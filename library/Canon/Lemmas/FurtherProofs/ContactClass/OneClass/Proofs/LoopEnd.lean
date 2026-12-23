/-
Loops of a second open book on a page of a first one.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CommonAngle
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.CommonRibbon
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopReach
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripSlide
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.CarriedMarks
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.SingleMiddle

/-!
# Loops of a second open book on a page of a first one

The loops dual to the strips of a second open book lie on a page of a first one, each of them
crosses one of its strips, and some field along them turns the pages of both books forward.  Then
isotopies give the books one angle near the loops and common strips near the crossings, and diagrams
of the two books with the middles of these strips marked are related by every relation that follows
the marks.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_related_of_loops`.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact FloerAnalysis HeegaardFloer
open StatementNotions FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ δ' : ℝ}
  {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M} {w : M} {g : Fin d' → ℝ → M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- On the page of angle `π` the angle of an open book grows like its negative imaginary part. -/
theorem rate_neg_im {x : M} (h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x) (h1 : ρ x = -1)
    (v : TangentSpace (𝓡 3) x) : rate (fun y => -(ρ y).im) x v =
      (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v)).im := by
  have h2 := (((-Complex.imCLM).hasFDerivAt (x := ρ x)).hasMFDerivAt.comp x
    (h.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [h1, map_neg, map_one, neg_one_mul, Complex.neg_im]
  exact congrArg (fun A => A v) h2

omit [ConnectedSpace M] in
/-- **One angle near a set on two pages.**  A compact set lies on the pages of angle `π` of two open
books, and at each of its points some vector turns the pages of both forward.  Then an isotopy that
fixes the set gives the books one angle near it. -/
theorem exists_isotopy_angle_eq {Γ : Set M} (hΓ : IsCompact Γ)
    (hL : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hL' : ∀ x ∉ ⋃ i, range (L' i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ' x ∧ ‖ρ' x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x ≠ 0)
    (hΓL : ∀ x ∈ Γ, ρ x = -1 ∧ x ∉ ⋃ i, range (L i))
    (hΓL' : ∀ x ∈ Γ, ρ' x = -1 ∧ x ∉ ⋃ i, range (L' i))
    (hN : ∀ x ∈ Γ, ∃ v : TangentSpace (𝓡 3) x,
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v)).im ∧
      0 < (conj (ρ' x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x v)).im) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∈ Γ, ψ t x = x) ∧
      ∀ᶠ x in 𝓝ˢ Γ, x ∉ (⋃ i, range (L i)) ∧ ρ x = ρ' ((ψ 1).symm x) := by
  have hoff : ∀ᶠ x in 𝓝ˢ Γ, x ∉ (⋃ i, range (L i)) ∧ x ∉ ⋃ i, range (L' i) :=
    (L.isClosed_carrier.isOpen_compl.inter L'.isClosed_carrier.isOpen_compl).mem_nhdsSet.2
      fun x hx => ⟨(hΓL x hx).2, (hΓL' x hx).2⟩
  have him : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun z : ℂ => -z.im :=
    Complex.imCLM.contDiff.neg.contMDiff
  obtain ⟨ψ, hψ, -, hψΓ, he⟩ := exists_isotopy_comp_eq (f₁ := fun x => -(ρ' x).im)
    (f₂ := fun x => -(ρ x).im) hΓ isOpen_univ (subset_univ Γ)
    (hoff.mono fun x hx => him.contMDiffAt.comp x (hL' x hx.2).1)
    (hoff.mono fun x hx => him.contMDiffAt.comp x (hL x hx.1).1)
    (fun x hx => by simp [(hΓL x hx).1, (hΓL' x hx).1]) fun x hx => by
      obtain ⟨v, h1, h2⟩ := hN x hx
      exact ⟨v, by rwa [rate_neg_im (hL' x (hΓL' x hx).2).1 (hΓL' x hx).1],
        by rwa [rate_neg_im (hL x (hΓL x hx).2).1 (hΓL x hx).1]⟩
  refine ⟨ψ, hψ, hψΓ, ?_⟩
  have hs : Tendsto (ψ 1).symm (𝓝ˢ Γ) (𝓝ˢ Γ) :=
    (ψ 1).symm.continuous.tendsto_nhdsSet fun x hx => by
      rwa [← hψΓ 1 x hx, (ψ 1).symm_apply_apply]
  -- both angles are near `-1`
  have hre : ∀ᶠ x in 𝓝ˢ Γ, (ρ x).re < 0 ∧ (ρ' x).re < 0 :=
    eventually_nhdsSet_iff_forall.2 fun x hx =>
      ((Complex.continuous_re.continuousAt.comp
        (hL x (hΓL x hx).2).1.continuousAt).eventually_lt_const (by simp [(hΓL x hx).1])).and
      ((Complex.continuous_re.continuousAt.comp
        (hL' x (hΓL' x hx).2).1.continuousAt).eventually_lt_const (by simp [(hΓL' x hx).1]))
  filter_upwards [hoff, hre, hs.eventually he, hs.eventually hoff, hs.eventually hre]
    with x h1 h2 h3 h4 h5
  rw [(ψ 1).apply_symm_apply] at h3
  have h6 : (ρ x).im = (ρ' ((ψ 1).symm x)).im := neg_injective h3
  have h7 : ∀ {z z' : ℂ}, ‖z‖ = 1 → ‖z'‖ = 1 → z.re < 0 → z'.re < 0 → z.im = z'.im → z = z' :=
    fun {z z'} hz hz' hr hr' h => by
      have h8 : z.re ^ 2 = z'.re ^ 2 := by
        rw [← Complex.sq_norm_sub_sq_im, ← Complex.sq_norm_sub_sq_im, hz, hz', h]
      exact Complex.ext ((sq_eq_sq_iff_eq_or_eq_neg.1 h8).resolve_right fun h9 => by linarith) h
  exact ⟨h1.1, h7 (hL x h1.1).2.1 (hL' _ h4.2).2.1 h2.1 h5.2 h6⟩

/-- **The diagrams of a first book are related to those of a second one** whose dual loops lie on a
page of the first, when each loop crosses one strip of the first book forward and some vectors along
the loops turn the pages of both books forward. -/
theorem IsStripBook.exists_related_of_loops (hd' : 0 < d') (hB : IsStripBook o T ρ δ F)
    (hB' : IsStripBook o T' ρ' δ' F') (hg : IsDualLoops ρ' L' F' w g)
    (hpage : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ρ (g k u) = -1 ∧ g k u ∉ ⋃ i, range (L i))
    {j : Fin d' → Fin d} (hj : Injective j)
    (hgF : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F k p → k = j i ∧ p.1 = 1 / 2)
    (hcross : ∀ i, ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧
      θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, g i u = F (j i) (1 / 2, θ u))
    (hN : ∀ x ∈ ⋃ i, g i '' Icc 0 1, ∃ v : TangentSpace (𝓡 3) x,
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v)).im ∧
      0 < (conj (ρ' x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x v)).im)
    {s : Manifold.VectorFieldClass (𝓡 3) M} :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ {R : FloerVertex (reversedBased o w) Flavour.hat s →
        (Fin d' → M) → FloerVertex (reversedBased o w) Flavour.hat s → (Fin d' → M) → Prop}
      (_ : FollowsMarks R) {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L ρ H → IsPageTurn L' ρ' H' → IsBookGenerator T ρ δ F H c v.diagram x →
        IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' →
          R v (fun k => F (j k) (crossTime c, stripHeight c)) v'
            fun k => F' k (crossTime c, stripHeight c) := by
  have hΓ : IsCompact (⋃ i, g i '' Icc 0 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (hg.contMDiff i).continuous
  have hw : w ∈ ⋃ i, g i '' Icc 0 1 := mem_iUnion.2 ⟨⟨0, hd'⟩, 0, by simp, hg.apply_zero _⟩
  have hreach : ∀ x, ρ x = -1 → x ∉ ⋃ i, range (L i) → x ∉ ⋃ i, g i '' Icc 0 1 →
      ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ i, range (L i)).Nonempty ∧
        C ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ⋃ i, g i '' Icc 0 1 := by
    have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
    exact fun x => hB.exists_reaching (fun i => (hg.contMDiff i).continuous.continuousOn)
      hg.apply_zero hg.apply_one hpage hg.eq_of_eq hgF hcross
  -- one angle near the loops
  obtain ⟨ψ, hψ, hψΓ, hρ⟩ := exists_isotopy_angle_eq hΓ hB.isOpenBook.1 hB'.isOpenBook.1
    (by
      rintro _ hx
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
      exact hpage i u hu)
    (by
      rintro _ hx
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
      exact hg.mem_page i u) hN
  have hψg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (g i u) = g i u := fun i u hu =>
    hψΓ 1 _ (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
  have hB₁ := hB'.mapDiffeo (ψ 1) (o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1)
  have hg₁ := hg.mapDiffeo (ψ 1)
  rw [hψΓ 1 w hw] at hg₁
  have hΓ₁ : ⋃ i, ψ 1 ∘ g i '' Icc 0 1 = ⋃ i, g i '' Icc 0 1 :=
    iUnion_congr fun i => image_congr (hψg i)
  -- common strips near the crossings
  obtain ⟨φ, hφ, hφw, hφL, hφρ, hφg, hφF⟩ := hB.exists_isotopy_strip_eq hB₁ hg₁ (by
    rwa [hΓ₁]) (j := j) (fun i => by
      obtain ⟨u₀, hu₀, θ, hθ, hθ0, hθ', h⟩ := hcross i
      refine ⟨u₀, hu₀, θ, hθ, hθ0, hθ', ?_⟩
      filter_upwards [h, Ioo_mem_nhds hu₀.1 hu₀.2] with u h1 h2
      rw [← h1]
      exact hψg i u (Ioo_subset_Icc_self h2))
  have hB₂ := hB₁.mapDiffeo (φ 1) (o.preserves_of_diffeomorph_family φ hφ.1 hφ.2.1 1)
  have hg₂ := hg₁.mapDiffeo (φ 1)
  rw [hφw 1] at hg₂
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∃ u' ∈ Icc (0 : ℝ) 1, φ 1 (ψ 1 (g i u)) = g i u' := by
    intro i u hu
    obtain ⟨u', hu', he⟩ := (hφg i).subset ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u', hu', he.symm.trans (hψg i u' hu')⟩
  have hΓ₂ : ⋃ i, φ 1 ∘ (ψ 1 ∘ g i) '' Icc 0 1 = ⋃ i, g i '' Icc 0 1 :=
    (iUnion_congr fun i => (image_comp _ _ _).trans (hφg i)).trans hΓ₁
  obtain ⟨η, hη, h⟩ := hB.exists_related hd' hB₂ hg₂
    (by
      rw [hΓ₂]
      refine hρ.mono fun x hx => ⟨hx.1, hx.2.trans ?_⟩
      by_cases h1 : (φ 1).symm x ∈ ⋃ i, range (L'.mapDiffeo (ψ 1) i)
      · have h2 := hφL 1 _ h1
        rw [(φ 1).apply_symm_apply] at h2
        exact congrArg (fun y => ρ' ((ψ 1).symm y)) h2
      · have h2 := (hφρ 1 _ h1).2
        rwa [(φ 1).apply_symm_apply] at h2) hj
    (fun i k u hu p hp he => by
      obtain ⟨u', hu', h1⟩ := hmem i u hu
      exact hgF i k u' hu' p hp (h1.symm.trans he))
    (fun i => (hφF i).mono fun p hp => hp.symm) (by rwa [hΓ₂])
  refine ⟨η, hη, fun c hc R hR v v' H H' x x' hH hH' hx hx' => ?_⟩
  obtain ⟨e, hs, H₁, he, hi, hH₁, hx₁⟩ := exists_isBookGenerator_push hψ (fun t => hψΓ t w hw) v'
    hH' hx'
  obtain ⟨e', hs', H₂, he', hi', hH₂, hx₂⟩ := exists_isBookGenerator_push hφ hφw (v'.push e hs) hH₁
    hx₁
  have h₁ := hR.push v' (fun k => F' k (crossTime c, stripHeight c)) e hs hi
  have h₂ := hR.push (v'.push e hs)
    (e.toDiffeomorph ∘ fun k => F' k (crossTime c, stripHeight c)) e' hs' hi'
  rw [he] at h₁ h₂
  rw [he'] at h₂
  exact hR.trans (h c hc hR hH hH₂ hx hx₂) (hR.symm (hR.trans h₁ h₂))

omit [CompactSpace M] [ConnectedSpace M] in
/-- **The only generator through the crossings on all strips** is the distinguished one. -/
theorem IsBookGenerator.middles_crossings {H : ℝ → M ≃ₜ M} {c : ℝ} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (h : IsBookGenerator T ρ δ F H c D x) :
    middles D (fun k _ => F k (crossTime c, stripHeight c)) = {x} := by
  obtain ⟨e, p, hD, hp, hpe⟩ := h
  rw [← hD.middles_eq hp hpe (j := e.symm) (by simp [e.symm.surjective.range_eq])
    (fun i hi => absurd (e.symm.surjective i) hi) (σ := fun _ => id) fun _ => rfl]
  refine Set.ext fun y => forall_congr' fun k => ?_
  dsimp only
  rw [innerStrip_half hD.abs_lt _ rfl, comp_apply, e.apply_symm_apply]

/-- **The classes on the distinguished generator** of the first book are carried to those of the
second one. -/
theorem IsStripBook.exists_carriesClasses_of_loops (hd' : 0 < d') (hB : IsStripBook o T ρ δ F)
    (hB' : IsStripBook o T' ρ' δ' F') (hg : IsDualLoops ρ' L' F' w g)
    (hpage : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ρ (g k u) = -1 ∧ g k u ∉ ⋃ i, range (L i))
    {j : Fin d' → Fin d} (hj : Injective j)
    (hgF : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F k p → k = j i ∧ p.1 = 1 / 2)
    (hcross : ∀ i, ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧
      θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, g i u = F (j i) (1 / 2, θ u))
    (hN : ∀ x ∈ ⋃ i, g i '' Icc 0 1, ∃ v : TangentSpace (𝓡 3) x,
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v)).im ∧
      0 < (conj (ρ' x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x v)).im)
    {s : Manifold.VectorFieldClass (𝓡 3) M} :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L ρ H → IsPageTurn L' ρ' H' → IsBookGenerator T ρ δ F H c v.diagram x →
        IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' → CarriesClasses v {x} v' {x'} := by
  have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
  obtain ⟨η, hη, h⟩ := hB.exists_related_of_loops hd' hB' hg hpage hj hgF hcross hN (s := s)
  refine ⟨η, hη, fun c hc v v' H H' x x' hH hH' hx hx' => ?_⟩
  obtain ⟨h1, -⟩ := h c hc followsMarks_carriesClasses hH hH' hx hx'
  have h2 : {x} ⊆ middles v.diagram fun k _ => F (j k) (crossTime c, stripHeight c) :=
    singleton_subset_iff.2 fun k => hx.middles_crossings.ge (mem_singleton x) (j k)
  exact (CarriesClasses.of_subset h2).trans (h1.trans (.of_subset hx'.middles_crossings.le))

end FurtherProofs.ContactClass

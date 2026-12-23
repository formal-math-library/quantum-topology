/-
A third open book that two open books of one contact structure reach.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.BouquetStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.GrayFixed
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.Spine

/-!
# A common third book

Two open books support one contact structure.  The Legendrian spines of both are moved until they
meet in one point only.  Then they lie together in the page of a third open book, whose dual loops
are reached from each of the two books by half twists.

## Main results

* `FurtherProofs.ContactClass.exists_reachesLoops`: the third book.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open FloerTheory.ContactIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Finitely many numbers are avoided by a unit number. -/
theorem exists_norm_eq_one_notMem {E : Set ℂ} (hE : E.Finite) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ∉ E := by
  have h : (Metric.sphere (0 : ℂ) 1).Infinite :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).infinite_of_nontrivial
      ⟨1, by simp, -1, by simp, by norm_num⟩
  obtain ⟨ζ, h1, h2⟩ := h.exists_notMem_finite hE
  exact ⟨ζ, by simpa using h1, h2⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M} {n n' d d' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {π π' : M → ℂ} {δ δ' : ℝ} {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M}

omit [ConnectedSpace M] in
/-- A contact structure is isotopic to that of every form adapted to a book that supports it. -/
theorem isContactIsotopic_of_isSupportingOpenBook (h : IsSupportingOpenBook o α L π)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : IsContactForm o β)
    (hβ' : IsSupportingOpenBook.IsAdapted o L π β) : IsContactIsotopic o α β := by
  obtain ⟨-, hB, α', hα, hα'⟩ := h
  refine isContactIsotopic_trans hα
    (isContactIsotopic_of_isAdapted hB ?_ hα' hβ hβ')
  obtain ⟨-, -, A, -, hA, -, h1⟩ := hα
  exact h1 ▸ hA 1

/-- **A common third book.**  Two open books with strips support one contact structure.  Then half
twists lead from each of them to a book whose page contains the dual loops of one third book. -/
theorem exists_reachesLoops (hB : IsStripBook o T π δ F) (hL : ∀ x ∈ L.carrier, π x = 0)
    (hα : IsSupportingOpenBook o α L π) (hw : w ∈ openPage L π)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (hB' : IsStripBook o T' π' δ' F')
    (hL' : ∀ x ∈ L'.carrier, π' x = 0) (hα' : IsSupportingOpenBook o α L' π')
    (hw' : w ∈ openPage L' π') (hwF' : ∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hd : 0 < d ∨ 0 < d') :
    ∃ (n₀ d₀ : ℕ) (L₀ : Knot.Link (𝓡 3) M n₀) (T₀ : Knot.Tube L₀) (π₀ : M → ℂ) (δ₀ : ℝ)
      (F₀ : Fin d₀ → ℝ × ℝ → M) (g : Fin d₀ → ℝ → M), 0 < d₀ ∧ IsStripBook o T₀ π₀ δ₀ F₀ ∧
      (∀ x ∈ L₀.carrier, π₀ x = 0) ∧ (∀ i, w ∉ F₀ i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      IsDualLoops π₀ L₀ F₀ w g ∧ ReachesLoops o T π δ F w π₀ g ∧
      ReachesLoops o T' π' δ' F' w π₀ g := by
  obtain ⟨α₁, C, Θ, K, a, hK, hΘ, ha⟩ := hB.exists_isSpine hL hw hwF
  obtain ⟨α₂, C', Θ', K', a', hK', hΘ', ha'⟩ := hB'.exists_isSpine hL' hw' hwF'
  -- the contact structures are made equal
  obtain ⟨χ, hχ, hχw, f, -, hf, hχα⟩ := exists_isotopy_fixing_pullback_eq_smul
    (isContactIsotopic_trans (isContactIsotopic_symm
      (isContactIsotopic_of_isSupportingOpenBook hα' hK'.isContactForm hK'.isAdapted))
      (isContactIsotopic_of_isSupportingOpenBook hα hK.isContactForm hK.isAdapted)) w
  have hχr : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
      α₁ (χ 1 x) ![mfderiv (𝓡 3) (𝓡 3) (χ 1) x v] = r * α₂ x ![v] := fun x =>
    ⟨f x, hf x, fun v => by
      have h1 := congrArg (fun A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ => A ![v])
        (congrFun hχα x)
      refine Eq.trans (Eq.trans ?_ (Manifold.pullback_apply (χ 1) α₁ x ![v]).symm) h1
      exact congrArg (α₁ (χ 1 x)) (funext fun i => by fin_cases i; rfl)⟩
  -- the radial charts are matched
  have hχΘ : IsRadialChart α₁ w C' (χ 1 ∘ Θ') := by
    refine ⟨hΘ'.pos, (congrArg (χ 1) hΘ'.apply_zero).trans (hχw 1), hΘ'.contMDiffAt.mono fun p hp =>
      (χ 1).contMDiff.contMDiffAt.comp p hp, ?_⟩
    filter_upwards [hΘ'.exists_pos, hΘ'.contMDiffAt] with p ⟨r, hr, h1⟩ h2
    obtain ⟨s, hs, h3⟩ := hχr (Θ' p)
    refine ⟨s * r, mul_pos hs hr, fun v => ?_⟩
    rw [mul_assoc, ← h1, ← h3]
    exact congrArg (fun v => α₁ (χ 1 (Θ' p)) ![v]) (mfderiv_comp_apply p
      ((χ 1).contMDiff.mdifferentiable (by simp) _) (h2.mdifferentiableAt (by simp)) v)
  obtain ⟨ζ, hζ, hζa⟩ := exists_norm_eq_one_notMem
    (finite_range fun p : (Fin d × Bool) × (Fin d' × Bool) => a p.1 / a' p.2)
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
  have hne : ∀ p q, a p ≠ ζ * a' q := fun p q he => hζa ⟨(p, q), (div_eq_iff (norm_pos_iff.1
    (ha'.norm_eq q ▸ one_pos))).2 he⟩
  obtain ⟨Φ, hΦ, hΦw, -, hΦΘ⟩ := IsRadialChart.exists_isContactIsotopy hK.isContactForm hΘ hχΘ
    univ_mem hζ
  -- the second bouquet is a star in the same disc
  let γ : Fin d' → ℝ → M := fun l => Φ 1 ∘ χ 1 ∘ K' l
  have hγ : ∀ l, IsLegendrianCurve α₁ (γ l) := fun l =>
    ((hK'.isLegendrianCurve l).comp hχr).comp (hΦ.exists_pos 1)
  have hγb : IsBouquet w γ := by
    have h1 := (hK'.isBouquet.mapDiffeo (χ 1)).mapDiffeo (Φ 1)
    rwa [hχw, hΦw] at h1
  have hγa : IsStar γ (fun z => Θ (0, z)) fun p => ζ * a' p := by
    refine ⟨ha.contMDiffAt, ha.injective_mfderiv, (mul_right_injective₀ hζ0).comp ha'.injective,
      fun p => by rw [norm_mul, hζ, ha'.norm_eq, mul_one], fun l => ?_⟩
    have hray : ∀ b, ∀ᶠ u : ℝ in 𝓝 0, Φ 1 (χ 1 (Θ' (0, u * a' (l, b)))) =
        Θ (0, u * (ζ * a' (l, b))) := fun b => by
      have h1 : Tendsto (fun u : ℝ => ((0 : ℝ), (u : ℂ) * a' (l, b))) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [h1.eventually hΦΘ] with u hu
      rw [← mul_left_comm]
      simpa using hu
    filter_upwards [ha'.eq_ray l, hray false, hray true] with u h1 h2 h3
    exact ⟨(congrArg (fun x => Φ 1 (χ 1 x)) h1.1).trans h2,
      (congrArg (fun x => Φ 1 (χ 1 x)) h1.2).trans h3⟩
  -- it is moved off the first one
  obtain ⟨Θ₀, h0, hΘ₀⟩ := hΘ.isLocalDiffeomorphAt hK.isContactForm
  obtain ⟨Ψ, hΨ, hΨw, hΨγ⟩ := hK.exists_isContactIsotopy hγ (ha.eventually_eq_of_ne hK.isBouquet hγa
    hγb (U := (fun z => ((0 : ℝ), z)) ⁻¹' Θ₀.source)
    ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (Θ₀.open_source.mem_nhds h0)) (fun z hz z' hz' he => (Prod.mk.inj (Θ₀.toPartialEquiv.injOn hz
        hz' ((hΘ₀ hz).symm.trans (he.trans (hΘ₀ hz'))))).2) hne)
  let Ξ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (χ t).trans ((Φ t).trans (Ψ t))
  have hΞ' := hΦ.trans hΨ
  have hΞ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) Ξ := isotopy_trans hχ
    ⟨hΞ'.contMDiff, Diffeomorph.ext hΞ'.zero_apply, univ, isCompact_univ,
      fun _ _ h => absurd (mem_univ _) h⟩
  have hΞw : ∀ t, Ξ t w = w := fun t =>
    (congrArg (fun x => Ψ t (Φ t x)) (hχw t)).trans ((congrArg (Ψ t) (hΦw t)).trans
      (hΨw.self_of_nhds t))
  have hΞr : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
      α₁ (Ξ 1 x) ![mfderiv (𝓡 3) (𝓡 3) (Ξ 1) x v] = r * α₂ x ![v] := fun x => by
    obtain ⟨r, hr, hrv⟩ := hχr x
    obtain ⟨s, hs, hsv⟩ := hΞ'.exists_pos 1 (χ 1 x)
    refine ⟨s * r, mul_pos hs hr, fun v => ?_⟩
    rw [mul_assoc, ← hrv, ← hsv]
    exact congrArg (fun v => α₁ (Ξ 1 x) ![v]) (mfderiv_comp_apply x
      (((Φ 1).trans (Ψ 1)).contMDiff.mdifferentiable (by simp) _)
      ((χ 1).contMDiff.mdifferentiable (by simp) _) v)
  -- the third book
  have hγ' : IsBouquet w fun l => Ψ 1 ∘ γ l := by
    have h1 := hγb.mapDiffeo (Ψ 1)
    rwa [hΨw.self_of_nhds 1] at h1
  have hγa' : IsStar (fun l => Ψ 1 ∘ γ l) (fun z => Θ (0, z)) fun p => ζ * a' p :=
    { hγa with
      eq_ray := fun l => by
        have h1 : Tendsto (γ l) (𝓝 0) (𝓝 w) :=
          (hγb.contMDiff l).continuous.tendsto' _ _ (hγb.apply_zero l)
        have h2 : Tendsto (fun u => γ l (1 - u)) (𝓝 0) (𝓝 w) :=
          ((hγb.contMDiff l).continuous.comp (continuous_const.sub continuous_id)).tendsto' _ _
            ((congrArg (γ l) (sub_zero 1)).trans (hγb.apply_one l))
        filter_upwards [hγa.eq_ray l, h1.eventually hΨw, h2.eventually hΨw] with u h3 h4 h5
        exact ⟨(h4 1).trans h3.1, (h5 1).trans h3.2⟩ }
  have hplane : ∀ z, α₁ (Θ (0, 0)) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => Θ (0, z)) 0 z] = 0 :=
    fun z => by
      obtain ⟨r, -, hr⟩ := hΘ.exists_pos.self_of_nhds
      have h1 : HasFDerivAt (fun z : ℂ => ((0 : ℝ), z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) 0 :=
        (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
      have h2 := mfderiv_comp_apply (0 : ℂ) (g := Θ) (f := fun z : ℂ => ((0 : ℝ), z))
        (hΘ.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
        h1.differentiableAt.mdifferentiableAt z
      rw [mfderiv_eq_fderiv, h1.fderiv] at h2
      exact (congrArg (fun v => α₁ (Θ 0) ![v]) h2).trans ((hr (0, z)).trans (by simp))
  have : Nonempty (Fin d ⊕ Fin d') := hd.elim (fun h => ⟨.inl ⟨0, h⟩⟩) fun h => ⟨.inr ⟨0, h⟩⟩
  obtain ⟨n₀, d₀, L₀, T₀, π₀, δ₀, F₀, g, β, i, ρ, hB₀, hL₀, hwF₀, hg, hβ, hβ', hβα, hgβ, hβw, hi,
    hρ⟩ := IsBouquet.exists_isStripBook hK.isContactForm (hK.isBouquet.sumElim hγ' hΨγ) (by
      rintro (k | l) u -
      exacts [(hK.isLegendrianCurve k).apply_eq_zero u,
        ((hγ l).comp (hΨ.exists_pos 1)).apply_eq_zero u]) (ha.sumElim hγa' hne) hplane
  have hd₀ : 0 < d₀ := (i (Classical.arbitrary _)).pos
  have hb : IsLegendrianBook o T₀ π₀ δ₀ F₀ w g α₁ := ⟨hB₀, hg, β, hβ, hβ', hβα, hgβ, hβw⟩
  refine ⟨n₀, d₀, L₀, T₀, π₀, δ₀, F₀, g, hd₀, hB₀, hL₀, hwF₀, hg,
    hK.reachesLoops hd₀ hb (hi.comp Sum.inl_injective)
      (fun k => ⟨(hρ (.inl k)).1, (hρ (.inl k)).2.1, (hρ (.inl k)).2.2.1, (hρ (.inl k)).2.2.2.1⟩)
      fun k => (hρ (.inl k)).2.2.2.2,
    .of_isotopy hΞ hΞw (hK'.reachesLoops hd₀ (hb.mapDiffeo hd₀ (Ξ 1).symm
      (o.preserves_of_diffeomorph_family (fun t => (Ξ t).symm) (isotopy_symm hΞ).1
        (isotopy_symm hΞ).2.1 1)
      (o.preserves_of_diffeomorph_family Ξ hΞ.1 hΞ.2.1 1) ?_ hΞr) (hi.comp Sum.inr_injective)
      (fun k => ⟨(hρ (.inr k)).1, (hρ (.inr k)).2.1, (hρ (.inr k)).2.2.1, (hρ (.inr k)).2.2.2.1⟩)
      fun k u hu => ?_)⟩
  · exact (Ξ 1).injective (((Ξ 1).apply_symm_apply w).trans (hΞw 1).symm)
  · exact (congrArg (Ξ 1).symm ((hρ (.inr k)).2.2.2.2 u hu)).trans ((Ξ 1).symm_apply_apply _)

end FurtherProofs.ContactClass

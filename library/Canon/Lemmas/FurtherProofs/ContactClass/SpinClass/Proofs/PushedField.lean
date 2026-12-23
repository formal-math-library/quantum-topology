/-
The field of the distinguished generator of an open book and its turns along the lines of the bands.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.PushedFields
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideTurns
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BandPoints
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookLift
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.DiagramBands
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.UpperBands

/-!
# The field of the distinguished generator

The field of the distinguished generator of a diagram of an open book may be taken equal to the
gradient-like field on the closed page of angle `0`.  Its lifts to spinors over the two halves of
the book then have the same turns along the lines of the bands at some small height.

## Main results

* `FurtherProofs.ContactClass.bandVel_eq_frameVel`: velocities in a band.
* `FurtherProofs.ContactClass.exists_pushedField`: the field.
-/

open Set Function Filter PoleDegree FarFloer.Contact FloerAnalysis FloerAnalysis.SpinClass
  FloerAnalysis.Isotopy HeegaardFloer HeegaardFloer.IsGeneratorSpinClass FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}
  {E : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {Γ Γ' : ℝ × ℝ → S}

/-- The horizontal vector of a band is the velocity of its line. -/
theorem bandVel_eq_frameVel (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hΓ : IsBand Γ) (t d : ℝ) :
    bandVel ι E Γ (t, d) (1, 0) = frameVel E (fun t => ι (Γ (t, d))) t := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, d)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const d t)).hasMFDerivAt
  have h2 := ((hι.mdifferentiable (by simp) _).hasMFDerivAt.comp t
    ((hΓ.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp t h1)).mfderiv
  show _ = E (ι (Γ (t, d))) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (ι ∘ Γ ∘ fun t => (t, d)) t (1 : ℝ))
  rw [h2]
  rfl

/-- Bands that agree near a point have the same vectors there. -/
theorem triple_bandVel_congr {p : ℝ × ℝ} (h : Γ =ᶠ[𝓝 p] Γ') (w : ∀ q : M, TangentSpace (𝓡 3) q) :
    triple (E (ι (Γ p)) (w (ι (Γ p)))) (bandVel ι E Γ p (1, 0)) (bandVel ι E Γ p (0, 1)) =
      triple (E (ι (Γ' p)) (w (ι (Γ' p)))) (bandVel ι E Γ' p (1, 0)) (bandVel ι E Γ' p (0, 1)) := by
  have e : bandDeriv Γ p = bandDeriv Γ' p := h.mfderiv_eq
  simp only [bandVel]
  rw [e, h.self_of_nhds]

/-- The image of a periodic family of points over a compact set is compact. -/
theorem isCompact_image_univ_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : ℝ × X → Y} (hφ : Continuous φ) (hp : ∀ x, Periodic (fun t => φ (t, x)) (2 * π)) {A : Set X}
    (hA : IsCompact A) : IsCompact (φ '' (univ ×ˢ A)) := by
  rw [show φ '' (univ ×ˢ A) = φ '' (Icc 0 (2 * π) ×ˢ A) from
    Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) le_rfl))]
  · exact (isCompact_Icc.prod hA).image hφ
  · rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    obtain ⟨s, hs, e⟩ := (hp x).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(s, x), ⟨Ico_subset_Icc_self hs, hx⟩, e.symm⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {θ : M → ℂ} {T : Knot.Tube L} {δ c : ℝ} {g : ℕ} {F : Fin g → ℝ × ℝ → M}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
  [RiemannSurface S] [CompactSpace S] [PreconnectedSpace S] [Nonempty S]

/-- **The pushed field.** -/
theorem exists_pushedField
    (hE : Continuous fun v : TangentBundle (𝓡 3) M => E v.1 v.2) (hEi : ∀ q, Injective (E q))
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hr : range ι = H₁ ∩ H₂)
    (hθ : ContinuousOn θ (⋃ i, range (L i))ᶜ) (hθ1 : ∀ q ∉ ⋃ i, range (L i), ‖θ q‖ = 1)
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsContactDiagram.IsPageTurn L θ fun t => (H t).toHomeomorph)
    (hHT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    (h : IsBookDiagram θ T δ (H π) c F H₁ H₂ α β z) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField H₁ H₂ α β w) {x : Fin g → M}
    (hx : ∀ i, x i = F i (crossTime c, stripHeight c)) {v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hball : FloerAnalysis.SpinBalls.IsBallChange w z x v) :
    ∃ (r : ℝ) (m : Fin g → ℤ) (b : Fin g → Circle → M) (v' : ∀ q : M, TangentSpace (𝓡 3) q)
      (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v'),
      Manifold.VectorFieldClass.mk v' hv' = Manifold.VectorFieldClass.mk v hv ∧
      (∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1}, v' q = w q) ∧
      (∀ i, Continuous (b i) ∧ Injective (b i) ∧ range (b i) = range (β i) ∧
        ∀ t, b i (Circle.exp t) = turnBand (F i) (H (-π)) (t, c)) ∧
      (∀ s : M → ℂ × ℂ, ContinuousOn s H₁ →
        (∀ q ∈ H₁, IsSpinor (E q (v' q)) (s q) ∧ s q ≠ 0) →
        ∀ i, Winds (fun t => normal (s (turnBand (F i) (H π) (t, r)))
          (frameVel E (fun t => turnBand (F i) (H π) (t, r)) t)) (m i)) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s H₂ →
        (∀ q ∈ H₂, IsSpinor (E q (v' q)) (s q) ∧ s q ≠ 0) →
        ∀ i, Winds (fun t => normal (s (turnBand (F i) (H (-π)) (t, r)))
          (frameVel E (fun t => turnBand (F i) (H (-π)) (t, r)) t)) (m i) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hF := h.isStripSystem
  have hK : IsHalfTurn θ T (H π) := isHalfTurn_of_isPageTurn hH hHT (by simp [Circle.coe_exp])
  have hK' : IsHalfTurn θ T (H (-π)) := isHalfTurn_of_isPageTurn hH hHT (by simp [Circle.coe_exp])
  have hsurf : range ι = {q | q ∈ (⋃ i, range (L i)) ∨ θ q = 1 ∨ θ q = -1} := by
    rw [hr, h.lowerBody_eq, h.upperBody_eq, halfBook_inter hθ1]
  have hemb := hι.isEmbedding
  have : T2Space S := hemb.t2Space
  have hdι := ((Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hι).2.2
  -- the flows
  have hU : H₁ ∪ H₂ = univ := by
    rw [h.lowerBody_eq, h.upperBody_eq]
    exact eq_univ_of_forall fun q => (le_total (θ q).im 0).imp Or.inr Or.inr
  obtain ⟨F₁, hFb, hFl, hFc⟩ := exists_lowerFlow hw hU
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hU)
  have hlev : G.level = F₁.level := by rw [hGl, hFl, inter_comm]
  have hιl : range ι = F₁.level := hr.trans hFl.symm
  have hιm : ∀ p, ι p ∈ F₁.level := fun p => hιl.le (mem_range_self p)
  -- the bands
  obtain ⟨k, f, hk, hk', hkm, hk1, hk0, hf, hfp, hf4, hkf⟩ := exists_heightChange h.abs_lt
  obtain ⟨Γ, a, hΓ, hΓF, ha, haΓ⟩ := exists_bookCircles hι hsurf hF hK hk hk' hkm.injective hk1 hf
    hfp fun t => (hf4 t).trans_lt (by norm_num)
  obtain ⟨Γ', b, hΓ', hΓF', hb, hbΓ⟩ := exists_bookCircles hι hsurf hF hK' hk hk' hkm.injective hk1
    (f := fun _ => 0) contDiff_const (fun _ => rfl) (by simp)
  have hexp : ∀ f : Circle → S, range (fun s => ι (f s)) = range fun t => ι (f (Circle.exp t)) :=
    fun f => (Circle.exp_surjective.range_comp (ι ∘ f)).symm
  have hαr : ∀ i, range (fun s => ι (a i s)) = range (α i) := fun i => by
    rw [hexp, h.range_lower]
    simp only [haΓ, hΓF, hkf]
    exact range_turnBand_cos hF hK i fun x => -x / 2
  have hβr : ∀ i, range (fun s => ι (b i s)) = range (β i) := fun i => by
    rw [hexp, h.range_upper]
    simp only [hbΓ, hΓF', hk0]
    refine (range_turnBand_cos hF hK' i fun _ => c).trans (congrArg (levelArc (F i) c ∪ ·)
      (congrFun (image_eq_preimage_of_inverse (fun x => ?_) fun x => ?_) _))
    · rw [← hadd, add_neg_cancel]
      exact hH.2.1 x
    · rw [← hadd, neg_add_cancel]
      exact hH.2.1 x
  -- the signs
  have hwc : Continuous fun q => E q (w q) := continuous_frame hE hw.1.continuous
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι.contMDiff hdι hE hEi F₁.f_smooth hιm (V := w) hwc
    fun p => (F₁.increasing _ (F₁.ne_zero_of_level (hιm p))).ne'
  choose ξ hξ1 hξ using fun i =>
    exists_bandSign hι.contMDiff hE (hΓ i) (hwc.comp hemb.continuous) hsign
  have hξ' : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ i : ℝ) *
      triple (E (ι (Γ' i p)) (w (ι (Γ' i p))))
        (bandVel ι E (Γ' i) p (1, 0))
        (bandVel ι E (Γ' i) p (0, 1)) := fun i => by
    obtain ⟨ξ', hξ1', hξ'⟩ :=
      exists_bandSign hι.contMDiff hE (hΓ' i) (hwc.comp hemb.continuous) hsign
    have h1 := hξ i (π / 2, 0) (by simp)
    have h2 := hξ' (π / 2, 0) (by simp)
    have hev : Γ' i =ᶠ[𝓝 (π / 2, 0)] Γ i := by
      have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (π / 2, 0), 0 < Real.sin p.1 :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin p.1).continuousAt.eventually_const_lt
          (by simp)
      filter_upwards [hs] with p hp
      refine hemb.injective ?_
      rw [hΓF, hΓF', turnBand, turnBand, if_pos hp.le, if_pos hp.le]
    rw [triple_bandVel_congr hev] at h2
    obtain rfl : ξ' = ξ i := by
      rcases hξ1' with e | e <;> rcases hξ1 i with e' | e' <;> rw [e, e'] <;> rw [e] at h2 <;>
        rw [e'] at h1 <;> push_cast at h1 h2 <;> linarith
    exact hξ'
  -- the thin bands
  have hzΓ : ∀ i (p : ℝ × ℝ), ι (Γ i p) ≠ z ∧ ι (Γ' i p) ≠ z := fun i p => by
    rw [hΓF, hΓF']
    exact ⟨turnBand_ne_basepoint hF hK h.basepoint_mem i (hk1 _),
      turnBand_ne_basepoint hF hK' h.basepoint_mem i (hk1 _)⟩
  have hFa : ∀ i, range (fun s => ι (a i s)) = F₁.circle i := fun i => (hαr i).trans (hFc i).symm
  have hGb' : ∀ i, range (fun s => ι (b i s)) = G.circle i := fun i => (hβr i).trans (hGc i).symm
  obtain ⟨B₀, hB₀z, ε, hε, hB₀⟩ := LowerFlow.Bands.exists_thinBands hι.contMDiff hemb hdι hιl hE hEi
    (hwc.comp hemb.continuous) hτ hsign ha hFa hΓ (f := fun _ => f)
    (fun _ => hf.differentiable (by simp)) (fun _ => hfp) (fun _ => hf4) haΓ hξ1 hξ (D := {z})
    isCompact_singleton fun i => by
      rw [← hFa, hexp]
      refine disjoint_singleton_right.2 ?_
      rintro ⟨t, ht⟩
      simp only [haΓ] at ht
      exact (hzΓ i _).1 ht
  obtain ⟨B, hR, ho, hsub, hle⟩ := B₀.exists_shrink hε
  obtain ⟨B', hB'z, hB'⟩ := exists_bands_turnsAsSides hι.contMDiff hemb hdι hE hEi G
    (hιl.trans hlev.symm) hwc hτ hsign hb hGb' hΓ' hbΓ hξ1 hξ' (D := {z}) isCompact_singleton
    fun i => by
      rw [← hGb', hexp]
      refine disjoint_singleton_right.2 ?_
      rintro ⟨t, ht⟩
      simp only [hbΓ] at ht
      exact (hzΓ i _).2 ht
  obtain ⟨d, ⟨hBd, hB'd⟩, hd0, hd4⟩ := (((hB₀ B hR ho hle).and hB').and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))))).exists
  have hd0 : 0 < d := hd0
  have hFC : ∀ i, IsCompact (F₁.circle i) := fun i =>
    hFa i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hGC : ∀ i, IsCompact (G.circle i) := fun i =>
    hGb' i ▸ isCompact_range (hemb.continuous.comp (hb.continuous i))
  -- the lines
  set A : Set (ℝ × ℝ) := Icc 0 1 ×ˢ (Icc d (1 / 4) ∪ Icc (-(1 / 4)) (-d)) with hA
  have hAc : IsCompact A := isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  let φ : (ℝ × ℝ → S) → ℝ × ℝ × ℝ → M := fun G y => ι (G (y.1, y.2.1 * f y.1 + y.2.2))
  have hφ : ∀ {G : ℝ × ℝ → S}, IsBand G → IsCompact (φ G '' (univ ×ˢ A)) := fun {G} hG =>
    isCompact_image_univ_prod (φ := φ G) ((hemb.continuous.comp hG.contMDiff.continuous).comp
      (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 * f y.1 + y.2.2)) (by
        have := hf.continuous
        fun_prop)) (fun x t => by simp only [φ, hfp t, hG.periodic]) hAc
  set Q : Set M := ((⋃ i, range (L i)) ∪ {q | θ q = 1}) ∪
    ⋃ i, (φ (Γ i) '' (univ ×ˢ A) ∪ φ (Γ' i) '' (univ ×ˢ A)) with hQ
  have hQc : IsCompact Q := (isClosed_page hθ).isCompact.union
    (isCompact_iUnion fun i => (hφ (hΓ i)).union (hφ (hΓ' i)))
  have hQl : Q ⊆ F₁.level := by
    rw [hQ, ← hιl, hsurf]
    refine union_subset (union_subset (fun q hq => Or.inl hq) fun q hq => Or.inr (Or.inl hq))
      (iUnion_subset fun i => ?_)
    rw [← hsurf]
    exact union_subset (image_subset_iff.2 fun y _ => mem_range_self _)
      (image_subset_iff.2 fun y _ => mem_range_self _)
  have hpage : ∀ q, θ q = -1 → q ∉ ⋃ i, range (L i) → q ∉ (⋃ i, range (L i)) ∪ {q | θ q = 1} := by
    rintro q h1 h2 (h3 | h3)
    · exact h2 h3
    · rw [mem_ofPred_eq, h1] at h3
      norm_num [Complex.ext_iff] at h3
  have hzQ : z ∉ Q := by
    rintro (h1 | h1)
    · exact hpage z h.basepoint_mem.1.1 h.basepoint_mem.1.2 h1
    · obtain ⟨i, ⟨y, -, h2⟩ | ⟨y, -, h2⟩⟩ := mem_iUnion.1 h1
      exacts [(hzΓ i _).1 h2, (hzΓ i _).2 h2]
  have hct : crossTime c ∈ Ioo (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec h.abs_lt).2.2 (mem_image_of_mem _ (by norm_num))
  have hxQ : ∀ i, x i ∉ Q := fun i => by
    have h0 := hF.mem_page i (crossTime c, stripHeight c) ⟨hct, abs_le.1 (abs_stripHeight_lt c).le⟩
    rw [← hx] at h0
    have hne : ∀ y ∈ (univ : Set ℝ) ×ˢ A, y.2.2 ≠ 0 := fun y hy e => by
      rcases hy.2.2 with h1 | h1 <;> rw [e] at h1 <;> linarith [h1.1, h1.2]
    rintro (h1 | h1)
    · exact hpage _ h0.1 h0.2 h1
    · obtain ⟨j, ⟨y, hy, h2⟩ | ⟨y, hy, h2⟩⟩ := mem_iUnion.1 h1
      · simp only [φ, hΓF, hx] at h2
        exact hne y hy (eq_zero_of_turnBand_eq hF hK h.abs_lt hkm.injective hk0 hkf h2)
      · simp only [φ, hΓF', hx] at h2
        exact hne y hy (eq_zero_of_turnBand_eq hF hK' h.abs_lt hkm.injective hk0 hkf h2)
  have hxα : ∀ i, x i ∈ range (α i) := fun i => by
    rw [h.range_lower, hx, ← climb_crossTime h.abs_lt]
    exact Or.inl ⟨_, Ioo_subset_Icc_self hct, rfl⟩
  have hxβ : ∀ i, x i ∈ range (β i) := fun i => by
    rw [h.range_upper, hx]
    exact Or.inl ⟨_, Ioo_subset_Icc_self hct, rfl⟩
  obtain ⟨v', hv', hmk, hv'w⟩ := exists_eqOn_caps hw hFc hGc hFl hlev B B' hFC hGC
    (hr.le (hsurf.ge (Or.inr (Or.inr h.basepoint_mem.1.1))))
    (fun i hi => disjoint_left.1 (hB₀z i) rfl (hsub i hi))
    (fun i hi => disjoint_left.1 (hB'z i) rfl hi) (Equiv.refl _) (Equiv.refl _) hxα hxβ hv hball
    hQc hQl hzQ hxQ
  have hmem : ∀ (l e : ℝ) (σ : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
      (l, σ * e) ∈ A := fun l e σ hl he hσ => by
    refine ⟨hl, ?_⟩
    rcases hσ with rfl | rfl
    · exact Or.inl (by simpa using he)
    · exact Or.inr ⟨by push_cast; linarith [he.2], by push_cast; linarith [he.1]⟩
  refine ⟨k d, fun i => -ξ i, fun i s => ι (b i s), v', hv', hmk, fun q hq =>
    hv'w q (Or.inr (Or.inl hq)), fun i => ⟨hemb.continuous.comp (hb.continuous i),
      hemb.injective.comp (hb.injective i), hβr i, fun t => by simp only [hbΓ, hΓF', hk0]⟩,
    fun s hs hsv i => ?_, fun s hs hsv i => ?_⟩
  · have h1 := hasSideTurns_of_eqOn B hE hEi (hBd i) hs hsv
      (fun q hq => ⟨hFb.le ((B.caps_spec i (hFC i) (hFa i ▸ range_nonempty _)).2 q hq).1,
        congrArg (E q) (hv'w q (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩))))⟩)
      (fun t l e σ hl he' hσ => ⟨(hr.le (mem_range_self _)).1, congrArg (E _) (hv'w _
        (Or.inr (Or.inr (mem_iUnion.2 ⟨i, Or.inl ⟨(t, l, σ * e), ⟨trivial, hmem l e σ hl he' hσ⟩,
          rfl⟩⟩))))⟩) 1 (Or.inl rfl)
    simpa only [Int.cast_one, one_mul, bandVel_eq_frameVel hι.contMDiff (hΓ i), hΓF] using h1
  · have h1 := hasSideTurns_neg_iff.1 (hasSideTurns_of_eqOn B' (w := fun q => -w q)
      (L := fun q => -E q) hE.neg (fun q => neg_injective.comp (hEi q)) (hB'd i) hs hsv
      (fun q hq => ⟨hGb.le ((B'.caps_spec i (hGC i) (hGb' i ▸ range_nonempty _)).2 q hq).1,
        (congrArg (E q) (hv'w q (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hq⟩))))).trans
          (by simp)⟩)
      (fun t l e σ hl he' hσ => ⟨(hr.le (mem_range_self _)).2, (congrArg (E _) (hv'w _
        (Or.inr (Or.inr (mem_iUnion.2 ⟨i, Or.inr ⟨(t, 0, σ * e),
          ⟨trivial, hmem 0 e σ (by simp) he' hσ⟩, by simp [φ]⟩⟩))))).trans (by simp)⟩)) 1
      (Or.inl rfl)
    simpa only [Int.cast_one, one_mul, bandVel_eq_frameVel hι.contMDiff (hΓ' i), hΓF'] using h1

end FurtherProofs.ContactClass

/-
The class of triangles of the translates after a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.TranslateFrame
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.UprightTriangle
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles

/-!
# The triangle of the translates after a handle

A generator is one crossing on each lower circle: the crossing of the core and the wave at the rise
of the new band, and a level in the band of each other lower circle.  There a small upright
triangle leads to the translated point; in the new band an upright triangle, read with its vertices
moved cyclically, leads to the point on the circle across the band.  Their product is a class of
triangles of index zero off the basepoint.

## Main results

* `FloerTheory.AbsoluteGrading.orientedBand_halfBand_zero`: the half of a band has the same rise.
* `FloerTheory.AbsoluteGrading.IsTranslateFrame.exists_class`: the class.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function Complex HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsPositiveAt isDiagramFamily_lower
  isDiagramFamily_upper)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The band of half the width has the same orientation at the core, so the same rise. -/
theorem orientedBand_halfBand_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) :
    HS.orientedBand (halfBand G) (0, 0) = HS.orientedBand G (0, 0) := by
  have h0 : ∀ x : ℝ, halfBand G (x, 0) = G (x, 0) := fun x => by simp [halfBand]
  have hiff : IsPositiveAt (halfBand G) 0 ↔ IsPositiveAt G 0 := by
    set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (0, 0)) (G r)
    set M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : DifferentiableAt ℝ Γ (M (0, 0)) := by
      rw [show M (0, 0) = (0, 0) by simp [M]]
      exact (HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (0, 0)))).differentiableAt
        one_ne_zero
    have hfun : (fun r => chartAt ℂ (G (0, 0)) (halfBand G r)) = Γ ∘ M := funext fun r => by
      simp [Γ, M, halfBand, div_eq_inv_mul]
    have he : HS.bandArea (halfBand G) (G (0, 0)) (0, 0) =
        2⁻¹ * HS.bandArea G (G (0, 0)) (0, 0) := by
      simp only [HS.bandArea]
      rw [hfun, (hd.hasFDerivAt.comp (0, 0) M.hasFDerivAt).fderiv,
        show M (0, 0) = (0, 0) by simp [M]]
      have h1 : M (1, 0) = (1, 0) := by simp [M]
      have h2 : M (0, 1) = (2 : ℝ)⁻¹ • ((0 : ℝ), (1 : ℝ)) := by simp [M]
      simp only [ContinuousLinearMap.comp_apply, h1, h2, map_smul]
      simp [signedArea]
      ring
    simp only [IsPositiveAt, h0, he, mul_pos_iff_of_pos_left (inv_pos.2 (two_pos (α := ℝ)))]
  by_cases h : IsPositiveAt G 0
  · simp [HS.orientedBand, h, hiff.2 h, h0]
  · simp [HS.orientedBand, h, mt hiff.1 h, h0, Isotopy.flipBand]

variable {S : Type} [TopologicalSpace S] {χ : OpenPartialHomeomorph S ℂ} {Ψ : ℂ → S}
  {α β γ : Circle → S} {kx ky kv : ℝ}

/-- With arguments of the sides, the three sides lie on the three curves. -/
theorem mem_range_of_hasTurns (h : HS.HasTurns χ Ψ α β γ kx ky kv) {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → Ψ z ∈ range α) ∧ (z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ range β) ∧
      (z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ range γ) := by
  obtain ⟨σa, σb, σc, -, -, -, e1, e2, e3, -⟩ := h
  refine ⟨fun hre => ⟨σa z.arg, ?_⟩, fun hre him => ⟨σb (2 * π - Real.arccos z.re), ?_⟩,
    fun hre him => ⟨σc (Real.arccos z.re), ?_⟩⟩
  · rw [e1 _ (abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre))]
    have := norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at this
    rw [this]
  · rw [e3 _ ⟨by linarith [Real.arccos_le_pi z.re],
      by linarith [HS.pi_div_two_le_arccos hre]⟩, HS.exp_two_pi_sub_arccos_of_im_nonpos hz him]
  · rw [e2 _ ⟨HS.pi_div_two_le_arccos hre, Real.arccos_le_pi _⟩,
      HS.exp_arccos_of_im_nonneg hz him]

namespace IsTranslateFrame

variable {E : PointedDiagram} {a b : Fin E.d} {G : ℝ × ℝ → E.Surface} {c : Circle → E.Surface}
  {m : ℕ} {κ ι : Option (Fin m) ≃ Fin E.d} {B : Fin m → ℝ × ℝ → E.Surface}
  {L : Fin m → Fin m → Set ℝ} {φ η : ℝ} {c' : Fin E.d → Circle → E.Surface}
  (h : IsTranslateFrame E a b G c κ ι B L φ η c')

include h

/-- The upright triangle in the band of another lower circle. -/
theorem exists_region_level {i j : Fin m} {s : ℝ} (hs : s ∈ L j i) :
    ∃ (K : Set E.Surface) (Φ : E.Surface → ℂ) (Ψ : ℂ → E.Surface)
      (χ : OpenPartialHomeomorph E.Surface ℂ) (mx : ℤ), IsTriangleRegion K ∅ ∅ Φ Ψ ∧
      χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E.Surface ∧ K ⊆ χ.source ∧
      K ⊆ B j '' {p | |p.2| < 1} ∧ Ψ (-I) = B j (s, 0) ∧
      Ψ I = B j (s, η * Real.sin (s - φ)) ∧ Ψ (-1) = HS.orientedBand (B j) (φ, 0) ∧
      HS.HasTurns χ Ψ (E.lower (κ (some i))) (E.upper (ι (some j))) (c' (ι (some j)))
        (mx * π) 0 (mx * π) := by
  obtain ⟨K, Φ, Ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_uprightTriangle (h.bands.isBand j) ⟨h.amplitude.1, by linarith [h.amplitude.2]⟩
      (h.phase j i s hs) (α := E.lower (κ (some i))) (β := E.upper (ι (some j)))
      (γ := c' (ι (some j)))
      (fun t ht => h.runsInBand_lower (p := (s, t)) (ht.trans_lt (by linarith [h.amplitude.2]))
        ((h.radial j i (s, t) (ht.trans_lt (by linarith [h.amplitude.2]))).2 hs))
      (h.runsInBand_upper j) (h.runsInBand_translate j)
  exact ⟨K, Φ, Ψ, χ, 1, h1, h2, h3,
    h4.trans (image_mono fun p (hp : |p.2| ≤ η) => show |p.2| < 1 from
      hp.trans_lt (by linarith [h.amplitude.2])), h5, h6, h7, by simpa using h8⟩

/-- The triangle in the band of the new circles, from the rise through the crest. -/
theorem exists_region_band :
    ∃ (K : Set E.Surface) (Φ : E.Surface → ℂ) (Ψ : ℂ → E.Surface)
      (χ : OpenPartialHomeomorph E.Surface ℂ) (mx : ℤ), IsTriangleRegion K ∅ ∅ Φ Ψ ∧
      χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E.Surface ∧ K ⊆ χ.source ∧
      K ⊆ G '' {p | |p.2| ≤ 1 / 2} ∧ Ψ (-I) = HS.orientedBand G (0, 0) ∧
      Ψ I = G (π / 2, 0) ∧ Ψ (-1) = halfBand G (π / 2, 1 / 2) ∧
      HS.HasTurns χ Ψ (E.lower a) (E.upper b) (c' b) (mx * π) 0 (mx * π) := by
  obtain ⟨K, Φ, Ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_uprightTriangle (isBand_halfBand h.band.isBand) (φ := 0) (s₁ := π / 2)
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) (by simp) (α := c' (ι none)) (β := E.lower a)
      (γ := E.upper b) (fun t ht => h.runsInBand_last (ht.trans_lt (by norm_num)))
      h.runsInBand_core h.runsInBand_wave
  have hR := (h1.rotate (A' := ∅) (B' := ∅) (fun _ _ hp => absurd hp (notMem_empty _))
    fun _ _ hp => absurd hp (notMem_empty _)).rotate (A' := ∅) (B' := ∅)
    (fun _ _ hp => absurd hp (notMem_empty _)) fun _ _ hp => absurd hp (notMem_empty _)
  obtain ⟨v1, v2, v3⟩ := vertexShiftFun_vertices
  refine ⟨K, _, _, χ, 0, hR, h2, h3, h4.trans ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨_, ?_, rfl⟩
    show |p.2 / 2| ≤ 1 / 2
    rw [abs_div, abs_two]
    linarith [show |p.2| ≤ 1 / 2 from hp]
  · simp only [comp_apply, v3, v1, h7, orientedBand_halfBand_zero h.band.isBand]
  · simp only [comp_apply, v1, v2, h5]
    simp [halfBand]
  · simp only [comp_apply, v2, v3, h6]
    norm_num
  · simpa [h.upper_none] using h8.rotate.rotate

/-- **The class of the translates**: from the rise and the levels to the circle across the band
and the translated levels, with index zero and multiplicity zero at the basepoint. -/
theorem exists_class (hs : Isotopy.IsDiagramFamily E c') (l : Fin E.k) (τ : Equiv.Perm (Fin m))
    {q : Fin m → ℝ}
    (hq : ∀ i, q i ∈ L (τ i) i) {X Y V : Fin E.d → E.Surface}
    (hX0 : X a = HS.orientedBand G (0, 0)) (hX : ∀ i, X (κ (some i)) = B (τ i) (q i, 0))
    (hY0 : Y (ι none) = halfBand G (π / 2, 1 / 2))
    (hY : ∀ j, Y (ι (some j)) = HS.orientedBand (B j) (φ, 0))
    (hV0 : V a = G (π / 2, 0))
    (hV : ∀ i, V (κ (some i)) = B (τ i) (q i, η * Real.sin (q i - φ))) :
    ∃ ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c'))
      (SymmetricProductSpace.mk X) (SymmetricProductSpace.mk Y) (SymmetricProductSpace.mk V),
      HasShiftedIndex (E.w l) ψ 0 := by
  -- the circle of the second and third family at each lower circle
  set π' : Equiv.Perm (Fin E.d) := κ.symm.trans ((Equiv.optionCongr τ).trans ι) with hπ'
  have hπ0 : π' a = b := by simp [hπ', ← h.lower_none, h.upper_none]
  have hπi : ∀ i, π' (κ (some i)) = ι (some (τ i)) := fun i => by simp [hπ']
  have hreg : ∀ k : Fin E.d, ∃ (K : Set E.Surface) (Φ : E.Surface → ℂ) (Ψ : ℂ → E.Surface)
      (χ : OpenPartialHomeomorph E.Surface ℂ) (mx : ℤ), IsTriangleRegion K ∅ ∅ Φ Ψ ∧
      χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E.Surface ∧ K ⊆ χ.source ∧
      ((k = a ∧ K ⊆ G '' {p | |p.2| ≤ 1 / 2}) ∨
        ∃ i, k = κ (some i) ∧ K ⊆ B (τ i) '' {p | |p.2| < 1}) ∧
      Ψ (-I) = X k ∧ Ψ I = V k ∧ Ψ (-1) = Y (π' k) ∧
      HS.HasTurns χ Ψ (E.lower k) (E.upper (π' k)) (c' (π' k)) (mx * π) 0 (mx * π) := by
    intro k
    obtain ⟨(- | i), rfl⟩ := κ.surjective k
    · obtain ⟨K, Φ, Ψ, χ, mx, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.exists_region_band
      rw [h.lower_none, hπ0]
      exact ⟨K, Φ, Ψ, χ, mx, h1, h2, h3, Or.inl ⟨rfl, h4⟩, h5.trans hX0.symm, h6.trans hV0.symm,
        h7.trans (h.upper_none ▸ hY0.symm), h8⟩
    · obtain ⟨K, Φ, Ψ, χ, mx, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.exists_region_level (hq i)
      rw [hπi]
      exact ⟨K, Φ, Ψ, χ, mx, h1, h2, h3, Or.inr ⟨i, rfl, h4⟩, h5.trans (hX i).symm,
        h6.trans (hV i).symm, h7.trans (hY _).symm, h8⟩
  choose K Φ Ψ χ mx hR hχ hsrc hloc hx hv hy hturn using hreg
  have hdisj : Pairwise (Function.onFun Disjoint K) := fun k k' hne => by
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hloc k with ⟨rfl, hK⟩ | ⟨i, rfl, hK⟩ <;>
      rcases hloc k' with ⟨e, hK'⟩ | ⟨i', e, hK'⟩
    · exact hne e.symm
    · obtain ⟨p, hp, rfl⟩ := hK' hz'
      exact h.bands.notMem _ p hp (Or.inl (Or.inl (hK hz)))
    · obtain ⟨p, hp, rfl⟩ := hK hz
      exact h.bands.notMem _ p hp (Or.inl (Or.inl (hK' hz')))
    · obtain ⟨p, hp, rfl⟩ := hK hz
      obtain ⟨p', hp', he⟩ := hK' hz'
      have := τ.injective (h.bands.eq_of_apply_eq _ _ p p' hp hp' he.symm)
      exact hne (by rw [e, this])
  have hperm : ∀ (p : Fin E.d → E.Surface) (C : Fin E.d → Set E.Surface),
      (∀ k, p k ∈ C (π' k)) → SymmetricProductSpace.mk p ∈ torus C :=
    fun p C hp => ⟨p ∘ π'.symm, fun i => by simpa using hp (π'.symm i),
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π', funext fun k => by simp⟩⟩
  obtain ⟨u, hW, hu, -, hmult⟩ := exists_smallTriangle (a := range ∘ E.lower)
    (b := range ∘ E.upper) (c := range ∘ c')
    (fun z hz hre => ⟨_, fun k => (mem_range_of_hasTurns (hturn k) hz).1 hre, rfl⟩)
    (fun z hz hre him => hperm _ (range ∘ E.upper) fun k =>
      (mem_range_of_hasTurns (hturn k) hz).2.1 hre him)
    (fun z hz hre him => hperm _ (range ∘ c') fun k =>
      (mem_range_of_hasTurns (hturn k) hz).2.2 hre him)
    (x := SymmetricProductSpace.mk X) (y := SymmetricProductSpace.mk Y)
    (v := SymmetricProductSpace.mk V) (congrArg SymmetricProductSpace.mk (funext hx).symm)
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π', funext fun k => by simp [hy]⟩)
    (congrArg SymmetricProductSpace.mk (funext hv).symm) hR
  refine ⟨_, 0, 0, ?_, hmult (E.w l) fun k hk => ?_, by norm_num⟩
  · choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using hturn
    exact isTriangleIndex_smallTriangle (α := E.lower) (β := E.upper) (γ := c') hR hdisj hu hW hχ
      hsrc E.isCurveFamily_lower E.isCurveFamily_upper
      (Diag.isCurveFamily_of_isSmoothEmbedding hs.isSmoothEmbedding hs.disjoint) 1 π' π'
      (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
      (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
      (fun t ht k => e1 k t ht) (fun t ht k => e2 k t ht) (fun t ht k => e3 k t ht) e4 e5 e6
      (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
      (mx := mx) (my := fun _ => 0) (mv := mx) (fun k => e10 k)
      (fun k => by simpa using e11 k) (fun k => e12 k) fun k => (add_zero _).symm
  · rcases hloc k with ⟨-, hK⟩ | ⟨i, -, hK⟩
    · obtain ⟨p, hp, he⟩ := hK hk
      exact h.band.notMem p (lt_of_le_of_lt hp (by norm_num)) (Or.inl ⟨l, he.symm⟩)
    · obtain ⟨p, hp, he⟩ := hK hk
      exact h.bands.notMem _ p hp (Or.inr ⟨l, he.symm⟩)

end IsTranslateFrame

end FloerTheory.AbsoluteGrading

end

/-
Layered data and their copies over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Copies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.WallData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.FormerLayers
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Products

/-!
# Copies of layered data over orbifolds

Let two four-orbifolds with ends be equivalent, by a homeomorphism which is the identity on the ends
and an isometry off a compact set.  Products of intervals and slices in the orbifolds correspond,
and so do terms which only depend on the slices.  So copies of layered data are layered.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isProductSystem` and
  `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isLayered`: products.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isSliced`: terms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.mem_layeredData`: **copies of layered
  data**.
-/

open scoped Manifold Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}

/-- **Derivatives of functions** which are carried along a lift. -/
theorem OrbifoldSpace.IsLift.frameDeriv_comp (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (h : OrbifoldSpace.IsLift j x e)
    {f : X → ℝ} (hf : IsDiffFunctionAt I f (j x)) (i : Fin n) : T'.frameDeriv i (f ∘ j) x =
      ∑ m, T'.cover.derivMatrix T.cover e (lift x) i m * T.frameDeriv m f (j x) := by
  have h1 : Manifold.frameDeriv T'.cover.frame i ((f ∘ j) ∘ proj) (lift x) =
      Manifold.frameDeriv T'.cover.frame i ((f ∘ proj) ∘ e) (lift x) :=
    congrArg (fun L : TangentSpace I' (lift x) →L[ℝ] ℝ => L (T'.cover.frame i (lift x)))
      (h.comp_eventuallyEq f h.lift_mem_source).mfderiv_eq
  rw [IsDiffFunctionAt, ← h.apply_lift] at hf
  rw [MetricFrame.frameDeriv, h1, Manifold.frameDeriv, mfderiv_comp _
    (hf.mdifferentiableAt one_ne_zero)
    ((h.contMDiffAt h.lift_mem_source).mdifferentiableAt (by simp))]
  refine (congrArg (mfderiv I 𝓘(ℝ) (f ∘ proj) (e (lift x)))
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i)).trans ?_
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans ?_)
  rw [h.apply_lift]
  rfl

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set X'} (h : F'.IsEquivalence F j U K)
include h

/-- **Products are carried along equivalences.** -/
theorem QuaternionBundle.IsEquivalence.isProduct [I'.Boundaryless] {t : X → ℝ} {N : Set X}
    {J : Set ℝ} (hN : T.IsProduct t N J) : T'.IsProduct (t ∘ j) (j ⁻¹' N) J where
  isOpen := hN.isOpen.preimage h.continuous
  contMDiffOn y hy := by
    obtain ⟨e, he, -⟩ := h.isPositive (proj y) (h.mem_source _)
    refine ((MetricBundle.isSmoothAt_proj (F := MetricBundle.trivial T' ℝ) (f := t ∘ j)).1
      ?_).contMDiffWithinAt
    exact ((hN.isSmoothFunctionAt hy).comp_of_eq (he.contMDiffAt he.lift_mem_source)
      he.apply_lift).congr_of_eventuallyEq (he.comp_eventuallyEq t he.lift_mem_source)
  exists_ne_zero x hx := by
    obtain ⟨e, he, -⟩ := h.isPositive x (h.mem_source x)
    by_contra! h1
    obtain ⟨i, hi⟩ := hN.exists_ne_zero _ hx
    refine hi (congrFun (Matrix.eq_zero_of_mulVec_eq_zero (v := fun m => T.frameDeriv m t (j x))
      (he.det_derivMatrix_ne_zero T' T he.lift_mem_source) (funext fun i => ?_)) i)
    exact (he.frameDeriv_comp T' T ((hN.isSmoothFunctionAt hx).of_le (by simp)) i).symm.trans (h1 i)
  isOpen_times := hN.isOpen_times
  ordConnected := hN.ordConnected
  mapsTo _ hx := hN.mapsTo hx
  isCompact_inter L hL hLJ := h.homeomorph.isCompact_preimage.2 (hN.isCompact_inter L hL hLJ)

/-- **Systems of products are carried along equivalences.** -/
theorem QuaternionBundle.IsEquivalence.isProductSystem [I'.Boundaryless] {κ : Type*} {Ω : Set X}
    {t : κ → X → ℝ} {N : κ → Set X} {J : κ → Set ℝ} (hN : T.IsProductSystem Ω t N J) :
    T'.IsProductSystem (j ⁻¹' Ω) (fun k => t k ∘ j) (fun k => j ⁻¹' N k) J where
  isOpen := hN.isOpen.preimage h.continuous
  isProduct k := h.isProduct (hN.isProduct k)
  mem_or_exists_mem x := hN.mem_or_exists_mem (j x)
  eq_of_mem k l x hk hl := hN.eq_of_mem k l (j x) hk hl
  exists_inter_eq k := by
    obtain ⟨O, hO, h1⟩ := hN.exists_inter_eq k
    exact ⟨O, hO, congrArg (j ⁻¹' ·) h1⟩
  isPreconnected k O hO hO' hOJ :=
    h.homeomorph.isPreconnected_preimage.2 (hN.isPreconnected k O hO hO' hOJ)

/-- **Layered products are carried along equivalences.** -/
theorem QuaternionBundle.IsEquivalence.isLayered [I'.Boundaryless] {κ : Type*} {Ω : Set X}
    {t : κ → X → ℝ} {N : κ → Set X} {J : κ → Set ℝ} (hN : T.IsLayered Ω t N J) :
    T'.IsLayered (j ⁻¹' Ω) (fun k => t k ∘ j) (fun k => j ⁻¹' N k) J where
  isOpen := hN.isOpen.preimage h.continuous
  isProduct k := h.isProduct (hN.isProduct k)
  mem_or_exists_mem x := hN.mem_or_exists_mem (j x)
  exists_inter_eq k := let ⟨O, hO, h1⟩ := hN.exists_inter_eq k; ⟨O, hO, congrArg (j ⁻¹' ·) h1⟩
  exists_inter_eq' k l := let ⟨O, hO, h1⟩ := hN.exists_inter_eq' k l; ⟨O, hO, congrArg (j ⁻¹' ·) h1⟩
  eq_iff_eq hx hy := hN.eq_iff_eq hx hy
  isPreconnected k O hO hO' hOJ :=
    h.homeomorph.isPreconnected_preimage.2 (hN.isPreconnected k O hO hO' hOJ)

end Products

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I' N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {R : ℝ}

namespace QuaternionBundle.IsEquivalence

section Ends

variable {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε}
  (hj : ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
include hj

omit [I.Boundaryless] [I'.Boundaryless] in
/-- The coordinates on the ends are the same. -/
private theorem map_symm_apply {k : κ} {x : N} (hx : x ∈ (W'.endAt k).map.target) :
    j x ∈ (W.endAt k).map.target ∧ (W.endAt k).map.symm (j x) = (W'.endAt k).map.symm x := by
  obtain ⟨p, hp, rfl⟩ := (W'.endAt k).map.image_source_eq_target.superset hx
  have h1 := ((W'.endAt k).mem_source_map p).1 hp
  have h2 := ((W.endAt k).mem_source_map p).2 h1
  rw [hj k p.1 p.2 h1, (W'.endAt k).map.left_inv hp]
  exact ⟨(W.endAt k).map.map_source h2, (W.endAt k).map.left_inv h2⟩

omit [I.Boundaryless] [I'.Boundaryless] in
/-- The points of the ends correspond. -/
private theorem mem_target_iff (h : F'.IsEquivalence F j U K) {k : κ} {x : N} :
    j x ∈ (W.endAt k).map.target ↔ x ∈ (W'.endAt k).map.target := by
  refine ⟨fun hx => ?_, fun hx => (map_symm_apply hj hx).1⟩
  obtain ⟨p, hp, hpx⟩ := (W.endAt k).map.image_source_eq_target.superset hx
  rw [(W.endAt k).mem_source_map] at hp
  exact h.homeomorph.injective ((hj k p.1 p.2 hp).trans hpx) ▸
    (W'.endAt k).map.map_source (((W'.endAt k).mem_source_map p).2 hp)

omit hj in
/-- Systems of products which contain the ends. -/
theorem isProductSystem_ends (h : F'.IsEquivalence F j U K) (hK : ∀ x ∈ K, W'.time x ≤ 0)
    (hj : ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {G : T.Stretch} {G' : T'.Stretch} (hG : ∀ x ∉ K, G'.toFun x = G.toFun (j x)) {η : Type*}
    {Ω : Set M} {t : η → M → ℝ} {N' : η → Set M} {J' : η → Set ℝ}
    (hp : W.IsProductSystem G 0 R Ω t N' J') :
    W'.IsProductSystem G' 0 R (j ⁻¹' Ω) (fun k => t k ∘ j) (fun k => j ⁻¹' N' k) J' := by
  have ht (x : N) := h.max_time_eq hj le_rfl le_rfl x
  have ht0 (x : N) : 0 < W.time (j x) ↔ 0 < W'.time x := by
    have h1 (a : ℝ) : 0 < a ↔ 0 < max 0 a := by simp
    rw [h1, ht, ← h1]
  refine ⟨(MetricFrame.isProductSystem_stretch _).2 (h.isProductSystem
    ((MetricFrame.isProductSystem_stretch _).1 hp.toIsProductSystem)), fun {x} hx => ?_,
      fun {x} hx hx' => hp.mem ((ht0 x).2 hx) ?_, fun k => ?_⟩
  · rw [hG x fun h' => (hK x h').not_gt hx, hp.eq_one ((ht0 x).2 hx)]
  · have h1 := ht x
    rw [max_eq_right hx.le, max_eq_right ((ht0 x).2 hx).le] at h1
    exact h1.trans_lt hx'
  · obtain ⟨i, c, h1, h2⟩ := hp.exists_eq k
    refine ⟨i, c, Set.ext fun x => (Set.ext_iff.1 h1 (j x)).trans
      (and_congr (mem_target_iff hj h) (ht0 x)), fun x hx => (h2 _ hx).trans ?_⟩
    rw [(map_symm_apply hj ((mem_target_iff hj h).1 (h1.subset hx).1)).2]

end Ends

variable [T2Space N] (h : F'.IsEquivalence F j U K)
include h

/-- **Terms which only depend on the slices of products** are carried along equivalences. -/
theorem isSliced {τ : (M → FormSpace) → M → FormSpace} {τ' : (N → FormSpace) → N → FormSpace}
    (hτ : ∀ A, F.IsConnection A → ∀ x, τ' (h.carry A) x = τ A (j x)) {η : Type*} {Ω : Set M}
    {t : η → M → ℝ} {N' : η → Set M} (hs : F.IsSliced Ω t N' τ) :
    F'.IsSliced (j ⁻¹' Ω) (fun k => t k ∘ j) (fun k => j ⁻¹' N' k) τ' where
  eq_zero {A x} hA hx := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    have hA := h.isConnection_carry.1 hA
    exact (hτ A hA x).trans (hs.eq_zero hA hx)
  eq_of_slice k A B x hA hB hx hAB := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    obtain ⟨B, rfl⟩ := h.carry.surjective B
    have hA := h.isConnection_carry.1 hA
    have hB := h.isConnection_carry.1 hB
    refine (hτ A hA x).trans ((hs.eq_of_slice k hA hB hx fun y hy hyt => ?_).trans (hτ B hB x).symm)
    have h1 := hAB (j.symm y) ((congrArg (· ∈ N' k) (h.apply_symm_apply y)).mpr hy)
      ((congrArg (t k) (h.apply_symm_apply y)).trans hyt)
    rw [← h.carry.symm_apply_apply A, ← h.carry.symm_apply_apply B]
    exact congrArg (fun a => formMap (h.matrix (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (a - h.shift (j.symm y))) h1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {C : Set M} {Λ Λ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {κ : Type}
  {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε} {P : Family F Λ}
  {P' : Family F' Λ'} {l : Λ} {l' : Λ'}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- **Copies of layered data** are layered. -/
theorem mem_layeredData (hR : 0 < R)
    (hj : ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}
    {z' : T'.Stretch × ((N → FormSpace) → N → FormSpace)}
    (hz' : ∀ x, 0 < W'.time x → z'.1.toFun x = 1)
    (hτ : ∀ A, F.IsConnection A → ∀ x, z'.2 (h.carry A) x = z.2 A (j x))
    (hz : z ∈ W.layeredData R) : z' ∈ W'.layeredData R := by
  obtain ⟨-, η, Ω, t, N', J', hp, hs⟩ := hz
  have ht {x : N} (hx : W.time (j x) < R) : W'.time x < R :=
    (le_max_right 0 _).trans_lt (h.max_time_eq hj le_rfl le_rfl x ▸ max_lt hR hx)
  have h1 := h.isLayered hp.isLayered
  have h2 := h.isSliced hτ hs
  have h3 : (fun q => j ⁻¹' Sum.elim (fun k => (W.endAt k).map.target) N' q) =
      Sum.elim (fun k => (W'.endAt k).map.target) fun i => j ⁻¹' N' i := funext fun q => by
    cases q with
    | inl k => exact Set.ext fun x => mem_target_iff hj h
    | inr i => rfl
  have h4 (q : κ ⊕ η) : EqOn (Sum.elim (fun k x => ((W'.endAt k).map.symm x).1)
      (fun i => t i ∘ j) q) (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t q ∘ j)
      (Sum.elim (fun k => (W'.endAt k).map.target) (fun i => j ⁻¹' N' i) q) := by
    cases q with
    | inl k => exact fun x hx => congrArg Prod.fst (map_symm_apply hj hx).2.symm
    | inr i => exact fun _ _ => rfl
  rw [h3] at h1 h2
  exact ⟨hz', η, j ⁻¹' Ω, fun i => t i ∘ j, fun i => j ⁻¹' N' i, J',
    ⟨h1.congr h4, fun hx => ht (hp.time_lt hx), fun hx => ht (hp.time_lt_of_mem hx)⟩,
      h2.congr h4⟩

/-- **Copies of layered data** with given metrics on sets. -/
theorem mem_wallData (hR : 0 < R) (hK : ∀ x ∈ K, j x ∉ C ∧ W'.time x ≤ 0)
    (hj : ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {G : N → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ x ∉ K, G x = 1) (hP : P'.IsCopyAt l' P l j C G)
    {D : Set M} {D' : Set N} (hD : ∀ x ∈ D', x ∉ K ∧ j x ∈ D)
    (hz : (P.metric l, P.term l) ∈ W.wallData R D) :
    (P'.metric l', P'.term l') ∈ W'.wallData R D' := by
  have hG' (x : N) (hx : x ∉ K) : (P'.metric l').toFun x = (P.metric l).toFun (j x) := by
    rw [hP.metric_eq, hG x hx, mul_one]
  refine ⟨h.mem_layeredData hR hj (fun x hx => ?_) (fun A hA x => ?_) hz.1,
    fun x hx => (hG' x (hD x hx).1).trans (hz.2 _ (hD x hx).2)⟩
  · refine (hG' x fun h' => (hK x h').2.not_gt hx).trans
      (QuaternionBundle.Ends.eq_one_of_mem_layeredData hz.1 ?_)
    have h1 : 0 < max 0 (W.time (j x)) :=
      h.max_time_eq hj le_rfl le_rfl x ▸ hx.trans_le (le_max_right _ _)
    simpa using h1
  · exact hP.term_eq x (h.isConnection_carry.2 hA) hA fun x hx =>
      h.carry_eq fun h' => (hK x h').1 hx

end QuaternionBundle.IsEquivalence

end Data

end FurtherProofs.Orbifold

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.FurtherProofs.TwistedModuli.ScalarFrames
import Canon.Lemmas.FurtherProofs.TwistedModuli.UnimodularHoms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ChartPoints
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Covered

/-!
# Frames over two charts

A flat bundle with central holonomy around a point has frames, up to scalars, over two charts that
cover the surface.

## Main results

* `UnitaryBundles.exists_isInduced_le`: charts inside given ones that miss given points.
* `TwistedModuli.exists_isProjectiveFrame`
-/

noncomputable section

open Filter Topology Matrix UpperHalfPlane FlatConnection UnitaryBundles CategoryTheory
open AlgebraicGeometry TopologicalSpace
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LowDimensionalTopology.TwistedHodge (RelatorGroup IsProperCocompact)
open CurveField CurveField.Complex LaszloLoops QuantumRep.SUn StackVerlinde.Bridge
open FurtherProofs.LaszloSection
open scoped MatrixGroups

variable {g n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {P : ℂ → Surface (RationalFunctions X)}

namespace UnitaryBundles

/-- **Charts inside given ones** that miss given points. -/
theorem exists_isInduced_le (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hP : IsUniformisation (mirrorMarking h) P) {C : TwoChartCover X.hom}
    {U : Cover (mirrorHom h) C.toTwoChartCurve} (hU : U.IsInduced P) {S₀ S₁ : Set ℍ}
    (hS₀ : S₀.Finite) (hS₁ : S₁.Finite) (h₀ : Disjoint S₀ U.D₁) (h₁ : Disjoint S₁ U.D₀)
    (h₀₁ : ∀ z ∈ S₀, ∀ γ, mirrorHom h γ • z ∉ S₁) :
    ∃ (C' : TwoChartCover X.hom) (U' : Cover (mirrorHom h) C'.toTwoChartCurve),
      C'.U₀ ≤ C.U₀ ∧ C'.U₁ ≤ C.U₁ ∧ U'.IsInduced P ∧ S₀ ⊆ U'.D₀ ∧ S₁ ⊆ U'.D₁ := by
  let F (S : Set ℍ) : Set X.left := ⋃ z ∈ S, {(closedPoint (P z) : X.left)}
  have hF {S : Set ℍ} (hS : S.Finite) : IsClosed (F S) :=
    hS.isClosed_biUnion fun z _ => (closedPoint (P z)).2
  let V₀ : X.left.Opens := C.U₀ ⊓ ⟨(F S₀)ᶜ, (hF hS₀).isOpen_compl⟩
  let V₁ : X.left.Opens := C.U₁ ⊓ ⟨(F S₁)ᶜ, (hF hS₁).isOpen_compl⟩
  have hinj {z w : ℍ} (hzw : (closedPoint (P z) : X.left) = closedPoint (P w)) :
      ∃ γ, mirrorHom h γ • z = w :=
    (apply_eq_iff hg hh hP z w).1
      ((ClassicalLanglands.CurveBridge.placeEquiv X.hom).symm.injective (Subtype.ext hzw))
  have hV : V₀ ⊔ V₁ = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    by_cases hx : x ∈ F S₀
    · obtain ⟨z, hz, rfl⟩ := Set.mem_iUnion₂.1 hx
      refine .inr ⟨not_not.1 fun hn => h₀.notMem_of_mem_left hz ((hU.mem_iff₁ z).2 hn),
        fun hx => ?_⟩
      obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨γ, rfl⟩ := hinj hwz
      exact h₀₁ z hz γ hw
    · by_cases hx₀ : x ∈ C.U₀
      · exact .inl ⟨hx₀, hx⟩
      refine .inr ⟨(C.sup_eq_top.ge (Opens.mem_top x)).resolve_left hx₀, fun hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Set.mem_iUnion₂.1 hx
      exact h₁.notMem_of_mem_left hz ((hU.mem_iff₀ z).2 hx₀)
  have hne {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}
      (hv : IsChart (mirrorHom h) D v) {S : Set ℍ} (hS : S.Finite) :
      ∃ z : ℍ, z ∉ D ∧ (closedPoint (P z) : X.left) ∉ F S := by
    obtain ⟨T, hT, -, hD⟩ := hv.exists_finite
    obtain ⟨_, z, hz, -⟩ := (eventually_notMem (isProperCocompact_mirrorHom hg hh) (hT.union hS)
      (D := {z | ∃ γ, mirrorHom h γ • z ∈ T ∪ S}) (fun _ => Iff.rfl) I).exists
    refine ⟨z, fun hzD => hz ?_, fun hzF => hz ?_⟩
    · obtain ⟨γ, hγ⟩ := (hD z).1 hzD
      exact ⟨γ, .inl hγ⟩
    · obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.1 hzF
      obtain ⟨γ, rfl⟩ := hinj hwz
      exact ⟨γ, .inr hw⟩
  have : Nonempty V₀ := by
    obtain ⟨z, hz, hzF⟩ := hne U.isChart₀ hS₀
    exact ⟨⟨_, not_not.1 fun hn => hz ((hU.mem_iff₀ z).2 hn), hzF⟩⟩
  have : Nonempty V₁ := by
    obtain ⟨z, hz, hzF⟩ := hne U.isChart₁ hS₁
    exact ⟨⟨_, not_not.1 fun hn => hz ((hU.mem_iff₁ z).2 hn), hzF⟩⟩
  obtain ⟨C', h₀', h₁'⟩ := ClassicalLanglands.Picard.exists_twoChartCover_le X.hom hV
  obtain ⟨U', hU'⟩ := exists_isInduced hg hh hP C'
  refine ⟨C', U', h₀'.trans inf_le_left, h₁'.trans inf_le_left, hU', fun z hz => ?_, fun z hz => ?_⟩
  · exact (hU'.mem_iff₀ z).2 fun h => (h₀' h).2 (Set.mem_biUnion hz rfl)
  · exact (hU'.mem_iff₁ z).2 fun h => (h₁' h).2 (Set.mem_biUnion hz rfl)

/-- A function on a chart has finitely many zeros, up to the group. -/
theorem IsChart.exists_finite_zeros {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {E : Type}
    [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} (hj : IsProperCocompact j)
    (hv : IsChart j D v) {a : E} (ha : a ≠ 0) :
    ∃ N : Set ℍ, N.Finite ∧ ∀ z, v z a = 0 → ∃ γ, j γ • z.1 ∈ N := by
  obtain ⟨n, f, hf, hfa, hfm⟩ := hv.exists_hasPoles a
  have hfM (z : ℍ) : MeromorphicAt f z := by
    by_cases hz : z ∈ D
    exacts [(hfm z hz).1, (hfa z hz).meromorphicAt]
  have hne (z : ℍ) : ∀ᶠ w in 𝓝[≠] (z : ℂ), f w ≠ 0 := by
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : {z // z ∉ D}, v z₁ a ≠ 0 := by
      by_contra! h1
      exact ha (hv.eq_of_forall fun z => by rw [h1, map_zero])
    rw [← meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hfM z)]
    refine MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := upperHalfPlaneSet)
      (fun z hz => hfM ⟨z, hz⟩) (convex_halfSpace_im_gt 0).isPreconnected z₁.1.im_pos z.im_pos ?_
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hfM _)]
    exact ((hfa _ z₁.2).continuousAt.eventually_ne (hf z₁ ▸ hz₁)).filter_mono nhdsWithin_le_nhds
  obtain ⟨K, hK, hKU, hcov⟩ := hj.2
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {w | w ≠ x → f w ≠ 0}) fun x hx =>
    eventually_nhdsWithin_iff.1 (hne ⟨x, hKU hx⟩)
  refine ⟨{w | (w : ℂ) ∈ t}, t.finite_toSet.preimage UpperHalfPlane.coe_injective.injOn,
    fun z hz => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov z.1 z.1.im_pos
  rw [LowDimensionalTopology.TwistedHodge.moebius_coe] at hγ
  obtain ⟨x, hx, hxz⟩ := Set.mem_iUnion₂.1 (ht hγ)
  refine ⟨γ, ?_⟩
  have h1 : ((j γ • z.1 : ℍ) : ℂ) = x := by
    by_contra h1
    refine hxz h1 ?_
    have h2 := hv.apply_smul γ z ⟨_, fun h => z.2 ((hv.smul_mem_iff γ _).1 h)⟩ rfl
    exact (hf ⟨_, fun h => z.2 ((hv.smul_mem_iff γ _).1 h)⟩).symm.trans
      ((DFunLike.congr_fun h2 a).trans hz)
  rw [← h1] at hx
  exact hx

end UnitaryBundles

namespace TwistedModuli

variable [NeZero n] {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}

omit [NeZero n] in
/-- A function without zeros on a chart is invertible. -/
theorem isUnit_of_forall_ne_zero {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E]
    [Algebra.FiniteType ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} (hs : Function.Surjective v) {a : E}
    (ha : ∀ z, v z a ≠ 0) : IsUnit a := by
  obtain ⟨q, hq⟩ := exists_sum_mul_eq_one hs (fun _ : Unit => a) fun z => ⟨(), ha z⟩
  exact .of_mul_eq_one (q ()) (by simpa [mul_comm] using hq)

omit [NeZero n] in
/-- The product of a matrix with one entry and two others. -/
theorem mul_single_one_mul_apply (M N : Matrix (Fin n) (Fin n) ℂ) (i k d l : Fin n) :
    (M * (single k d 1 : Matrix (Fin n) (Fin n) ℂ) * N) i l = M i k * N d l := by
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply,
    mulVec_single_one, single_one_vecMul]
  rfl

/-- The matrix between two frames, multiplied by an entry of its inverse, consists of functions. -/
theorem IsScalarFrame.exists_apply_eq {j : RelatorGroup g →* SL(2, ℝ)}
    {ρ₀ : centralHolonomyVariety g _ ζ} {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E]
    {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} {e₀ e₁ : {z // z ∉ D} → GL (Fin n) ℂ}
    (h₀ : IsScalarFrame j ρ₀ e₀) (h₁ : IsScalarFrame j ρ₀ e₁) (hv : IsChart j D v) (d : Fin n) :
    ∃ x : Matrix (Fin n) (Fin n) E, ∀ z, x.map (v z) =
      ((e₀ z)⁻¹ * e₁ z)⁻¹.1 d 0 • ((e₀ z)⁻¹ * e₁ z).1 := by
  choose X hX using fun k => h₀.exists_eq_conj hv (h₁.isFlatHom hv (single k d 1))
  refine ⟨of fun i k => X k i 0, fun z => ?_⟩
  ext i k
  have h2 := congrArg ((e₀ z)⁻¹.1 * · * (e₀ z).1) (hX k z)
  simp only [map_single _ _ _ (v z), map_one, mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left,
    mul_one] at h2
  rw [← mul_assoc, ← mul_assoc] at h2
  rw [_root_.mul_inv_rev, inv_inv]
  exact (congrFun (congrFun h2.symm i) 0).trans
    ((mul_single_one_mul_apply _ _ _ _ _ _).trans (mul_comm _ _))

/-- **Frames over two charts** inside given ones. -/
theorem exists_isProjectiveFrame (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hP : IsUniformisation (mirrorMarking h) P) (C₀ : TwoChartCover X.hom)
    (ρ₀ : centralHolonomyVariety g _ ζ) :
    ∃ (C : TwoChartCover X.hom) (U : Cover (mirrorHom h) C.toTwoChartCurve)
      (e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ) (e₁ : {z // z ∉ U.D₁} → GL (Fin n) ℂ)
      (G : GL (Fin n) C.toTwoChartCurve.A), C.U₀ ≤ C₀.U₀ ∧ C.U₁ ≤ C₀.U₁ ∧ U.IsInduced P ∧
        IsProjectiveFrame U ρ₀ e₀ e₁ G := by
  have hj := isProperCocompact_mirrorHom hg hh
  obtain ⟨U₀, hU₀⟩ := exists_isInduced hg hh hP C₀
  obtain ⟨T₀, hT₀, -, hD₀⟩ := U₀.isChart₀.exists_finite
  obtain ⟨T₁, hT₁, -, hD₁⟩ := U₀.isChart₁.exists_finite
  obtain ⟨S₀, a₀, hS₀, hST₀, ha₀⟩ := exists_isScalarFrame hg hh hP ρ₀ hT₁
  obtain ⟨S₁, a₁, hS₁, hST₁, ha₁⟩ := exists_isScalarFrame hg hh hP ρ₀ (hT₀.union hS₀)
  obtain ⟨C₁, U₁, h₀, h₁, hU₁, hSU₀, hSU₁⟩ := exists_isInduced_le hg hh hP hU₀ hS₀ hS₁
    (Set.disjoint_left.2 fun z hz hzD => by
      obtain ⟨γ, hγ⟩ := (hD₁ z).1 hzD
      exact hST₀ _ hγ γ⁻¹ (by rwa [map_inv, inv_smul_smul]))
    (Set.disjoint_left.2 fun z hz hzD => by
      obtain ⟨γ, hγ⟩ := (hD₀ z).1 hzD
      exact hST₁ _ (.inl hγ) γ⁻¹ (by rwa [map_inv, inv_smul_smul]))
    fun z hz => hST₁ z (.inr hz)
  have hs₀ : {z | ∃ γ, mirrorHom h γ • z ∈ S₀} ⊆ U₁.D₀ := fun z ⟨γ, hγ⟩ =>
    (U₁.isChart₀.smul_mem_iff γ z).1 (hSU₀ hγ)
  have hs₁ : {z | ∃ γ, mirrorHom h γ • z ∈ S₁} ⊆ U₁.D₁ := fun z ⟨γ, hγ⟩ =>
    (U₁.isChart₁.smul_mem_iff γ z).1 (hSU₁ hγ)
  choose x hx using (ha₀.restrict (hs₀.trans Set.subset_union_left)).exists_apply_eq
    (ha₁.restrict (hs₁.trans Set.subset_union_right)) U₁.isChart
  obtain ⟨d, hd⟩ : ∃ d, x d 0 d ≠ 0 := by
    by_contra! h0
    refine one_ne_zero (α := C₁.toTwoChartCurve.A) (U₁.isChart.eq_of_forall fun z => ?_)
    let q := (a₀ ⟨z, fun h => z.2 (.inl (hs₀ h))⟩)⁻¹ * a₁ ⟨z, fun h => z.2 (.inr (hs₁ h))⟩
    have h1 : (q.1 * q⁻¹.1) 0 0 = 0 := by
      rw [mul_apply]
      refine Finset.sum_eq_zero fun d _ => (mul_comm _ _).trans ?_
      exact (congrFun (congrFun (hx d z) 0) d).symm.trans (by rw [map_apply, h0, map_zero])
    rw [Units.mul_inv, one_apply_eq] at h1
    exact (one_ne_zero h1).elim
  obtain ⟨N, hN, hNz⟩ := U₁.isChart.exists_finite_zeros hj hd
  obtain ⟨C, U, h₀', h₁', hU, hNU, -⟩ := exists_isInduced_le hg hh hP hU₁ (S₀ := N \ U₁.D₁)
    (S₁ := ∅) (hN.subset Set.sdiff_subset) Set.finite_empty Set.disjoint_sdiff_left
    (Set.empty_disjoint _) fun _ _ _ => id
  have hUU₀ : U₁.D₀ ⊆ U.D₀ := fun z hz => (hU.mem_iff₀ z).2 fun h => (hU₁.mem_iff₀ z).1 hz (h₀' h)
  have hUU₁ : U₁.D₁ ⊆ U.D₁ := fun z hz => (hU.mem_iff₁ z).2 fun h => (hU₁.mem_iff₁ z).1 hz (h₁' h)
  have he₀ := ha₀.restrict (hs₀.trans hUU₀)
  have he₁ := ha₁.restrict (hs₁.trans hUU₁)
  obtain ⟨G, hG⟩ := (he₀.restrict Set.subset_union_left).exists_apply_eq
    (he₁.restrict Set.subset_union_right) U.isChart d
  have hc (z : {z // z ∉ U.D₀ ∪ U.D₁}) :
      ((a₀ ⟨z, fun h => z.2 (.inl (hUU₀ (hs₀ h)))⟩)⁻¹ *
        a₁ ⟨z, fun h => z.2 (.inr (hUU₁ (hs₁ h)))⟩)⁻¹.1 d 0 ≠ 0 := fun h0 => by
    obtain ⟨γ, hγ⟩ := hNz ⟨z, fun h => z.2 (h.imp (@hUU₀ z) (@hUU₁ z))⟩ <|
      (congrFun (congrFun (hx d ⟨z, fun h => z.2 (h.imp (@hUU₀ z) (@hUU₁ z))⟩) 0) d).trans (by
        rw [h0, zero_smul]
        rfl)
    refine z.2 (.inl ((U.isChart₀.smul_mem_iff γ z).1 (hNU ⟨hγ, fun h => z.2 (.inr (hUU₁ ?_))⟩)))
    exact (U₁.isChart₁.smul_mem_iff γ z).1 h
  have := C.toTwoChartCurve.finiteType
  have hGu : IsUnit G.det := isUnit_of_forall_ne_zero (U.isChart.surjective hj) fun z => by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hG, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (hc z)) ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  have hr {p q : GL (Fin n) ℂ} {M : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : c ≠ 0)
      (hM : M = c • (p⁻¹ * q).1) : ∃ r : ℂ, q.1 = r • (p.1 * M) :=
    ⟨c⁻¹, by rw [hM, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, Units.val_mul,
      Units.mul_inv_cancel_left]⟩
  exact ⟨C, U, _, _, GeneralLinearGroup.mk'' G hGu, h₀'.trans h₀, h₁'.trans h₁, hU, he₀, he₁,
    fun z => hr (hc z) (hG z)⟩

end TwistedModuli

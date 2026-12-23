/-
The operators of the tubes in the cylinder over slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.TopForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Cuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ray
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ActionLaw
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# The operators of the tubes

The cylinder over slices without its tubes is a bordism, and the boundary of a tube is the product
of a surface and the circle.  The surface in the slices can be moved to this product, and so can a
point.  So classes in the top summand of the slices give forms in that of the product.

## Main results

* `FurtherProofs.InstantonKnot.SliceCrossing.TubeCut.mem_topEigenspace`: the forms.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Module Manifold InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

section Curry

variable {ι κ η : Type} {N : ι → FloerSlice} {K : κ → FloerSlice} {N' : η → FloerSlice}

/-- The values of a bordism with two families of incoming ends. -/
def Values.curry (F : Values) (R : Bordism (Sum.elim N K) N') :
    MultilinearMap ℂ (fun i => (N i).homology) (MultilinearMap ℂ (fun k => (K k).homology)
      (MultilinearMap ℂ (fun l => Dual ℂ (N' l).homology) ℂ)) :=
  (F.value R).currySum

namespace Bordism.IsLined

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ} {U : Set M} {R : Bordism (Sum.elim N K) N'} {e e' a S}
  [DecidableEq ι] [DecidableEq κ] {f : ∀ i, (N i).Space → ℂ} {f' : ∀ k, (K k).Space → ℂ}
  {g : ∀ l, (N' l).Space → ℂ}

private theorem value_mu_sum (F : Values) [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η]
    (h : R.IsLined T P U e e' a S) {θ : M → ℂ}
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ U) (h1 : ∀ x ∈ U, ‖θ x‖ = 1)
    (hf : ∀ i p, p.1 < -1 → θ (e (.inl i) p) = f i p.2)
    (hf' : ∀ k p, p.1 < -1 → θ (e (.inr k) p) = f' k p.2)
    (hg : ∀ l p, 1 < p.1 → θ (e' l p) = g l p.2) (x v ξ) :
    ∑ i, F.curry R (update x i ((N i).orientation.muOfMap (f i) (x i))) v ξ +
      ∑ k, F.curry R x (update v k ((K k).orientation.muOfMap (f' k) (v k))) ξ =
        ∑ l, F.curry R x v (update ξ l (ξ l ∘ₗ (N' l).orientation.muOfMap (g l))) := by
  let H (i : ι ⊕ κ) := (Sum.elim N K i).homology
  refine Eq.trans ?_ (h.value_mu F hθ h1 (f := Sum.rec f f') (Sum.rec hf hf') hg (Sum.rec x v) ξ)
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun k _ => ?_)).trans (Fintype.sum_sum_type _).symm
  · exact congrArg (F.value R · ξ) (Sum.rec_update_left (γ := H) x v i _)
  · exact congrArg (F.value R · ξ) (Sum.rec_update_right (γ := H) x v k _)

/-- A surface which comes from one end of each family is moved from one to the other. -/
theorem value_mu_add (F : Values) [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η]
    (h : R.IsLined T P U e e' a S) {θ : M → ℂ}
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ U) (h1 : ∀ x ∈ U, ‖θ x‖ = 1)
    (hf : ∀ i p, p.1 < -1 → θ (e (.inl i) p) = f i p.2)
    (hf' : ∀ k p, p.1 < -1 → θ (e (.inr k) p) = f' k p.2)
    (hg : ∀ l p, 1 < p.1 → θ (e' l p) = g l p.2) {i₀ : ι} {k₀ : κ}
    (hf0 : ∀ i ≠ i₀, (N i).orientation.muOfMap (f i) = 0)
    (hf0' : ∀ k ≠ k₀, (K k).orientation.muOfMap (f' k) = 0)
    (hg0 : ∀ l, (N' l).orientation.muOfMap (g l) = 0) (x v ξ) :
    F.curry R (update x i₀ ((N i₀).orientation.muOfMap (f i₀) (x i₀))) v ξ +
      F.curry R x (update v k₀ ((K k₀).orientation.muOfMap (f' k₀) (v k₀))) ξ = 0 := by
  have h2 (i) (hi : i ≠ i₀) :
      F.curry R (update x i ((N i).orientation.muOfMap (f i) (x i))) v ξ = 0 := by
    rw [hf0 i hi, LinearMap.zero_apply, MultilinearMap.map_update_zero]
    rfl
  have h3 (k) (hk : k ≠ k₀) :
      F.curry R x (update v k ((K k).orientation.muOfMap (f' k) (v k))) ξ = 0 := by
    rw [hf0' k hk, LinearMap.zero_apply, MultilinearMap.map_update_zero]
    rfl
  have h4 (l) : F.curry R x v (update ξ l (ξ l ∘ₗ (N' l).orientation.muOfMap (g l))) = 0 := by
    rw [hg0, LinearMap.comp_zero, MultilinearMap.map_update_zero]
  exact (congrArg₂ (· + ·) (Fintype.sum_eq_single i₀ h2).symm
    (Fintype.sum_eq_single k₀ h3).symm).trans ((h.value_mu_sum F hθ h1 hf hf' hg x v ξ).trans
      (Finset.sum_eq_zero fun l _ => h4 l))

end Bordism.IsLined

end Curry

namespace SliceCrossing

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}
  {J : C.Join} (t : TubeCut J)

theorem IsProjection.conj_apply {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ)
    (y : C.product.Space) : conj (θ y) = (C.productEquiv y).2 := by
  set p := C.productEquiv y with hp
  have h1 : C.productMap (p.1, -(Complex.arg p.2) / (2 * Real.pi)) = y := by
    refine C.productEquiv.injective ?_
    rw [C.productEquiv_apply, ← hp, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg, Circle.exp_arg]
  rw [← h1, hθ.2, ← Complex.exp_conj]
  conv_rhs => rw [← Circle.exp_arg p.2, Circle.coe_exp]
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  field_simp

/-- The operator of a map to the circle on the product. -/
private theorem IsProjection.mu_eq (B : OperatorLaws) {θ : C.product.Space → ℂ}
    (hθ : C.IsProjection θ) {k : Circle → ℝ} (hk : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ k) :
    C.product.orientation.muOfMap (fun y => ((C.productEquiv y).2 : ℂ) *
      Complex.exp (k (C.productEquiv y).2 * Complex.I)) = -C.product.orientation.muOfMap θ := by
  have h1 (y) : (C.productEquiv y).2 = direction (conj (θ y)) := by
    have h2 := direction_real_mul one_pos (C.productEquiv y).2
    rwa [Complex.ofReal_one, one_mul, ← hθ.conj_apply, eq_comm] at h2
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => k (C.productEquiv y).2 := fun y => by
    simp only [h1]
    exact hk.contMDiffAt.comp y ((contMDiffAt_direction (norm_pos_iff.1
      (by rw [hθ.1.star.norm_eq_one]; exact one_pos))).comp y hθ.1.star.contMDiff.contMDiffAt)
  simp only [← hθ.conj_apply]
  rw [(B.isAdditive_mu _).mul hθ.1.star (.exp h2), (B.isAdditive_mu _).exp h2, add_zero,
    (B.isAdditive_mu _).star hθ.1]

private theorem isCircleMap_slice {D : C.Source → ℂ} (hD : IsCircleMap D) (i : ι) :
    IsCircleMap fun y => D (C.slice i y) :=
  ⟨hD.contMDiff.comp (C.isDivision.isLocalDiffeomorph i).contMDiff, fun _ => hD.norm_eq_one _⟩

/-- The operator of a surface that does not meet the slice. -/
private theorem mu_slice_eq_zero (B : OperatorLaws) {b : Bool} {i j : ι}
    (hj : ∀ s, C.collar (copy b s, 0) ∈ range (C.slice j)) {D : C.Source → ℂ} (hD : IsCircleMap D)
    (hD' : IsDual D fun p : C.Surface × ℝ => C.collar (copy b p.1, p.2)) (hi : i ≠ j) :
    ((N i).orientation.muOfMap fun y => D (C.slice i y)) = 0 := by
  have h1 := isCircleMap_slice hD i
  rw [← (B.isAdditive_mu (N i).orientation).const (z := -1) (by simp)]
  refine (B.isAdditive_mu _).eq_of_sameClassOn ⟨contMDiff_const, by simp⟩ h1
    (sameClassOn_of_ne_neg continuous_const h1.contMDiff.continuous (by simp)
      h1.norm_eq_one fun y h2 => hi ?_)
  rw [neg_neg] at h2
  obtain ⟨s, hs⟩ := (hD'.eq_one_iff _).1 h2
  obtain ⟨y', hy'⟩ := hj s
  exact congrArg Sigma.fst (C.isDivision.bijective.injective (a₁ := ⟨i, y⟩) (a₂ := ⟨j, y'⟩)
    (hs.symm.trans hy'.symm))

/-- The points of the end at a tube. -/
private theorem norm_tube {r : ℝ} (hr : r < -1) (z : Circle) :
    Real.exp (4 * Real.pi) < ‖((Real.exp (2 * Real.pi * ((1 - r)⁻¹ + 2)) : ℝ) : ℂ) * z‖ ∧
      ‖((Real.exp (2 * Real.pi * ((1 - r)⁻¹ + 2)) : ℝ) : ℂ) * z‖ < Real.exp (6 * Real.pi) := by
  have h1 : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  have h2 : (1 - r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.exp_lt_exp, Real.exp_lt_exp]
  constructor <;> nlinarith [Real.pi_pos]

/-- The end at a tube. -/
theorem TubeCut.earlyEnd_neck (b : Bool) (p : ℝ × C.product.Space) (hp : p.1 < -1) :
    earlyEnd (t.neck b) p = collarTube C.collar (copy b (C.productEquiv p.2).1,
      fold ((Real.exp (2 * Real.pi * ((1 - p.1)⁻¹ + 2)) : ℝ) * (C.productEquiv p.2).2)) := by
  have h1 : 0 < (1 - p.1)⁻¹ := inv_pos.2 (by linarith)
  have h2 : (1 - p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine t.neck_apply b ((1 - p.1)⁻¹, p.2) ?_
  rw [t.isLineCut.isCut.source_eq]
  exact ⟨⟨by linarith, h2⟩, mem_univ _⟩

section Move

variable {t} {R : Bordism (Sum.elim N fun _ : Bool => C.product) N} {a S}
  (hR : R.IsLined t.frame (fun p => C.line p.2) t.outer
    (Sum.rec C.early fun k => earlyEnd (t.neck k)) C.late a S) {b : Bool} {j : ι}
  (hj : ∀ s, C.collar (copy b s, 0) ∈ range (C.slice j))

include hR hj

/-- A surface can be moved from the slices to the boundary of a tube. -/
theorem TubeCut.value_mu (F : Values) (B : OperatorLaws) [Fintype ι] [DecidableEq ι]
    {D : C.Source → ℂ} (hD : IsCircleMap D)
    (hD' : IsDual D fun p : C.Surface × ℝ => C.collar (copy b p.1, p.2)) {θ : C.product.Space → ℂ}
    (hθ : C.IsProjection θ) (x v ξ) :
    F.curry R (update x j ((N j).orientation.muOfMap (fun y => D (C.slice j y)) (x j))) v ξ =
      F.curry R x (update v b (C.product.orientation.muOfMap θ (v b))) ξ := by
  obtain ⟨Θ, h, k, hΘ, hΘ1, hlate, hearly, hh, hhD, hk, hw, hw'⟩ := C.isCrossing.exists_ray b
  have hout {p} (hp : p ∈ t.outer) : p ∉ slits (collarTube C.collar) := fun h1 => by
    have h2 := t.outer_subset hp
    rw [J.isCylinderJoin.source_left] at h2
    exact h2 h1
  have h1 (i : ι) : (N i).orientation.muOfMap (fun y => h (C.slice i y)) =
      (N i).orientation.muOfMap fun y => D (C.slice i y) :=
    (B.isAdditive_mu _).eq_of_sameClassOn (isCircleMap_slice hD i) (isCircleMap_slice hh i)
      ((hhD D hD').comp (C.isDivision.isLocalDiffeomorph i).contMDiff.continuous.continuousOn
        (mapsTo_univ _ _))
  let f (c : Bool) (y : C.product.Space) : ℂ := if c = b then
    ((C.productEquiv y).2 : ℂ) * Complex.exp (k (C.productEquiv y).2 * Complex.I) else 1
  have h3 : C.product.orientation.muOfMap (f b) = -C.product.orientation.muOfMap θ :=
    (congrArg _ (funext fun y => if_pos rfl)).trans (hθ.mu_eq B hk)
  have h4 : F.curry R x (update v b (C.product.orientation.muOfMap (f b) (v b))) ξ =
      -F.curry R x (update v b (C.product.orientation.muOfMap θ (v b))) ξ :=
    (congrArg (fun φ => F.curry R x (update v b (φ (v b))) ξ) h3).trans
      (congrArg (· ξ) ((F.curry R x).map_update_neg v b _))
  refine (congrArg (fun φ => F.curry R (update x j (φ (x j))) v ξ) (h1 j).symm).trans
    ((eq_neg_of_add_eq_zero_left ?_).trans (neg_eq_iff_eq_neg.2 h4))
  refine hR.value_mu_add F (θ := Θ) (hΘ.mono fun p hp => hout hp)
    (fun p hp => hΘ1 p (hout hp)) (f := fun i y => h (C.slice i y)) (f' := f) (g := fun _ _ => 1)
    (fun i p hp => hearly _ (sub_le_iff_le_add.2 (by linarith))) (fun c p hp => ?_)
    (fun i p hp => hlate _ ((le_add_iff_nonneg_left _).2 (one_pos.trans hp).le))
    (fun i hi => (h1 i).trans (mu_slice_eq_zero B hj hD hD' hi))
    (fun c hc => (congrArg _ (funext fun y => if_neg hc)).trans
      (B.isAdditive_mu _).one) (fun i => (B.isAdditive_mu _).one) x v ξ
  refine (congrArg Θ (t.earlyEnd_neck c p hp)).trans ?_
  by_cases hc : c = b
  · subst hc
    obtain ⟨h5, h6⟩ := norm_tube hp (C.productEquiv p.2).2
    rw [hw _ _ ((Real.one_lt_exp_iff.2 (by positivity)).trans h5) h6,
      direction_real_mul (Real.exp_pos _)]
    exact (if_pos rfl).symm
  · obtain rfl : c = !b := Bool.eq_not_iff.2 hc
    exact (hw' _ _).trans (if_neg hc).symm

/-- A point can be moved from the slices to the boundary of a tube. -/
theorem TubeCut.value_muPoint (F : Values) [Finite ι] [DecidableEq ι] (x v ξ) :
    F.curry R (update x j ((N j).orientation.muPoint (x j))) v ξ =
      F.curry R x (update v b (C.product.orientation.muPoint (v b))) ξ := by
  obtain ⟨s⟩ := C.nonempty_surface
  obtain ⟨y, hy⟩ := hj s
  let z : Circle := Circle.exp (-(Real.pi / 2))
  have hz : (z : ℂ) = -Complex.I := by simp [z]
  let γ (r : ℝ) : ℝ × C.Source := collarTube C.collar (copy b s, fold (r * z))
  have hγ (r : ℝ) (hr : 0 < r) : γ r = (-(r + r⁻¹) / 2, C.slice j y) := by
    have h1 : fold (r * z) = ((-(r + r⁻¹) / 2 : ℝ) : ℂ) * Complex.I := by
      have h2 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      rw [hz, fold, mul_inv, inv_neg, Complex.inv_I]
      push_cast
      ring
    simp only [γ, collarTube, h1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, hy]
  have h0 {r : ℝ} (hr : r ∈ Ioi (Real.exp (4 * Real.pi))) : 0 < r := (Real.exp_pos _).trans hr
  have hc : ContinuousOn γ (Ioi (Real.exp (4 * Real.pi))) :=
    ((((continuousOn_id.add (continuousOn_id.inv₀ fun r hr => (h0 hr).ne')).neg).div_const 2).prodMk
      continuousOn_const).congr fun r hr => hγ r (h0 hr)
  have key := hR.value_muPoint F (Sum.rec x v) ξ (isPreconnected_Ioi.image γ hc) ?_
    (.inl (.inl j)) (.inl (.inr b)) ?_ ?_
  · let H (i : ι ⊕ Bool) := (Sum.elim N (fun _ : Bool => C.product) i).homology
    exact (congrArg (F.value R · ξ) (Sum.rec_update_left (γ := H) x v j _)).trans
      (key.trans (congrArg (F.value R · ξ) (Sum.rec_update_right (γ := H) x v b _).symm))
  · rintro _ ⟨r, hr, rfl⟩
    refine t.mem_outer b s _ ?_
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 hr).le]
  · let r := 2 * (far + 1) + Real.exp (4 * Real.pi)
    have h1 : 0 < far := Real.exp_pos _
    have h2 : Real.exp (4 * Real.pi) < r := lt_add_of_pos_left _ (by linarith)
    have h3 : 0 < r⁻¹ := inv_pos.2 (h0 h2)
    have h4 : 2 * (far + 1) < r := lt_add_of_pos_right _ (Real.exp_pos _)
    refine ⟨γ r, ⟨r, h2, rfl⟩, (-(r + r⁻¹) / 2 + far, y), ?_, ?_⟩
    · show -(r + r⁻¹) / 2 + far < -1
      linarith
    · exact (Prod.ext (add_sub_cancel_right _ _) rfl : C.early j (_, y) = (-(r + r⁻¹) / 2, _)).trans
        (hγ r (h0 h2)).symm
  · let r := Real.exp (2 * Real.pi * ((1 - (-2 : ℝ))⁻¹ + 2))
    refine ⟨γ r, ⟨r, ?_, rfl⟩, (-2, C.productEquiv.symm (s, z)), ?_, ?_⟩
    · have h1 := (norm_tube (r := -2) (by norm_num) z).1
      rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    · show (-2 : ℝ) < -1
      norm_num
    · refine (t.earlyEnd_neck b _ (by norm_num)).trans ?_
      simp only [Homeomorph.apply_symm_apply, γ, r]

end Move

/-- **The operators of the tubes are those of the slices.** -/
theorem TubeCut.mem_topEigenspace (F : Values) (B : OperatorLaws) [Fintype ι] [DecidableEq ι]
    {R : Bordism (Sum.elim N fun _ : Bool => C.product) N} {a S}
    (hR : R.IsLined t.frame (fun p => C.line p.2) t.outer
      (Sum.rec C.early fun k => earlyEnd (t.neck k)) C.late a S) {g : ℤ} {j D x}
    (hx : C.IsTop g j D x) {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ) (b : Bool)
    (v : Bool → C.product.homology) (ξ) {φ : Dual ℂ C.product.homology}
    (hφ : ∀ w, φ w = F.value R (Sum.rec x (update v b w)) ξ) :
    φ ∈ topEigenspace (C.product.orientation.muOfMap θ).dualMap
        C.product.orientation.muPoint.dualMap
      g := by
  let A : (N (j b)).homology →ₗ[ℂ] Dual ℂ C.product.homology := LinearMap.mk₂ ℂ
    (fun u w => F.curry R (update x (j b) u) (update v b w) ξ)
    (fun u u' w => by rw [MultilinearMap.map_update_add]; rfl)
    (fun c u w => by rw [MultilinearMap.map_update_smul]; rfl)
    (fun u w w' => by rw [MultilinearMap.map_update_add]; rfl)
    (fun c u w => by rw [MultilinearMap.map_update_smul]; rfl)
  have h1 : φ = A (x (j b)) := LinearMap.ext fun w => (hφ w).trans
    (congrArg (fun y => F.curry R y (update v b w) ξ) (update_eq_self (j b) x).symm)
  have h2 (u) (f : (N (j b)).homology → (N (j b)).homology) :
      update (update x (j b) u) (j b) (f (update x (j b) u (j b))) = update x (j b) (f u) := by
    rw [update_self, update_idem]
  have h3 (w) (f : C.product.homology → C.product.homology) :
      update (update v b w) b (f (update v b w b)) = update v b (f w) := by
    rw [update_self, update_idem]
  rw [h1]
  refine mem_topEigenspace_dualMap A (fun u w => ?_) (fun u w => ?_) (hx.mem b)
  · exact (congrArg (fun y => F.curry R y (update v b w) ξ) (h2 u _).symm).trans
      ((TubeCut.value_mu hR (hx.mem_range b) F B (hx.isCircleMap b) (hx.isDual b) hθ
        (update x (j b) u) (update v b w) ξ).trans
          (congrArg (fun y => F.curry R (update x (j b) u) y ξ) (h3 w _)))
  · exact (congrArg (fun y => F.curry R y (update v b w) ξ) (h2 u _).symm).trans
      ((TubeCut.value_muPoint hR (hx.mem_range b) F (update x (j b) u) (update v b w) ξ).trans
        (congrArg (fun y => F.curry R (update x (j b) u) y ξ) (h3 w _)))

end SliceCrossing

end FurtherProofs.InstantonKnot

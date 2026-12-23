import Canon.Lemmas.HQFT.StateSum.Closed.Sum
import Canon.Lemmas.HQFT.StateSum.MovesOn
import Canon.Lemmas.HQFT.StateSum.Restrict
import Canon.Lemmas.SimplicialComplex.FlipOrientation
import Canon.Lemmas.StateSum.Graded.FrozenRename
import Canon.Lemmas.StateSum.SphereValue

/-!
# The boundary of the 4-simplex with flat labels

For a spherical fusion category graded by a group the edges of the boundary of the 4-simplex carry
elements of the group that multiply along the triangles.  Whatever they are, the state sum is the
fourth power of the dimension of the neutral component, for either orientation.

* `FurtherTheory.FlatSphere.faceSum_of_isOneFourOn`: the four tetrahedra at one vertex are replaced
  by one, which then meets its mirror image.
* `FurtherTheory.FlatSphere.sum_gp_mul_gn`: the sum over the labels and states of these two.
* `FurtherTheory.FlatSphere.positionalSum_skeleton`: the value.
* `FurtherTheory.FlatSphere.gradedStateSum_of_five_vertices`: the state sum of a triangulation of
  this kind.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex

universe u v w w' z z₀ u₁ v₁

noncomputable section

namespace FurtherTheory.FlatSphere

section Scalar

open StateSum

variable {k : Type*} [Field k] {J I₀ : Type*} [Fintype J] [Fintype I₀]

/-- For weights of the labels that depend on the edge and satisfy the identity of the move from one
tetrahedron to four with the factor `c`, the state sum of the boundary of the 4-simplex is `c` times
that of the tetrahedron `(0234)` and its mirror image. -/
theorem faceSum_of_isOneFourOn {de : Fin 5 → Fin 5 → J → k} {gp gn : TetWeights k J I₀}
    {c : k} (h14 : IsOneFourOn de gp gn c) :
    faceSum gp gn de (fun _ _ _ _ _ _ _ => 1) (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) =
      c * ∑ e03, ∑ e04, ∑ e34, ∑ e02, ∑ e23, ∑ e24,
        de 0 3 e03 * de 0 4 e04 * de 3 4 e34 * de 0 2 e02 * de 2 3 e23 * de 2 4 e24 *
          ∑ s034, ∑ s023, ∑ s024, ∑ s234, gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 *
            gn e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 := by
  classical
  have hfin : (skeleton (Fin 5) 3).faces.Finite := Set.toFinite _
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  have := finite_ordTetrahedron hfin
  let := Fintype.ofFinite (skeleton (Fin 5) 3).OrdEdge
  let := Fintype.ofFinite (skeleton (Fin 5) 3).OrdTriangle
  let := Fintype.ofFinite (skeleton (Fin 5) 3).OrdTetrahedron
  -- the weights of the five tetrahedra
  have w0234 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 1) =
      gn (ℓ (sphereOuterEdge 3)) (ℓ (sphereOuterEdge 0)) (ℓ (sphereOuterEdge 4))
        (ℓ (sphereOuterEdge 2)) (ℓ (sphereOuterEdge 5)) (ℓ (sphereOuterEdge 1))
        (s (sphereOuterTriangle 3)) (s (sphereOuterTriangle 0)) (s (sphereOuterTriangle 2))
        (s (sphereOuterTriangle 1)) :=
    fun ℓ s => tetScalar_of_notMem ℓ s
      (fun h => absurd ((sphereTet_toFun_mem 1).1 h) (by decide))
  have w0123 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 4) =
      gp (ℓ (sphereInnerEdge 0)) (ℓ (sphereOuterEdge 3)) (ℓ (sphereInnerEdge 1))
        (ℓ (sphereOuterEdge 4)) (ℓ (sphereInnerEdge 2)) (ℓ (sphereOuterEdge 0))
        (s (sphereInnerTriangle 3)) (s (sphereOuterTriangle 1)) (s (sphereInnerTriangle 1))
        (s (sphereInnerTriangle 0)) :=
    fun ℓ s => tetScalar_of_mem ℓ s ((sphereTet_toFun_mem 4).2 (by decide))
  have w0134 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 2) =
      gp (ℓ (sphereInnerEdge 0)) (ℓ (sphereOuterEdge 0)) (ℓ (sphereInnerEdge 2))
        (ℓ (sphereOuterEdge 2)) (ℓ (sphereInnerEdge 3)) (ℓ (sphereOuterEdge 1))
        (s (sphereInnerTriangle 5)) (s (sphereOuterTriangle 0)) (s (sphereInnerTriangle 2))
        (s (sphereInnerTriangle 1)) :=
    fun ℓ s => tetScalar_of_mem ℓ s ((sphereTet_toFun_mem 2).2 (by decide))
  have w1234 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 0) =
      gp (ℓ (sphereInnerEdge 1)) (ℓ (sphereInnerEdge 2)) (ℓ (sphereOuterEdge 4))
        (ℓ (sphereOuterEdge 2)) (ℓ (sphereOuterEdge 5)) (ℓ (sphereInnerEdge 3))
        (s (sphereOuterTriangle 3)) (s (sphereInnerTriangle 5)) (s (sphereInnerTriangle 4))
        (s (sphereInnerTriangle 3)) :=
    fun ℓ s => tetScalar_of_mem ℓ s ((sphereTet_toFun_mem 0).2 (by decide))
  have w0124 : ∀ ℓ s, tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s (sphereTet 3) =
      gn (ℓ (sphereInnerEdge 0)) (ℓ (sphereOuterEdge 3)) (ℓ (sphereInnerEdge 1))
        (ℓ (sphereOuterEdge 5)) (ℓ (sphereInnerEdge 3)) (ℓ (sphereOuterEdge 1))
        (s (sphereInnerTriangle 4)) (s (sphereOuterTriangle 2)) (s (sphereInnerTriangle 2))
        (s (sphereInnerTriangle 0)) :=
    fun ℓ s => tetScalar_of_notMem ℓ s
      (fun h => absurd ((sphereTet_toFun_mem 3).1 h) (by decide))
  simp only [faceSum, faceScalar, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  rw [sum_split (fun e => de e.1.1 e.1.2)
    (fun θ ℓ s => tetScalar gp gn (simplexBoundaryOrientation 4) ℓ s θ)
    (fun _ _ _ => 1) (fun (_ : Fin 1) (ℓc : Fin 6 → J) (sc : Fin 4 → I₀) =>
      gn (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2) (sc 1))
    (fun _ _ _ => 1) bijective_sphereEdge bijective_sphereTriangle bijective_sphereTet_elim
    (fun θ ℓ s => by fin_cases θ; exact w0234 ℓ s) (fun _ _ _ => rfl)]
  -- the four tetrahedra at the vertex `1` are replaced by the tetrahedron `(0234)`
  have hinner : ∀ (ℓc : Fin 6 → J) (sc : Fin 4 → I₀),
      ((∏ θ : Fin 1, gn (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2) (sc 1)) *
          ∏ _t : Fin 4, (1 : k)) *
        (∏ e, de (sphereOuterEdge e).1.1 (sphereOuterEdge e).1.2 (ℓc e)) *
        ∑ ℓo : Fin 4 → J, (∏ e, de (sphereInnerEdge e).1.1 (sphereInnerEdge e).1.2 (ℓo e)) *
          ∑ so : Fin 6 → I₀,
            (∏ θ : Fin 4, tetScalar gp gn (simplexBoundaryOrientation 4)
              (glue sphereOuterEdge sphereInnerEdge bijective_sphereEdge ℓc ℓo)
              (glue sphereOuterTriangle sphereInnerTriangle bijective_sphereTriangle sc so)
              ((![sphereTet 4, sphereTet 2, sphereTet 0, sphereTet 3] :
                Fin 4 → (skeleton (Fin 5) 3).OrdTetrahedron) θ)) * ∏ _t : Fin 6, (1 : k) =
        c * (de 0 3 (ℓc 0) * de 0 4 (ℓc 1) * de 3 4 (ℓc 2) * de 0 2 (ℓc 3) * de 2 3 (ℓc 4) *
          de 2 4 (ℓc 5) * (gp (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2)
            (sc 1) * gn (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2)
            (sc 1))) := by
    intro ℓc sc
    have hout : ∏ e, de (sphereOuterEdge e).1.1 (sphereOuterEdge e).1.2 (ℓc e) =
        de 0 3 (ℓc 0) * de 0 4 (ℓc 1) * de 3 4 (ℓc 2) * de 0 2 (ℓc 3) * de 2 3 (ℓc 4) *
          de 2 4 (ℓc 5) := Fin.prod_univ_six _
    rw [hout]
    by_cases h0 : de 0 3 (ℓc 0) * de 0 4 (ℓc 1) * de 3 4 (ℓc 2) * de 0 2 (ℓc 3) * de 2 3 (ℓc 4) *
        de 2 4 (ℓc 5) = 0
    · rw [h0]
      simp
    simp only [mul_ne_zero_iff] at h0
    obtain ⟨⟨⟨⟨⟨h03, h04⟩, h34⟩, h02⟩, h23⟩, h24⟩ := h0
    have key : ∑ ℓo : Fin 4 → J,
        (∏ e, de (sphereInnerEdge e).1.1 (sphereInnerEdge e).1.2 (ℓo e)) *
          ∑ so : Fin 6 → I₀,
            (∏ θ : Fin 4, tetScalar gp gn (simplexBoundaryOrientation 4)
              (glue sphereOuterEdge sphereInnerEdge bijective_sphereEdge ℓc ℓo)
              (glue sphereOuterTriangle sphereInnerTriangle bijective_sphereTriangle sc so)
              ((![sphereTet 4, sphereTet 2, sphereTet 0, sphereTet 3] :
                Fin 4 → (skeleton (Fin 5) 3).OrdTetrahedron) θ)) * ∏ _t : Fin 6, (1 : k) =
        c * gp (ℓc 3) (ℓc 0) (ℓc 4) (ℓc 2) (ℓc 5) (ℓc 1) (sc 3) (sc 0) (sc 2) (sc 1) := by
      simp only [Fin.prod_univ_four, Finset.prod_const_one, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w0123, w0134, w1234,
        w0124, glue_apply_left, glue_apply_right]
      rw [sum_fin_four_arrow]
      simp only [sum_fin_six_arrow]
      exact h14 (ℓc 3) (ℓc 0) (ℓc 1) (ℓc 4) (ℓc 5) (ℓc 2) (sc 1) (sc 2) (sc 0) (sc 3) h02 h03 h04
        h23 h24 h34
    rw [key]
    simp only [Fin.prod_univ_one, Finset.prod_const_one, mul_one]
    ring
  simp only [hinner]
  rw [sum_fin_six_arrow]
  simp only [sum_fin_four_arrow, Finset.mul_sum]
  rfl

end Scalar

section Graded

open StateSum StateSum.Graded

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {J : Type z} [Fintype J]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {deg : J → G} {S : J → C}
  (hS : IsLabelFamily k γ deg S) (hγ : γ.IsGFusion k) {I₀ : Type z₀} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J,
    IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hS hγ in
/-- **A tetrahedron and its mirror image.**  Over the labels of degrees that multiply along the
triangles the products of the weights sum to the third power of the dimension of the neutral
component. -/
theorem sum_gp_mul_gn {h02 h03 h04 h23 h24 h34 : G} (h023 : h03 = h23 * h02)
    (h234 : h24 = h34 * h23) (h034 : h04 = h34 * h03) (c1 : Covers γ deg S 1)
    (c02 : Covers γ deg S h02) (c03 : Covers γ deg S h03) (c04 : Covers γ deg S h04)
    (c23 : Covers γ deg S h23) (c24 : Covers γ deg S h24) (c34 : Covers γ deg S h34) :
    let M := categoryLabelModel (scalarTraceForm k) S B B' hB
    ∑ e03 ∈ fibre deg h03, ∑ e04 ∈ fibre deg h04, ∑ e34 ∈ fibre deg h34, ∑ e02 ∈ fibre deg h02,
      ∑ e23 ∈ fibre deg h23, ∑ e24 ∈ fibre deg h24,
        M.d e03 * M.d e04 * M.d e34 * M.d e02 * M.d e23 * M.d e24 *
          ∑ s034, ∑ s023, ∑ s024, ∑ s234, M.gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 *
            M.gn e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 =
      (∑ j ∈ fibre deg 1, M.d j ^ 2) ^ 3 := by
  intro M
  have hd : ∀ j, M.d j = scalarTraceForm k (S j) (𝟙 (S j)) := fun _ => rfl
  have hsum : ∀ {g : G}, Covers γ deg S g → ∑ j ∈ fibre deg g, M.d j ^ 2 =
      ∑ j ∈ fibre deg 1, M.d j ^ 2 := fun hg => sum_fibre_sq hS hγ hg c1
  -- the three edges at the vertex `2`
  have step : ∀ e03 ∈ fibre deg h03, ∀ e04, ∀ e34 ∈ fibre deg h34,
      ∑ e02 ∈ fibre deg h02, ∑ e23 ∈ fibre deg h23, ∑ e24 ∈ fibre deg h24,
        M.d e03 * M.d e04 * M.d e34 * M.d e02 * M.d e23 * M.d e24 *
          ∑ s034, ∑ s023, ∑ s024, ∑ s234, M.gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 *
            M.gn e02 e03 e23 e34 e24 e04 s234 s034 s024 s023 =
      M.d e03 * M.d e04 * M.d e34 * ((∑ j ∈ fibre deg 1, M.d j ^ 2) *
        (Module.finrank k (S e04 ⟶ S e34 ⊗ S e03) : k)) := by
    intro e03 h3 e04 e34 h4
    have h := fun s034 => sum_posWeight_mul_negWeight_at (scalarTraceForm k) S B B'
      hS.exists_smul_id_eq hB (fibre deg h02) (fibre deg h23) (fibre deg h24) (e02 := e03)
      (e04 := e04) (e24 := e34) (tr_id_ne_zero hS hγ e03)
      (fun c hc => sum_fibre_bubble hS hγ
        (by rw [mem_fibre.1 hc, mem_fibre.1 h3, h023, inv_mul_cancel_left]) c02)
      (fun c hc => sum_fibre_smul_sum_comp hS (scalarTraceForm k) c24
        (by rw [h234, ← mem_fibre.1 hc, ← mem_fibre.1 h4]
            exact γ.tensor_mem (hS.mem e34) (hS.mem c))
        (fun q => B e34 q c) (fun q => B' e34 q c) fun q _ => hB e34 q c)
      (B e34 e04 e03 s034) (B' e34 e04 e03 s034)
    have hfr : ∑ s034, scalarTraceForm k (S e04) (B e34 e04 e03 s034 ≫ B' e34 e04 e03 s034) =
        (Module.finrank k (S e04 ⟶ S e34 ⊗ S e03) : k) :=
      (hB e34 e04 e03).sum_pairing_eq_finrank
    rw [← hfr, ← hsum c23, Finset.mul_sum (a := ∑ j ∈ fibre deg h23, M.d j ^ 2)]
    refine Eq.trans ?_ (congrArg _ (Finset.sum_congr rfl fun s034 _ => h s034))
    simp only [Finset.sum_comm (γ := I₀) (α := J), Finset.mul_sum]
    have hring : ∀ a b c d e f g h : k, a * b * c * d * e * f * (g * h) =
        a * b * c * (d * e * f * (g * h)) := fun _ _ _ _ _ _ _ _ => by ring
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => hring _ _ _ _ _ _ _ _
  calc _ = ∑ e03 ∈ fibre deg h03, ∑ e04 ∈ fibre deg h04, ∑ e34 ∈ fibre deg h34,
        M.d e03 * M.d e04 * M.d e34 * ((∑ j ∈ fibre deg 1, M.d j ^ 2) *
          (Module.finrank k (S e04 ⟶ S e34 ⊗ S e03) : k)) :=
        Finset.sum_congr rfl fun e03 h3 => Finset.sum_congr rfl fun e04 _ =>
          Finset.sum_congr rfl fun e34 h4 => step e03 h3 e04 e34 h4
    _ = ∑ e04 ∈ fibre deg h04, ∑ e34 ∈ fibre deg h34, (∑ j ∈ fibre deg 1, M.d j ^ 2) *
        (M.d e04 * M.d e34 * ∑ e03 ∈ fibre deg h03,
          M.d e03 * (Module.finrank k (S e04 ⟶ S e34 ⊗ S e03) : k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e04 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e34 _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e03 _ => by ring
    _ = ∑ e04 ∈ fibre deg h04, ∑ e34 ∈ fibre deg h34, (∑ j ∈ fibre deg 1, M.d j ^ 2) *
        (M.d e04 ^ 2 * M.d e34 ^ 2) := by
        refine Finset.sum_congr rfl fun e04 h4 => Finset.sum_congr rfl fun e34 h34' => ?_
        rw [show ∑ e03 ∈ fibre deg h03, M.d e03 * (Module.finrank k (S e04 ⟶ S e34 ⊗ S e03) : k) =
          M.d e34 * M.d e04 from sum_fibre_bubble hS hγ
            (by rw [mem_fibre.1 h4, mem_fibre.1 h34', h034, inv_mul_cancel_left]) c03]
        ring
    _ = _ := by
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul, hsum c04, hsum c34]
        ring

include hS hγ in
/-- **The boundary of the 4-simplex.**  With the degrees `t j * (t i)⁻¹` on the edges `(ij)` its
state sum is the fourth power of the dimension of the neutral component. -/
theorem faceSum_skeleton (t : Fin 5 → G) (c1 : Covers γ deg S 1)
    (hcov : ∀ i j, i < j → Covers γ deg S (t j * (t i)⁻¹)) :
    let M := categoryLabelModel (scalarTraceForm k) S B B' hB
    faceSum M.gp M.gn (fun i j a => if deg a = t j * (t i)⁻¹ then M.d a else 0)
        (fun _ _ _ _ _ _ _ => 1) (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (∑ j ∈ fibre deg 1, M.d j ^ 2) ^ 4 := by
  intro M
  have hflat : ∀ i j l : Fin 5, i < j → j < l →
      t l * (t i)⁻¹ = t l * (t j)⁻¹ * (t j * (t i)⁻¹) := fun i j l _ _ => by group
  have h14 : IsOneFourOn (fun i j a => if deg a = t j * (t i)⁻¹ then M.d a else 0) M.gp M.gn
      (∑ j ∈ fibre deg 1, M.d j ^ 2) :=
    isOneFourOn hS B B' hB hγ (H := fun i j => t j * (t i)⁻¹) hflat (hcov 0 1 (by decide)) c1
      (fun j hj => hcov 1 j hj) (fun i j a _ h => by
        by_contra hne
        exact h (if_neg hne)) fun i j a _ _ => rfl
  rw [faceSum_of_isOneFourOn h14, pow_succ' _ 3,
    ← sum_gp_mul_gn hS hγ B B' hB (hflat 0 2 3 (by decide) (by decide))
      (hflat 2 3 4 (by decide) (by decide)) (hflat 0 3 4 (by decide) (by decide)) c1
      (hcov 0 2 (by decide)) (hcov 0 3 (by decide)) (hcov 0 4 (by decide)) (hcov 2 3 (by decide))
      (hcov 2 4 (by decide)) (hcov 3 4 (by decide))]
  refine congrArg _ ?_
  simp only [fibre, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e03 _ => ?_
  by_cases h03 : deg e03 = t 3 * (t 0)⁻¹
  swap
  · simp [h03]
  simp only [if_pos h03]
  refine Finset.sum_congr rfl fun e04 _ => ?_
  by_cases h04 : deg e04 = t 4 * (t 0)⁻¹
  swap
  · simp [h04]
  simp only [if_pos h04]
  refine Finset.sum_congr rfl fun e34 _ => ?_
  by_cases h34 : deg e34 = t 4 * (t 3)⁻¹
  swap
  · simp [h34]
  simp only [if_pos h34]
  refine Finset.sum_congr rfl fun e02 _ => ?_
  by_cases h02 : deg e02 = t 2 * (t 0)⁻¹
  swap
  · simp [h02]
  simp only [if_pos h02]
  refine Finset.sum_congr rfl fun e23 _ => ?_
  by_cases h23 : deg e23 = t 3 * (t 2)⁻¹
  swap
  · simp [h23]
  simp only [if_pos h23]
  refine Finset.sum_congr rfl fun e24 _ => ?_
  by_cases h24 : deg e24 = t 4 * (t 2)⁻¹
  swap
  · simp [h24]
  simp only [if_pos h24]
  rfl

end Graded

section Value

open HQFT HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) (hγ : γ.IsGFusion k)

/-- Every edge of a complex with all sets of at most four of five vertices as simplices lies in a
finite set of degrees closed under inversion. -/
theorem exists_finset_quotients (t : Fin 5 → G) : ∃ F : Finset G, (1 : G) ∈ F ∧ (∀ g ∈ F, g⁻¹ ∈ F) ∧
    ∀ i j, t j * (t i)⁻¹ ∈ F := by
  classical
  refine ⟨Finset.univ.image fun p : Fin 5 × Fin 5 => t p.2 * (t p.1)⁻¹,
    Finset.mem_image.2 ⟨(0, 0), Finset.mem_univ _, mul_inv_cancel _⟩, fun g hg => ?_,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hg
  exact Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, by simp⟩

open Classical in
include hγ in
/-- With the degrees `t j * (t i)⁻¹` on the edges `(ij)` of the boundary of the 4-simplex the state
sum is the fourth power of the dimension of the neutral component, for either orientation. -/
theorem positionalSum_skeleton (t : Fin 5 → G) {P : Set (Fin 4 → Fin 5)}
    (hP : (skeleton (Fin 5) 3).IsOrientation P) :
    _root_.StateSum.positionalSum R.gp R.gn ∅
        (fun x y j => if j.1 = t y * (t x)⁻¹ then R.weight j else 0) (fun _ _ _ _ => 1)
        (skeleton (Fin 5) 3) P = PivotalCategoryB.categoryDim k (R.S 1) ^ 4 := by
  have hK := isSingularManifold_skeleton (V := Fin 5) (by simp)
  -- the sum of the finite label model
  have hmodel : ∀ (t : Fin 5 → G) (F : Finset G) (_ : (1 : G) ∈ F) (_ : ∀ i j, t j * (t i)⁻¹ ∈ F)
      (N : ℕ) (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
      (P : Set (Fin 4 → Fin 5)) (_ : (skeleton (Fin 5) 3).IsOrientation P),
      _root_.StateSum.positionalSum R.gp R.gn ∅
          (fun x y j => if j.1 = t y * (t x)⁻¹ then R.weight j else 0) (fun _ _ _ _ => 1)
          (skeleton (Fin 5) 3) P =
        _root_.StateSum.positionalSum (R.model hN).gp (R.model hN).gn ∅
          (fun x y j => if (R.incl F j).1 = t y * (t x)⁻¹ then (R.model hN).d j else 0)
          (fun _ _ _ _ => 1) (skeleton (Fin 5) 3) P := by
    intro t F h1 hF N hN P hP
    rw [R.positionalSum_eq_model hN hK.1 (fun x j hj => by
      by_contra h
      exact hj (if_neg fun e => h (by rw [e]; exact hF _ _))) fun t => Or.inr ?_]
    · simp only [R.model_d hN]
    · obtain ⟨σ, hσ, -⟩ := existsUnique_vectorSlot hK hP t
      refine ⟨σ, fun _ => Set.notMem_empty _, ?_⟩
      unfold IsVectorSlot at hσ
      split_ifs at hσ <;> tauto
  have hstd : ∀ t : Fin 5 → G, _root_.StateSum.positionalSum R.gp R.gn ∅
        (fun x y j => if j.1 = t y * (t x)⁻¹ then R.weight j else 0) (fun _ _ _ _ => 1)
        (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      PivotalCategoryB.categoryDim k (R.S 1) ^ 4 := by
    intro t
    obtain ⟨F, h1, -, hF⟩ := exists_finset_quotients t
    obtain ⟨N, hN⟩ := R.exists_rank_le F
    rw [hmodel t F h1 hF N hN _ isOrientation_skeleton, ← _root_.StateSum.faceSum_of_states]
    refine (faceSum_skeleton
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F) hγ _ _ _ t
      (_root_.StateSum.Graded.covers_label R.isRepresentative F h1) fun i j _ =>
        _root_.StateSum.Graded.covers_label R.isRepresentative F (hF i j)).trans ?_
    exact congrArg (· ^ 4) (_root_.StateSum.Graded.sum_fibre_label_sq hγ R.S h1)
  rcases eq_or_eq_of_isOrientation_skeleton hP with rfl | rfl
  · exact hstd t
  -- exchanging the vertices `0` and `1` reverses the orientation
  obtain ⟨F, h1, hinv, hF⟩ := exists_finset_quotients t
  obtain ⟨N, hN⟩ := R.exists_rank_le F
  obtain ⟨D, hs⟩ := R.exists_swapData hN hinv
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  have hor : (fun v : Fin 4 → Fin 5 => σ ∘ v) '' simplexBoundaryOrientation 4 =
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    image_simplexBoundaryOrientation_of_sign_eq_neg_one
      (Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide))
  have hF' : ∀ i j, t (σ j) * (t (σ i))⁻¹ ∈ F := fun i j => hF _ _
  rw [← hstd (t ∘ σ), hmodel t F h1 hF N hN _ hP, hmodel (t ∘ σ) F h1 hF' N hN _
    isOrientation_skeleton]
  have h := (R.model hN).positionalSum_map (f := σ) (Q := ∅) (Q' := ∅) (K := skeleton (Fin 5) 3)
    (P := simplexBoundaryOrientation 4)
    (de := fun x y j => if (R.incl F j).1 = t (σ y) * (t (σ x))⁻¹ then (R.model hN).d j else 0)
    (de' := fun x y j => if (R.incl F j).1 = t y * (t x)⁻¹ then (R.model hN).d j else 0)
    (wt := fun _ _ _ _ => 1) (wt' := fun _ _ _ _ => 1) D hK isOrientation_skeleton
    σ.injective.injOn
    { mem_ghosts := fun _ _ => Iff.rfl
      edge_lt := fun _ _ _ => rfl
      edge_gt := fun e _ j => by
        simp only [R.model_d hN, hs, R.fst_star, R.weight_star]
        refine if_congr ?_ rfl rfl
        rw [inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]
      triangle := fun _ => Or.inr ⟨fun _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => Set.notMem_empty _⟩ }
  simp only [skeleton_map_equiv, hor] at h
  exact h

/-- **The sphere with any labels.**  With five vertices, any four of which span a tetrahedron, and
holonomies that multiply along the triangles the state sum is the inverse of the dimension of the
neutral component. -/
theorem gradedStateSum_of_five_vertices (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (oT : T.Orientation 3) (hn : T.numVertices = 5)
    (hT : ∀ s, s ∈ T.faces ↔ s.Nonempty ∧ s.card ≤ 4)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (hα : ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      α t.edge1 = α t.edge2 * α t.edge0) :
    gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α =
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ := by
  classical
  obtain ⟨R⟩ := nonempty_reps hγ
  have key : ∀ (m : ℕ) (_ : m = 5) (K : PreAbstractSimplicialComplex (Fin m))
      (_ : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s.card ≤ 4), K.IsSingularManifold ∧
        ∀ (P : Set (Fin 4 → Fin m)) (_ : K.IsOrientation P) (t : Fin m → G),
          _root_.StateSum.positionalSum R.gp R.gn ∅
              (fun x y j => if j.1 = t y * (t x)⁻¹ then R.weight j else 0) (fun _ _ _ _ => 1) K P =
            PivotalCategoryB.categoryDim k (R.S 1) ^ 4 := by
    rintro _ rfl K hK
    obtain rfl : K = skeleton (Fin 5) 3 := PreAbstractSimplicialComplex.ext (Set.ext hK)
    exact ⟨isSingularManifold_skeleton (by simp), fun P hP t => positionalSum_skeleton R hγ t hP⟩
  obtain ⟨hK, hsum⟩ := key _ hn T.complex.toPreAbstractSimplicialComplex hT
  let v₀ : Fin T.numVertices := ⟨0, by omega⟩
  have hv₀ : ∀ i, i ≠ v₀ → v₀ < i := fun i hi =>
    lt_of_le_of_ne (Fin.le_def.2 (Nat.zero_le _)) (Ne.symm hi)
  have hcard : ∀ x y z : Fin T.numVertices, ({x, y, z} : Finset (Fin T.numVertices)) ∈ T.faces :=
    fun x y z => (hT _).2 ⟨Finset.insert_nonempty _ _, Finset.card_le_three.trans (by norm_num)⟩
  have hcard₂ : ∀ x y : Fin T.numVertices, ({x, y} : Finset (Fin T.numVertices)) ∈ T.faces :=
    fun x y => (hT _).2 ⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by norm_num)⟩
  let t : Fin T.numVertices → G := fun i =>
    if h : v₀ < i then (α ⟨(v₀, i), h, hcard₂ v₀ i⟩)⁻¹ else 1
  have hdeg : ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      t e.1.2 * (t e.1.1)⁻¹ = (α e)⁻¹ := by
    rintro ⟨⟨i, j⟩, hij, he⟩
    have hj : v₀ < j := lt_of_le_of_lt (Fin.le_def.2 (Nat.zero_le _)) hij
    by_cases hi : i = v₀
    · subst hi
      simp only [t, dif_pos hj, lt_irrefl, dif_neg, not_false_eq_true, inv_one, mul_one]
    · have h := hα ⟨(v₀, i, j), hv₀ i hi, hij, hcard v₀ i j⟩
      simp only [t, dif_pos hj, dif_pos (hv₀ i hi), inv_inv]
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
      exact h.symm
  obtain ⟨e, he⟩ := R.exists_equiv 1 (hS 1)
  have h := hsum _ (oT.negSigns.isOrientation_positiveOrderings hK) t
  rw [gradedStateSum_eq_positionalSum R hS T oT hK α (fun x y => t y * (t x)⁻¹) hdeg]
  refine (congrArg _ h).trans ?_
  rw [hn, ← _root_.StateSum.categoryDim_eq_of_equiv k e he]
  field_simp

end Value

end FurtherTheory.FlatSphere

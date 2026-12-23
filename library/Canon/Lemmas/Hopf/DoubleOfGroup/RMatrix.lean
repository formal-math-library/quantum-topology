import Canon.Lemmas.Hopf.DoubleOfGroup.Hopf
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Drinfeld double of a finite group: R-matrix and ribbon element

The element `R = ∑_g δ_g 1 ⊗ g` of `D(G) ⊗ D(G)` is invertible, satisfies the two hexagon
identities and intertwines the comultiplication with its opposite.  The element
`v = ∑_g δ_g g⁻¹` is central and invertible, is fixed by the antipode, and
`Δ(v) R₂₁ R = v ⊗ v`.
-/

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- A basis vector times a group element: `δ_a b * g = δ_a (b g)`. -/
theorem single_mul_ofGroup (a b g : G) : single k a b * ofGroup k g = single k a (b * g) := by
  rw [ofGroup, Finset.mul_sum, Finset.sum_eq_single (b⁻¹ * a * b)]
  · rw [single_mul_single, if_pos (by group)]
  · intro c _ hc
    rw [single_mul_single, if_neg fun h => hc (by rw [h]; group)]
  · simp

/-- A group element times a basis vector: `g * δ_c d = δ_{g c g⁻¹} (g d)`. -/
theorem ofGroup_mul_single (g c d : G) :
    ofGroup k g * single k c d = single k (g * c * g⁻¹) (g * d) := by
  rw [ofGroup, Finset.sum_mul, Finset.sum_eq_single (g * c * g⁻¹)]
  · rw [single_mul_single, if_pos rfl]
  · intro a _ ha
    rw [single_mul_single, if_neg ha]
  · simp

/-- The group elements of `D(G)` multiply as in `G`. -/
theorem ofGroup_mul_ofGroup (g h : G) : ofGroup k g * ofGroup k h = ofGroup k (g * h) := by
  conv_lhs => rw [show ofGroup k h = ∑ c : G, single k c h from rfl, Finset.mul_sum]
  simp only [ofGroup_mul_single]
  exact Fintype.sum_equiv ((Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)) _ _ fun c => rfl

/-- The group element of the unit of `G` is the unit of `D(G)`. -/
theorem ofGroup_one : ofGroup k (1 : G) = 1 := by rw [ofGroup, one_eq_sum]

/-- The ribbon element times a basis vector: `v * δ_a b = δ_a (a⁻¹ b)`. -/
theorem ribbonElement_mul_single (a b : G) :
    ribbonElement k G * single k a b = single k a (a⁻¹ * b) := by
  rw [ribbonElement, Finset.sum_mul, Finset.sum_eq_single a]
  · rw [single_mul_single, if_pos (by group)]
  · intro g _ hg
    rw [single_mul_single, if_neg fun h => hg (by
      calc g = g * g * g⁻¹ := by group
        _ = g * (g⁻¹ * a * g⁻¹⁻¹) * g⁻¹ := by rw [← h]
        _ = a := by group)]
  · simp

/-- A basis vector times the ribbon element: `δ_a b * v = δ_a (a⁻¹ b)`. -/
theorem single_mul_ribbonElement (a b : G) :
    single k a b * ribbonElement k G = single k a (a⁻¹ * b) := by
  rw [ribbonElement, Finset.mul_sum, Finset.sum_eq_single (b⁻¹ * a * b)]
  · rw [single_mul_single, if_pos (by group)]
    congr 1; group
  · intro c _ hc
    rw [single_mul_single, if_neg fun h => hc (by rw [h]; group)]
  · simp

/-- `v * v⁻¹ = 1`. -/
theorem ribbonElement_mul_ribbonElementInv : ribbonElement k G * ribbonElementInv k G = 1 := by
  simp [ribbonElementInv, Finset.mul_sum, ribbonElement_mul_single, one_eq_sum]

/-- `v⁻¹ * v = 1`. -/
theorem ribbonElementInv_mul_ribbonElement : ribbonElementInv k G * ribbonElement k G = 1 := by
  simp [ribbonElementInv, Finset.sum_mul, single_mul_ribbonElement, one_eq_sum]

/-- The ribbon element is invertible. -/
theorem isUnit_ribbonElement : IsUnit (ribbonElement k G) :=
  ⟨⟨_, _, ribbonElement_mul_ribbonElementInv, ribbonElementInv_mul_ribbonElement⟩, rfl⟩

/-- The ribbon element is central. -/
theorem commute_ribbonElement (x : GroupDouble k G) : Commute (ribbonElement k G) x := by
  have key : LinearMap.mulLeft k (ribbonElement k G) = LinearMap.mulRight k (ribbonElement k G) :=
    linearMap_ext fun a b => by simp [ribbonElement_mul_single, single_mul_ribbonElement]
  exact congrArg (fun f => f x) key

/-- The antipode fixes the ribbon element. -/
theorem antipode_ribbonElement :
    HopfAlgebra.antipode k (ribbonElement k G) = ribbonElement k G := by
  change antipodeLinearMap k G (ribbonElement k G) = ribbonElement k G
  simp only [ribbonElement, map_sum, antipodeLinearMap_single, inv_inv]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp

/-- The `δ_g 1` are orthogonal idempotents. -/
theorem single_one_mul_single_one (g h : G) :
    single k g 1 * single k h 1 = if g = h then single k g 1 else 0 := by
  simp [single_mul_single]

/-- `R * R⁻¹ = 1`. -/
theorem rMatrix_mul_rMatrixInv : rMatrix k G * rMatrixInv k G = 1 := by
  simp only [rMatrix, rMatrixInv, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul,
    single_one_mul_single_one, ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ofGroup_mul_ofGroup, mul_inv_cancel, ofGroup_one]
  rw [← sum_tmul, ← one_eq_sum, Algebra.TensorProduct.one_def]

/-- `R⁻¹ * R = 1`. -/
theorem rMatrixInv_mul_rMatrix : rMatrixInv k G * rMatrix k G = 1 := by
  simp only [rMatrix, rMatrixInv, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul,
    single_one_mul_single_one, ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ofGroup_mul_ofGroup, inv_mul_cancel, ofGroup_one]
  rw [← sum_tmul, ← one_eq_sum, Algebra.TensorProduct.one_def]

/-- The universal R-matrix is invertible. -/
theorem isUnit_rMatrix : IsUnit (rMatrix k G) :=
  ⟨⟨_, _, rMatrix_mul_rMatrixInv, rMatrixInv_mul_rMatrix⟩, rfl⟩

/-- The comultiplication map sends a group element `g` to `g ⊗ g`. -/
theorem comulLinearMap_ofGroup (g : G) :
    comulLinearMap k G (ofGroup k g) = ofGroup k g ⊗ₜ ofGroup k g := by
  simp only [ofGroup, map_sum, comulLinearMap_single, sum_tmul, tmul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun a => by simp

/-- The group elements of `D(G)` are group-like. -/
theorem comul_ofGroup (g : G) :
    Coalgebra.comul (R := k) (ofGroup k g) = ofGroup k g ⊗ₜ ofGroup k g :=
  comulLinearMap_ofGroup g

/-- The comultiplication of the basis vector `δ_a b`. -/
theorem comul_single (a b : G) :
    Coalgebra.comul (R := k) (single k a b) = ∑ a₁ : G, single k a₁ b ⊗ₜ single k (a₁⁻¹ * a) b :=
  comulLinearMap_single a b

/-- The hexagon identity `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem comul_left_rMatrix :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (GroupDouble k G)) (AlgHom.id k _)
        (rMatrix k G) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k _)
        (rMatrix k G) *
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k _)
          (rMatrix k G) := by
  simp only [rMatrix, map_sum, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
    AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ofGroup_mul_ofGroup]
  simp only [comul_single, sum_tmul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun a => by simp

/-- The hexagon identity `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem comul_right_rMatrix :
    (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := GroupDouble k G)
        (C := GroupDouble k G)
      (D := GroupDouble k G)).symm
        (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k _) (rMatrix k G)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k _)
        (rMatrix k G) * Algebra.TensorProduct.includeLeft (S := k) (rMatrix k G) := by
  simp only [rMatrix, map_sum, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
    AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, single_one_mul_single_one, ite_tmul]
  simp [comul_ofGroup]

/-- The R-matrix intertwines the comultiplication and its opposite: `Δᵒᵖ(h) R = R Δ(h)`. -/
theorem comul_op_rMatrix (h : GroupDouble k G) :
    TensorProduct.comm k _ _ (Coalgebra.comul h) * rMatrix k G =
      rMatrix k G * Coalgebra.comul h := by
  have key : LinearMap.mulRight k (rMatrix k G) ∘ₗ
      (TensorProduct.comm k (GroupDouble k G) (GroupDouble k G)).toLinearMap ∘ₗ comulLinearMap k G =
        LinearMap.mulLeft k (rMatrix k G) ∘ₗ comulLinearMap k G := by
    refine linearMap_ext fun a b => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulLinearMap_single, map_sum, comm_tmul,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, rMatrix, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, single_mul_ofGroup, ofGroup_mul_single,
          single_mul_single, one_mul, mul_one,
      inv_one, ite_tmul]
    simp only [← conj_eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight a)) _ _ fun x => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
    congr 2 <;> group
  exact congrArg (fun f => f h) key

/-- The monodromy `R₂₁ R = ∑_{g,h} δ_{g h g⁻¹} g ⊗ δ_g h`. -/
theorem comm_rMatrix_mul_rMatrix : TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G =
    ∑ g : G, ∑ h : G, single k (g * h * g⁻¹) g ⊗ₜ single k g h := by
  simp only [rMatrix, map_sum, comm_tmul, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, ofGroup_mul_single, single_mul_ofGroup, mul_one, one_mul]
  exact Finset.sum_comm

/-- The comultiplication of the ribbon element times a tensor of two basis vectors. -/
theorem comul_ribbonElement_mul_single_tmul (p q r s : G) :
    Coalgebra.comul (R := k) (ribbonElement k G) * (single k p q ⊗ₜ single k r s) =
      single k (r⁻¹ * p * r) (r⁻¹ * p⁻¹ * q)
          ⊗ₜ single k (r⁻¹ * p⁻¹ * r * p * r) (r⁻¹ * p⁻¹ * s) := by
  simp only [ribbonElement, map_sum, comul_single, Finset.sum_mul,
      Algebra.TensorProduct.tmul_mul_tmul,
    single_mul_single, ite_tmul, tmul_ite]
  rw [Finset.sum_eq_single (p * r)]
  · rw [Finset.sum_eq_single (r⁻¹ * p * r)]
    · rw [if_pos (by group), if_pos (by group)]
      congr 2 <;> group
    · intro a₁ _ ha
      rw [if_neg fun h => ha (by
        calc a₁ = ((a₁⁻¹ * (p * r)) * (p * r)⁻¹)⁻¹ := by group
          _ = (((p * r)⁻¹ * r * (p * r)⁻¹⁻¹) * (p * r)⁻¹)⁻¹ := by rw [h]
          _ = r⁻¹ * p * r := by group)]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun a₁ _ => ?_
    split_ifs with hA hB
    · exfalso; subst hB
      apply hc
      calc c = p * (p⁻¹ * c) := by group
        _ = p * r := by
          congr 1
          calc p⁻¹ * c = c * ((c⁻¹ * p * c⁻¹⁻¹)⁻¹ * c) * c⁻¹ := by group
            _ = c * (c⁻¹ * r * c⁻¹⁻¹) * c⁻¹ := by rw [hA]
            _ = r := by group
    · rfl
    · rfl
  · simp

/-- `Δ(v) R₂₁ R = v ⊗ v`. -/
theorem comul_ribbonElement_mul :
    Coalgebra.comul (ribbonElement k G) * (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G) =
      ribbonElement k G ⊗ₜ ribbonElement k G := by
  rw [comm_rMatrix_mul_rMatrix]
  simp only [Finset.mul_sum, comul_ribbonElement_mul_single_tmul]
  conv_rhs => rw [ribbonElement, sum_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [tmul_sum]
  refine Fintype.sum_equiv ((Equiv.mulLeft h⁻¹).trans (Equiv.mulRight h)) _ _ fun g => ?_
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
  congr 2 <;> group

/-- `Δ(v) R₂₁ R (x ⊗ y) = v x ⊗ v y`. -/
theorem comul_ribbonElement_mul_tmul (x y : GroupDouble k G) :
    Coalgebra.comul (ribbonElement k G) *
        (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G) * (x ⊗ₜ y) =
      (ribbonElement k G * x) ⊗ₜ (ribbonElement k G * y) := by
  rw [comul_ribbonElement_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The inverse of the ribbon element times a basis vector: `v⁻¹ * δ_a b = δ_a (a b)`. -/
theorem ribbonElementInv_mul_single (a b : G) :
    ribbonElementInv k G * single k a b = single k a (a * b) := by
  rw [ribbonElementInv, Finset.sum_mul, Finset.sum_eq_single a]
  · rw [single_mul_single, if_pos (by group)]
  · intro g _ hg
    rw [single_mul_single, if_neg fun h => hg (by
      calc g = g⁻¹ * g * g := by group
        _ = g⁻¹ * (g * a * g⁻¹) * g := by rw [← h]
        _ = a := by group)]
  · simp

/-- `Δ(v⁻¹) = (v⁻¹ ⊗ v⁻¹) R₂₁ R`. -/
theorem comul_ribbonElementInv :
    Coalgebra.comul (R := k) (ribbonElementInv k G) =
      ribbonElementInv k G ⊗ₜ ribbonElementInv k G *
        (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G) := by
  rw [comm_rMatrix_mul_rMatrix]
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, ribbonElementInv_mul_single]
  simp only [ribbonElementInv, map_sum, comul_single]
  symm
  calc ∑ g : G, ∑ h : G, single k (g * h * g⁻¹) (g * h * g⁻¹ * g) ⊗ₜ single k g (g * h)
      = ∑ g : G, ∑ c : G, single k (c * g⁻¹) c ⊗ₜ[k] single k g c :=
        Finset.sum_congr rfl fun g _ => Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by
          simp only [Equiv.coe_mulLeft]
          congr 2; group
    _ = ∑ c : G, ∑ g : G, single k (c * g⁻¹) c ⊗ₜ[k] single k g c := Finset.sum_comm
    _ = ∑ c : G, ∑ a : G, single k a c ⊗ₜ[k] single k (a⁻¹ * c) c :=
        Finset.sum_congr rfl fun c _ =>
          Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft c)) _ _ fun g => by
            simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
            congr 2; group

/-- `Δ(v⁻¹) (x ⊗ y) = (v⁻¹ ⊗ v⁻¹) R₂₁ R (x ⊗ y)`. -/
theorem comul_ribbonElementInv_mul_tmul (x y : GroupDouble k G) :
    Coalgebra.comul (ribbonElementInv k G) * (x ⊗ₜ y) =
      ribbonElementInv k G ⊗ₜ ribbonElementInv k G *
        (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G) * (x ⊗ₜ y) := by
  rw [comul_ribbonElementInv]

/-- The antipode fixes the inverse of the ribbon element. -/
theorem antipode_ribbonElementInv :
    HopfAlgebra.antipode k (ribbonElementInv k G) = ribbonElementInv k G := by
  change antipodeLinearMap k G (ribbonElementInv k G) = ribbonElementInv k G
  simp only [ribbonElementInv, map_sum, antipodeLinearMap_single]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp

/-- The antipode inverts the group elements of `D(G)`. -/
theorem antipode_ofGroup (g : G) : antipode k (ofGroup k g) = ofGroup k g⁻¹ := by
  change antipodeLinearMap k G (ofGroup k g) = ofGroup k g⁻¹
  simp only [ofGroup, map_sum, antipodeLinearMap_single]
  exact Fintype.sum_equiv ((Equiv.inv G).trans ((Equiv.mulLeft g⁻¹).trans (Equiv.mulRight g)))
    _ _ fun a => rfl

/-- The antipode of `D(G)` is an involution. -/
theorem antipode_antipode (h : GroupDouble k G) : antipode k (antipode k h) = h := by
  have key : antipodeLinearMap k G ∘ₗ antipodeLinearMap k G = LinearMap.id :=
    linearMap_ext fun a b => by
      simp only [LinearMap.comp_apply, antipodeLinearMap_single, LinearMap.id_apply]
      congr 1 <;> group
  exact congrArg (fun f => f h) key

/-- The hexagon identity `(id ⊗ Δ)(R) = R₁₂ R₁₃`, the factors commuting in `D(G)`. -/
theorem comul_right_rMatrix_swap :
    (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := GroupDouble k G)
      (C := GroupDouble k G) (D := GroupDouble k G)).symm
        (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k _) (rMatrix k G)) =
      Algebra.TensorProduct.includeLeft (S := k) (rMatrix k G) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k _)
          (rMatrix k G) := by
  simp only [rMatrix, map_sum, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
    AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, single_one_mul_single_one, ite_tmul]
  simp [comul_ofGroup]

end HopfAlgebra.GroupDouble

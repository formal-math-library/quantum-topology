/-
The crossings of two entries to first order.
-/
import Canon.Lemmas.FockRosly.Kernel
import Canon.LinearAlgebraicGroup.LieAlgebra

/-!
# The crossings of two entries to first order

* `ClassicalData.IsFirstOrder D dr r`: the differentials `dr` and the braiding to first order.
* `endDeriv`: the derivatives of a matrix coefficient at the two ends of an edge.
* `exists_reorder_first_order`: the reordering operator to first order, evaluated at elements of
  the group, is the sum over its crossings of `r₂₁` on the derivatives at the two ends.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics LinearAlgebraicGroup

open Combinatorics.CiliatedGraph (crossingOp legCrossing EntrySpace)

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The differentials of the reductions and the tensor `r` of the braiding to first order: the
differential on a dual is minus the transpose, and modulo `X²` the braiding is the flip after
`1 + X r`. -/
structure ClassicalData.IsFirstOrder (D : ClassicalData Λ B α G)
    (dr : ∀ W, lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))
    (r : lieAlgebra G ⊗[ℂ] lieAlgebra G) : Prop where
  dual_diff : ∀ (W : HadicWeightRep Λ B α) (x : lieAlgebra G) (φ φ' : (dual W).M),
    D.π (dual W) φ' = dr (dual W) x (D.π (dual W) φ) → ∀ v v' : W.M,
      D.π W v' = dr W x (D.π W v) →
        constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ') v) =
          -constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ) v')
  braiding : ∀ (W W' : HadicWeightRep Λ B α) (v : W.M) (w : W'.M),
    ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
      (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
          (w ⊗ₜ[ℂ⟦X⟧] v + (X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M) ∧
        ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M),
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) z) =
            TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
              (D.formRed W φ ∘ₗ (dr W).flip (D.π W v))
              (D.formRed W' ψ ∘ₗ (dr W').flip (D.π W' w))) r

variable (D : ClassicalData Λ B α G) (dr : ∀ W, lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))

/-- The derivative of the coefficient of `φ` and `v` at an end of an edge: `U x` at the source,
for `false`, and `-x U` at the target, for `true`. -/
def endDeriv (b : Bool) (g : G) {W : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    lieAlgebra G →ₗ[ℂ] ℂ :=
  D.formRed W φ ∘ₗ
    if b then -(dr W).flip (D.R W g (D.π W v)) else D.R W g ∘ₗ (dr W).flip (D.π W v)

/-- The two derivatives multiplied. -/
def pairDeriv (a b : Bool) (g h : G) {W W' : HadicWeightRep Λ B α}
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    lieAlgebra G ⊗[ℂ] lieAlgebra G →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (endDeriv D dr a g φ v) (endDeriv D dr b h ψ w))

/-- The value of a product of two entries at two elements of the group. -/
def pairVal (g h : G) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  TensorProduct.lift ((LinearMap.mul ℂ⟦X⟧ ℂ⟦X⟧).compl₁₂
    (TensorProduct.lift (pairValue ℂ⟦X⟧ (D.lift g W)))
    (TensorProduct.lift (pairValue ℂ⟦X⟧ (D.lift h W'))))

/-- The form on a leg whose value is that of the entry. -/
theorem formRed_end_src (g : G) {W : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (x : lieAlgebra G) :
    D.formRed W (φ ∘ₗ D.lift g W) (dr W x (D.π W v)) = endDeriv D dr false g φ v x := by
  obtain ⟨v', hv'⟩ := D.π_surjective W (dr W x (D.π W v))
  simp only [endDeriv, Bool.false_eq_true, if_false, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [← hv', D.formRed_π, ← D.π_lift, D.formRed_π]
  rfl

variable {D dr} {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}

/-- The form on a target leg whose value is that of the entry. -/
theorem formRed_end_tgt (hD : D.IsFirstOrder dr r) (g : G) {W : HadicWeightRep Λ B α}
    (φ : (dual W).M) (v : W.M) (x : lieAlgebra G) :
    D.formRed (dual W) (Module.Dual.eval ℂ⟦X⟧ W.M (D.lift g W v))
        (dr (dual W) x (D.π (dual W) φ)) =
      endDeriv D dr true g (show Module.Dual ℂ⟦X⟧ W.M from φ) v x := by
  obtain ⟨φ', hφ'⟩ := D.π_surjective (dual W) (dr (dual W) x (D.π (dual W) φ))
  obtain ⟨v', hv'⟩ := D.π_surjective W (dr W x (D.π W (D.lift g W v)))
  simp only [endDeriv, if_true, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.flip_apply,
    map_neg]
  rw [← D.π_lift, ← hv']
  exact ((congrArg _ hφ'.symm).trans (D.formRed_π (dual W) _ φ')).trans
    ((hD.dual_diff W x φ φ' hφ' _ v' hv').trans
      (congrArg Neg.neg (D.formRed_π W (show Module.Dual ℂ⟦X⟧ W.M from φ) v').symm))

/-- A crossing to first order, read by two forms. -/
theorem exists_crossingOp_first_order (hD : D.IsFirstOrder dr r) (Y U : HadicWeightRep Λ B α)
    (m : U.M) (y : Y.M) :
    ∃ ζ : U.M ⊗[ℂ⟦X⟧] Y.M, crossingOp Y U (m ⊗ₜ[ℂ⟦X⟧] y) = m ⊗ₜ[ℂ⟦X⟧] y + (X : ℂ⟦X⟧) • ζ ∧
      ∀ (χ : Module.Dual ℂ⟦X⟧ U.M) (ω : Module.Dual ℂ⟦X⟧ Y.M),
        constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ U.M Y.M (χ ⊗ₜ[ℂ⟦X⟧] ω) ζ) =
          TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
              (D.formRed U χ ∘ₗ (dr U).flip (D.π U m))
              (D.formRed Y ω ∘ₗ (dr Y).flip (D.π Y y)))
            (TensorProduct.comm ℂ _ _ r) := by
  obtain ⟨ζ, h1, h2⟩ := hD.braiding Y U y m
  refine ⟨ζ, h1, fun χ ω => (h2 ω χ).trans ?_⟩
  clear h1 h2 hD
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- One crossing of two entries, inserted from the two legs that cross. -/
theorem exists_insert_first_order (hD : D.IsFirstOrder dr r) {Y U : HadicWeightRep Λ B α}
    {W W' : HadicWeightRep Λ B α} (g h : G)
    (ins : U.M ⊗[ℂ⟦X⟧] Y.M →ₗ[ℂ⟦X⟧] EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W')
    (m : U.M) (y : Y.M) (χ : Module.Dual ℂ⟦X⟧ U.M) (ω : Module.Dual ℂ⟦X⟧ Y.M)
    (hins : ∀ m' y', pairVal D g h W W' (ins (m' ⊗ₜ[ℂ⟦X⟧] y')) = χ m' * ω y') :
    ∃ ρ, ins (crossingOp Y U (m ⊗ₜ[ℂ⟦X⟧] y)) = ins (m ⊗ₜ[ℂ⟦X⟧] y) + (X : ℂ⟦X⟧) • ρ ∧
      constantCoeff (pairVal D g h W W' ρ) =
        TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
            (D.formRed U χ ∘ₗ (dr U).flip (D.π U m))
            (D.formRed Y ω ∘ₗ (dr Y).flip (D.π Y y)))
          (TensorProduct.comm ℂ _ _ r) := by
  obtain ⟨ζ, h1, h2⟩ := exists_crossingOp_first_order hD Y U m y
  refine ⟨ins ζ, by rw [h1, map_add, map_smul], ?_⟩
  have e : pairVal D g h W W' ∘ₗ ins =
      TensorProduct.dualDistrib ℂ⟦X⟧ U.M Y.M (χ ⊗ₜ[ℂ⟦X⟧] ω) :=
    TensorProduct.ext' fun m' y' => hins m' y'
  rw [← LinearMap.comp_apply (pairVal D g h W W') ins, e, h2]

/-- A crossing of two entries to first order. -/
theorem exists_legCrossing_first_order (hD : D.IsFirstOrder dr r) (g h : G)
    {W W' : HadicWeightRep Λ B α} (a b : Bool) (φ : (dual W).M) (v : W.M)
    (ψ : (dual W').M) (w : W'.M) :
    ∃ ρ, legCrossing W W' a b ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
        (φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w) + (X : ℂ⟦X⟧) • ρ ∧
      constantCoeff (pairVal D g h W W' ρ) =
        pairDeriv D dr a b g h φ v ψ w (TensorProduct.comm ℂ _ _ r) := by
  cases a <;> cases b
  · obtain ⟨ρ, h1, h2⟩ := exists_insert_first_order hD (Y := W') (U := W) g h
      ((TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ ((dual W).M ⊗[ℂ⟦X⟧] (dual W').M) (W.M ⊗[ℂ⟦X⟧] W'.M)
          (φ ⊗ₜ[ℂ⟦X⟧] ψ)) v w (φ ∘ₗ D.lift g W) (ψ ∘ₗ D.lift h W') fun m y => rfl
    refine ⟨ρ, h1, h2.trans (LinearMap.congr_fun (TensorProduct.ext' fun p q => ?_) _)⟩
    exact congrArg₂ (· * ·) (formRed_end_src D dr g φ v p) (formRed_end_src D dr h ψ w q)
  · obtain ⟨ρ, h1, h2⟩ := exists_insert_first_order hD (Y := dual W') (U := W) g h
      ((TensorProduct.congr (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M)
        (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W')) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] (dual W').M) ((dual W).M ⊗[ℂ⟦X⟧] W'.M)).flip
          (φ ⊗ₜ[ℂ⟦X⟧] w)) v ψ (φ ∘ₗ D.lift g W)
        (Module.Dual.eval ℂ⟦X⟧ W'.M (D.lift h W' w)) fun m y => rfl
    refine ⟨ρ, h1, h2.trans (LinearMap.congr_fun (TensorProduct.ext' fun p q => ?_) _)⟩
    exact congrArg₂ (· * ·) (formRed_end_src D dr g φ v p) (formRed_end_tgt hD h ψ w q)
  · obtain ⟨ρ, h1, h2⟩ := exists_insert_first_order hD (Y := W') (U := dual W) g h
      ((TensorProduct.congr (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W))
        (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M) ≪≫ₗ
          TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ ((dual W).M ⊗[ℂ⟦X⟧] W'.M) (W.M ⊗[ℂ⟦X⟧] (dual W').M)).flip
          (v ⊗ₜ[ℂ⟦X⟧] ψ)) φ w (Module.Dual.eval ℂ⟦X⟧ W.M (D.lift g W v))
        (ψ ∘ₗ D.lift h W') fun m y => rfl
    refine ⟨ρ, h1, h2.trans (LinearMap.congr_fun (TensorProduct.ext' fun p q => ?_) _)⟩
    exact congrArg₂ (· * ·) (formRed_end_tgt hD g φ v p) (formRed_end_src D dr h ψ w q)
  · obtain ⟨ρ, h1, h2⟩ := exists_insert_first_order hD (Y := dual W') (U := dual W) g h
      ((TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ ((dual W).M ⊗[ℂ⟦X⟧] (dual W').M) (W.M ⊗[ℂ⟦X⟧] W'.M)).flip
          (v ⊗ₜ[ℂ⟦X⟧] w)) φ ψ (Module.Dual.eval ℂ⟦X⟧ W.M (D.lift g W v))
        (Module.Dual.eval ℂ⟦X⟧ W'.M (D.lift h W' w)) fun m y => rfl
    refine ⟨ρ, h1, h2.trans (LinearMap.congr_fun (TensorProduct.ext' fun p q => ?_) _)⟩
    exact congrArg₂ (· * ·) (formRed_end_tgt hD g φ v p) (formRed_end_tgt hD h ψ w q)

variable {V H : Type} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

/-- The reordering of two entries to first order. -/
theorem exists_reorder_first_order (hD : D.IsFirstOrder dr r) (e f : H) (g h : G)
    {W W' : HadicWeightRep Λ B α} (φ : (dual W).M) (v : W.M)
    (ψ : (dual W').M) (w : W'.M) :
    ∃ ρ, Γ.reorder e f W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
        (φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w) + (X : ℂ⟦X⟧) • ρ ∧
      constantCoeff (pairVal D g h W W' ρ) =
        ((Γ.crossingList e f).map fun p =>
          pairDeriv D dr p.1 p.2 g h φ v ψ w (TensorProduct.comm ℂ _ _ r)).sum := by
  unfold CiliatedGraph.reorder
  generalize Γ.crossingList e f = l
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨ρ, hρ, hval⟩ := ih
    obtain ⟨ρ₁, hρ₁, hval₁⟩ := exists_legCrossing_first_order hD g h p.1 p.2 φ v ψ w
    let A : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :=
      (l.map fun q => legCrossing W W' q.1 q.2).reverse.prod
    refine ⟨ρ + A ρ₁, ?_, ?_⟩
    · simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Module.End.mul_apply]
      change A (legCrossing W W' p.1 p.2 _) = _
      rw [hρ₁, map_add, map_smul, show A _ = _ from hρ, smul_add, add_assoc]
    · have hA : IsFlat A := by
        have hflat := flatCrossings D
        have : ∀ l' : List (Bool × Bool),
            IsFlat (M := EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W')
              ((l'.map fun q => legCrossing W W' q.1 q.2).reverse.prod) := fun l' => by
          induction l' with
          | nil => exact IsFlat.id
          | cons q l' ih =>
            simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
            exact ih.mul (isFlat_legCrossing hflat W W' q.1 q.2)
        exact this l
      obtain ⟨u, hu⟩ := hA ρ₁
      rw [map_add, map_add, hu, map_add, map_smul, map_add, smul_eq_mul, map_mul, constantCoeff_X,
        zero_mul, add_zero, hval, hval₁, List.map_cons, List.sum_cons, add_comm]

end FockRoslyModel

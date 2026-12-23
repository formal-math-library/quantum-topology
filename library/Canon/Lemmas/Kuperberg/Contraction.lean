import Canon.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.CircleProduct
import Canon.Lemmas.Kuperberg.BasisContraction

open WithConv Module

namespace Kuperberg

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Evaluating at a vector is a linear form on the convolution algebra of linear forms. -/
theorem isLinearMap_evalConv (v : H) :
    IsLinearMap k (fun F : WithConv (H →ₗ[k] k) => F v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The multilinear form of the lower circles. -/
noncomputable def lowerForm (lower : List (H × List X))
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1) :
    MultilinearMap k (fun _ : X => Dual k H) k :=
  circleForm (fun (v : H) (F : WithConv (H →ₗ[k] k)) => F v) isLinearMap_evalConv lower hl
    (fun _ => (WithConv.linearEquiv k (H →ₗ[k] k)).symm.toLinearMap)

/-- The multilinear form of the upper circles. -/
noncomputable def upperForm (upper : List ((H →ₗ[k] k) × List X))
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) (f : X → H →ₗ[k] H) :
    MultilinearMap k (fun _ : X => H) k :=
  circleForm (fun (φ : H →ₗ[k] k) (h : H) => φ h) (fun φ => φ.isLinear) upper hu f

/-- The contraction of a decorated code in which every crossing occurs exactly once on the lower and
once on the upper circles is the basis contraction of two multilinear forms. -/
theorem contraction_eq_basisContraction (b : Basis ι k H) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    contraction b lower upper f = basisContraction b (lowerForm lower hl) (upperForm upper hu f) :=
  rfl

/-- The contraction of a valid decorated code does not depend on the basis. -/
theorem contraction_eq_of_basis [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b : Basis ι k H) (b' : Basis ι' k H) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    contraction b lower upper f = contraction b' lower upper f := by
  rw [contraction_eq_basisContraction b lower upper f hl hu,
    contraction_eq_basisContraction b' lower upper f hl hu]
  exact basisContraction_eq_of_basis b b' _ _

section pairing

variable {H' : Type*} [Semiring H'] [HopfAlgebra k H']

/-- In a Hopf pairing, the product of evaluation forms at `a₁, …, aₙ` on `H'` is the evaluation at
the product. -/
theorem prod_evalPairing (e : H' →ₗ[k] (H →ₗ[k] k))
    (hcomul : ∀ a a' : H,
      toConv (LinearMap.applyₗ a ∘ₗ e) * toConv (LinearMap.applyₗ a' ∘ₗ e) =
        toConv (LinearMap.applyₗ (a * a') ∘ₗ e))
    (hcounit : toConv (LinearMap.applyₗ (1 : H) ∘ₗ e) = 1) (l : List H) :
    (l.map fun a => toConv (LinearMap.applyₗ a ∘ₗ e)).prod =
      toConv (LinearMap.applyₗ l.prod ∘ₗ e) := by
  induction l with
  | nil => simpa using hcounit.symm
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, hcomul, List.prod_cons]

/-- In a Hopf pairing, the pairing of a product in `H'` is the convolution product of the
pairings. -/
theorem prod_pairing (e : H' →ₗ[k] (H →ₗ[k] k))
    (hmul : ∀ f g : H', toConv (e (f * g)) = toConv (e f) * toConv (e g))
    (hone : toConv (e 1) = 1) (l : List H') :
    toConv (e l.prod) = (l.map fun f => toConv (e f)).prod := by
  induction l with
  | nil => simpa using hone
  | cons a l ih => rw [List.prod_cons, hmul, ih, List.map_cons, List.prod_cons]

/-- **Duality for contractions.** Let `e` identify a Hopf algebra `H'` with the linear dual of `H`
so that the product of `H'` is convolution of forms and the product of `H` is convolution of
evaluation forms on `H'`. Then the contraction over `H'` with the roles of lower and upper circles
exchanged and the transposed endomorphisms equals the contraction over `H`. -/
theorem contraction_dual [DecidableEq ι] (b : Basis ι k H)
    (e : H' ≃ₗ[k] (H →ₗ[k] k))
    (hmul : ∀ f g : H', toConv (e (f * g)) = toConv (e f) * toConv (e g))
    (hone : toConv (e 1) = 1)
    (hcomul : ∀ a a' : H, toConv (LinearMap.applyₗ a ∘ₗ e.toLinearMap) *
      toConv (LinearMap.applyₗ a' ∘ₗ e.toLinearMap) =
        toConv (LinearMap.applyₗ (a * a') ∘ₗ e.toLinearMap))
    (hcounit : toConv (LinearMap.applyₗ (1 : H) ∘ₗ e.toLinearMap) = 1)
    (lower : List (H × List X)) (upper : List ((H →ₗ[k] k) × List X))
    (f : X → H →ₗ[k] H) (f' : X → H' →ₗ[k] H')
    (hf : ∀ x h', e (f' x h') = e h' ∘ₗ f x)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    contraction (b.dualBasis.map e.symm) (upper.map fun c => (e.symm c.1, c.2))
        (lower.map fun c => (LinearMap.applyₗ c.1 ∘ₗ e.toLinearMap, c.2)) f' =
      contraction b lower upper f := by
  have hcoord : ∀ i, (b.dualBasis.map e.symm).coord i =
      LinearMap.applyₗ (b i) ∘ₗ e.toLinearMap := by
    intro i
    ext h'
    simp [Basis.dualBasis_repr]
  rw [contraction_eq_basisContraction b lower upper f hl hu]
  have key := basisContraction_comp b (lowerForm lower hl)
    (upperForm upper hu fun _ => LinearMap.id) f
  have : basisContraction b (⇑(lowerForm lower hl)) (⇑(upperForm upper hu f)) =
      basisContraction b (⇑(lowerForm lower hl))
        (fun h => upperForm upper hu (fun _ => LinearMap.id) fun x => f x (h x)) := rfl
  rw [this, ← key]
  unfold contraction basisContraction
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  congr 1
  · -- the lower circles of `H`
    simp only [circleWeight, lowerForm, circleForm_apply, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.applyₗ_apply_apply]
    have := prod_pairing e.toLinearMap hmul hone
      (c.2.map fun x => f' x ((b.dualBasis.map e.symm) (a x)))
    simp only [LinearEquiv.coe_coe, List.map_map] at this
    have h2 : (c.2.map ((fun f => toConv (e f)) ∘ fun x => f' x ((b.dualBasis.map e.symm) (a x)))) =
        c.2.map fun x => (WithConv.linearEquiv k (H →ₗ[k] k)).symm (b.coord (a x) ∘ₗ f x) := by
      apply List.map_congr_left
      intro x _
      simp [hf]
    rw [h2] at this
    rw [← this]
  · -- the upper circles of `H`
    simp only [circleWeight, upperForm, circleForm_apply, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, hcoord, LinearMap.id_apply]
    have := prod_evalPairing e.toLinearMap hcomul hcounit (c.2.map fun x => b (a x))
    simp only [List.map_map] at this
    have h2 : (c.2.map
        ((fun a => toConv (LinearMap.applyₗ a ∘ₗ e.toLinearMap)) ∘ fun x => b (a x))) =
        c.2.map fun x => toConv (LinearMap.applyₗ (b (a x)) ∘ₗ e.toLinearMap) := rfl
    rw [h2] at this
    rw [this]
    simp

end pairing

end Kuperberg

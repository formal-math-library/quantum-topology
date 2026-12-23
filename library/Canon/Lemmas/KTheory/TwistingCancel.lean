/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.VirtualBundle
import Canon.Lemmas.KTheory.AlgebraBundleTotal
import Canon.Lemmas.Superalgebra.CliffordTwoSided

/-!
# The twisting of a virtual bundle and its negative

The twistings of a virtual bundle `V` and of `-V` cancel: the algebras of `τ_{V - V}` act on those
of `τ_V` from both sides, and `τ_{V - V}` is the bundle of endomorphisms of the vector bundle that
underlies `τ_V`.

## Main results

* `Bundle.VirtualBundle.twistingTrivializationSubSelf`: this trivialisation.
-/

noncomputable section

open TensorProduct KTheory

namespace KTheory.LinearAtlas

variable {X : Type} [TopologicalSpace X]

/-- The form on a Whitney sum is the sum of the forms. -/
theorem fiberForm_sum_apply {P N : X → Type} [∀ x, AddCommGroup (P x)] [∀ x, Module ℝ (P x)]
    [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)] {A : LinearAtlas P} {B : LinearAtlas N}
    (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (x : X) (v : P x) (w : N x) :
    (A.sum B).fiberForm x (v, w) = A.fiberForm x v + B.fiberForm x w := by
  obtain ⟨c, hc⟩ := A.exists_mem_dom x
  obtain ⟨d, hd⟩ := B.exists_mem_dom x
  obtain ⟨u, rfl⟩ := (A.frame c x hc).surjective v
  obtain ⟨t, rfl⟩ := (B.frame d x hd).surjective w
  let p : (A.sum B).Chart := (c, d)
  have hp : x ∈ (A.sum B).dom p := ⟨hc, hd⟩
  let z : Fin ((A.sum B).rank p) → ℝ := Fin.append u t
  have hz : (A.sum B).frame p x hp z = (A.frame c x hc u, B.frame d x hd t) :=
    Prod.ext (congrArg (A.frame c x hc) (funext fun i => Fin.append_left u t i))
      (congrArg (B.frame d x hd) (funext fun i => Fin.append_right u t i))
  rw [← hz, (hA.sum hB).fiberForm_frame, hA.fiberForm_frame, hB.fiberForm_frame,
    LinearAtlas.sumSquares_apply, LinearAtlas.sumSquares_apply, LinearAtlas.sumSquares_apply]
  exact (Fin.sum_univ_add fun i : Fin (A.rank c + B.rank d) => z i ^ 2).trans
    (congrArg₂ _ (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Fin.append_left u t i))
      (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Fin.append_right u t i)))

end KTheory.LinearAtlas

namespace Bundle.VirtualBundle

open CliffordAlgebra in
/-- A family of actions on a Clifford algebra is continuous if the vectors act continuously. -/
theorem continuous_action {T : Type} [TopologicalSpace T] {p n p' n' : ℕ}
    (α : T → CliffordAlgebra ((LinearAtlas.modelForm p n).baseChange ℂ) →ₐ[ℂ]
      Module.End ℂ (CliffordAlgebra ((LinearAtlas.modelForm p' n').baseChange ℂ)))
    (h : ∀ v w (f : CliffordAlgebra ((LinearAtlas.modelForm p' n').baseChange ℂ) →ₗ[ℂ] ℂ),
      Continuous fun t => f (α t (ι _ (1 ⊗ₜ v)) w))
    (a : CliffordAlgebra ((LinearAtlas.modelForm p n).baseChange ℂ))
    (w : CliffordAlgebra ((LinearAtlas.modelForm p' n').baseChange ℂ))
    (f : CliffordAlgebra ((LinearAtlas.modelForm p' n').baseChange ℂ) →ₗ[ℂ] ℂ) :
    Continuous fun t => f (α t a w) := by
  induction a using CliffordAlgebra.induction generalizing w f with
  | algebraMap r => simpa using continuous_const
  | ι x =>
    induction x using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul z v =>
      have e : z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [e, map_smul, LinearMap.smul_apply]
      exact (h v w f).const_smul z
    | add x y hx hy => exact (hx.add hy).congr fun t => by simp
  | mul x y hx hy =>
    have := LinearAtlas.finite_complexClifford_modelForm p' n'
    let b := Module.finBasis ℂ (CliffordAlgebra ((LinearAtlas.modelForm p' n').baseChange ℂ))
    have e : ∀ t, f (α t (x * y) w) = ∑ i, b.coord i (α t y w) * f (α t x (b i)) := fun t => by
      rw [map_mul, Module.End.mul_apply]
      conv_lhs => rw [← b.sum_repr (α t y w), map_sum, map_sum]
      simp
    simp only [e]
    exact continuous_finsetSum _ fun i _ => (hy w _).mul (hx _ f)
  | add x y hx hy => exact ((hx w f).add (hy w f)).congr fun t => by simp

variable {X : Type} [TopologicalSpace X] (V : VirtualBundle X) (hV : V.IsEuclidean)

/-- The vectors of `V - V` that act from the left: those of `V₊` and of the first `V₋`. -/
def leftVector (x : X) : ((V.plus x × V.minus x) × (V.minus x × V.plus x)) →ₗ[ℝ]
    (V.plus x × V.minus x) :=
  (LinearMap.fst ℝ _ _).prodMap (LinearMap.fst ℝ _ _)

/-- The vectors of `V - V` that act from the right. -/
def rightVector (x : X) : ((V.plus x × V.minus x) × (V.minus x × V.plus x)) →ₗ[ℝ]
    (V.plus x × V.minus x) :=
  ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)).prod
    ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _))

include hV in
/-- The form of `V - V` is the difference of the pullbacks of that of `V`. -/
theorem virtualForm_sub_self (x : X)
    (v : ℂ ⊗[ℝ] ((V.plus x × V.minus x) × (V.minus x × V.plus x))) :
    (LinearAtlas.virtualForm (V.add V.negate).plusAtlas (V.add V.negate).minusAtlas x).baseChange ℂ
        v =
      (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ
          ((V.leftVector x).baseChange ℂ v) -
        (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ
          ((V.rightVector x).baseChange ℂ v) := by
  let Q := (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ
  have key : (LinearAtlas.virtualForm (V.add V.negate).plusAtlas (V.add V.negate).minusAtlas
      x).baseChange ℂ = Q.comp ((V.leftVector x).baseChange ℂ) -
        Q.comp ((V.rightVector x).baseChange ℂ) := by
    refine baseChange_ext fun w => ?_
    let a : V.plus x := w.1.1
    let b : V.minus x := w.1.2
    let c : V.minus x := w.2.1
    let d : V.plus x := w.2.2
    have h := LinearAtlas.fiberForm_sum_apply hV.plus hV.minus x a b
    have h' := LinearAtlas.fiberForm_sum_apply hV.minus hV.plus x c d
    refine (QuadraticForm.baseChange_tmul _ _ _).trans ?_
    refine (congrArg (· • ((1 : ℂ) * 1)) (congrArg₂ (· + ·) h (congrArg Neg.neg h'))).trans ?_
    change _ = Q (1 ⊗ₜ (a, c)) - Q (1 ⊗ₜ (d, b))
    simp only [Q, QuadraticForm.baseChange_tmul, LinearAtlas.virtualForm, QuadraticMap.prod_apply,
      neg_apply]
    rw [← sub_smul]
    congr 1
    ring
  exact DFunLike.congr_fun key v

instance (x : X) : Module.Finite ℝ (V.plus x) :=
  Module.Finite.equiv (V.plusAtlas.frame _ x (V.plusAtlas.mem_dom_chartAt x))

instance (x : X) : Module.Finite ℝ (V.minus x) :=
  Module.Finite.equiv (V.minusAtlas.frame _ x (V.minusAtlas.mem_dom_chartAt x))

/-- The dimension of the algebras of the twisting. -/
theorem finrank_fiber_eq_two_pow (x : X) :
    Module.finrank ℂ ((V.DonovanKaroubi hV).fiber x).carrier =
      2 ^ (Module.finrank ℝ (V.plus x) + Module.finrank ℝ (V.minus x)) := by
  let Q := (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ
  have _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  let b := Module.finBasis ℂ (ℂ ⊗[ℝ] (V.plus x × V.minus x))
  refine (CliffordAlgebra.equivExterior Q).finrank_eq.trans ?_
  rw [Module.finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset, Fintype.card_fin,
    Module.finrank_baseChange, Module.finrank_prod]

/-- The action of the algebra of `τ_{V - V}` over a point on that of `τ_V`. -/
def cancelHom (x : X) : (((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).fiber x).carrier →ₐ[ℂ]
    Module.End ℂ ((V.DonovanKaroubi hV).fiber x).carrier :=
  CliffordAlgebra.twoSided (V.virtualForm_sub_self hV x)

/-- A vector of `V - V` acts by its parts in `V₊` and the first `V₋` from the left and by the other
two from the right. -/
theorem cancelHom_ι (x : X) (m : (V.plus x × V.minus x) × (V.minus x × V.plus x))
    (w : CliffordAlgebra ((LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ)) :
    V.cancelHom hV x (CliffordAlgebra.ι ((LinearAtlas.virtualForm (V.add V.negate).plusAtlas
        (V.add V.negate).minusAtlas x).baseChange ℂ) (1 ⊗ₜ m)) w =
      CliffordAlgebra.ι _ (1 ⊗ₜ (m.1.1, m.2.1)) * w +
        CliffordAlgebra.involute w * CliffordAlgebra.ι _ (1 ⊗ₜ (m.2.2, m.1.2)) :=
  CliffordAlgebra.twoSided_ι (V.virtualForm_sub_self hV x) _ _

theorem bijective_cancelHom (x : X) : Function.Bijective (V.cancelHom hV x) := by
  have hf (W : VirtualBundle X) (hW : W.IsEuclidean) :
      Module.Finite ℂ ((W.DonovanKaroubi hW).fiber x).carrier :=
    Module.finite_of_finrank_pos (by rw [W.finrank_fiber_eq_two_pow hW x]; positivity)
  have := hf V hV
  have := hf _ (hV.add hV.negate)
  have : Nontrivial ((V.DonovanKaroubi hV).fiber x).carrier :=
    Module.nontrivial_of_finrank_pos (R := ℂ)
      (by rw [V.finrank_fiber_eq_two_pow hV x]; positivity)
  have hi : Function.Injective (V.cancelHom hV x) :=
    CliffordAlgebra.injective_twoSided two_ne_zero _
      (LinearAtlas.isCentralSimple_cliffordTwisting (hV.add hV.negate).plus
        (hV.add hV.negate).minus x)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (V.cancelHom hV x).toLinearMap) ?_).1 hi⟩
  rw [(V.add V.negate).finrank_fiber_eq_two_pow (hV.add hV.negate) x, Module.finrank_linearMap,
    V.finrank_fiber_eq_two_pow hV x, ← pow_add]
  refine congrArg (2 ^ ·) ?_
  change Module.finrank ℝ (V.plus x × V.minus x) + Module.finrank ℝ (V.minus x × V.plus x) = _
  rw [Module.finrank_prod, Module.finrank_prod]
  ring

/-- The inverse trivialisations take vectors to vectors. -/
theorem triv_symm_ι (c : (V.DonovanKaroubi hV).Chart) (x : X)
    (hx : x ∈ (V.DonovanKaroubi hV).dom c)
    (v : (Fin (V.plusAtlas.rank c.1) → ℝ) × (Fin (V.minusAtlas.rank c.2) → ℝ)) :
    ((V.DonovanKaroubi hV).triv c x hx).symm (CliffordAlgebra.ι _ (1 ⊗ₜ v)) =
      CliffordAlgebra.ι ((LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ)
        (1 ⊗ₜ (V.plusAtlas.frame c.1 x hx.1 v.1, V.minusAtlas.frame c.2 x hx.2 v.2)) :=
  CliffordAlgebra.map_apply_ι _ _

/-- The trivialisations preserve the grade involution. -/
theorem triv_involute (c : (V.DonovanKaroubi hV).Chart) (x : X)
    (hx : x ∈ (V.DonovanKaroubi hV).dom c)
    (a : CliffordAlgebra ((LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ)) :
    (V.DonovanKaroubi hV).triv c x hx (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (Q := (LinearAtlas.modelForm _ _).baseChange ℂ)
        ((V.DonovanKaroubi hV).triv c x hx a) :=
  CliffordAlgebra.map_involute _ a

/-- In the trivialisations of the two twistings the action is continuous. -/
theorem continuous_cancelHom (C : ((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).Chart)
    (c : (V.DonovanKaroubi hV).Chart)
    (a : (((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).model C).carrier)
    (w : ((V.DonovanKaroubi hV).model c).carrier)
    (f : ((V.DonovanKaroubi hV).model c).carrier →ₗ[ℂ] ℂ) :
    Continuous fun s : ↥(((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).dom C ∩
        (V.DonovanKaroubi hV).dom c) =>
      f ((V.DonovanKaroubi hV).triv c s s.2.2 (V.cancelHom hV s
        ((((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).triv C s s.2.1).symm a)
        (((V.DonovanKaroubi hV).triv c s s.2.2).symm w))) := by
  let α (s : ↥(((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).dom C ∩
      (V.DonovanKaroubi hV).dom c)) :=
    (((V.DonovanKaroubi hV).triv c s s.2.2).toLinearEquiv.conjAlgEquiv ℂ).toAlgHom.comp
      ((V.cancelHom hV s).comp
        (((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).triv C s s.2.1).symm.toAlgHom)
  refine continuous_action α (fun v w f => ?_) a w f
  let p (s : ↥(((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).dom C ∩
      (V.DonovanKaroubi hV).dom c)) :=
    ((V.plusAtlas.frame c.1 s s.2.2.1).symm
      (V.plusAtlas.frame C.1.1 s s.2.1.1.1 fun i => v.1 (i.castAdd _)),
    (V.minusAtlas.frame c.2 s s.2.2.2).symm
      (V.minusAtlas.frame C.2.1 s s.2.1.2.1 fun i => v.2 (i.castAdd _)))
  let r (s : ↥(((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).dom C ∩
      (V.DonovanKaroubi hV).dom c)) :=
    ((V.plusAtlas.frame c.1 s s.2.2.1).symm
      (V.plusAtlas.frame C.2.2 s s.2.1.2.2 fun i => v.2 (i.natAdd _)),
    (V.minusAtlas.frame c.2 s s.2.2.2).symm
      (V.minusAtlas.frame C.1.2 s s.2.1.1.2 fun i => v.1 (i.natAdd _)))
  have key : ∀ s, α s (CliffordAlgebra.ι _ (1 ⊗ₜ v)) w =
      CliffordAlgebra.ι ((LinearAtlas.modelForm _ _).baseChange ℂ) (1 ⊗ₜ p s) * w +
        CliffordAlgebra.involute w *
          CliffordAlgebra.ι ((LinearAtlas.modelForm _ _).baseChange ℂ) (1 ⊗ₜ r s) := fun s => by
    change (V.DonovanKaroubi hV).triv c s s.2.2 (V.cancelHom hV s
      ((((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).triv C s s.2.1).symm
        (CliffordAlgebra.ι _ (1 ⊗ₜ v))) (((V.DonovanKaroubi hV).triv c s s.2.2).symm w)) = _
    rw [triv_symm_ι]
    refine (congrArg _ (V.cancelHom_ι hV s _ _)).trans
      ((CliffordAlgebra.map_ι_mul_add _ _ _ _).trans ?_)
    exact congrArg (fun u => CliffordAlgebra.ι ((LinearAtlas.modelForm _ _).baseChange ℂ)
      (1 ⊗ₜ p s) * u + CliffordAlgebra.involute u *
        CliffordAlgebra.ι ((LinearAtlas.modelForm _ _).baseChange ℂ) (1 ⊗ₜ r s))
      (((V.DonovanKaroubi hV).triv c s s.2.2).apply_symm_apply w)
  have hp : Continuous p :=
    ((V.plusAtlas.continuous_transition C.1.1 c.1 fun i => v.1 (i.castAdd _)).comp
      (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.1.1, s.2.2.1⟩)).prodMk
    ((V.minusAtlas.continuous_transition C.2.1 c.2 fun i => v.2 (i.castAdd _)).comp
      (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.2.1, s.2.2.2⟩))
  have hr : Continuous r :=
    ((V.plusAtlas.continuous_transition C.2.2 c.1 fun i => v.2 (i.natAdd _)).comp
      (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.2.2, s.2.2.1⟩)).prodMk
    ((V.minusAtlas.continuous_transition C.1.2 c.2 fun i => v.1 (i.natAdd _)).comp
      (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.1.2, s.2.2.2⟩))
  let ℓ : (Fin (V.plusAtlas.rank c.1) → ℝ) × (Fin (V.minusAtlas.rank c.2) → ℝ) →ₗ[ℝ]
      CliffordAlgebra ((LinearAtlas.modelForm (V.plusAtlas.rank c.1)
        (V.minusAtlas.rank c.2)).baseChange ℂ) :=
    ((CliffordAlgebra.ι ((LinearAtlas.modelForm (V.plusAtlas.rank c.1)
      (V.minusAtlas.rank c.2)).baseChange ℂ)).restrictScalars ℝ).comp
        (TensorProduct.mk ℝ ℂ _ 1)
  have h₁ := (LinearMap.continuous_of_finiteDimensional ((f.restrictScalars ℝ).comp
    ((LinearMap.mulRight ℝ w).comp ℓ))).comp hp
  have h₂ := (LinearMap.continuous_of_finiteDimensional ((f.restrictScalars ℝ).comp
    ((LinearMap.mulLeft ℝ (CliffordAlgebra.involute w)).comp ℓ))).comp hr
  exact (h₁.add h₂).congr fun s => (map_add f _ _).symm.trans (congrArg f (key s).symm)

/-- **The twistings of `V` and `-V` cancel**: the twisting of `V - V` is the bundle of endomorphisms
of the graded vector bundle that underlies `τ_V`. -/
def twistingTrivializationSubSelf :
    (V.add V.negate).TwistingTrivialization (hV.add hV.negate) where
  bundle := (V.DonovanKaroubi hV).toVectorBundle
  grade x := (CliffordAlgebra.involute
    (Q := (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ)).toLinearMap
  grade_grade _ _ := CliffordAlgebra.involute_involute _
  continuous_grade := ((V.DonovanKaroubi hV).continuous_fiberMap (U := Set.univ) (fun s =>
    (CliffordAlgebra.involute (Q := (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas
      s).baseChange ℂ)).toLinearMap) fun c a f => by
      refine (continuous_const (y := f (CliffordAlgebra.involute
        (Q := (LinearAtlas.modelForm _ _).baseChange ℂ) a))).congr fun s => congrArg f ?_
      exact ((V.triv_involute hV c s s.2.2 _).trans (congrArg _
        (((V.DonovanKaroubi hV).triv c s s.2.2).apply_symm_apply a))).symm).comp
    (continuous_id.subtype_mk fun _ => Set.mem_univ _)
  fiberIso x := AlgEquiv.ofBijective (V.cancelHom hV x) (V.bijective_cancelHom hV x)
  grade_fiberIso x _ _ ha w :=
    CliffordAlgebra.involute_twoSided_of_mem (V.virtualForm_sub_self hV x) ha w
  continuous_fiberIso C a := (V.DonovanKaroubi hV).continuous_fiberMap (fun s =>
    V.cancelHom hV s ((((V.add V.negate).DonovanKaroubi (hV.add hV.negate)).triv C s s.2).symm a))
      fun c w f => V.continuous_cancelHom hV C c a w f

end Bundle.VirtualBundle

end

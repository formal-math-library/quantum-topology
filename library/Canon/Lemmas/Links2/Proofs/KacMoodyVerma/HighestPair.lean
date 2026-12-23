import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.HighestCharacter
import Canon.Published2.KacMoodyVerma

/-!
# Verma modules

The proofs take for the module of highest weight `a` of the Lie algebra of a Cartan datum the
quotient of the free algebra on the generators `f i` by the ideal of the Serre elements. Over a
field this is the official Verma module of the Cartan matrix.

## Main statements

* `Published2.Links.KacMoodyVerma.carrierEquiv`: the isomorphism of the two modules.
* `Published2.Links.KacMoodyVerma.carrierEquiv_vac`: the highest weight vectors.
* `Published2.Links.KacMoodyVerma.carrierEquiv_rep`: the actions of the Lie algebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.KacMoodyVerma

open Canon Canon.SerreAlgebra Canon.FiniteType Published2.KacMoodyVerma FreeAlgebra

universe u

variable {I : Type} [DecidableEq I] (D : Canon.CartanDatum I) (K : Type u) [Field K] (a : I → K)

/-- The official action of the generator `f i`. -/
abbrev lower (i : I) : Module.End K (VermaModule K D.cartanMatrix a) :=
  action K D.cartanMatrix a (genF K D.cartanMatrix i)

/-- The elements of the free algebra on the `f i` applied to the official highest weight vector. -/
def ofFree : FreeAlgebra K I →ₗ[K] VermaModule K D.cartanMatrix a :=
  LinearMap.applyₗ (Published2.KacMoodyVerma.vac K D.cartanMatrix a) ∘ₗ
    (FreeAlgebra.lift K (lower D K a)).toLinearMap

/-- The Serre elements act as zero. -/
theorem lift_serreElement (i j : I) :
    FreeAlgebra.lift K (lower D K a) (FreeVerma.serreElement D K i j) = 0 := by
  refine (map_iterate_lie (FreeAlgebra.lift K (lower D K a)).toLieHom _ _ _).trans ?_
  rw [AlgHom.toLieHom_apply, AlgHom.toLieHom_apply, lift_ι_apply, lift_ι_apply, ← map_iterate_lie,
    Function.iterate_succ_apply]
  exact (congrArg _ (isSerreFamily_gen.serre_F i j)).trans (map_zero _)

theorem ofFree_eq_zero {x : FreeAlgebra K I} (hx : x ∈ FreeVerma.serreIdeal D K) :
    ofFree D K a x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (ofFree D K a))).2 ?_ hx
  rintro - ⟨i, j, -, u, v, rfl⟩
  simp [ofFree, lift_serreElement]

theorem ofFree_ι_mul (i : I) (u : FreeAlgebra K I) :
    ofFree D K a (ι K i * u) = lower D K a i (ofFree D K a u) := by
  simp [ofFree]

theorem action_lower (x : D.lieAlgebra K) (i : I) (m : VermaModule K D.cartanMatrix a) :
    action K D.cartanMatrix a x (lower D K a i m) = lower D K a i (action K D.cartanMatrix a x m) +
      action K D.cartanMatrix a ⁅x, genF K D.cartanMatrix i⁆ m := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, add_sub_cancel]

/-- The values of the generators `h i` and `e i` at the highest weight vector. -/
theorem action_vac (c : I) :
    action K D.cartanMatrix a (genH K D.cartanMatrix c) (vac K D.cartanMatrix a) =
        a c • vac K D.cartanMatrix a ∧
      action K D.cartanMatrix a (genE K D.cartanMatrix c) (vac K D.cartanMatrix a) = 0 := by
  constructor
  · refine (Submodule.Quotient.eq _).2 ?_
    beta_reduce
    rw [smul_eq_mul, mul_one, ← Algebra.algebraMap_eq_smul_one]
    exact Submodule.subset_span (Or.inr ⟨c, rfl⟩)
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    beta_reduce
    rw [smul_eq_mul, mul_one]
    exact Submodule.subset_span (Or.inl ⟨c, rfl⟩)

/-- The operators of the proofs on the free algebra are the official actions of the `h i` and
`e i`. -/
theorem ofFree_op (c : I) (u : FreeAlgebra K I) :
    ofFree D K a (FreeVerma.opH D K a c u) =
        action K D.cartanMatrix a (genH K D.cartanMatrix c) (ofFree D K a u) ∧
      ofFree D K a (FreeVerma.opE D K a c u) =
        action K D.cartanMatrix a (genE K D.cartanMatrix c) (ofFree D K a u) := by
  let P : FreeAlgebra K I → Prop := fun u => ofFree D K a (FreeVerma.opH D K a c u) =
        action K D.cartanMatrix a (genH K D.cartanMatrix c) (ofFree D K a u) ∧
      ofFree D K a (FreeVerma.opE D K a c u) =
        action K D.cartanMatrix a (genE K D.cartanMatrix c) (ofFree D K a u)
  have key : ∀ u x, P x → P (u * x) := fun u => by
    induction u using FreeAlgebra.induction with
    | grade0 r =>
      intro x hx
      simp only [P, ← Algebra.smul_def, map_smul, hx.1, hx.2, and_self]
    | grade1 d =>
      intro x hx
      simp only [P, (FreeVerma.op_ι_mul D K a c d x).1, (FreeVerma.op_ι_mul D K a c d x).2,
        map_add, map_zsmul, ofFree_ι_mul, hx.1, hx.2, action_lower, isSerreFamily_gen.lie_H_F c d,
        map_neg, LinearMap.neg_apply, LinearMap.smul_apply, Matrix.of_apply, sub_eq_add_neg,
        true_and, add_right_inj]
      split_ifs with h
      · rw [h, isSerreFamily_gen.lie_E_F_self, ← h, hx.1]
      · rw [isSerreFamily_gen.lie_E_F_ne c d h, map_zero, map_zero, LinearMap.zero_apply]
    | mul p q hp hq => intro x hx; rw [mul_assoc]; exact hp _ (hq x hx)
    | add p q hp hq =>
      intro x hx
      simp only [P, add_mul, map_add, (hp x hx).1, (hq x hx).1, (hp x hx).2, (hq x hx).2, and_self]
  have h1 : P 1 := by
    have h : ofFree D K a 1 = vac K D.cartanMatrix a := by simp [ofFree]
    simp only [P, (FreeVerma.op_one D K a c).1, (FreeVerma.op_one D K a c).2, map_smul, map_zero, h,
      (action_vac D K a c).1, (action_vac D K a c).2, and_self]
  simpa using key u 1 h1

/-- The map from the module of the proofs to the official Verma module. -/
def ofCarrier : HighestPair.Carrier D K →ₗ[K] VermaModule K D.cartanMatrix a :=
  (FreeVerma.serreIdeal D K).liftQ (ofFree D K a) fun _ => ofFree_eq_zero D K a

theorem ofCarrier_rep (x : D.lieAlgebra K) (m : HighestPair.Carrier D K) :
    ofCarrier D K a (HighestPair.rep D K a x m) =
      action K D.cartanMatrix a x (ofCarrier D K a m) := by
  let S : LieSubalgebra K (D.lieAlgebra K) :=
    { carrier := {x | ∀ m, ofCarrier D K a (HighestPair.rep D K a x m) =
        action K D.cartanMatrix a x (ofCarrier D K a m)}
      add_mem' := fun {x y} hx hy m => by
        simp only [map_add, LinearMap.add_apply, hx m, hy m]
      zero_mem' := fun m => by simp only [map_zero, LinearMap.zero_apply]
      smul_mem' := fun r x hx m => by simp only [map_smul, LinearMap.smul_apply, hx m]
      lie_mem' := fun {x y} hx hy m => by
        simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply, map_sub, hx _, hy _] }
  refine eq_top_of_genE_genF_mem D.cartanMatrix S (fun i m => ?_) (fun i m => ?_) x m
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [HighestPair.rep, (lift_gen (FreeVerma.isSerreFamily D K a) i).2.1]
    exact (ofFree_op D K a i u).2
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [HighestPair.rep, (lift_gen (FreeVerma.isSerreFamily D K a) i).2.2]
    exact ofFree_ι_mul D K a i u

/-- The action of the enveloping algebra on the module of the proofs. -/
def envAction : UniversalEnvelopingAlgebra K (D.lieAlgebra K) →ₐ[K]
    Module.End K (HighestPair.Carrier D K) :=
  UniversalEnvelopingAlgebra.lift K (HighestPair.rep D K a)

theorem ofCarrier_envAction (u : UniversalEnvelopingAlgebra K (D.lieAlgebra K)) :
    ∀ m, ofCarrier D K a (envAction D K a u m) = u • ofCarrier D K a m := by
  induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
  | hr r => intro m; simp [Module.algebraMap_end_apply]
  | hι x =>
    intro m
    rw [envAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact ofCarrier_rep D K a x m
  | hmul u v hu hv => intro m; rw [map_mul, Module.End.mul_apply, hu, hv, mul_smul]
  | hadd u v hu hv => intro m; rw [map_add, LinearMap.add_apply, map_add, hu, hv, add_smul]

/-- The highest weight vector generates the module of the proofs. -/
theorem exists_envAction_vac (m : HighestPair.Carrier D K) :
    ∃ u, envAction D K a u (HighestPair.vac D K) = m := by
  have key : ∀ x y : FreeAlgebra K I, envAction D K a (FreeAlgebra.lift K (fun i =>
      UniversalEnvelopingAlgebra.ι K (genF K D.cartanMatrix i)) x) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk (x * y) := fun x => by
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro y
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def]
      rfl
    | grade1 i =>
      intro y
      rw [lift_ι_apply, envAction, UniversalEnvelopingAlgebra.lift_ι_apply, HighestPair.rep,
        (lift_gen (FreeVerma.isSerreFamily D K a) i).2.2]
      rfl
    | mul p q hp hq => intro y; rw [map_mul, map_mul, Module.End.mul_apply, hq, hp, mul_assoc]
    | add p q hp hq =>
      intro y
      rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_mul]
      rfl
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact ⟨_, (key x 1).trans (by rw [mul_one])⟩

theorem ofCarrier_vac : ofCarrier D K a (HighestPair.vac D K) = vac K D.cartanMatrix a :=
  (by simp [ofFree] : ofFree D K a 1 = vac K D.cartanMatrix a)

theorem ofCarrier_bijective : Function.Bijective (ofCarrier D K a) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    obtain ⟨w, rfl⟩ := exists_envAction_vac D K a m
    rw [ofCarrier_envAction, ofCarrier_vac] at hm
    have hw := (Submodule.Quotient.mk_eq_zero _).1 hm
    beta_reduce at hw
    rw [smul_eq_mul, mul_one] at hw
    clear hm
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine (LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply K _ _) _).trans ?_
        refine (LinearMap.congr_fun (lift_gen (FreeVerma.isSerreFamily D K a) i).2.1 _).trans ?_
        exact congrArg Submodule.Quotient.mk (FreeVerma.op_one D K a i).2
      · rw [map_sub, LinearMap.sub_apply, AlgHom.commutes, Module.algebraMap_end_apply, sub_eq_zero]
        refine (LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply K _ _) _).trans ?_
        exact HighestPair.rep_genH_vac D K a i
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul u x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  · intro m
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨envAction D K a w (HighestPair.vac D K), ?_⟩
    rw [ofCarrier_envAction, ofCarrier_vac]
    exact congrArg Submodule.Quotient.mk (mul_one w)

/-- **The module of highest weight `a`** of the proofs is the official Verma module, for every
Cartan datum and every weight over a field. -/
def carrierEquiv : HighestPair.Carrier D K ≃ₗ[K] VermaModule K D.cartanMatrix a :=
  LinearEquiv.ofBijective (ofCarrier D K a) (ofCarrier_bijective D K a)

/-- **The highest weight vector** of the proofs is the official one. -/
theorem carrierEquiv_vac :
    carrierEquiv D K a (HighestPair.vac D K) = vac K D.cartanMatrix a :=
  ofCarrier_vac D K a

/-- **The action of the Lie algebra** on the module of the proofs is the official one. -/
theorem carrierEquiv_rep (x : D.lieAlgebra K) (m : HighestPair.Carrier D K) :
    carrierEquiv D K a (HighestPair.rep D K a x m) =
      action K D.cartanMatrix a x (carrierEquiv D K a m) :=
  ofCarrier_rep D K a x m

end Published2.Links.KacMoodyVerma

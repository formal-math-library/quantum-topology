/-
Finite sets as symplectic correspondences between finite groups.
-/
import Canon.Lemmas.Hamiltonian.TrivialScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Correspondence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteSet
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReductiveProduct
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Finite sets between finite groups

A finite set with commuting actions of two finite groups is a symplectic correspondence, of
dimension zero.  Such correspondences compose by taking orbits of the middle group, and the
cotangent bundle of a finite group is the group itself.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.ofSet`: the correspondence of a finite set.
* `FurtherTheorems.MooreTachikawa.Correspondence.regular`: a finite group with both translations.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.isomorphic_ofSet_iff`: isomorphisms are bijections
  that respect both actions.
* `FurtherTheorems.MooreTachikawa.Correspondence.isCotangent_regular`: the cotangent bundle of a finite
  group.
* `FurtherTheorems.MooreTachikawa.Correspondence.isComposite_ofSet`: composites of finite sets.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness WithConv
open PoissonPlane (zeroBracket)

namespace FurtherTheorems.MooreTachikawa

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra in
/-- A finite group is reductive: functions are averaged over it. -/
theorem isReductive_constantGroup (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    IsReductive ℂ (constantGroup Γ).functions := by
  have hΓ : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let μ : (Γ → ℂ) →ₗ[ℂ] ℂ := (Fintype.card Γ : ℂ)⁻¹ • ∑ g, LinearMap.proj g
  have hμ (f : Γ → ℂ) : μ f = (Fintype.card Γ : ℂ)⁻¹ * ∑ g, f g := by simp [μ]
  have key (t : (Γ → ℂ) ⊗[ℂ] (Γ → ℂ)) (x : Γ) : TensorProduct.rid ℂ (Γ → ℂ) (μ.lTensor _ t) x =
      μ fun y ↦ Algebra.TensorProduct.lift (Pi.evalAlgHom ℂ (fun _ : Γ ↦ ℂ) x)
        (Pi.evalAlgHom ℂ (fun _ : Γ ↦ ℂ) y) (fun _ _ ↦ Commute.all _ _) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp [hμ]
    | add s t hs ht => simp [hs, ht, hμ, Finset.sum_add_distrib, mul_add]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul, hμ,
        Algebra.TensorProduct.lift_tmul, Pi.evalAlgHom_apply, ← Finset.mul_sum]
      ring
  have : RightComodule.IsNormalizedIntegral (H := (constantGroup Γ).functions) μ :=
    ⟨(hμ 1).trans (by simp [hΓ]), fun f ↦ funext fun x ↦ by
      refine (key _ x).trans ((hμ _).trans ((congrArg ((Fintype.card Γ : ℂ)⁻¹ * ·)
        (Finset.sum_congr rfl fun y _ ↦ Hadic.FunctionMonoid.lift_eval_comul f x y)).trans ?_))
      refine (congrArg ((Fintype.card Γ : ℂ)⁻¹ * ·)
        (Fintype.sum_equiv (Equiv.mulLeft x) _ f fun y ↦ rfl)).trans ?_
      exact ((hμ f).symm.trans (mul_one (μ f)).symm)⟩
  exact SatakeCategory.isReductive_of_isActSemisimple
    (isActSemisimple_of_isNormalizedIntegral this)

variable {Γ Δ S : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] [Group Δ] [Fintype Δ] [DecidableEq Δ]

namespace Correspondence

/-- A finite set with commuting actions of two finite groups, as a correspondence. -/
def ofSet [Finite S] (ρ : Γ →* Equiv.Perm S) (σ : Δ →* Equiv.Perm S)
    (h : ∀ g k, Commute (ρ g) (σ k)) : Correspondence (constantGroup Γ) (constantGroup Δ) where
  carrier := S → ℂ
  poisson := zeroBracket ℂ (S → ℂ)
  isSymplectic := isHolomorphicSymplecticVariety_set S
  isHolonomic := isHolonomic_set S
  source := permAction ρ
  target := permAction σ
  act_comm p q f := by
    obtain ⟨g, rfl⟩ := exists_constantPoint p
    obtain ⟨k, rfl⟩ := exists_constantPoint q
    funext s
    refine (permAction_act ρ g _ s).trans ((permAction_act σ k f _).trans ?_)
    refine Eq.trans ?_ ((permAction_act σ k _ s).trans (permAction_act ρ g f _)).symm
    exact congrArg f (Equiv.congr_fun (h g k).inv_inv.eq.symm s)
  source_comoment p η := map_zero _
  target_comoment q ξ := map_zero _
  scaling := trivialScaling (S → ℂ)
  scale_source t p f := by simp only [trivialScaling_act]
  scale_target t p f := by simp only [trivialScaling_act]
  scale_source_comoment t ξ := (map_zero _).trans (smul_zero _).symm
  scale_target_comoment t ξ := (map_zero _).trans (smul_zero _).symm

/-- The moment maps of a finite set vanish. -/
theorem ofSet_moment [Finite S] {ρ : Γ →* Equiv.Perm S} {σ : Δ →* Equiv.Perm S} {h}
    (r : (constantGroup Γ).LieAlg × (constantGroup Δ).LieAlg) :
    (ofSet ρ σ h).toMoment.moment r = 0 :=
  add_zero (0 : S → ℂ)

/-- Functions separate the elements of a set. -/
theorem eq_of_forall_apply {X : Type} {x y : X} (h : ∀ f : X → ℂ, f x = f y) : x = y := by
  classical
  by_contra hxy
  simpa [Pi.single_apply, hxy, Ne.symm hxy] using h (Pi.single x 1)

/-- The map of functions that a map of sets induces commutes with the actions exactly when the map
does. -/
theorem comp_permAction_iff {S' : Type} {ρ : Γ →* Equiv.Perm S} {ρ' : Γ →* Equiv.Perm S'}
    {φ : S' → S} {ε : (S → ℂ) → S' → ℂ} (hε : ∀ f, ε f = f ∘ φ) :
    (∀ p f, ε ((permAction ρ).act p f) = (permAction ρ').act p (ε f)) ↔
      ∀ g s, φ (ρ' g s) = ρ g (φ s) := by
  have key (g f s) : (ε ((permAction ρ).act (constantPoint g) f) s =
      (permAction ρ').act (constantPoint g) (ε f) s) ↔
        f ((ρ g)⁻¹ (φ s)) = f (φ ((ρ' g)⁻¹ s)) := by
    rw [hε, hε, permAction_act, Function.comp_apply, Function.comp_apply, permAction_act]
  constructor
  · intro h g s
    refine eq_of_forall_apply fun f ↦ ?_
    have := (key g⁻¹ f s).1 (congrFun (h _ f) s)
    rw [map_inv, map_inv, inv_inv, inv_inv] at this
    exact this.symm
  · intro h p f
    obtain ⟨g, rfl⟩ := exists_constantPoint p
    refine funext fun s ↦ (key g f s).2 (congrArg f ?_)
    have := h g⁻¹ s
    rw [map_inv, map_inv] at this
    exact this.symm

/-- Finite sets are isomorphic correspondences exactly when a bijection respects both actions. -/
theorem isomorphic_ofSet_iff {S' : Type} [Finite S] [Finite S'] {ρ : Γ →* Equiv.Perm S}
    {σ : Δ →* Equiv.Perm S} {ρ' : Γ →* Equiv.Perm S'} {σ' : Δ →* Equiv.Perm S'} {h h'} :
    (ofSet ρ σ h).Isomorphic (ofSet ρ' σ' h') ↔
      ∃ e : S' ≃ S, (∀ g s, e (ρ' g s) = ρ g (e s)) ∧ ∀ k s, e (σ' k s) = σ k (e s) := by
  constructor
  · rintro ⟨ε, hε⟩
    let ε' : (S → ℂ) ≃ₐ[ℂ] (S' → ℂ) := ε
    choose φ hφ using fun s ↦ ((Pi.evalAlgHom ℂ (fun _ : S' ↦ ℂ) s).comp
      ε'.toAlgHom).eq_piEvalAlgHom
    choose ψ hψ using fun s ↦ ((Pi.evalAlgHom ℂ (fun _ : S ↦ ℂ) s).comp
      ε'.symm.toAlgHom).eq_piEvalAlgHom
    replace hφ (f) : ε' f = f ∘ φ := funext fun s ↦ DFunLike.congr_fun (hφ s) f
    replace hψ (f) : ε'.symm f = f ∘ ψ := funext fun s ↦ DFunLike.congr_fun (hψ s) f
    exact ⟨⟨φ, ψ, fun s ↦ eq_of_forall_apply fun f ↦ congrFun ((hφ (f ∘ ψ)).symm.trans
        ((congrArg ε' (hψ f).symm).trans (ε'.apply_symm_apply f))) s,
      fun s ↦ eq_of_forall_apply fun f ↦ congrFun ((hψ (f ∘ φ)).symm.trans
        ((congrArg ε'.symm (hφ f).symm).trans (ε'.symm_apply_apply f))) s⟩,
      (comp_permAction_iff hφ).1 hε.source_act, (comp_permAction_iff hφ).1 hε.target_act⟩
  · rintro ⟨e, he, he'⟩
    let ε : (S → ℂ) ≃ₐ[ℂ] (S' → ℂ) := AlgEquiv.ofAlgHom
      (AlgHom.pi fun s ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (e s))
      (AlgHom.pi fun s ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (e.symm s))
      (AlgHom.ext fun f ↦ funext fun s ↦ congrArg f (e.symm_apply_apply s))
      (AlgHom.ext fun f ↦ funext fun s ↦ congrArg f (e.apply_symm_apply s))
    exact ⟨ε, fun a b ↦ map_zero ε, (comp_permAction_iff fun _ ↦ rfl).2 he,
      (comp_permAction_iff fun _ ↦ rfl).2 he', fun _ ↦ map_zero ε, fun _ ↦ map_zero ε,
      fun t f ↦ (congrArg ε (trivialScaling_act t f)).trans (trivialScaling_act t (ε f)).symm⟩

/-- The finite group `Γ` as a set on which `Γ` acts by left translations, and again by right
translations. -/
def regular (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    Correspondence (constantGroup Γ) (constantGroup Γ) :=
  ofSet (MulAction.toPermHom Γ Γ)
    ((MulAction.toPermHom Γᵐᵒᵖ Γ).comp (MulEquiv.inv' Γ).toMonoidHom)
    fun g k ↦ Equiv.ext fun x ↦ (mul_assoc g x k⁻¹).symm

/-- The functions on the cotangent bundle of a finite group are those on the group. -/
def cotangentConstantGroup (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    (constantGroup Γ).CotangentFunctions ≃ₐ[ℂ] (constantGroup Γ).functions :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.productMap (AlgHom.id ℂ (constantGroup Γ).functions)
      (SymmetricAlgebra.lift 0))
    Algebra.TensorProduct.includeLeft
    (AlgHom.ext fun f ↦ by simp)
    (Algebra.TensorProduct.ext (AlgHom.ext fun f ↦ by simp)
      (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
        rw [Subsingleton.elim ξ 0]
        simp)))

/-- The finite group `Γ` is its own cotangent bundle. -/
theorem isCotangent_regular (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    (regular Γ).IsCotangent := by
  let e := cotangentConstantGroup Γ
  have hb (f : (constantGroup Γ).functions) : e (baseFunction f) = f := by
    simp [e, cotangentConstantGroup]
  have hf (ξ : (constantGroup Γ).LieAlg) : e (fibreFunction ξ) = 0 := by
    rw [Subsingleton.elim ξ 0]
    simp [e, fibreFunction]
  have h0 (u : (constantGroup Γ).functions) (hu : u = 0) : u = -e 0 := by
    rw [hu, map_zero, neg_zero]
  refine ⟨e, fun f f' ↦ rfl, fun η f ↦ ?_, fun η η' ↦ ?_, fun p f ↦ ?_,
    fun p η ↦ ?_, fun p f ↦ ?_, fun p η ↦ ?_, fun p ξ ↦ ?_, fun η ↦ ?_, fun t f ↦ ?_, fun t η ↦ ?_⟩
  · rw [toForm_constantGroup]
    refine (h0 _ rfl).trans (congrArg (fun x ↦ -e x) ?_)
    simp [baseFunction]
  · refine (h0 _ rfl).trans (congrArg (fun x ↦ -e x) ?_)
    rw [Subsingleton.elim ⁅η, η'⁆ 0]
    simp [fibreFunction]
  · obtain ⟨g, rfl⟩ := exists_constantPoint p
    refine (congrArg ((regular Γ).source.act (constantPoint g)) (hb f)).trans
      (Eq.trans (funext fun x ↦ ?_) (hb _).symm)
    refine (permAction_act _ g f x).trans (Eq.trans ?_
      (apply_leftShift (pointInv (constantPoint g)) (constantPoint x) f).symm)
    rw [pointInv_constantPoint, constantPoint_mul]
    rfl
  · exact (congrArg ((regular Γ).source.act p) (hf η)).trans ((map_zero _).trans (hf η).symm)
  · obtain ⟨g, rfl⟩ := exists_constantPoint p
    refine (congrArg ((regular Γ).target.act (constantPoint g)) (hb f)).trans
      (Eq.trans (funext fun x ↦ ?_) (hb _).symm)
    refine (permAction_act _ g f x).trans (Eq.trans ?_
      (apply_rightShift (constantPoint g) (constantPoint x) f).symm)
    rw [constantPoint_mul]
    exact congrArg (fun y ↦ f (x * y)) (inv_inv g)
  · exact (congrArg ((regular Γ).target.act p) (hf η)).trans ((map_zero _).trans (hf _).symm)
  · rw [Subsingleton.elim (PointDerivation.adjoint (pointInv p) ξ) 0, map_zero]
    exact (congrArg (restrictFibre p) (map_zero e.symm)).trans (map_zero _)
  · exact (h0 _ rfl).trans (congrArg (fun x ↦ -x) ((map_zero e).trans (hf η).symm))
  · exact trivialScaling_act t _
  · exact (trivialScaling_act t _).trans ((hf η).trans
      ((smul_zero _).symm.trans (congrArg (t (LaurentPolynomial.T 2) • ·) (hf η).symm)))

variable {Λ T U : Type} [Group Λ] [Fintype Λ] [DecidableEq Λ]

/-- The value of a function on `S × T`, given as a tensor, at a pair. -/
def pairValue (p : S × T) : (S → ℂ) ⊗[ℂ] (T → ℂ) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.productMap (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) p.1)
    (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) p.2)

/-- Every function on `S × T` is given by one tensor. -/
theorem existsUnique_pairValue [Finite T] (f : S × T → ℂ) :
    ∃! x : (S → ℂ) ⊗[ℂ] (T → ℂ), ∀ p, pairValue p x = f p := by
  classical
  have := Fintype.ofFinite T
  let E : (S → ℂ) ⊗[ℂ] (T → ℂ) ≃ₐ[ℂ] (T → S → ℂ) :=
    Algebra.TensorProduct.piScalarRight ℂ ℂ (S → ℂ) T
  have hE (p : S × T) (x : (S → ℂ) ⊗[ℂ] (T → ℂ)) : pairValue p x = E x p.2 p.1 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]
    | tmul a b => simp [pairValue, E, mul_comm]
  refine ⟨E.symm fun t s ↦ f (s, t), fun p ↦ by rw [hE, E.apply_symm_apply], fun x hx ↦ ?_⟩
  rw [AlgEquiv.eq_symm_apply]
  exact funext fun t ↦ funext fun s ↦ (hE (s, t) x).symm.trans (hx (s, t))

/-- Permutations of the two factors move the values. -/
theorem pairValue_map (ρ : Γ →* Equiv.Perm S) (σ : Δ →* Equiv.Perm T) (g : Γ) (k : Δ) (p : S × T)
    (x : (S → ℂ) ⊗[ℂ] (T → ℂ)) :
    pairValue p (Algebra.TensorProduct.map ((permAction ρ).act (constantPoint g))
      ((permAction σ).act (constantPoint k)) x) = pairValue ((ρ g)⁻¹ p.1, (σ k)⁻¹ p.2) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [pairValue, permAction_act]

/-- Finite sets compose to the set of orbits of the middle group on their product. -/
theorem isComposite_ofSet [Finite S] [Finite T] [Finite U] {ρ : Γ →* Equiv.Perm S}
    {σ : Δ →* Equiv.Perm S} {σ' : Δ →* Equiv.Perm T} {τ : Λ →* Equiv.Perm T}
    {α : Γ →* Equiv.Perm U} {β : Λ →* Equiv.Perm U} {h h' h''} (q : S × T → U)
    (hq : Function.Surjective q)
    (hq' : ∀ p p', q p = q p' ↔ ∃ k, (σ k p.1, σ' k p.2) = p')
    (hα : ∀ g p, q (ρ g p.1, p.2) = α g (q p)) (hβ : ∀ l p, q (p.1, τ l p.2) = β l (q p)) :
    (ofSet ρ σ h).IsComposite (ofSet σ' τ h') (ofSet α β h'') := by
  let r := Function.surjInv hq
  have hr : ∀ u, q (r u) = u := Function.surjInv_eq hq
  let π : (S → ℂ) ⊗[ℂ] (T → ℂ) →ₐ[ℂ] (U → ℂ) := AlgHom.pi fun u ↦ pairValue (r u)
  let X := ofSet ρ σ h
  let Y := ofSet σ' τ h'
  let M := X.toMoment.tensor Y.toMoment
  let v (p : S × T) : M.carrier →ₐ[ℂ] ℂ := pairValue p
  have hext {x y : M.carrier} (hxy : ∀ p, v p x = v p y) : x = y :=
    (existsUnique_pairValue fun p ↦ v p y).unique hxy fun _ ↦ rfl
  have hfix (x : M.carrier) : x ∈ M.fixed (middlePoints _ _ _) ↔
      ∀ p p', q p = q p' → v p x = v p' x := by
    refine MomentAlgebra.mem_fixed.trans ⟨fun hx p p' hp ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := (hq' p p').1 hp
      have hk := congrArg (v (σ k p.1, σ' k p.2)) (hx _ ⟨toConv (constantPoint k), rfl⟩)
      rw [MomentAlgebra.tensor_act, toMoment_act_right, toMoment_act_left] at hk
      refine Eq.trans ?_ ((pairValue_map σ σ' k k _ x).symm.trans hk)
      show pairValue _ x = pairValue _ x
      simp
    · rintro hx _ ⟨w, rfl⟩
      obtain ⟨k, hk⟩ := exists_constantPoint w.ofConv
      rw [MomentAlgebra.tensor_act, toMoment_act_right, toMoment_act_left, hk]
      refine hext fun p ↦ (pairValue_map σ σ' k k p x).trans (hx _ _ ((hq' _ _).2 ⟨k, ?_⟩))
      simp
  have hz (x y : M.carrier) : M.poisson.bracket x y = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_zero]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', add_zero]
      | tmul a' b' =>
        exact (PoissonAlgebra.tensorProductBracket_tmul _ _ _ _ _ _).trans
          ((congrArg₂ (· + ·) (zero_tmul _ _) (tmul_zero _ _)).trans (add_zero 0))
  have hm (r) : M.moment r = 0 := by
    rw [MomentAlgebra.tensor_moment, ofSet_moment, ofSet_moment, zero_tmul, tmul_zero, add_zero]
  refine isComposite_iff.2 (MomentAlgebra.IsQuotient.of_algHom π ?_ ?_ (fun f ↦ ?_)
    (fun x hx ↦ ?_) (fun x _ y _ ↦ ?_) (fun s x hx ↦ ?_) (fun c x _ ↦ ?_) fun r ↦ ?_)
  · rintro _ ⟨k, rfl⟩ s
    simp [Commute, SemiconjBy]
  · rintro _ ⟨k, rfl⟩ r
    simp
  · obtain ⟨x, hx, -⟩ := existsUnique_pairValue fun p ↦ f (q p)
    exact ⟨x, (hfix x).2 fun p p' hp ↦ (hx p).trans ((congrArg f hp).trans (hx p').symm),
      funext fun u ↦ (hx (r u)).trans (congrArg f (hr u))⟩
  · have hM : M.momentIdeal (middleLie _ _ _) = ⊥ := by
      rw [MomentAlgebra.momentIdeal, Ideal.span_eq_bot]
      rintro _ ⟨r, -, rfl⟩
      exact hm r
    rw [hM]
    constructor
    · intro h0
      suffices x = 0 by
        rw [this]
        exact zero_mem _
      exact hext fun p ↦ (((hfix x).1 hx p (r (q p)) (hr _).symm).trans
        (congrFun h0 (q p))).trans (map_zero _).symm
    · rintro ⟨n, hn⟩
      refine funext fun u ↦ eq_zero_of_pow_eq_zero (n := n) ((map_pow (v (r u)) x n).symm.trans ?_)
      exact (congrArg (v (r u)) ((Submodule.mem_bot _).1 hn)).trans (map_zero _)
  · exact (congrArg π (hz x y)).trans (map_zero π)
  · obtain ⟨g, hg⟩ := exists_constantPoint s.1.ofConv
    obtain ⟨l, hl⟩ := exists_constantPoint s.2.ofConv
    rw [MomentAlgebra.tensor_act, toMoment_act_left, toMoment_act_right, hg, hl]
    have hs : (ofSet α β h'').toMoment.act s (π x) = (permAction α).act (constantPoint g)
        ((permAction β).act (constantPoint l) (π x)) := by
      rw [← hg, ← hl]
      rfl
    refine funext fun u ↦ (pairValue_map ρ τ g l (r u) x).trans (Eq.trans ?_
      ((congrFun hs u).trans ((permAction_act α g _ u).trans (permAction_act β l _ _))).symm)
    refine (hfix x).1 hx _ _ (Eq.trans ?_ (hr _).symm)
    have h₁ := hα g⁻¹ ((r u).1, (τ l)⁻¹ (r u).2)
    have h₂ := hβ l⁻¹ (r u)
    rw [map_inv, map_inv] at h₁ h₂
    exact h₁.trans ((congrArg _ (h₂.trans (congrArg _ (hr u)))).trans
      (Equiv.congr_fun (h'' g l).inv_inv.eq u))
  · have hc : M.scale c = AlgHom.id ℂ M.carrier := Algebra.TensorProduct.ext'
      fun a b ↦ congrArg₂ (· ⊗ₜ ·) (trivialScaling_act c a) (trivialScaling_act c b)
    exact (congrArg π (DFunLike.congr_fun hc x)).trans (trivialScaling_act c (π x)).symm
  · exact (congrArg π (hm _)).trans ((map_zero π).trans (ofSet_moment r).symm)

end Correspondence

end FurtherTheorems.MooreTachikawa

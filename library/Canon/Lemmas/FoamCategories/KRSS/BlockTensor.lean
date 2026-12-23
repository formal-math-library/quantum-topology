/-
Tensor products with an extension by variables.
-/
import Canon.Lemmas.FoamCategories.KRSS.OuterExtension
import Canon.Lemmas.Soergel.RestrictVariables

/-!
# Tensor products with an extension

If `A` extends `A'` by the variables of the left summand of `e`, then, over the variables of the
right summand, `A ⊗ M` is `A' ⊗ M` and `M ⊗ A` is `M ⊗ A'`.

## Main definitions

* `FoamCat.outer`: a complex over the variables of the right summand.
* `FoamCat.VariableExtension.leftEquiv`, `FoamCat.VariableExtension.rightEquiv`: the isomorphisms.

## Main results

* `FoamCat.rightFree_outer`: free on the right over fewer variables.
* `FoamCat.VariableExtension.leftEquiv_isBimodHom`, `leftEquiv_d`, and those of `rightEquiv`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {r s N : ℕ} {e : Fin r ⊕ Fin s ≃ Fin N}

/-- A complex as one over the variables of the right summand of `e`. -/
abbrev outer (e : Fin r ⊕ Fin s ≃ Fin N) (M : BimoduleComplex k N) : BimoduleComplex k s :=
  M.restrictVariables (Function.Embedding.inr.trans e.toEmbedding)

/-- A complex that is free on the right stays so over fewer variables. -/
theorem rightFree_outer {M : BimoduleComplex k N} (h : M.RightFree) : (outer e M).RightFree := by
  obtain ⟨W, _, _, f, hf⟩ := h
  refine ⟨(Fin r →₀ ℕ) →₀ W, inferInstance, inferInstance, f.trans ((Finsupp.domLCongr
    ((splitExponents e).symm.trans (Equiv.prodComm _ _))).trans (Finsupp.curryLinearEquiv k)),
    fun q (x : M.carrier) => ?_⟩
  show Finsupp.curryLinearEquiv k (Finsupp.domLCongr _ (f (M.xr (e (Sum.inr q)) x))) =
    Finsupp.lmapDomain _ k _ (Finsupp.curryLinearEquiv k (Finsupp.domLCongr _ (f x)))
  rw [hf]
  generalize f x = p
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | single α w =>
    obtain ⟨⟨β, γ⟩, rfl⟩ := (splitExponents e).surjective α
    have h1 : splitExponents e (β, γ) + Finsupp.single (e (Sum.inr q)) 1 =
        splitExponents e (β, γ + Finsupp.single q 1) := by
      rw [← splitExponents_single_inr, ← splitExponents_add]
      simp
    simp [Finsupp.mapDomain_single, h1]

/-- The monomial with the exponents `β` in the variables of the left summand. -/
abbrev blockMonomial (e : Fin r ⊕ Fin s ≃ Fin N) (β : Fin r →₀ ℕ) : MvPolynomial (Fin N) k :=
  MvPolynomial.monomial (splitExponents e (β, 0)) 1

theorem blockMonomial_add (l : Fin r) (β : Fin r →₀ ℕ) :
    (blockMonomial e (β + Finsupp.single l 1) : MvPolynomial (Fin N) k) =
      blockMonomial e β * MvPolynomial.X (e (Sum.inl l)) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← splitExponents_single_inl,
    ← splitExponents_add]
  simp [blockMonomial]

theorem blockMonomial_zero : (blockMonomial e 0 : MvPolynomial (Fin N) k) = 1 := by
  rw [blockMonomial, show splitExponents e ((0 : Fin r →₀ ℕ), (0 : Fin s →₀ ℕ)) = 0 by
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with l | q <;> simp [splitExponents_apply_inl, splitExponents_apply_inr]]
  rfl

namespace VariableExtension

variable {A' : BimoduleComplex k s} {A : BimoduleComplex k N} (E : VariableExtension e A' A)
  (M : BimoduleComplex k N)

theorem expand_single_xl (q : Fin s) (β : Fin r →₀ ℕ) (a : A'.carrier) :
    E.expand (Finsupp.single β (A'.xl q a)) =
      A.xl (e (Sum.inr q)) (E.expand (Finsupp.single β a)) :=
  E.expand_comm (F := A'.xl q) (G := A.xl (e (Sum.inr q))) (E.expand_xl q)
    (fun _ x => A.xl_xr_comm_apply _ _ x) β a

theorem expand_single_xr (q : Fin s) (β : Fin r →₀ ℕ) (a : A'.carrier) :
    E.expand (Finsupp.single β (A'.xr q a)) =
      A.xr (e (Sum.inr q)) (E.expand (Finsupp.single β a)) :=
  E.expand_comm (F := A'.xr q) (G := A.xr (e (Sum.inr q))) (E.expand_xr q)
    (fun _ x => A.xr_comm_apply _ _ x) β a

/-- The map `a ⊗ m ↦ a ⊗ m` from `A' ⊗ M` to `A ⊗ M`. -/
def leftHom : (A'.tensor (outer e M)).carrier →ₗ[k] (A.tensor M).carrier :=
  tensorLift A' (outer e M) (tmulₗ A M ∘ₗ E.incl) fun i a m =>
    (congrArg (tmul A M · m) (E.expand_xr i a)).trans (xr_tmul A M _ _ m)

theorem leftHom_tmul (a : A'.carrier) (m : M.carrier) :
    E.leftHom M (tmul A' (outer e M) a m) = tmul A M (E.incl a) m :=
  rfl

/-- The bilinear map that moves the monomials of `A` onto `M`. -/
def leftAux : A.carrier →ₗ[k] M.carrier →ₗ[k] (A'.tensor (outer e M)).carrier :=
  (Finsupp.lsum k fun β => (LinearMap.lcomp k _ (lact M (blockMonomial e β))).comp
    (tmulₗ A' (outer e M))) ∘ₗ E.expand.symm.toLinearMap

theorem leftAux_expand (β : Fin r →₀ ℕ) (a : A'.carrier) (m : M.carrier) :
    E.leftAux M (E.expand (Finsupp.single β a)) m =
      tmul A' (outer e M) a (lact M (blockMonomial e β) m) := by
  simp [leftAux, tmul]
  rfl

theorem leftAux_balanced (i : Fin N) (x : A.carrier) (m : M.carrier) :
    E.leftAux M (A.xr i x) m = E.leftAux M x (M.xl i m) := by
  refine LinearMap.congr_fun (f := (E.leftAux M).flip m ∘ₗ A.xr i)
    (g := (E.leftAux M).flip (M.xl i m)) (E.hom_ext fun β a => ?_) x
  show E.leftAux M (A.xr i _) m = E.leftAux M _ (M.xl i m)
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with l | q
  · rw [← E.expand_add, leftAux_expand, leftAux_expand, blockMonomial_add, lact_mul_X]
  · rw [← E.expand_single_xr, leftAux_expand, leftAux_expand, ← lact_mul_X, mul_comm,
      lact_X_mul]
    exact xr_tmul A' (outer e M) q a _

/-- Over the variables of the right summand `A ⊗ M` is `A' ⊗ M`. -/
def leftEquiv : (A'.tensor (outer e M)).carrier ≃ₗ[k] (A.tensor M).carrier :=
  LinearEquiv.ofLinearMap (E.leftHom M) (tensorLift A M (E.leftAux M) (E.leftAux_balanced M))
    (tensor_ext A M fun x m => by
      refine LinearMap.congr_fun (f := E.leftHom M ∘ₗ (E.leftAux M).flip m)
        (g := (tmulₗ A M).flip m) (E.hom_ext fun β a => ?_) x
      show E.leftHom M (E.leftAux M _ m) = tmul A M _ m
      rw [leftAux_expand, leftHom_tmul]
      induction β using exponent_induction generalizing m with
      | h0 => rw [blockMonomial_zero, map_one]; rfl
      | hs l β ih => rw [blockMonomial_add, lact_mul_X, ih, E.expand_add, xr_tmul])
    (tensor_ext A' (outer e M) fun a m => by
      show tensorLift A M (E.leftAux M) (E.leftAux_balanced M) (tmul A M (E.incl a) m) = _
      refine (E.leftAux_expand M 0 a m).trans ?_
      rw [blockMonomial_zero, map_one]
      rfl)

/-- The identification of `A' ⊗ M` with `A ⊗ M` respects the actions and the bidegrees. -/
theorem leftEquiv_isBimodHom :
    IsBimodHom (A'.tensor (outer e M)) (outer e (A.tensor M)) 0 0
      (E.leftEquiv M).toLinearMap where
  xl q t := by
    refine LinearMap.congr_fun (f := (E.leftEquiv M).toLinearMap ∘ₗ (A'.tensor (outer e M)).xl q)
      (g := (A.tensor M).xl (e (Sum.inr q)) ∘ₗ (E.leftEquiv M).toLinearMap)
      (tensor_ext _ _ fun a m => ?_) t
    exact congrArg (tmul A M · m) (E.expand_xl q a)
  xr q t := by
    refine LinearMap.congr_fun (f := (E.leftEquiv M).toLinearMap ∘ₗ (A'.tensor (outer e M)).xr q)
      (g := (A.tensor M).xr (e (Sum.inr q)) ∘ₗ (E.leftEquiv M).toLinearMap)
      (tensor_ext _ _ fun a m => ?_) t
    rfl
  mem p q t ht := by
    rw [add_zero, add_zero]
    refine tensor_piece_induction A' (outer e M)
      (motive := fun t => E.leftEquiv M t ∈ (A.tensor M).piece p q) (fun p' q' a m ha hm => ?_)
      ?_ (fun x y hx hy => ?_) (fun c x hx => ?_) t ht
    · have := tmul_mem_piece A M (E.expand_mem p' q' a ha) hm
      rwa [add_sub_cancel, add_sub_cancel] at this
    · simp
    · simpa using add_mem hx hy
    · simpa using Submodule.smul_mem _ c hx

/-- The identification of `A' ⊗ M` with `A ⊗ M` commutes with the differentials. -/
theorem leftEquiv_d (t : (A'.tensor (outer e M)).carrier) :
    E.leftEquiv M ((A'.tensor (outer e M)).d t) = (A.tensor M).d (E.leftEquiv M t) := by
  refine LinearMap.congr_fun (f := (E.leftEquiv M).toLinearMap ∘ₗ (A'.tensor (outer e M)).d)
    (g := (A.tensor M).d ∘ₗ (E.leftEquiv M).toLinearMap) (tensor_ext _ _ fun a m => ?_) t
  show E.leftHom M (tmul _ _ (A'.d a) m + tmul _ _ (A'.sign a) (M.d m)) =
    tmul A M (A.d (E.incl a)) m + tmul A M (A.sign (E.incl a)) (M.d m)
  rw [map_add]
  show tmul A M (E.incl (A'.d a)) m + tmul A M (E.incl (A'.sign a)) (M.d m) = _
  rw [E.incl_sign]
  exact congrArg (tmul A M · m + _) (E.expand_d a)

/-- The map `m ⊗ a ↦ m ⊗ a` from `M ⊗ A'` to `M ⊗ A`. -/
def rightHom : ((outer e M).tensor A').carrier →ₗ[k] (M.tensor A).carrier :=
  tensorLift (outer e M) A' ((tmulₗ M A).compl₂ E.incl) fun i m a =>
    (xr_tmul M A _ m (E.incl a)).trans (congrArg (tmul M A m) (E.expand_xl i a).symm)

theorem rightHom_tmul (m : M.carrier) (a : A'.carrier) :
    E.rightHom M (tmul (outer e M) A' m a) = tmul M A m (E.incl a) :=
  rfl

/-- The bilinear map that moves the monomials of `A` onto `M` from the right. -/
def rightAux : M.carrier →ₗ[k] A.carrier →ₗ[k] ((outer e M).tensor A').carrier :=
  ((Finsupp.lsum k fun β => (LinearMap.lcomp k _ (ract M (blockMonomial e β))).comp
    (tmulₗ (outer e M) A').flip) ∘ₗ E.expand.symm.toLinearMap).flip

theorem rightAux_expand (β : Fin r →₀ ℕ) (m : M.carrier) (a : A'.carrier) :
    E.rightAux M m (E.expand (Finsupp.single β a)) =
      tmul (outer e M) A' (ract M (blockMonomial e β) m) a := by
  simp [rightAux, tmul]
  rfl

theorem rightAux_balanced (i : Fin N) (m : M.carrier) (x : A.carrier) :
    E.rightAux M (M.xr i m) x = E.rightAux M m (A.xl i x) := by
  refine LinearMap.congr_fun (f := E.rightAux M (M.xr i m))
    (g := E.rightAux M m ∘ₗ A.xl i) (E.hom_ext fun β a => ?_) x
  show E.rightAux M (M.xr i m) _ = E.rightAux M m (A.xl i _)
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with l | q
  · rw [E.xl_eq_xr, ← E.expand_add, rightAux_expand, rightAux_expand, blockMonomial_add,
      ract_mul_X]
  · rw [← E.expand_single_xl, rightAux_expand, rightAux_expand, ← ract_mul_X, mul_comm]
    refine (congrArg (tmul (outer e M) A' · a) (polyAct_X_mul M.xr M.xr_comm _ _ m)).trans ?_
    exact xr_tmul (outer e M) A' q _ a

/-- Over the variables of the right summand `M ⊗ A` is `M ⊗ A'`. -/
def rightEquiv : ((outer e M).tensor A').carrier ≃ₗ[k] (M.tensor A).carrier :=
  LinearEquiv.ofLinearMap (E.rightHom M) (tensorLift M A (E.rightAux M) (E.rightAux_balanced M))
    (tensor_ext M A fun m x => by
      refine LinearMap.congr_fun (f := E.rightHom M ∘ₗ E.rightAux M m) (g := tmulₗ M A m)
        (E.hom_ext fun β a => ?_) x
      show E.rightHom M (E.rightAux M m _) = tmul M A m _
      rw [rightAux_expand, rightHom_tmul]
      induction β using exponent_induction generalizing m with
      | h0 => rw [blockMonomial_zero, map_one]; rfl
      | hs l β ih => rw [blockMonomial_add, ract_mul_X, ih, E.expand_add, xr_tmul, E.xl_eq_xr])
    (tensor_ext (outer e M) A' fun m a => by
      show tensorLift M A (E.rightAux M) (E.rightAux_balanced M) (tmul M A m (E.incl a)) = _
      refine (E.rightAux_expand M 0 m a).trans ?_
      rw [blockMonomial_zero, map_one]
      rfl)

/-- The identification of `M ⊗ A'` with `M ⊗ A` respects the actions and the bidegrees. -/
theorem rightEquiv_isBimodHom :
    IsBimodHom ((outer e M).tensor A') (outer e (M.tensor A)) 0 0
      (E.rightEquiv M).toLinearMap where
  xl q t := by
    refine LinearMap.congr_fun (f := (E.rightEquiv M).toLinearMap ∘ₗ ((outer e M).tensor A').xl q)
      (g := (M.tensor A).xl (e (Sum.inr q)) ∘ₗ (E.rightEquiv M).toLinearMap)
      (tensor_ext _ _ fun m a => ?_) t
    rfl
  xr q t := by
    refine LinearMap.congr_fun (f := (E.rightEquiv M).toLinearMap ∘ₗ ((outer e M).tensor A').xr q)
      (g := (M.tensor A).xr (e (Sum.inr q)) ∘ₗ (E.rightEquiv M).toLinearMap)
      (tensor_ext _ _ fun m a => ?_) t
    exact congrArg (tmul M A m) (E.expand_xr q a)
  mem p q t ht := by
    rw [add_zero, add_zero]
    refine tensor_piece_induction (outer e M) A'
      (motive := fun t => E.rightEquiv M t ∈ (M.tensor A).piece p q)
      (fun p' q' m a hm ha => ?_) ?_ (fun x y hx hy => ?_) (fun c x hx => ?_) t ht
    · have := tmul_mem_piece M A hm (E.expand_mem _ _ a ha)
      rwa [add_sub_cancel, add_sub_cancel] at this
    · simp
    · simpa using add_mem hx hy
    · simpa using Submodule.smul_mem _ c hx

/-- The identification of `M ⊗ A'` with `M ⊗ A` commutes with the differentials. -/
theorem rightEquiv_d (t : ((outer e M).tensor A').carrier) :
    E.rightEquiv M (((outer e M).tensor A').d t) = (M.tensor A).d (E.rightEquiv M t) := by
  refine LinearMap.congr_fun (f := (E.rightEquiv M).toLinearMap ∘ₗ ((outer e M).tensor A').d)
    (g := (M.tensor A).d ∘ₗ (E.rightEquiv M).toLinearMap) (tensor_ext _ _ fun m a => ?_) t
  show E.rightHom M (tmul (outer e M) A' (M.d m) a + tmul (outer e M) A' (M.sign m) (A'.d a)) =
    tmul M A (M.d m) (E.incl a) + tmul M A (M.sign m) (A.d (E.incl a))
  rw [map_add]
  exact congrArg (_ + tmul M A (M.sign m) ·) (E.expand_d a)

end VariableExtension

end FoamCat

end

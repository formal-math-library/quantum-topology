import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLine

/-!
# Operators on polynomial values with coefficients in one object

Let `G` have polynomial values in `t` on the morphisms out of `U`, and let `τ` be an endomorphism
of `G W` that extends `t` to the morphisms `U ⟶ W`.  For an endomorphism `T` of `W` we describe
the cokernel of `τ - G T` on morphisms out of `G U`: the operator is injective and every class of
the cokernel is a constant.  This is the presentation on an affine line of the sheaf with
operator `T`.

## Main results

* `LanglandsTheory.LineStep.exists_map_add_comp`: constants represent the cokernel.
* `LanglandsTheory.LineStep.eq_zero_of_comp_sub_eq_zero`: the operator is injective.
-/

namespace LanglandsTheory.LineStep

open CategoryTheory Category

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E] {G : D ⥤ E}
  [G.Additive] {U W : D} {t : End (G.obj U)} (h : G.PolynomialAt t) (T : W ⟶ W)
  {τ : G.obj W ⟶ G.obj W} (hτ : ∀ f : U ⟶ W, G.map f ≫ τ = t ≫ G.map f)

include hτ in
/-- The operator on a polynomial. -/
theorem polynomialHom_comp_sub (p : ℕ →₀ (U ⟶ W)) :
    G.polynomialHom t W p ≫ (τ - G.map T) =
      G.polynomialHom t W (p.mapDomain (· + 1) - p.mapRange (· ≫ T) Limits.zero_comp) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, Finsupp.mapRange_add fun _ _ => Preadditive.add_comp _ _ _ _ _ _,
      map_add, Preadditive.add_comp, ha, hb, map_sub, map_sub, map_sub, map_add, map_add]
    abel
  | single n f =>
    rw [Finsupp.mapDomain_single, Finsupp.mapRange_single, map_sub, G.polynomialHom_single,
      G.polynomialHom_single, G.polynomialHom_single, pow_succ', End.mul_def, assoc,
      Preadditive.comp_sub, hτ, G.map_comp, assoc, Preadditive.comp_sub]

include h hτ

/-- The operator is injective. -/
theorem eq_zero_of_comp_sub_eq_zero {x : G.obj U ⟶ G.obj W} (hx : x ≫ (τ - G.map T) = 0) :
    x = 0 := by
  obtain ⟨p, rfl⟩ := (h.bijective W).2 x
  rw [polynomialHom_comp_sub T hτ] at hx
  have e := (h.bijective W).1 (hx.trans (map_zero _).symm)
  have step : ∀ k, p (k + 1) = 0 → p k = 0 := fun k hk => by
    have ek := DFunLike.congr_fun e (k + 1)
    rw [Finsupp.sub_apply, Finsupp.mapDomain_apply (add_left_injective 1),
      Finsupp.mapRange_apply, hk, Limits.zero_comp, sub_zero] at ek
    exact ek
  have key : ∀ j k, p.support.sup id < k + j → p k = 0 := by
    intro j
    induction j with
    | zero =>
      exact fun k hk => Finsupp.notMem_support_iff.1 fun hs =>
        (Finset.le_sup (f := id) hs).not_gt (by simpa using hk)
    | succ j ih => exact fun k hk => step k (ih (k + 1) (by omega))
  have hp : p = 0 := Finsupp.ext fun k => key (p.support.sup id + 1) k (by omega)
  rw [hp, map_zero]

/-- **Every class of the cokernel is a constant.** -/
theorem exists_map_add_comp (x : G.obj U ⟶ G.obj W) :
    ∃ (v : U ⟶ W) (z : G.obj U ⟶ G.obj W), x = G.map v + z ≫ (τ - G.map T) := by
  obtain ⟨p, rfl⟩ := (h.bijective W).2 x
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨v, z, e⟩ := ha
    obtain ⟨v', z', e'⟩ := hb
    refine ⟨v + v', z + z', ?_⟩
    rw [map_add, e, e', G.map_add, Preadditive.add_comp]
    abel
  | single n f =>
    rw [G.polynomialHom_single]
    induction n generalizing f with
    | zero => exact ⟨f, 0, by simp [End.one_def]⟩
    | succ n ih =>
      obtain ⟨v, z, e⟩ := ih (f ≫ T)
      refine ⟨v, z + (t ^ n : End (G.obj U)) ≫ G.map f, ?_⟩
      rw [Preadditive.add_comp, ← add_assoc, ← e, assoc, Preadditive.comp_sub, hτ, G.map_comp,
        Preadditive.comp_sub, pow_succ', End.mul_def, assoc]
      abel

end LanglandsTheory.LineStep

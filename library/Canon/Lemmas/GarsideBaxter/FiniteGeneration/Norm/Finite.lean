/-
Finite cohomology of smash products from norms of classes.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.ComapComp
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Avoidance
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.SmashStep

/-!
# Finite cohomology of a smash product from norms

Let `A` be a smash product of `K` and a finite group `Γ`.  If every class of `K` of even positive
degree has a norm, a class of `A` restricting to the product of its conjugates, and the cohomology
of `K` is finite, then the norms of finitely many polynomials in generating classes restrict to
classes over which the cohomology of `K` is finite, and the step theorem applies.

* `GarsideBaxter.FiniteGeneration.SmashData.hasFiniteCohomology_of_norm`: the result.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K A Γ : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring A] [HopfAlgebra k A]
  [Group Γ] [Fintype Γ]

/-- A class of degree zero is a scalar. -/
theorem EvenClass.element_eq_algebraMap {H : Type u} [Ring H] [HopfAlgebra k H]
    (c : EvenClass k H) (hc : c.degree = 0) :
    ∃ r : k, c.element = algebraMap k (Bialgebra.CohomologyAlgebra k H) r := by
  obtain ⟨d, he, x⟩ := c
  subst hc
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  let o : Bialgebra.trivialModule k H := (Bialgebra.trivialModuleEquiv k H).symm 1
  refine ⟨Bialgebra.trivialModuleEquiv k H (f.hom o), ?_⟩
  have hf : f = Bialgebra.trivialModuleEquiv k H (f.hom o) • 𝟙 _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x =>
      (Bialgebra.trivialModuleEquiv k H).injective ?_)
    have hx : x = algebraMap k H (Bialgebra.trivialModuleEquiv k H x) • o :=
      (Bialgebra.trivialModuleEquiv k H).injective (by
        rw [Bialgebra.trivialModuleEquiv_smul, Bialgebra.counit_algebraMap,
          LinearEquiv.apply_symm_apply, mul_one])
    conv_lhs => rw [hx, map_smul, Bialgebra.trivialModuleEquiv_smul, Bialgebra.counit_algebraMap]
    show _ = Bialgebra.trivialModuleEquiv k H
      (algebraMap k H (Bialgebra.trivialModuleEquiv k H (f.hom o)) • x)
    rw [Bialgebra.trivialModuleEquiv_smul, Bialgebra.counit_algebraMap]
    exact mul_comm _ _
  conv_lhs => rw [EvenClass.element, hf, Ext.mk₀_smul, Bialgebra.of_smul]
  rw [Algebra.algebraMap_eq_smul_one, ExtAlgebra.one_def]

/-- Values of polynomials in classes which are themselves values of polynomials. -/
theorem classEval_eq_aeval {H : Type u} [Ring H] [HopfAlgebra k H] {ι κ : Type*}
    {χ : ι → EvenClass k H} {χ' : κ → EvenClass k H} (g : ι → MvPolynomial κ k)
    (hg : ∀ i, (χ i).element = classEval χ' (g i)) (p : MvPolynomial ι k) :
    classEval χ p = classEval χ' (MvPolynomial.aeval g p) :=
  AlgHom.congr_fun (show classEval χ = (classEval χ').comp (MvPolynomial.aeval g) from
    MvPolynomial.algHom_ext fun i => by
      rw [classEval_X, AlgHom.comp_apply, MvPolynomial.aeval_X, hg]) p

namespace SmashData

/-- The action of the unit is the identity. -/
theorem act_one (D : SmashData k K A Γ) (a : K) : D.act 1 a = a := D.incl_injective (by
  have h := D.point_mul_incl 1 a
  rw [map_one, one_mul, mul_one] at h
  exact h.symm)

/-- The action is multiplicative. -/
theorem act_mul (D : SmashData k K A Γ) (g h : Γ) (a : K) :
    D.act (g * h) a = D.act g (D.act h a) := D.incl_injective (by
  have e : D.incl (D.act (g * h) a) * D.point (g * h) =
      D.incl (D.act g (D.act h a)) * D.point (g * h) := by
    rw [← D.point_mul_incl, map_mul, mul_assoc, D.point_mul_incl, ← mul_assoc, D.point_mul_incl,
      mul_assoc]
  have e' := congrArg (· * D.point (g * h)⁻¹) e
  simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using e')

/-- Classes over which the cohomology of `K` is finite, with the conjugates of the classes of a
finite family of positive degree. -/
theorem exists_conjugates (D : SmashData k K A Γ) (hK : HasFiniteCohomology k K) :
    ∃ (n : ℕ) (χ : Fin n → EvenClass k K), (∀ i, 0 < (χ i).degree) ∧
      ∀ V : ModuleCat.{u} K, FiniteDimensional k V →
        IsFiniteOver (fun j : Fin n × Γ => (χ j.1).comap (D.act j.2)) V := by
  classical
  obtain ⟨n, χ, hχ⟩ := hK
  let e := Fintype.equivFin {i : Fin n // 0 < (χ i).degree}
  refine ⟨_, fun i => χ (e.symm i).1, fun i => (e.symm i).2, fun V hV => ?_⟩
  have hg : ∀ i, ∃ q : MvPolynomial (Fin (Fintype.card {i : Fin n // 0 < (χ i).degree}) × Γ) k,
      (χ i).element = classEval (fun j => (χ (e.symm j.1).1).comap (D.act j.2)) q := fun i => by
    by_cases hi : 0 < (χ i).degree
    · refine ⟨MvPolynomial.X (e ⟨i, hi⟩, 1), ?_⟩
      have h1 : D.act 1 = BialgHom.id k K := BialgHom.ext D.act_one
      rw [classEval_X, EvenClass.element_comap, h1, comapHom_id, AlgHom.id_apply,
        e.symm_apply_apply]
    · obtain ⟨r, hr⟩ := (χ i).element_eq_algebraMap (Nat.eq_zero_of_not_pos hi)
      exact ⟨algebraMap k _ r, by rw [hr, AlgHom.commutes]⟩
  choose q hq using hg
  exact IsFiniteOver.of_classEval q hq (hχ V hV)

/-- Conjugating a polynomial in the conjugates of classes renames the variables. -/
theorem comapHom_act_classEval (D : SmashData k K A Γ) {n : ℕ} (χ : Fin n → EvenClass k K) (g : Γ)
    (p : MvPolynomial (Fin n × Γ) k) :
    comapHom (D.act g) (classEval (fun j => (χ j.1).comap (D.act j.2)) p) =
      classEval (fun j => (χ j.1).comap (D.act j.2))
        (MvPolynomial.rename (fun j => (j.1, j.2 * g)) p) := by
  rw [comapHom_classEval, MvPolynomial.rename_eq_aeval]
  refine (classEval_eq_aeval (χ' := fun j : Fin n × Γ => (χ j.1).comap (D.act j.2))
    (fun j => MvPolynomial.X (j.1, j.2 * g)) (fun j => ?_) p).trans ?_
  · rw [classEval_X, EvenClass.element_comap, EvenClass.element_comap, EvenClass.element_comap,
      ← AlgHom.comp_apply, ← comapHom_comp]
    exact congrArg (fun f => comapHom f (χ j.1).element)
      (BialgHom.ext fun a => (D.act_mul j.2 g a).symm)
  · rfl

/-- A homogeneous polynomial in even classes of positive weight gives a class of positive
degree. -/
theorem _root_.GarsideBaxter.FiniteGeneration.exists_evenClass_pos {H : Type u} [Ring H]
    [HopfAlgebra k H] {J : Type*} (c : J → EvenClass k H) {b : MvPolynomial J k} {d : ℕ}
    (hd : 0 < d) (hb : b.IsWeightedHomogeneous (fun j => (c j).degree) d) :
    ∃ β : EvenClass k H, 0 < β.degree ∧ β.element = classEval c b := by
  by_cases h0 : b = 0
  · exact ⟨⟨2, even_two, 0⟩, two_pos, by rw [h0, map_zero]; exact map_zero (ExtAlgebra.of 2)⟩
  · obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
    have heven : Even d := by
      rw [← hb he, Finsupp.weight_apply, Finsupp.sum]
      exact Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun j _ =>
        (c j).even.mul_left _
    obtain ⟨β, hdeg, hβ⟩ := exists_evenClass_of_isWeightedHomogeneous c heven hb
    exact ⟨β, hdeg ▸ hd, hβ⟩

/-- **Finite cohomology of a smash product from norms.** -/
theorem hasFiniteCohomology_of_norm [FiniteDimensional k K] (D : SmashData k K A Γ)
    (hΓ : HasFiniteCohomology k (MonoidAlgebra k Γ)) (hK : HasFiniteCohomology k K)
    (hnorm : ∀ β : EvenClass k K, 0 < β.degree → ∃ ψ : EvenClass k A, 0 < ψ.degree ∧
      (ψ.comap D.incl).element =
        classEval (fun g => β.comap (D.act g)) (∏ g, MvPolynomial.X g)) :
    HasFiniteCohomology k A := by
  obtain ⟨n, χ, hpos, hχ⟩ := D.exists_conjugates hK
  let _ : MulAction Γ (Fin n × Γ) :=
    { smul := fun g j => (j.1, j.2 * g⁻¹)
      one_smul := fun j => show (j.1, j.2 * (1 : Γ)⁻¹) = j by rw [inv_one, mul_one]
      mul_smul := fun g h j => show (j.1, j.2 * (g * h)⁻¹) = (j.1, j.2 * h⁻¹ * g⁻¹) by
        rw [mul_inv_rev, mul_assoc] }
  obtain ⟨m, b, d, hd, hb, hfin⟩ := exists_finite_aeval_norm (k := k) (Γ := Γ)
    (w := fun j : Fin n × Γ => (χ j.1).degree) (fun j => hpos j.1) (fun g j => rfl)
  choose β hβd hβ using fun t => exists_evenClass_pos
    (fun j : Fin n × Γ => (χ j.1).comap (D.act j.2)) (hd t) (hb t)
  choose ψ hψd hψ using fun t => hnorm (β t) (hβd t)
  refine D.hasFiniteCohomology hΓ ψ hψd fun W hW => IsFiniteOver.of_aeval _ hfin (fun t => ?_)
    (hχ W hW)
  rw [hψ, ← Equiv.prod_comp (Equiv.inv Γ)
    (fun g => MvPolynomial.rename (fun j : Fin n × Γ => g • j) (b t))]
  refine (classEval_eq_aeval (χ' := fun j : Fin n × Γ => (χ j.1).comap (D.act j.2))
    (fun g => MvPolynomial.rename (fun j : Fin n × Γ => g⁻¹ • j) (b t)) (fun g => ?_) _).trans ?_
  · rw [EvenClass.element_comap, hβ, comapHom_act_classEval]
    refine congrArg (fun f => classEval _ (MvPolynomial.rename f (b t))) (funext fun j => ?_)
    show _ = (j.1, j.2 * g⁻¹⁻¹)
    rw [inv_inv]
  · rw [map_prod]
    simp only [MvPolynomial.aeval_X, Equiv.inv_apply]

end SmashData

end GarsideBaxter.FiniteGeneration

end

/-
Field theories of dimension 0|1 under a dilation of the odd coordinate.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Operations

/-!
# Dilations of the odd coordinate

A dilation `θ ↦ a θ` of the odd line by an even function `a` multiplies the differentials of
functions by `a`, so a form of degree `k` by `a ^ k`.  So the values of a field theory on connected
families are multiplied by `a ^ k` under all dilations if and only if its form has degree `k`.

## Main results

* `FurtherTheorems.StolzTeichner.onGlobal_dilation`: the pull-back of a form of degree `k`.
* `FurtherTheorems.StolzTeichner.value_single_dilation`: the values of a theory of degree `k`.
* `FurtherTheorems.StolzTeichner.closedForm_eq_zero_of_dilation`: the form of a theory that a dilation
  multiplies by a number.
-/

open CategoryTheory Manifold Supermanifold
open Supermanifold.EuclideanFieldTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S : Supermanifold.{u}}

/-- A monomial of a family whose odd coordinate is dilated. -/
theorem monomial_dilation {P Q : OddPath I X S} {a : S.functions ⊤}
    (ha : (S.functions ⊤).parity a = a)
    (h0 : ∀ f, (Q.onGlobal f).const = (P.onGlobal f).const)
    (h1 : ∀ f, (Q.onGlobal f).coeff = a * (P.onGlobal f).coeff) {k : ℕ}
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (g : Fin k → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    Q.monomial f g = a ^ k * P.monomial f g := by
  have hc : ∀ b, Commute a b := fun b => (S.functions ⊤).even_comm _ b ha
  have hp : ∀ (j : ℕ) (d : Fin j → S.functions ⊤),
      (List.ofFn fun i => a * d i).prod = a ^ j * (List.ofFn d).prod := by
    intro j
    induction j with
    | zero => intro d; simp
    | succ j ih =>
      intro d
      rw [List.ofFn_succ, List.prod_cons, ih fun i => d i.succ, List.ofFn_succ (f := d),
        List.prod_cons, mul_assoc, ← mul_assoc (d 0), ← ((hc (d 0)).pow_left j).eq, pow_succ']
      simp only [mul_assoc]
  simp only [OddPath.monomial, h0, h1, hp]
  rw [← mul_assoc _ (a ^ k), ← ((hc _).pow_left k).eq, mul_assoc]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] (U : UniversalOddPath I X)

/-- **A dilation by `a` multiplies a form of degree `k` by `a ^ k`.** -/
theorem onGlobal_dilation {φ ψ : Supermanifold.Hom S U.base} {a : S.functions ⊤}
    (ha : (S.functions ⊤).parity a = a)
    (h0 : ∀ f, ((U.eval.comp ψ).onGlobal f).const = ((U.eval.comp φ).onGlobal f).const)
    (h1 : ∀ f, ((U.eval.comp ψ).onGlobal f).coeff = a * ((U.eval.comp φ).onGlobal f).coeff)
    {k : ℕ} {b : U.base.functions ⊤} (hb : ∀ q, q ≠ k → (U.forms b).1 q = 0) :
    ψ.onGlobal b = a ^ k * φ.onGlobal b := by
  refine (U.eval.comp φ).ext_of_const_mul fun x => ?_
  obtain ⟨χ, hχ, ⟨R⟩⟩ := U.exists_eq_sum_monomial b x
  refine ⟨χ, hχ, ?_⟩
  have e : ψ.onGlobal.toAlgHom ((U.eval.onGlobal χ).const * b) =
      a ^ k * φ.onGlobal.toAlgHom ((U.eval.onGlobal χ).const * b) := by
    rw [R.eq_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hq : q = k := by
      by_contra hq
      exact (R.size_eq_zero q (hb q hq) ▸ s : Fin 0).elim0
    subst hq
    exact (U.eval.onGlobal_monomial ψ _ _).trans ((monomial_dilation ha h0 h1 _ _).trans
      (congrArg _ (U.eval.onGlobal_monomial φ _ _).symm))
  have hc : ∀ z, Commute a z := fun z => (S.functions ⊤).even_comm _ z ha
  rw [map_mul, map_mul] at e
  rw [← mul_assoc, ← ((hc _).pow_left k).eq, mul_assoc, (U.eval.comp_onGlobal φ χ).1]
  refine Eq.trans ?_ e
  refine congrArg (· * _) ?_
  exact (U.eval.comp_onGlobal φ χ).1.symm.trans ((h0 χ).symm.trans (U.eval.comp_onGlobal ψ χ).1)

omit [I.Boundaryless] [T2Space X] in
/-- The homogeneous parts of a function on a universal base. -/
theorem exists_homogeneous_parts (b : U.base.functions ⊤) :
    ∃ c : ℕ → U.base.functions ⊤, (∀ q, (U.forms (c q)).1 = Pi.single q ((U.forms b).1 q)) ∧
      b = ∑ q ∈ Finset.range (Module.finrank ℝ E + 1), c q := by
  have h : ∀ q, (Pi.single q ((U.forms b).1 q) :
      ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) ∈ allForms I X := fun q r => by
    by_cases hr : r = q
    · subst hr
      rw [Pi.single_eq_same]
      exact (U.forms b).2 r
    · rw [Pi.single_eq_of_ne hr]
      exact zero_mem _
  refine ⟨fun q => U.forms.symm ⟨_, h q⟩, fun q => by rw [LinearEquiv.apply_symm_apply], ?_⟩
  refine U.ext_forms fun q => ?_
  simp only [map_sum, Submodule.coe_sum, Finset.sum_apply, LinearEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single q, Pi.single_eq_same]
  · exact fun r _ hr => Pi.single_eq_of_ne hr.symm _
  · intro hq
    rw [Pi.single_eq_same]
    exact eq_zero_of_finrank_lt (by simpa [Nat.lt_succ_iff] using hq) _

/-- **A dilation by a number `c` multiplies the part of degree `q` of a form by `c ^ q`.** -/
theorem forms_onGlobal_dilation {ψ : Supermanifold.Hom U.base U.base} {c : ℝ}
    (h0 : ∀ f, ((U.eval.comp ψ).onGlobal f).const = (U.eval.onGlobal f).const)
    (h1 : ∀ f, ((U.eval.comp ψ).onGlobal f).coeff =
      algebraMap ℝ (U.base.functions ⊤) c * (U.eval.onGlobal f).coeff)
    (b : U.base.functions ⊤) (q : ℕ) :
    (U.forms (ψ.onGlobal b)).1 q = c ^ q • (U.forms b).1 q := by
  obtain ⟨d, hd, hb⟩ := exists_homogeneous_parts U b
  have e : ∀ r, ψ.onGlobal (d r) = c ^ r • d r := fun r => by
    refine (onGlobal_dilation U (φ := Supermanifold.Hom.id U.base)
      (AlgEquiv.commutes (U.base.functions ⊤).parity c) ?_ ?_ (k := r) fun s hs => ?_).trans ?_
    · exact fun f => (h0 f).trans (by rw [OddPath.comp_id])
    · exact fun f => (h1 f).trans (by rw [OddPath.comp_id])
    · rw [hd, Pi.single_eq_of_ne hs]
    · rw [Hom.onGlobal_id_apply, ← map_pow, ← Algebra.smul_def]
  have e' : ψ.onGlobal b =
      ∑ r ∈ Finset.range (Module.finrank ℝ E + 1), c ^ r • d r := by
    conv_lhs => rw [hb]
    exact (map_sum ψ.onGlobal.toAlgHom _ _).trans (Finset.sum_congr rfl fun r _ => e r)
  rw [e', hb]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, Finset.smul_sum, hd]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : q = r
  · rw [hr]
  · rw [Pi.single_eq_of_ne hr, smul_zero, smul_zero]

end Families

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {n : ℤ}

/-- **The values of a theory whose form has degree `k`** are multiplied by `a ^ k` when the odd
coordinate is multiplied by `a`. -/
theorem value_single_dilation {Φ : EuclideanFieldTheory n I X} {k : ℕ}
    (hΦ : ∀ q, q ≠ k → Φ.closedForm.1 q = 0) {S : Supermanifold.{u}} {P Q : OddPath I X S}
    {a : S.functions ⊤} (ha : (S.functions ⊤).parity a = a)
    (h0 : ∀ f, (Q.onGlobal f).const = (P.onGlobal f).const)
    (h1 : ∀ f, (Q.onGlobal f).coeff = a * (P.onGlobal f).coeff) :
    Φ.onPath Q = a ^ k * Φ.onPath P := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  rw [value_single_of_universal U Φ Q, value_single_of_universal U Φ P]
  refine onGlobal_dilation U ha ?_ ?_ fun q hq => ?_
  · rw [U.comp_classify, U.comp_classify]
    exact h0
  · rw [U.comp_classify, U.comp_classify]
    exact h1
  · rw [← closedForm_eq_forms U]
    exact hΦ q hq

/-- **The form of a theory that a dilation multiplies by a number** has only the degrees in which
the dilation does so. -/
theorem closedForm_eq_zero_of_dilation {Φ : EuclideanFieldTheory n I X} (U : UniversalOddPath I X)
    {Q : OddPath I X U.base} {c r : ℝ}
    (h0 : ∀ f, (Q.onGlobal f).const = (U.eval.onGlobal f).const)
    (h1 : ∀ f, (Q.onGlobal f).coeff =
      algebraMap ℝ (U.base.functions ⊤) c * (U.eval.onGlobal f).coeff)
    (h : Φ.onPath Q = r • Φ.onPath U.eval)
    {q : ℕ} (hq : c ^ q ≠ r) : Φ.closedForm.1 q = 0 := by
  rw [value_single_of_universal U Φ Q] at h
  have e := forms_onGlobal_dilation U (ψ := U.classify Q) (c := c)
    (by rw [U.comp_classify]; exact h0) (by rw [U.comp_classify]; exact h1)
    (Φ.onPath U.eval) q
  rw [h, map_smul, Submodule.coe_smul, Pi.smul_apply, ← closedForm_eq_forms U] at e
  have e' : (r - c ^ q) • Φ.closedForm.1 q = 0 := by rw [sub_smul, e, sub_self]
  exact (smul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hq.symm)

end FurtherTheorems.StolzTeichner

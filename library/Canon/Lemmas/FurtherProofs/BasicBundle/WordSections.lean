/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.WordFunctions
import Mathlib.RingTheory.Smooth.Basic

/-!
# Sections on words

The values of a linear form on a vacuum module are functions on words, and their derivatives are
given by the action on the module.  Functions of the words over smooth algebras that change with the
isomorphisms of bundles like the powers of such values extend to the words over all algebras.

## Main definitions

* `HopfAlgebra.CellDatum.WordFunction.formSection`: the values of a linear form.
* `HopfAlgebra.CellDatum.WordFunction.ChangesLike`: functions that change with the isomorphisms of
  bundles like a power of the values of a linear form.

## Main results

* `HopfAlgebra.CellDatum.WordFunction.IsDominant.mul`: functions that are not zero have a common
  word at which they are not zero.
* `HopfAlgebra.CellDatum.WordFunction.exists_changesLike`: **extension to words over all algebras.**
-/

noncomputable section

open LieAlgebra.AffineLaurent TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Polynomial nonZeroDivisors

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ} {E : C.Disc}

theorem IsRelated.trans {R : Type} [CommRing R] [Algebra ℂ R] {c c' : R}
    {u v w : List (ι × R ⊗[ℂ] C.A)} (h : D.IsRelated hκ hκs E c u v)
    (h' : D.IsRelated hκ hκs E c' v w) : D.IsRelated hκ hκs E (c * c') u w :=
  ⟨h.1.trans h'.1, fun ℓ N => by rw [h.2, h'.2, smul_smul, mul_pow]⟩

/-- A word can be deformed to the trivial word along a line. -/
theorem exists_deformation (v : List (ι × ℂ ⊗[ℂ] C.A)) : ∃ V : List (ι × ℂ[X] ⊗[ℂ] C.A),
    substWord (1 : ℂ) V = v ∧ D.IsRelated hκ hκs E 1 (substWord (0 : ℂ) V) [] := by
  induction v with
  | nil => exact ⟨[], rfl, isRelated_refl _⟩
  | cons p v ih =>
    obtain ⟨V, hV, h⟩ := ih
    obtain ⟨i, b⟩ := p
    obtain ⟨a, rfl⟩ : ∃ a : C.A, b = 1 ⊗ₜ a :=
      ⟨TensorProduct.lid ℂ C.A b, ((TensorProduct.lid ℂ C.A).symm_apply_apply b).symm⟩
    refine ⟨[(i, Polynomial.X ⊗ₜ a)] ++ V, ?_, ?_⟩
    · rw [substWord_append, hV]
      simp [substWord, mapBase]
    · rw [substWord_append]
      have h1 := ((isTangent_singleton i a).isRelated_zero.append_right (substWord 0 V)).trans h
      rwa [mul_one] at h1

/-- Words over an algebra come from words over a polynomial ring. -/
theorem exists_mapBase_eq {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A)) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R)
      (w' : List (ι × MvPolynomial (Fin n) ℂ ⊗[ℂ] C.A)), mapBase p w' = w := by
  obtain ⟨M, hM, h⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {b | ∃ i, (i, b) ∈ w} ((List.finite_toSet (w.map Prod.snd)).subset fun b ⟨i, hi⟩ =>
      List.mem_map.2 ⟨_, hi, rfl⟩)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℂ) (M := M)
  let p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R := MvPolynomial.aeval fun i => (s i : R)
  have hp (m : M) : ∃ P, p P = m := by
    have hm : m ∈ Submodule.span ℂ (Set.range s) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ i⟩
    | zero => exact ⟨0, map_zero p⟩
    | add m m' _ _ hm hm' =>
      obtain ⟨P, hP⟩ := hm
      obtain ⟨P', hP'⟩ := hm'
      exact ⟨P + P', by rw [map_add, hP, hP']; rfl⟩
    | smul c m _ hm =>
      obtain ⟨P, hP⟩ := hm
      exact ⟨c • P, by rw [map_smul, hP]; rfl⟩
  have hp' (t : M ⊗[ℂ] C.A) : ∃ b, Algebra.TensorProduct.map p (AlgHom.id ℂ C.A) b =
      M.subtype.rTensor C.A t := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add t t' ht ht' =>
      obtain ⟨b, hb⟩ := ht
      obtain ⟨b', hb'⟩ := ht'
      exact ⟨b + b', by rw [map_add, hb, hb', map_add]⟩
    | tmul m a =>
      obtain ⟨P, hP⟩ := hp m
      exact ⟨P ⊗ₜ a, by simp [hP]⟩
  obtain ⟨w', hw'⟩ : w ∈ Set.range (List.map
      (Prod.map (id : ι → ι) (Algebra.TensorProduct.map p (AlgHom.id ℂ C.A)))) := by
    rw [Set.range_list_map]
    intro x hx
    obtain ⟨t, ht⟩ := h ⟨x.1, hx⟩
    obtain ⟨b, hb⟩ := hp' t
    exact ⟨(x.1, b), Prod.ext rfl (hb.trans ht)⟩
  exact ⟨n, p, w', hw'⟩

namespace WordFunction

variable {θ : D.WordFunction hκ hκs E} {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ)
  (ψ : Module.Dual ℂ N.V)

variable (θ) in
/-- The values of a linear form at the vectors of words, for any vector in place of the vacuum. -/
def formSection (z : N.V) : θ.sections ℓ :=
  ⟨fun x => evalForm x.R ψ (N.operator E x.w (1 ⊗ₜ z)), fun x y f c hc => by
    have h := N.operator_map_tmul E f x.w z
    rw [← evalForm_rTensor, ← h]
    change evalForm y.R ψ (N.operator E (mapBase f x.w) _) = _
    rw [hc.2, LinearMap.smul_apply, map_smul, smul_eq_mul]⟩

variable {R : Type} [CommRing R] [Algebra ℂ R] {v : List (ι × R ⊗[ℂ] C.A)}

theorem app_formSection (z : N.V) (hv : θ.toFun R v ∈ R⁰) :
    app (formSection θ N ψ z) v hv = evalForm R ψ (N.operator E v (1 ⊗ₜ z)) :=
  rfl

variable {q : List (ι × ℂ[X] ⊗[ℂ] C.A)} {t : C.A ⊗[ℂ] PointDerivation ℂ H}
  (hq : D.IsTangent hκ hκs E q t)

include hq in
/-- The derivatives of the values of a linear form, times an element with square zero. -/
theorem mul_app_derivative_formSection (z : N.V) (hv : θ.toFun R v ∈ R⁰) {s : R} (hs : s * s = 0) :
    s * app (derivative hq (formSection θ N ψ z)) v hv =
      s * app (formSection θ N ψ (N.act E t z)) v hv := by
  have h1 := app_append (formSection θ N ψ z) hq hs hv
  rw [app_formSection, N.operator_append, (hq _ _ hs).2, Module.End.mul_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul, map_add, map_add,
    map_smul, map_smul, smul_eq_mul, app_formSection, add_right_inj] at h1
  exact h1.symm

/-- The derivatives of the values of a linear form. -/
theorem derivative_formSection (z : N.V) :
    derivative hq (formSection θ N ψ z) = formSection θ N ψ (N.act E t z) := by
  refine ext_app fun p => ?_
  have h1 := mul_app_derivative_formSection (R := DualNumber p.R) N ψ hq z (mem_dual p.mem)
    DualNumber.eps_mul_eps
  rw [app_dual _ p.mem, app_dual _ p.mem] at h1
  simpa using congrArg TrivSqZeroExt.snd h1

section Action

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

theorem prod_action_formSection (s : List (C.A × PointDerivation ℂ H)) (z : N.V) :
    (s.map fun p => action θ ℓ hD (p.1 ⊗ₜ p.2)).prod (formSection θ N ψ z) =
      formSection θ N ψ ((s.map fun p => N.act E (p.1 ⊗ₜ p.2)).prod z) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨q, hq⟩ := exists_isTangent (hκ := hκ) (hκs := hκs) (E := E) hD (p.1 ⊗ₜ p.2)
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, List.map_cons, List.prod_cons,
      Module.End.mul_apply, action_eq hD hq, derivative_formSection N ψ hq]

end Action

/-- The product of two functions on words. -/
def mul (θ θ' : D.WordFunction hκ hκs E) : D.WordFunction hκ hκs E where
  toFun R _ _ w := θ.toFun R w * θ'.toFun R w
  map f _ _ h := by rw [map_mul, θ.map f h, θ'.map f h]

/-- The function of the words that end in a given word. -/
def translate (θ : D.WordFunction hκ hκs E) (γ : List (ι × ℂ ⊗[ℂ] C.A)) :
    D.WordFunction hκ hκs E where
  toFun R _ _ w := θ.toFun R (w ++ mapBase (Algebra.ofId ℂ R) γ)
  map {R S} _ _ _ _ f v w h := θ.map f (by
    have h1 : f.comp (Algebra.ofId ℂ R) = Algebra.ofId ℂ S := Subsingleton.elim _ _
    rw [mapBase_append, mapBase_mapBase, h1]
    exact h.append_right _)

variable (E) in
/-- The values of a linear form at words. -/
def ofForm {k : ℕ} (N : D.VacuumModule hκ hκs k) (χ : Module.Dual ℂ N.V) :
    D.WordFunction hκ hκs E where
  toFun R _ _ w := N.value E χ w
  map f v w h := by
    refine (N.value_map E f χ v).symm.trans ?_
    rw [N.value_eq_operator, N.value_eq_operator]
    change evalForm _ χ (N.operator E (mapBase f v) _) = _
    rw [h.2, one_pow, one_smul]

/-- Functions that do not vanish at all words that end in a given word. -/
def IsDominant (θ : D.WordFunction hκ hκs E) : Prop :=
  ∀ w, ∃ v, θ.toFun ℂ (v ++ w) ≠ 0

theorem isDominant_ofForm [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {k : ℕ} (N : D.VacuumModule hκ hκs k)
    {χ : Module.Dual ℂ N.V} (hχ : χ ≠ 0) : (ofForm E N χ).IsDominant :=
  exists_value_append_ne_zero N E hD hχ

theorem IsDominant.translate {θ : D.WordFunction hκ hκs E} (h : θ.IsDominant)
    (γ : List (ι × ℂ ⊗[ℂ] C.A)) : (θ.translate γ).IsDominant := fun w => by
  obtain ⟨v, hv⟩ := h (w ++ γ)
  refine ⟨v, ?_⟩
  change θ.toFun ℂ (v ++ w ++ mapBase (Algebra.ofId ℂ ℂ) γ) ≠ 0
  rwa [show Algebra.ofId ℂ ℂ = AlgHom.id ℂ ℂ from Subsingleton.elim _ _, mapBase_id,
    List.append_assoc]

/-- **Two functions that are not zero have a common word at which they are not zero.** -/
theorem IsDominant.mul {θ θ' : D.WordFunction hκ hκs E} (h : θ.IsDominant) (h' : θ'.IsDominant) :
    (θ.mul θ').IsDominant := fun w => by
  obtain ⟨v, hv⟩ := h w
  obtain ⟨v', hv'⟩ := h' (v ++ w)
  obtain ⟨V, hV, hV₀⟩ := exists_deformation (D := D) (hκ := hκ) (hκs := hκs) (E := E) v'
  let W := V ++ mapBase Polynomial.CAlgHom (v ++ w)
  have hW (s : ℂ) (θ : D.WordFunction hκ hκs E) :
      (θ.toFun ℂ[X] W).eval s = θ.toFun ℂ (substWord s V ++ (v ++ w)) := θ.map (evalHom s) (by
    have h1 : (evalHom s).comp Polynomial.CAlgHom = AlgHom.id ℂ ℂ := Subsingleton.elim _ _
    rw [mapBase_append, mapBase_mapBase, h1, mapBase_id]
    exact isRelated_refl _)
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (θ.toFun ℂ[X] W * θ'.toFun ℂ[X] W).eval s ≠ 0 := by
    by_contra! h0
    have h1 : θ.toFun ℂ[X] W * θ'.toFun ℂ[X] W = 0 := Polynomial.funext fun s => by
      rw [h0, Polynomial.eval_zero]
    rcases mul_eq_zero.1 h1 with h1 | h1
    · refine hv ?_
      have h2 := hW 0 θ
      rw [h1, Polynomial.eval_zero] at h2
      rw [h2]
      refine (θ.map (AlgHom.id ℂ ℂ) ?_).symm
      rw [mapBase_id]
      exact hV₀.append_right _
    · exact hv' (by rw [← hV, ← hW, h1, Polynomial.eval_zero])
  rw [Polynomial.eval_mul, hW, hW, ← List.append_assoc] at hs
  exact ⟨_, hs⟩

/-- A function on words **changes like** a linear form `φ` on the vacuum module of level one if its
values at words that glue isomorphic bundles differ by the power `ℓ` of the quotient of the values
of `φ`. -/
def ChangesLike (N₁ : D.VacuumModule hκ hκs 1) (φ : Module.Dual ℂ N₁.V) (h : θ.sections ℓ) : Prop :=
  ∀ (R R' S : Type) [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] [CommRing S]
    [Algebra ℂ S] (f : R →ₐ[ℂ] S) (f' : R' →ₐ[ℂ] S) (w : List (ι × R ⊗[ℂ] C.A))
    (w' : List (ι × R' ⊗[ℂ] C.A)) (hw : θ.toFun R w ∈ R⁰) (hw' : θ.toFun R' w' ∈ R'⁰),
    C.GluesSame (D.word (mapBase f w)) (D.word (mapBase f' w')) →
    f (app h w hw) * f' (N₁.value E φ w') ^ ℓ = f' (app h w' hw') * f (N₁.value E φ w) ^ ℓ

/-- Equal points glue the same bundle. -/
theorem gluesSame_of_eq {g g' : Points ℂ H (R ⊗[ℂ] C.A)} (h : g = g') : C.GluesSame g g' :=
  ⟨1, 1, by rw [map_one, map_one, one_mul, mul_one, h]⟩

/-- Words over domains which become regular are regular. -/
theorem mem_of_mapBase_eq {S : Type} [CommRing S] [Algebra ℂ S] [IsDomain R] [Nontrivial S]
    {f : R →ₐ[ℂ] S} {w : List (ι × S ⊗[ℂ] C.A)} (hv : mapBase f v = w) (hw : θ.toFun S w ∈ S⁰) :
    θ.toFun R v ∈ R⁰ := by
  refine mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero hw ?_
  rw [← hv, ← θ.map f (isRelated_refl _), h0, map_zero]

/-- **Extension to words over all algebras**: a function of the words over smooth algebras that
changes like a linear form `φ` is given by a function on the words over all algebras. -/
theorem exists_changesLike (N₁ : D.VacuumModule hκ hκs 1) {φ : Module.Dual ℂ N₁.V}
    (hφ : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A)),
      θ.toFun R w ∈ R⁰ → N₁.value E φ w ∈ R⁰)
    (F : ∀ (R : Type) [CommRing R] [Algebra ℂ R], List (ι × R ⊗[ℂ] C.A) → R)
    (hF : ∀ (R R' S : Type) [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] [CommRing S]
      [Algebra ℂ S] [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ R'] (f : R →ₐ[ℂ] S) (f' : R' →ₐ[ℂ] S)
      (w : List (ι × R ⊗[ℂ] C.A)) (w' : List (ι × R' ⊗[ℂ] C.A)), θ.toFun R w ∈ R⁰ →
      θ.toFun R' w' ∈ R'⁰ → C.GluesSame (D.word (mapBase f w)) (D.word (mapBase f' w')) →
      f (F R w) * f' (N₁.value E φ w') ^ ℓ = f' (F R' w') * f (N₁.value E φ w) ^ ℓ) :
    ∃ h : θ.sections ℓ, ChangesLike N₁ φ h ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] (w : List (ι × R ⊗[ℂ] C.A))
        (hw : θ.toFun R w ∈ R⁰), app h w hw = F R w := by
  choose n p v hv using fun x : θ.Point => exists_mapBase_eq x.w
  have hsm (k : ℕ) : Algebra.Smooth ℂ (MvPolynomial (Fin k) ℂ) := {}
  have hreg (x : θ.Point) (_ : Nontrivial x.R) :
      θ.toFun _ (v x) ∈ (MvPolynomial (Fin (n x)) ℂ)⁰ := mem_of_mapBase_eq (hv x) x.mem
  have hval {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
      (w : List (ι × R ⊗[ℂ] C.A)) : N₁.value E φ (mapBase f w) = f (N₁.value E φ w) :=
    N₁.value_map E f φ w
  let h₀ (x : θ.Point) : x.R := p x (F _ (v x))
  have hlaw (x y : θ.Point) (S : Type) [CommRing S] [Algebra ℂ S] (f : x.R →ₐ[ℂ] S)
      (f' : y.R →ₐ[ℂ] S) (hg : C.GluesSame (D.word (mapBase f x.w)) (D.word (mapBase f' y.w))) :
      f (h₀ x) * f' (N₁.value E φ y.w) ^ ℓ = f' (h₀ y) * f (N₁.value E φ x.w) ^ ℓ := by
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have h1 := hF _ _ S (f.comp (p x)) (f'.comp (p y)) (v x) (v y)
      (hreg x f.toRingHom.domain_nontrivial) (hreg y f'.toRingHom.domain_nontrivial) (by
        rwa [← mapBase_mapBase, ← mapBase_mapBase, hv, hv])
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      ← hval (p y) (v y), ← hval (p x) (v x), hv, hv] at h1
  refine ⟨⟨h₀, fun x y f c hc => ?_⟩, fun R R' S _ _ _ _ _ _ f f' w w' hw hw' =>
    hlaw ⟨R, w, hw⟩ ⟨R', w', hw'⟩ S f f', fun R _ _ _ w hw => ?_⟩
  · have h1 := hlaw x y y.R f (AlgHom.id ℂ y.R) (gluesSame_of_eq (by rw [hc.1, mapBase_id]))
    have h2 : f (N₁.value E φ x.w) = c * N₁.value E φ y.w := by
      rw [← hval, N₁.value_eq_operator, hc.2, pow_one, LinearMap.smul_apply, map_smul, smul_eq_mul,
        N₁.value_eq_operator]
    rw [h2, mul_pow, ← mul_assoc, mul_comm _ (c ^ ℓ)] at h1
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem (hφ y.R y.w y.mem) ℓ)).1 h1
  · let x : θ.Point := ⟨R, w, hw⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    have h1 := hF _ R R (p x) (AlgHom.id ℂ R) (v x) w (hreg x hR) hw
      (gluesSame_of_eq (by rw [hv, mapBase_id]))
    rw [← hval (p x) (v x), hv] at h1
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem (hφ R w hw) ℓ)).1 h1

end WordFunction

end HopfAlgebra.CellDatum

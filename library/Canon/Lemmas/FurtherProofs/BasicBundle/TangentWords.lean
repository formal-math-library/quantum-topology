/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.CurveOperators
import Mathlib.Tactic.Module

/-!
# Words tangent to functions with values in the Lie algebra

Each function on the overlap of two charts of a curve with values in the Lie algebra of a simply
connected group is the derivative of a word with one parameter.  To second order the commutators of
such words are given by the bracket, with a residue on the vacuum modules.

## Main definitions

* `HopfAlgebra.CellDatum.IsTangent`: the derivative of a word with one parameter.
* `HopfAlgebra.CellDatum.IsRelated`: words which differ by a number.

## Main results

* `HopfAlgebra.CellDatum.exists_isTangent`: **every function is the derivative of a word.**
* `HopfAlgebra.CellDatum.IsTangent.isRelated_bracket`: **the commutator.**
-/

noncomputable section

open TensorProduct WithConv
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Polynomial

/-- Powers of an element near one. -/
theorem one_add_pow_of_mul_self_eq_zero {R : Type*} [CommRing R] {a : R} (ha : a * a = 0) (n : ℕ) :
    (1 + a) ^ n = 1 + n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination n * ha

/-- The commutator of two elements near one. -/
theorem one_add_smul_mul_one_add_smul {R M : Type*} [CommRing R] [Ring M] [Algebra R M] {s s' r : R}
    (hs : s * s = 0) (hs' : s' * s' = 0) {x y z : M} (h : x * y - y * x = z + r • 1) :
    (1 + s • x) * (1 + s' • y) =
      (1 + s * s' * r) • ((1 + s' • y) * ((1 + s • x) * (1 + (s * s') • z))) := by
  have h1 : x * y = y * x + z + r • 1 := by rw [add_assoc, ← h]; abel
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    h1]
  match_scalars <;> grind

namespace HopfAlgebra

variable {k H A B : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B]

/-- Change of the algebra in the convolution algebra. -/
def convMap (f : A →ₐ[k] B) : WithConv (H →ₗ[k] A) →ₐ[k] WithConv (H →ₗ[k] B) where
  toFun φ := toConv (f.toLinearMap ∘ₗ φ.ofConv)
  map_one' := WithConv.ofConv_injective (LinearMap.ext fun _ => f.commutes _)
  map_mul' _ _ := WithConv.ofConv_injective (LinearMap.algHom_comp_convMul_distrib f _ _)
  map_zero' := WithConv.ofConv_injective (LinearMap.ext fun _ => map_zero f)
  map_add' _ _ := WithConv.ofConv_injective (LinearMap.ext fun _ => map_add f _ _)
  commutes' c := WithConv.ofConv_injective (LinearMap.ext fun _ =>
    (map_smul f c _).trans (congrArg (c • ·) (f.commutes _)))

theorem convMap_toConvForm (f : A →ₐ[k] B) (g : Points k H A) :
    convMap f g.toConvForm = (pointsMap k H f g).toConvForm :=
  rfl

variable (H A) in
/-- The tangent vectors at the unit with values in an algebra. -/
def tangentForm : A ⊗[k] PointDerivation k H →ₗ[k] WithConv (H →ₗ[k] A) :=
  (WithConv.linearEquiv k (H →ₗ[k] A)).symm.toLinearMap ∘ₗ
    TensorProduct.lift (LinearMap.smulRightₗ ∘ₗ PointDerivation.toForm k H).flip

theorem tangentForm_tmul (a : A) (x : PointDerivation k H) : tangentForm H A (a ⊗ₜ x) =
    a • convMap (Algebra.ofId k A) (toConv (PointDerivation.toForm k H x)) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun h => ?_)
  change PointDerivation.toForm k H x h • a = a * algebraMap k A (PointDerivation.toForm k H x h)
  rw [Algebra.smul_def, mul_comm]

/-- The bracket is the commutator. -/
theorem tangentForm_mul_sub_mul (a b : A) (x y : PointDerivation k H) :
    tangentForm H A (a ⊗ₜ x) * tangentForm H A (b ⊗ₜ y) -
        tangentForm H A (b ⊗ₜ y) * tangentForm H A (a ⊗ₜ x) =
      tangentForm H A ((a * b) ⊗ₜ ⁅x, y⁆) := by
  have h : toConv (PointDerivation.toForm k H ⁅x, y⁆) =
      toConv (PointDerivation.toForm k H x) * toConv (PointDerivation.toForm k H y) -
        toConv (PointDerivation.toForm k H y) * toConv (PointDerivation.toForm k H x) :=
    WithConv.ofConv_injective (LinearMap.ext fun a => PointDerivation.toForm_lie x y a)
  simp only [tangentForm_tmul, smul_mul_smul_comm, h, map_sub, map_mul, smul_sub, mul_comm b a]

/-- A tangent vector with parameters. -/
theorem smul_convMap_tangentForm {R : Type*} [CommRing R] [Algebra k R] (r : R) (a : A)
    (x : PointDerivation k H) :
    r • convMap (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
        (tangentForm H A (a ⊗ₜ x)) =
      (r ⊗ₜ[k] a) • convMap (Algebra.ofId k (R ⊗[k] A))
        (toConv (PointDerivation.toForm k H x)) := by
  rw [tangentForm_tmul]
  refine WithConv.ofConv_injective (LinearMap.ext fun h => ?_)
  change r • ((1 : R) ⊗ₜ[k] (a * algebraMap k A (PointDerivation.toForm k H x h))) =
    (r ⊗ₜ[k] a) * algebraMap k _ (PointDerivation.toForm k H x h)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm a, ← Algebra.smul_def,
    mul_comm (r ⊗ₜ[k] a), ← Algebra.smul_def, TensorProduct.tmul_smul]

end HopfAlgebra

namespace HopfAlgebra.CellDatum

section

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) {B : Type*} [CommRing B] [Algebra ℂ B]

/-- Root elements to first order. -/
theorem toConvForm_x_of_sq_eq_zero (i : ι) {b : B} (hb : b * b = 0) : (D.x i b).toConvForm =
    1 + b • convMap (Algebra.ofId ℂ B) (toConv (PointDerivation.toForm ℂ H (D.rootVector i))) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  have h1 := Polynomial.aeval_add_of_sq_eq_zero (D.root i a) 0 b (by rw [pow_two, hb])
  rw [zero_add] at h1
  change Polynomial.aeval b (D.root i a) = algebraMap ℂ B (Coalgebra.counit a) +
    b * algebraMap ℂ B ((D.root i a).coeff 1)
  rw [h1, mul_comm b, ← D.coeff_zero_root i]
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_derivative]

/-- The inverse of a word. -/
def invWord {R : Type*} [Neg R] (w : List (ι × R)) : List (ι × R) :=
  (w.map fun p => (p.1, -p.2)).reverse

theorem invWord_invWord {R : Type*} [InvolutiveNeg R] (w : List (ι × R)) :
    invWord (invWord w) = w := by
  simp [invWord, List.map_reverse, Function.comp_def]

theorem word_invWord (w : List (ι × B)) : D.word (invWord w) = (D.word w)⁻¹ := by
  simp [word, invWord, List.prod_inv_reverse, Function.comp_def, List.map_reverse, x_inv]

end

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ} (E : C.Disc)
  {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The operator of a letter zero. -/
theorem VacuumModule.operator_singleton_zero {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) (i : ι) :
    N.operator E [(i, (0 : R ⊗[ℂ] C.A))] = 1 := by
  have h := N.operator_singleton_of_sq_eq_zero E (R := R) (mul_zero 0) i 0
  rwa [TensorProduct.zero_tmul, zero_smul, add_zero] at h

/-- The operator of the inverse of a word. -/
theorem VacuumModule.operator_append_invWord {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ)
    (w : List (ι × R ⊗[ℂ] C.A)) : N.operator E (w ++ invWord w) = 1 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have h : p :: w ++ invWord (p :: w) = [p] ++ ((w ++ invWord w) ++ [(p.1, -p.2)]) := by
      simp [invWord]
    rw [h, N.operator_append, N.operator_append, ih, one_mul, ← N.operator_append,
      List.singleton_append, ← N.operator_singleton_add, add_neg_cancel, N.operator_singleton_zero]

/-- Change of parameters in a word on the curve. -/
def mapBase (f : R →ₐ[ℂ] S) (w : List (ι × R ⊗[ℂ] C.A)) : List (ι × S ⊗[ℂ] C.A) :=
  w.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A)))

theorem mapBase_append (f : R →ₐ[ℂ] S) (v w : List (ι × R ⊗[ℂ] C.A)) :
    mapBase f (v ++ w) = mapBase f v ++ mapBase f w :=
  List.map_append

theorem mapBase_mapBase {B : Type} [CommRing B] [Algebra ℂ B] (f : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] B)
    (w : List (ι × R ⊗[ℂ] C.A)) : mapBase g (mapBase f w) = mapBase (g.comp f) w := by
  rw [mapBase, mapBase, List.map_map]
  refine List.map_congr_left fun p _ => Prod.ext rfl ?_
  exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun r a => by simp :
    (Algebra.TensorProduct.map g (AlgHom.id ℂ C.A)).comp
      (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A)) =
        Algebra.TensorProduct.map (g.comp f) (AlgHom.id ℂ C.A)) p.2

theorem mapBase_id (w : List (ι × R ⊗[ℂ] C.A)) : mapBase (AlgHom.id ℂ R) w = w := by
  rw [mapBase, Algebra.TensorProduct.map_id]
  simp

/-- The word over `R` of a word with one parameter. -/
def substWord (s : R) (q : List (ι × ℂ[X] ⊗[ℂ] C.A)) : List (ι × R ⊗[ℂ] C.A) :=
  mapBase (Polynomial.aeval s) q

theorem mapBase_substWord (f : R →ₐ[ℂ] S) (s : R) (q : List (ι × ℂ[X] ⊗[ℂ] C.A)) :
    mapBase f (substWord s q) = substWord (f s) q := by
  rw [substWord, mapBase_mapBase, substWord, ← Polynomial.aeval_algHom]

variable (D hκ hκs) in
/-- A word with one parameter is **tangent** to a function with values in the Lie algebra if it is
trivial to order zero and this function to first order. -/
def IsTangent (q : List (ι × ℂ[X] ⊗[ℂ] C.A)) (t : C.A ⊗[ℂ] PointDerivation ℂ H) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (s : R), s * s = 0 →
    (D.word (substWord s q)).toConvForm = 1 + s • convMap
      (Algebra.TensorProduct.includeRight : C.A →ₐ[ℂ] R ⊗[ℂ] C.A) (tangentForm H C.A t) ∧
    ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ),
      N.operator E (substWord s q) = 1 + s • (N.act E t).baseChange R

theorem substWord_append (s : R) (q q' : List (ι × ℂ[X] ⊗[ℂ] C.A)) :
    substWord s (q ++ q') = substWord s q ++ substWord s q' :=
  List.map_append

variable {E} {q q' : List (ι × ℂ[X] ⊗[ℂ] C.A)} {t t' : C.A ⊗[ℂ] PointDerivation ℂ H}

theorem isTangent_nil : D.IsTangent hκ hκs E [] 0 := fun R _ _ s _ =>
  ⟨by
    rw [map_zero, map_zero, smul_zero, add_zero]
    exact Points.toConvForm_one, fun ℓ N => by
    rw [map_zero, LinearMap.baseChange_zero, smul_zero, add_zero]
    rfl⟩

theorem IsTangent.append (h : D.IsTangent hκ hκs E q t)
    (h' : D.IsTangent hκ hκs E q' t') :
    D.IsTangent hκ hκs E (q ++ q') (t + t') := fun R _ _ s hs => by
  have key {M : Type} [Ring M] [Algebra R M] (x y : M) :
      (1 + s • x) * (1 + s • y) = 1 + s • (x + y) := by
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, hs, zero_smul, add_zero, smul_add,
      add_assoc]
  refine ⟨?_, fun ℓ N => ?_⟩
  · rw [substWord_append, word_append, Points.toConvForm_mul, (h R s hs).1, (h' R s hs).1, key,
      map_add, map_add]
  · rw [substWord_append, N.operator_append, (h R s hs).2, (h' R s hs).2, key, map_add,
      LinearMap.baseChange_add]

theorem isTangent_singleton (i : ι) (a : C.A) :
    D.IsTangent hκ hκs E [(i, Polynomial.X ⊗ₜ a)] (a ⊗ₜ D.rootVector i) :=
  fun R _ _ s hs => by
    have h : substWord s [(i, (Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] a)] = [(i, s ⊗ₜ a)] := by
      simp [substWord, mapBase]
    rw [h]
    refine ⟨?_, fun ℓ N => N.operator_singleton_of_sq_eq_zero E hs i a⟩
    rw [smul_convMap_tangentForm, ← D.toConvForm_x_of_sq_eq_zero i (b := s ⊗ₜ[ℂ] a) (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hs, TensorProduct.zero_tmul])]
    simp [word]

theorem substWord_invWord (s : R) (q : List (ι × ℂ[X] ⊗[ℂ] C.A)) :
    substWord s (invWord q) = invWord (substWord s q) := by
  simp [substWord, mapBase, invWord, List.map_reverse, Function.comp_def]

/-- Conjugates of the letters by constants. -/
theorem isTangent_conjugate [Algebra.FiniteType ℂ H] {c : List (ι × ℂ)} {i : ι}
    {η : PointDerivation ℂ H}
    (h : toConv (PointDerivation.toForm ℂ H η) * (D.word c).toConvForm =
      (D.word c).toConvForm * toConv (PointDerivation.toForm ℂ H (D.rootVector i))) (a : C.A) :
    ∃ q, D.IsTangent hκ hκs E q (a ⊗ₜ η) := by
  let k (B : Type) [CommRing B] [Algebra ℂ B] : List (ι × B) := c.map (Prod.map id (algebraMap ℂ B))
  refine ⟨k (ℂ[X] ⊗[ℂ] C.A) ++ ([(i, Polynomial.X ⊗ₜ a)] ++ invWord (k (ℂ[X] ⊗[ℂ] C.A))),
    fun R _ _ s hs => ?_⟩
  have hk : substWord s (k (ℂ[X] ⊗[ℂ] C.A)) = k (R ⊗[ℂ] C.A) := by
    rw [substWord, mapBase, List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext rfl (AlgHom.commutes _ _)
  have ha := D.isTangent_singleton (hκ := hκ) (hκs := hκs) (E := E) i a R s hs
  rw [substWord_append, substWord_append, substWord_invWord, hk]
  refine ⟨?_, fun ℓ N => ?_⟩
  · have hK : (D.word (k (R ⊗[ℂ] C.A))).toConvForm =
        convMap (Algebra.ofId ℂ (R ⊗[ℂ] C.A)) (D.word c).toConvForm := by
      rw [convMap_toConvForm, D.map_word]
      rfl
    rw [D.word_append, D.word_append, D.word_invWord, Points.toConvForm_mul, Points.toConvForm_mul,
      ha.1, smul_convMap_tangentForm, smul_convMap_tangentForm, ← mul_assoc, mul_add, mul_one,
      mul_smul_comm, hK, ← map_mul, ← h, map_mul, ← hK, ← smul_mul_assoc, add_mul, mul_assoc,
      Points.toConvForm_mul_toConvForm_inv, mul_one]
  · have h1 := N.operator_append_invWord E (k (R ⊗[ℂ] C.A))
    rw [N.operator_append] at h1
    rw [N.operator_append, N.operator_append, ha.2, ← mul_assoc, mul_add, mul_one, mul_smul_comm,
      N.operator_constant_mul E h, ← smul_mul_assoc, add_mul, mul_assoc, h1, mul_one]

/-- **Every function with values in the Lie algebra is tangent to a word.** -/
theorem exists_isTangent [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (t : C.A ⊗[ℂ] PointDerivation ℂ H) :
    ∃ q, D.IsTangent hκ hκs E q t := by
  obtain ⟨m, c, i, b, hb, hc⟩ := D.exists_span_conjugates hD
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨[], isTangent_nil⟩
  | add t t' ht ht' =>
    obtain ⟨q, hq⟩ := ht
    obtain ⟨q', hq'⟩ := ht'
    exact ⟨q ++ q', hq.append hq'⟩
  | tmul a x =>
    have hx : x ∈ Submodule.span ℂ (Set.range b) := hb ▸ Submodule.mem_top
    induction hx using Submodule.span_induction generalizing a with
    | zero => exact ⟨[], by rw [TensorProduct.tmul_zero]; exact isTangent_nil⟩
    | add x y _ _ hx hy =>
      obtain ⟨q, hq⟩ := hx a
      obtain ⟨q', hq'⟩ := hy a
      exact ⟨q ++ q', by rw [TensorProduct.tmul_add]; exact hq.append hq'⟩
    | smul r x _ hx =>
      rw [← TensorProduct.smul_tmul]
      exact hx (r • a)
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact isTangent_conjugate (hc j) a

variable (D hκ hκs E) in
/-- Two words are **related by `c`** if they have the same product and their operators on the vacuum
modules of level `ℓ` differ by the factor `c ^ ℓ`. -/
def IsRelated (c : R) (v w : List (ι × R ⊗[ℂ] C.A)) : Prop :=
  D.word v = D.word w ∧
    ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), N.operator E v = c ^ ℓ • N.operator E w

variable {c : R} {v w : List (ι × R ⊗[ℂ] C.A)}

theorem isRelated_refl (w : List (ι × R ⊗[ℂ] C.A)) : D.IsRelated hκ hκs E 1 w w :=
  ⟨rfl, fun ℓ N => by rw [one_pow, one_smul]⟩

/-- A word after a word and its inverse. -/
theorem isRelated_append_invWord (u w : List (ι × R ⊗[ℂ] C.A)) :
    D.IsRelated hκ hκs E 1 (u ++ (invWord u ++ w)) w := by
  refine ⟨by rw [D.word_append, D.word_append, D.word_invWord, mul_inv_cancel_left], fun k N => ?_⟩
  rw [← List.append_assoc, N.operator_append, N.operator_append_invWord, one_mul, one_pow, one_smul]

theorem IsRelated.append_left (h : D.IsRelated hκ hκs E c v w) (u : List (ι × R ⊗[ℂ] C.A)) :
    D.IsRelated hκ hκs E c (u ++ v) (u ++ w) :=
  ⟨by rw [D.word_append, D.word_append, h.1], fun ℓ N => by
    rw [N.operator_append, N.operator_append, h.2, mul_smul_comm]⟩

theorem IsRelated.append_right (h : D.IsRelated hκ hκs E c v w) (u : List (ι × R ⊗[ℂ] C.A)) :
    D.IsRelated hκ hκs E c (v ++ u) (w ++ u) :=
  ⟨by rw [D.word_append, D.word_append, h.1], fun ℓ N => by
    rw [N.operator_append, N.operator_append, h.2, smul_mul_assoc]⟩

theorem IsRelated.map (h : D.IsRelated hκ hκs E c v w) (f : R →ₐ[ℂ] S) :
    D.IsRelated hκ hκs E (f c) (mapBase f v) (mapBase f w) := by
  refine ⟨by rw [mapBase, mapBase, ← D.map_word, ← D.map_word, h.1], fun ℓ N =>
    TensorProduct.AlgebraTensorModule.ext fun s z => ?_⟩
  have hr (r : R) (z : R ⊗[ℂ] N.V) :
      f.toLinearMap.rTensor N.V (r • z) = f r • f.toLinearMap.rTensor N.V z := by
    induction z with
    | zero => simp
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
    | tmul s v => simp [TensorProduct.smul_tmul']
  have h1 : s ⊗ₜ[ℂ] z = s • (1 : S) ⊗ₜ[ℂ] z := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, mapBase, mapBase, N.operator_map_tmul, h.2, LinearMap.smul_apply,
    LinearMap.smul_apply, N.operator_map_tmul, hr, map_pow]

/-- Tangent words at zero are trivial. -/
theorem IsTangent.isRelated_zero (h : D.IsTangent hκ hκs E q t) :
    D.IsRelated hκ hκs E (1 : R) (substWord 0 q) [] := by
  obtain ⟨h1, h2⟩ := h R 0 (mul_zero 0)
  exact ⟨Points.toConvForm_injective (by rw [h1, zero_smul, add_zero]; rfl), fun ℓ N => by
    rw [h2, zero_smul, add_zero, one_pow, one_smul]; rfl⟩

/-- Words tangent to multiples of one function. -/
theorem IsTangent.isRelated (h : D.IsTangent hκ hκs E q t) {r : ℂ}
    (h' : D.IsTangent hκ hκs E q' (r • t)) {s : R} (hs : s * s = 0) :
    D.IsRelated hκ hκs E (1 : R) (substWord s q') (substWord (r • s) q) := by
  obtain ⟨h1, h2⟩ := h R (r • s) (by rw [smul_mul_smul_comm, hs, smul_zero])
  obtain ⟨h3, h4⟩ := h' R s hs
  refine ⟨Points.toConvForm_injective ?_, fun ℓ N => ?_⟩
  · have hr (φ : WithConv (H →ₗ[ℂ] R ⊗[ℂ] C.A)) : (r • s) • φ = r • s • φ :=
      WithConv.ofConv_injective (LinearMap.ext fun _ => smul_assoc r s _)
    rw [h1, h3, map_smul, map_smul, smul_comm s r, hr]
  · rw [h2, h4, map_smul, LinearMap.baseChange_smul, one_pow, one_smul, smul_comm s r, smul_assoc]

/-- **The bracket**: the commutator of two tangent words. -/
theorem IsTangent.isRelated_bracket {a b : C.A} {x y : PointDerivation ℂ H}
    {q q' q'' : List (ι × ℂ[X] ⊗[ℂ] C.A)} (h : D.IsTangent hκ hκs E q (a ⊗ₜ x))
    (h' : D.IsTangent hκ hκs E q' (b ⊗ₜ y)) (h'' : D.IsTangent hκ hκs E q'' ((a * b) ⊗ₜ ⁅x, y⁆))
    {s s' : R} (hs : s * s = 0) (hs' : s' * s' = 0) :
    D.IsRelated hκ hκs E
      (1 + s * s' * algebraMap ℂ R (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y))
      (substWord s q ++ substWord s' q')
      (substWord s' q' ++ (substWord s q ++ substWord (s * s') q'')) := by
  obtain ⟨h1, h2⟩ := h R s hs
  obtain ⟨h3, h4⟩ := h' R s' hs'
  obtain ⟨h5, h6⟩ := h'' R (s * s') (by linear_combination s' * s' * hs)
  refine ⟨Points.toConvForm_injective ?_, fun ℓ N => ?_⟩
  · rw [word_append, word_append, word_append, Points.toConvForm_mul, Points.toConvForm_mul,
      Points.toConvForm_mul, h1, h3, h5, one_add_smul_mul_one_add_smul hs hs' (r := 0), mul_zero,
      add_zero, one_smul]
    rw [zero_smul, add_zero, ← tangentForm_mul_sub_mul, map_sub, map_mul, map_mul]
  · rw [N.operator_append, N.operator_append, N.operator_append, h2, h4, h6,
      one_add_smul_mul_one_add_smul hs hs' (r := ℓ * algebraMap ℂ R
        (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y))]
    · rw [one_add_pow_of_mul_self_eq_zero (by grind), mul_left_comm]
    · rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, ← LinearMap.baseChange_sub,
        N.act_mul_sub_mul, LinearMap.baseChange_add, LinearMap.baseChange_smul,
        LinearMap.baseChange_one, ← algebraMap_smul R, map_mul, map_natCast]

end HopfAlgebra.CellDatum

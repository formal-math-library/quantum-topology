/-
Bimodules whose values on a projective module are projective.
-/
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.KTheory.GradedSum
import Canon.Lemmas.ShortProofs.Webster.ProjectiveTensor

/-!
# Projective values of tensor products

If the part `e(t) P` of a bimodule `P` is free over the second algebra on one element of degree `z`
that ends in `e(t')`, the projective module of `t` tensored with `P` is the projective module of
`t'` shifted by `z`.

## Main results

* `FurtherTheory.Webster.nonempty_tensorWith_projObj_iso`: the value of the tensor product.
-/

universe u v w

open CategoryTheory MulOpposite

noncomputable section

namespace FurtherTheory.Webster

section Coordinate

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] {M N : GradedModuleCatB 𝒜}

/-- A coordinate on `M` and an element of `N` of degree `z` give a map of `M` shifted by `z`. -/
def coordHom {c : M →ₗ[A] A} (hc : ∀ n, ∀ m ∈ M.deg n, c m ∈ 𝒜 n) {z : ℤ} {v : N}
    (hv : v ∈ N.deg z) : M.shift z ⟶ N :=
  ⟨(LinearMap.toSpanSingleton A N v).comp c, fun n m hm => by
    have h := N.smul_mem (hc _ m hm) hv
    rwa [sub_add_cancel] at h⟩

end Coordinate

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (projObj projElem projVal projVal_mul_idem projElem_projVal)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {t : StendhalTriple ls ν} {t' : StendhalTriple ls' ν'}

variable (C D t) in
/-- The coordinate on the projective module of a triple. -/
def projCoord :
    (projObj C Q D t).obj →ₗ[TensorProductAlgebra Q ls ν] TensorProductAlgebra Q ls ν where
  toFun m := projVal (C := C) (D := D) (t := t) m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate keeps the degree. -/
theorem projCoord_mem {n : ℤ} {m : (projObj C Q D t).obj} (h : m ∈ (projObj C Q D t).obj.deg n) :
    projCoord C D t m ∈ grading C Q D ls ν n := by
  have h1 := h ()
  rwa [sub_zero] at h1

section Corner

variable {P : Type w} [AddCommGroup P] [Module (TensorProductAlgebra Q ls ν) P]
  [Module (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ P]
  [SMulCommClass (TensorProductAlgebra Q ls ν) (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ P]

variable (Q t t') in
/-- The part `e(t) P` of a bimodule is free over the second algebra on an element that ends in
`e(t')`. -/
structure IsFreeCorner (x : P) : Prop where
  /-- The element begins in `e(t)`. -/
  left : TensorProductAlgebra.idem Q ls t • x = x
  /-- The element ends in `e(t')`. -/
  right : op (TensorProductAlgebra.idem Q ls' t') • x = x
  /-- The element generates `e(t) P`. -/
  exists_eq (p : P) (hp : TensorProductAlgebra.idem Q ls t • p = p) :
    ∃ b : TensorProductAlgebra Q ls' ν', p = op b • x
  /-- There are no relations. -/
  idem_mul_eq_zero (b : TensorProductAlgebra Q ls' ν') (hb : op b • x = 0) :
    TensorProductAlgebra.idem Q ls' t' * b = 0

/-- A free corner read as a left module is the projective module. -/
theorem IsFreeCorner.bijective {x : P} (h : IsFreeCorner Q t t' x) {N : Type*} [AddCommGroup N]
    [Module (TensorProductAlgebra Q ls' ν') N] {f : P → N}
    (hf : Function.Bijective fun p : {p : P // TensorProductAlgebra.idem Q ls t • p = p} => f p.1)
    (h0 : f 0 = 0) (hact : ∀ (b : TensorProductAlgebra Q ls' ν') (p : P),
      b • f p = f (op (TensorProductAlgebra.flip Q ls' b) • p)) :
    Function.Bijective fun m : (projObj C Q D t').obj => projCoord C D t' m • f x := by
  have hfix (b : TensorProductAlgebra Q ls' ν') :
      TensorProductAlgebra.idem Q ls t • op b • x = op b • x :=
    (smul_comm _ _ _).trans (congrArg _ h.left)
  refine ⟨(injective_iff_map_eq_zero
    ((LinearMap.toSpanSingleton _ N (f x)).comp (projCoord C D t'))).2 fun m hm => ?_, fun y => ?_⟩
  · have h1 : f (op (TensorProductAlgebra.flip Q ls' (projCoord C D t' m)) • x) = f 0 := by
      rw [← hact, h0]
      exact hm
    have h2 := h.idem_mul_eq_zero _
      (congrArg Subtype.val (hf.1 (a₁ := ⟨_, hfix _⟩) (a₂ := ⟨0, smul_zero _⟩) h1))
    have h3 := congrArg (TensorProductAlgebra.flip Q ls') h2
    rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
      TensorProductAlgebra.flip_idem, map_zero] at h3
    have h4 : projVal (C := C) (D := D) (t := t') m = 0 := (projVal_mul_idem m).symm.trans h3
    rw [← projElem_projVal (C := C) (D := D) (t := t') m, h4]
    exact Subtype.ext (funext fun _ => zero_mul _)
  · obtain ⟨⟨p, hp⟩, rfl⟩ := hf.2 y
    obtain ⟨b, rfl⟩ := h.exists_eq p hp
    refine ⟨projElem (C := C) (D := D) t' (TensorProductAlgebra.flip Q ls' b), ?_⟩
    show (TensorProductAlgebra.flip Q ls' b * TensorProductAlgebra.idem Q ls' t') • f x = _
    rw [hact, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
      TensorProductAlgebra.flip_idem, op_mul, mul_smul, h.right]

end Corner

variable (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]

/-- **The value at a free corner.** If `e(t) P` is free over the second algebra on an element of
degree `z` that ends in `e(t')`, the projective module of `t` tensored with `P` is that of `t'`
shifted by `z`. -/
theorem nonempty_tensorWith_projObj_iso {x : P.carrier} (h : IsFreeCorner Q t t' x) {z : ℤ}
    (hz : x ∈ P.deg z) : Nonempty ((gradingShift C Q D ls' ν' z).obj (projObj C Q D t') ≅
      (tensorWith P).obj (projObj C Q D t)) := by
  obtain ⟨f, hf, hdeg, hadd, hact⟩ : ∃ f : P.carrier → ((tensorWith P).obj (projObj C Q D t)).obj,
      (Function.Bijective fun p : {p : P.carrier // TensorProductAlgebra.idem Q ls t • p = p} =>
          f p.1) ∧
        (∀ z, ∀ p ∈ P.deg z, f p ∈ ((tensorWith P).obj (projObj C Q D t)).obj.deg z) ∧
        (∀ p q, f (p + q) = f p + f q) ∧
        ∀ (b : TensorProductAlgebra Q ls' ν') (p : P.carrier),
          b • f p = f (op (TensorProductAlgebra.flip Q ls' b) • p) :=
    ShortProofs.Webster.bijective_tensorOf_projModule P t
  have h0 : f 0 = 0 := by simpa using hadd 0 0
  have key : Function.Bijective fun m : (projObj C Q D t').obj => projCoord C D t' m • f x :=
    h.bijective hf h0 hact
  exact ⟨ObjectProperty.isoMk _ (GradedModuleCatB.isoOfBijective
    (coordHom (c := projCoord C D t') (fun n m hm => projCoord_mem hm) (hdeg z x hz))
    key)⟩

end FurtherTheory.Webster

end

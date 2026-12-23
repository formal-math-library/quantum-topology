/-
The homology of a differential on functions on a finite type that shifts a degree.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The total homology of a differential that shifts a degree

Let `ι` be a finite type with a degree `deg : ι → δ`, and let `d` be an endomorphism of the module
of functions `ι → R` that carries the functions supported in a degree `b` to functions supported
in the degree `e b`, for a permutation `e` of the degrees.  The homology in degree `b` is the
module of the functions supported in degree `b` and killed by `d`, modulo the images under `d` of
the functions supported in degree `e.symm b`.

## Main results

* `DegreeTotal.piecesEquiv`: the direct sum of the homologies in all degrees is linearly
  equivalent to the total homology `ker d / im d`.

The degrees may be pairs of integers and `e` the shift of the first entry: this is the case of a
bigraded complex whose differential has bidegree `(1, 0)`.  For a module graded by the integers
that need not consist of functions, see `Canon.Lemmas.Homology.PiecesTotal`.
-/

open scoped DirectSum

namespace DegreeTotal

variable {R : Type*} [CommRing R] {ι : Type*} {δ : Type*} [DecidableEq δ]

/-- The part of a function in degree `b`: its values at the elements of degree `b`, and zero
elsewhere. -/
def restr (R : Type*) [CommRing R] (deg : ι → δ) (b : δ) : (ι → R) →ₗ[R] (ι → R) where
  toFun f x := if deg x = b then f x else 0
  map_add' f g := by
    funext x
    show (if deg x = b then f x + g x else 0) =
      (if deg x = b then f x else 0) + (if deg x = b then g x else 0)
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c f := by
    funext x
    show (if deg x = b then c * f x else 0) = c * (if deg x = b then f x else 0)
    split_ifs
    · rfl
    · rw [mul_zero]

/-- The values of the part of a function in degree `b`. -/
theorem restr_apply (deg : ι → δ) (b : δ) (f : ι → R) (x : ι) :
    restr R deg b f x = if deg x = b then f x else 0 :=
  rfl

/-- The map from the homology in degree `b` to the total homology induced by the inclusion of the
cycles of degree `b` into all cycles. -/
def toTotal (P : δ → Submodule R (ι → R)) (d : (ι → R) →ₗ[R] (ι → R)) (e : δ ≃ δ) (b : δ) :
    (↥(LinearMap.ker d ⊓ P b) ⧸
        ((P (e.symm b)).map d).comap (LinearMap.ker d ⊓ P b).subtype) →ₗ[R]
      (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) (by
    rintro z ⟨w, -, hw⟩
    exact ⟨w, hw⟩)

section Pieces

variable {deg : ι → δ} {P : δ → Submodule R (ι → R)}
  (hP : ∀ b f, f ∈ P b ↔ ∀ x, f x ≠ 0 → deg x = b)

include hP

/-- The part of a function in degree `b` is supported in degree `b`. -/
theorem restr_mem (b : δ) (f : ι → R) : restr R deg b f ∈ P b := by
  refine (hP b _).2 fun x hx => ?_
  by_contra h
  exact hx (by rw [restr_apply, if_neg h])

/-- The part in degree `b` of a function supported in degree `b` is the function. -/
theorem restr_of_mem {b : δ} {f : ι → R} (hf : f ∈ P b) : restr R deg b f = f := by
  funext x
  rw [restr_apply]
  split_ifs with h
  · rfl
  · by_contra h'
    exact h ((hP b f).1 hf x fun h0 => h' h0.symm)

/-- The part in another degree of a function supported in degree `b` is zero. -/
theorem restr_of_mem_ne {b c : δ} {f : ι → R} (hf : f ∈ P b) (hc : c ≠ b) :
    restr R deg c f = 0 := by
  funext x
  rw [restr_apply]
  split_ifs with h
  · by_contra h'
    exact hc (h.symm.trans ((hP b f).1 hf x h'))
  · rfl

omit hP in
/-- A function is the sum of its parts in the degrees of a finite set that contains all degrees
that occur. -/
theorem sum_restr [Fintype ι] (deg : ι → δ) (S : Finset δ) (hS : ∀ x, deg x ∈ S) (f : ι → R) :
    ∑ b ∈ S, restr R deg b f = f := by
  funext x
  rw [Finset.sum_apply]
  simp only [restr_apply]
  rw [Finset.sum_ite_eq, if_pos (hS x)]

variable [Fintype ι] {d : (ι → R) →ₗ[R] (ι → R)} {e : δ ≃ δ}
  (hd : ∀ b, ∀ f ∈ P b, d f ∈ P (e b))

include hd

/-- The differential carries the part in degree `b` of a function to the part in degree `e b` of
its image. -/
theorem restr_map (b : δ) (f : ι → R) :
    restr R deg (e b) (d f) = d (restr R deg b f) := by
  classical
  have hS : ∀ x, deg x ∈ insert b (Finset.univ.image deg) := fun x =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem deg (Finset.mem_univ x))
  conv_lhs => rw [← sum_restr deg _ hS f, map_sum, map_sum]
  rw [Finset.sum_eq_single b]
  · exact restr_of_mem hP (hd b _ (restr_mem hP b f))
  · intro c _ hc
    exact restr_of_mem_ne hP (hd c _ (restr_mem hP c f)) fun h => hc (e.injective h).symm
  · intro h
    exact absurd (Finset.mem_insert_self b _) h

/-- The part in degree `b` of a cycle is a cycle supported in degree `b`. -/
def cycleRestr (b : δ) : ↥(LinearMap.ker d) →ₗ[R] ↥(LinearMap.ker d ⊓ P b) :=
  LinearMap.codRestrict _ (restr R deg b ∘ₗ (LinearMap.ker d).subtype) fun z => by
    refine ⟨LinearMap.mem_ker.2 ?_, restr_mem hP b _⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← restr_map hP hd b,
      LinearMap.mem_ker.1 z.2, map_zero]

/-- The underlying function of the part in degree `b` of a cycle. -/
theorem coe_cycleRestr (b : δ) (z : ↥(LinearMap.ker d)) :
    (cycleRestr hP hd b z : ι → R) = restr R deg b (z : ι → R) :=
  rfl

/-- The map from the total homology to the homology in degree `b` that sends the class of a cycle
to the class of its part in degree `b`. -/
def fromTotal (b : δ) :
    (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) →ₗ[R]
      (↥(LinearMap.ker d ⊓ P b) ⧸
        ((P (e.symm b)).map d).comap (LinearMap.ker d ⊓ P b).subtype) :=
  Submodule.mapQ _ _ (cycleRestr hP hd b) (by
    rintro z ⟨w, hw⟩
    refine ⟨restr R deg (e.symm b) w, restr_mem hP _ w, ?_⟩
    have h := restr_map hP hd (e.symm b) w
    rw [Equiv.apply_symm_apply] at h
    rw [← h, hw]
    rfl)

/-- The class of a cycle of degree `c`, sent to the total homology and back to the homology in
degree `b`, is the class itself if `b = c`. -/
theorem fromTotal_toTotal_self (b : δ)
    (h : ↥(LinearMap.ker d ⊓ P b) ⧸
      ((P (e.symm b)).map d).comap (LinearMap.ker d ⊓ P b).subtype) :
    fromTotal hP hd b (toTotal P d e b h) = h := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ h
  refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
  exact restr_of_mem hP z.2.2

/-- The class of a cycle of degree `c`, sent to the total homology and back to the homology in
another degree `b`, is zero. -/
theorem fromTotal_toTotal_of_ne {b c : δ} (hbc : b ≠ c)
    (h : ↥(LinearMap.ker d ⊓ P c) ⧸
      ((P (e.symm c)).map d).comap (LinearMap.ker d ⊓ P c).subtype) :
    fromTotal hP hd b (toTotal P d e c h) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ h
  have h0 : cycleRestr hP hd b (Submodule.inclusion inf_le_left z) = 0 :=
    Subtype.ext (restr_of_mem_ne hP z.2.2 hbc)
  show Submodule.mkQ _ (cycleRestr hP hd b (Submodule.inclusion inf_le_left z)) = 0
  rw [h0, map_zero]

omit [DecidableEq δ] [Fintype ι] hd in
/-- The homology in a degree that no element has is zero. -/
theorem subsingleton_of_forall_ne {b : δ} (hb : ∀ x, deg x ≠ b) :
    Subsingleton (↥(LinearMap.ker d ⊓ P b) ⧸
      ((P (e.symm b)).map d).comap (LinearMap.ker d ⊓ P b).subtype) := by
  have h0 : ∀ z : ↥(LinearMap.ker d ⊓ P b), z = 0 := fun z => Subtype.ext (funext fun x => by
    by_contra hx
    exact hb x ((hP b _).1 z.2.2 x hx))
  refine ⟨fun u v => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  rw [h0 z, h0 w]

/-- **The total homology is the direct sum of the homologies in each degree.**  Let `d` be an
endomorphism of the functions on a finite type with a degree, carrying the functions supported in
a degree `b` to functions supported in the degree `e b`.  Then the direct sum over all degrees `b`
of the cycles supported in degree `b` modulo the images of the functions supported in degree
`e.symm b` is linearly equivalent to the cycles of `d` modulo its boundaries. -/
noncomputable def piecesEquiv :
    (⨁ b : δ, (↥(LinearMap.ker d ⊓ P b) ⧸
        ((P (e.symm b)).map d).comap (LinearMap.ker d ⊓ P b).subtype)) ≃ₗ[R]
      (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  LinearEquiv.ofLinearMap (DirectSum.toModule R δ _ (toTotal P d e))
    (∑ b ∈ Finset.univ.image deg, DirectSum.lof R δ _ b ∘ₗ fromTotal hP hd b)
    (by
      refine LinearMap.ext fun u => ?_
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
      rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply]
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
      have h1 : ∀ b, toTotal P d e b (fromTotal hP hd b (Submodule.mkQ _ z)) =
          Submodule.mkQ _ (Submodule.inclusion inf_le_left (cycleRestr hP hd b z)) := fun b => rfl
      simp only [h1]
      rw [← map_sum]
      refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      rw [Submodule.coe_sum]
      exact sum_restr deg _ (fun x => Finset.mem_image_of_mem deg (Finset.mem_univ x)) _)
    (by
      refine DirectSum.linearMap_ext R fun c => LinearMap.ext fun h => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.sum_apply, LinearMap.id_comp]
      simp only [LinearMap.comp_apply]
      by_cases hc : c ∈ Finset.univ.image deg
      · rw [Finset.sum_eq_single c]
        · rw [fromTotal_toTotal_self]
        · intro b _ hb
          rw [fromTotal_toTotal_of_ne hP hd hb, map_zero]
        · intro hc'
          exact absurd hc hc'
      · have : Subsingleton (↥(LinearMap.ker d ⊓ P c) ⧸
            ((P (e.symm c)).map d).comap (LinearMap.ker d ⊓ P c).subtype) :=
          subsingleton_of_forall_ne hP fun x hx =>
            hc (hx ▸ Finset.mem_image_of_mem deg (Finset.mem_univ x))
        obtain rfl : h = 0 := Subsingleton.elim _ _
        simp only [map_zero, Finset.sum_const_zero])

/-- The equivalence sends the class of a cycle of degree `b`, placed in the summand `b`, to its
class in the total homology. -/
theorem piecesEquiv_lof (b : δ) (z : ↥(LinearMap.ker d ⊓ P b)) :
    piecesEquiv hP hd (DirectSum.lof R δ _ b (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨(z : ι → R), z.2.1⟩ :=
  DirectSum.toModule_lof R b _

end Pieces

end DegreeTotal

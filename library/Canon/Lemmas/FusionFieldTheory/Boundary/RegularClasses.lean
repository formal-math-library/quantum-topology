/-
Functionals on graded vector spaces up to isomorphism.
-/
import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFinrank
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Functionals on `Vec_G`

A linear functor from `Vec_G^ω` to vector spaces is determined up to isomorphism by the
dimensions of its values at the lines, so every one is the part of degree one moved by the
translation of some object.

* `FusionFieldTheory.Boundary.degreeOne`: the part of degree one.
* `FusionFieldTheory.Boundary.nonempty_iso_iff_finrank_single`: functionals and dimensions.
* `FusionFieldTheory.Boundary.finrank_degreeOne_tensor_comm`: it is symmetric in two factors.
* `FusionFieldTheory.Boundary.exists_translate_degreeOne`: every functional is a translate of
  the part of degree one.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.VecG

universe w v

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A graded vector space is a direct sum of lines. -/
theorem nonempty_decomposition_single (X : VecG k ω) :
    Nonempty (Semisimple.Decomposition (single k ω) X) := by
  classical
  let e := (Fintype.equivFin X.ι).symm
  exact ⟨{ n := Fintype.card X.ι
           idx := fun a => X.deg (e a)
           ι := fun a => incl X (e a)
           π := fun a => proj X (e a)
           ι_π := fun a => incl_proj X (e a)
           ι_π_ne := fun a a' h => incl_proj_of_ne X fun h' => h (e.injective h')
           total := (Equiv.sum_comp e fun i => proj X i ≫ incl X i).trans (proj_incl_total X) }⟩

section Functional

variable (F F' : VecG k ω ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F'.Additive]
  [F'.Linear k]

/-- Linear functors to vector spaces are isomorphic exactly when their values at the lines have
the same dimensions. -/
theorem nonempty_iso_iff_finrank_single :
    Nonempty (F ≅ F') ↔
      ∀ g : G, finrank k (F.obj (single k ω g)) = finrank k (F'.obj (single k ω g)) := by
  constructor
  · rintro ⟨e⟩ g
    exact (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1 ⟨e.app _⟩
  intro h
  have t : ∀ g, F.obj (single k ω g) ≅ F'.obj (single k ω g) := fun g =>
    ((fgModuleCat_nonempty_iso_iff_finrank_eq _ _).2 (h g)).some
  obtain ⟨τ, -⟩ := Semisimple.exists_natIso_of_additive nonempty_decomposition_single F F' t
    fun {g g'} u => by
      by_cases hg : g = g'
      · subst hg
        rw [single_hom_eq_smul_id u, F.map_smul, F'.map_smul, F.map_id, F'.map_id]
        simp
      · rw [single_hom_eq_zero hg u]
        simp
  exact ⟨τ⟩

end Functional

open Classical in
/-- The matrix of a morphism between the parts of degree one. -/
noncomputable def degreeOneMat {X Y : VecG k ω} (t : X ⟶ Y) :
    Matrix {i : X.ι // X.deg i = 1} {j : Y.ι // Y.deg j = 1} k :=
  (mat t).submatrix Subtype.val Subtype.val

open Classical in
/-- Morphisms compose on the parts of degree one. -/
theorem degreeOneMat_comp {X Y Z : VecG k ω} (s : X ⟶ Y) (t : Y ⟶ Z) :
    degreeOneMat (s ≫ t) = degreeOneMat s * degreeOneMat t := by
  ext i l
  simp only [degreeOneMat, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [mat_comp_apply, ← Fintype.sum_subtype_add_sum_subtype (fun j : Y.ι => Y.deg j = 1)]
  refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
  rw [mat_eq_zero s (fun h => j.2 (h.symm.trans i.2)), zero_mul]

variable (k ω) in
open Classical in
/-- The part of degree one of a graded vector space. -/
noncomputable def degreeOne : VecG k ω ⥤ FGModuleCat.{w} k where
  obj X := FGModuleCat.of k ({i : X.ι // X.deg i = 1} → k)
  map t := FGModuleCat.ofHom (Matrix.toLinearMapRight' (degreeOneMat t))
  map_id X := by
    have h : degreeOneMat (𝟙 X) = 1 := Matrix.submatrix_one _ Subtype.val_injective
    rw [h, Matrix.toLinearMapRight'_one]
    rfl
  map_comp s t := by
    rw [degreeOneMat_comp, Matrix.toLinearMapRight'_mul]
    rfl

open Classical in
instance : (degreeOne k ω).Additive where
  map_add {X Y} s t := by
    apply FGModuleCat.hom_ext
    exact map_add Matrix.toLinearMapRight' (degreeOneMat s) (degreeOneMat t)

open Classical in
instance : (degreeOne k ω).Linear k where
  map_smul {X Y} t a := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun x => funext fun j => ?_
    change ∑ i, x i * (a * mat t i.1 j.1) = a * ∑ i, x i * mat t i.1 j.1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

open Classical in
/-- The dimension of the part of degree one counts the basis vectors of degree one. -/
theorem finrank_degreeOne_obj (X : VecG k ω) :
    finrank k ((degreeOne k ω).obj X) = (Finset.univ.filter fun i : X.ι => X.deg i = 1).card := by
  change finrank k ({i : X.ι // X.deg i = 1} → k) = _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

open Classical in
/-- The part of degree one of a line. -/
theorem finrank_degreeOne_single (g : G) :
    finrank k ((degreeOne k ω).obj (single k ω g)) = if g = 1 then 1 else 0 := by
  rw [finrank_degreeOne_obj]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun _ _ => h]
    rfl
  · rw [Finset.filter_false_of_mem fun _ _ => h]
    rfl

open Classical in
/-- The part of degree one does not see the order of two factors. -/
theorem finrank_degreeOne_tensor_comm (X Y : VecG k ω) :
    finrank k ((degreeOne k ω).obj (X ⊗ Y)) = finrank k ((degreeOne k ω).obj (Y ⊗ X)) := by
  rw [finrank_degreeOne_obj, finrank_degreeOne_obj, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.prodComm X.ι Y.ι).subtypeEquiv fun p => mul_eq_one_comm)

variable [Finite G]

/-- Every functional is, at the lines, the part of degree one moved by some object. -/
theorem exists_translate_degreeOne (F : VecG k ω ⥤ FGModuleCat.{w} k) :
    ∃ Y : VecG k ω, ∀ g : G,
      finrank k ((degreeOne k ω).obj (Y ⊗ single k ω g)) = finrank k (F.obj (single k ω g)) := by
  classical
  let e := (Finite.equivFin G).symm
  let n : Fin (Nat.card G) → ℕ := fun a => finrank k (F.obj (single k ω (e a)))
  refine ⟨VecG.Obj.of k ω (Σ a, Fin (n a)) fun p => (e p.1)⁻¹, fun g => ?_⟩
  rw [finrank_degreeOne_obj, ← Fintype.card_subtype]
  refine Eq.trans (Fintype.card_congr ?_) (Fintype.card_fin (n (e.symm g))) |>.trans ?_
  · exact
    { toFun := fun p => Fin.cast (congrArg n (e.eq_symm_apply.2
        (inv_mul_eq_one.1 p.2))) p.1.1.2
      invFun := fun i => ⟨(⟨e.symm g, i⟩, PUnit.unit),
        show (e (e.symm g))⁻¹ * g = 1 by simp⟩
      left_inv := fun ⟨⟨⟨a, i⟩, ⟨⟩⟩, h⟩ => by
        obtain rfl : a = e.symm g := e.eq_symm_apply.2 (inv_mul_eq_one.1 h)
        rfl
      right_inv := fun i => rfl }
  · exact congrArg (fun x => finrank k (F.obj (single k ω x))) (e.apply_symm_apply g)

end FusionFieldTheory.Boundary

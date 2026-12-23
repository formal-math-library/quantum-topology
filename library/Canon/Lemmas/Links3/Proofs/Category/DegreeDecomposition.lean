import Canon.Lemmas.TensorCat.GCrossed.GradingFinite
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.Other.Proofs.Category.Fusion.DegreeDecomposition
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Gradings given by projections

Some proofs grade a monoidal category by a finite group with `Canon.DegreeDecomposition`, natural
projections of every object to its part of each degree.  The official gradings are
`TensorCat.Grading`, decompositions into full subcategories.  They are the same in every category
with an additive tensor product in which idempotents split, as they do in abelian categories.

## Main results

* `Published3.Links.DegreeDecomposition.exists_grading_equiv`: the gradings by projections are the
  official gradings; the objects of degree `g` are those on which the projection of degree `g` is
  the identity, and the projections are those to the parts of a grading.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits Finset

namespace Published3.Links.DegreeDecomposition

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {G : Type w} [Group G] [Fintype G] [DecidableEq G]

/-- The projections to the parts of an official grading. -/
def ofGrading [MonoidalPreadditive C] (γ : TensorCat.Grading G C) :
    Canon.DegreeDecomposition C G where
  proj := γ.proj
  naturality g _ _ f := (γ.proj_naturality g f).symm
  proj_comp := γ.proj_comp_proj
  sum_proj := γ.sum_proj
  proj_tensor g X Y := by
    have h : (∑ a, ∑ b, (γ.proj a X ⊗ₘ γ.proj b Y)) = 𝟙 (X ⊗ Y) := by
      simp_rw [← tensor_sum, ← sum_tensor, γ.sum_proj, id_tensorHom_id]
    rw [← Category.id_comp (γ.proj g (X ⊗ Y)), ← h]
    simp only [Preadditive.sum_comp, γ.tensorHom_proj_comp_proj]

/-- The projections of other degrees vanish on an object of degree `g`. -/
theorem proj_eq_zero (P : Canon.DegreeDecomposition C G) {g h : G} (hgh : g ≠ h) {X : C}
    (hX : P.proj g X = 𝟙 X) : P.proj h X = 0 := by
  rw [← Category.id_comp (P.proj h X), ← hX, P.proj_comp, if_neg hgh]

/-- An object is the direct sum of its parts, when idempotents split. -/
theorem exists_parts [IsIdempotentComplete C] (P : Canon.DegreeDecomposition C G) (X : C) :
    ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P.proj (g i) (Y i) = 𝟙 (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  choose Z i p hip hpi using fun g : G =>
    IsIdempotentComplete.idempotents_split X (P.proj g X) (by rw [P.proj_comp, if_pos rfl])
  have hi (g : G) : i g ≫ P.proj g X = i g := by rw [← hpi, reassoc_of% hip]
  have hp (g : G) : P.proj g X ≫ p g = p g := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  let σ := (Fintype.equivFin G).symm
  refine ⟨_, σ, fun j => Z (σ j),
    { pt := X, π := fun j => p (σ j), ι := fun j => i (σ j), ι_π := fun j j' => ?_ }, fun j => ?_,
    ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl X⟩⟩
  · split_ifs with h
    · subst h
      exact hip _
    · rw [← hi, ← hp, Category.assoc, reassoc_of% P.proj_comp, if_neg (σ.injective.ne h), zero_comp,
        comp_zero]
  · rw [← Category.id_comp (P.proj _ _), ← hip, Category.assoc, P.naturality, ← Category.assoc, hi]
  · simp only [hpi]
    rw [Equiv.sum_comp σ fun g => P.proj g X, P.sum_proj]

variable [MonoidalPreadditive C] [IsIdempotentComplete C]

/-- The official grading of projections: the objects of degree `g` are those on which the projection
of degree `g` is the identity. -/
def toGrading (P : Canon.DegreeDecomposition C G) : TensorCat.Grading G C :=
  .ofTensorAdditive (fun g X => P.proj g X = 𝟙 X)
    (fun {g h X Y} hX hY => by
      rw [P.proj_tensor, sum_eq_single g, sum_eq_single h, if_pos rfl, hX, hY, id_tensorHom_id]
      · exact fun b _ hb => by simp [proj_eq_zero P hb.symm hY]
      · simp
      · exact fun a _ ha => by simp [proj_eq_zero P ha.symm hX]
      · simp)
    (fun {g h} hgh {X Y} hX hY f => by
      rw [← Category.comp_id f, ← hY, P.naturality, proj_eq_zero P hgh hX, zero_comp])
    (exists_parts P)
    (fun g n Y b hb hY => by
      rw [← Category.id_comp (P.proj g b.pt), ← IsBilimit.total hb, Preadditive.sum_comp]
      exact sum_congr rfl fun j _ => by
        rw [Category.assoc, P.naturality, hY, Category.id_comp])

/-- **Gradings by projections.**  In a monoidal category with an additive tensor product in which
idempotents split, the gradings of the proofs by a finite group correspond one to one to the
official gradings.  The objects of degree `g` are those on which the projection of degree `g` is the
identity, and the projections are those of every object to its parts. -/
theorem exists_grading_equiv :
    ∃ e : Canon.DegreeDecomposition C G ≃ TensorCat.Grading G C,
      (∀ P g X, (e P).component g X ↔ P.proj g X = 𝟙 X) ∧ ∀ γ, (e.symm γ).proj = γ.proj := by
  refine ⟨⟨toGrading, ofGrading, fun P => ?_, fun γ => ?_⟩, fun _ _ _ => Iff.rfl, fun _ => rfl⟩
  · have h : (toGrading P).proj = P.proj := funext fun g => funext fun X =>
      ((toGrading P).existsUnique_proj g X).unique
        ⟨fun Z f hZ => by rw [(toGrading P).comp_proj_of_mem hZ, if_pos rfl],
          fun b Z f hb hZ => by rw [(toGrading P).comp_proj_of_mem hZ, if_neg hb.symm]⟩
        ⟨fun Z f hZ => by rw [P.naturality, show P.proj g Z = 𝟙 Z from hZ, Category.id_comp],
          fun b Z f hb hZ => by rw [P.naturality, proj_eq_zero P hb hZ, zero_comp]⟩
    cases P
    simp only [ofGrading, h]
  · refine TensorCat.Grading.eq_of_component_eq (funext fun g => ?_)
    ext X
    exact ⟨fun h => γ.of_proj_eq_zero fun a ha => proj_eq_zero (ofGrading γ) ha.symm h,
      fun h => (γ.proj_of_mem h g).trans (if_pos rfl)⟩

end Published3.Links.DegreeDecomposition

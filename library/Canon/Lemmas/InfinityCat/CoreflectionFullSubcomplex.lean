import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.InfinityCat.StronglyInitial

/-!
# Coreflections in full simplicial subsets

An arrow between two vertices of a full simplicial subset that is strongly final among the arrows
from `P` to its target stays so among those of the subset (compare Lurie, *Higher algebra*,
Proposition 1.4.4.4, for restricted t-structures).

## Main results

* `InfinityCat.overObjects.toFull`: the arrows of a full subset as arrows of the whole.
* `InfinityCat.isStronglyFinal_of_toFull`: coreflections restrict.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} (P Q : Set (C _⦋0⦌))

/-- The members of `P` among the vertices of the full simplicial subset on `Q`. -/
abbrev fullMembers : Set ((fullSubcomplex C Q : SSet.{u}) _⦋0⦌) := {v | v.1 ∈ P}

/-- The members of `P` in the full simplicial subset on `Q`, as members of `P`. -/
noncomputable def fullMembersIncl :
    (fullSubcomplex (fullSubcomplex C Q : SSet.{u}) (fullMembers P Q) : SSet.{u}) ⟶
      (fullSubcomplex C P : SSet.{u}) :=
  Subcomplex.lift ((fullSubcomplex _ _).ι ≫ (fullSubcomplex C Q).ι)
    (range_le_fullSubcomplex _ fun v =>
      ((vertex_mem_fullSubcomplex_iff _).1 v.2 : v.1 ∈ fullMembers P Q))

namespace overObjects

/-- The arrows of a full simplicial subset from `P` to `x`, as arrows of the whole. -/
noncomputable def toFull (x : (fullSubcomplex C Q : SSet.{u}) _⦋0⦌) :
    overObjects (fullSubcomplex (fullSubcomplex C Q : SSet.{u}) (fullMembers P Q)).ι x ⟶
      overObjects (fullSubcomplex C P).ι x.1 :=
  mk (base _ _ ≫ fullMembersIncl P Q) (homotopy (𝟙 _) ≫ (fullSubcomplex C Q).ι)
    (by
      rw [← Category.assoc ι₀, ι₀_homotopy, fullMembersIncl]
      simp only [Category.assoc, Category.id_comp, Subcomplex.lift_ι])
    (by rw [← Category.assoc, ι₁_homotopy, const_comp]; rfl)

end overObjects

variable {P Q}

/-- **Coreflections restrict to full simplicial subsets** that contain both ends. -/
theorem isStronglyFinal_of_toFull {x : (fullSubcomplex C Q : SSet.{u}) _⦋0⦌}
    (e : (overObjects (fullSubcomplex (fullSubcomplex C Q : SSet.{u}) (fullMembers P Q)).ι x) _⦋0⦌)
    (he : IsStronglyFinal ((overObjects.toFull P Q x).app _ e)) : IsStronglyFinal e := by
  intro n σ hσ
  let F := (fullSubcomplex C P).ι
  obtain ⟨τ, hτ⟩ := he n (σ ≫ overObjects.toFull P Q x)
    (congrArg ((overObjects.toFull P Q x).app _) hσ)
  let R : Δ[n + 1] ⊗ Δ[1] ⟶ C := overObjects.homotopy τ
  let R₀ := overObjects.homotopy σ
  have hR : (∂Δ[n + 1].ι ▷ Δ[1]) ≫ R = R₀ ≫ (fullSubcomplex C Q).ι := by
    rw [← overObjects.homotopy_comp, hτ, overObjects.homotopy_comp, overObjects.toFull,
      overObjects.homotopy_mk, ← Category.assoc, ← overObjects.homotopy_comp, Category.comp_id]
  have hb : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, y ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) :=
    fun y => by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      exact Set.mem_univ _
  have hQ : ∀ w : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, R.app _ w ∈ Q := by
    rintro ⟨y, t⟩
    have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app (op ⦋0⦌) (⟨y, hb y⟩, t)) hR
    exact (congrArg (· ∈ Q) h).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 (R₀.app (op ⦋0⦌) (⟨y, hb y⟩, t)).2)
  let R' : Δ[n + 1] ⊗ Δ[1] ⟶ (fullSubcomplex C Q : SSet.{u}) :=
    Subcomplex.lift R (range_le_fullSubcomplex _ hQ)
  have hR'A : (∂Δ[n + 1].ι ▷ Δ[1]) ≫ R' = R₀ := by
    rw [← cancel_mono (fullSubcomplex C Q).ι, Category.assoc, Subcomplex.lift_ι, hR]
  have hmem : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, (ι₀ ≫ R').app _ y ∈ fullMembers P Q := fun y =>
    ((congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ C => φ.app (op ⦋0⦌) y ∈ P)
      (overObjects.ι₀_homotopy τ)).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 ((τ ≫ overObjects.base F x.1).app _ y).2))
  refine ⟨overObjects.mk (Subcomplex.lift (ι₀ ≫ R') (range_le_fullSubcomplex _ hmem)) R'
    (Subcomplex.lift_ι _ _).symm ?_, overObjects.hom_ext ?_ ?_⟩
  · rw [← cancel_mono (fullSubcomplex C Q).ι, Category.assoc, Subcomplex.lift_ι,
      overObjects.ι₁_homotopy, const_comp]
    rfl
  · rw [Category.assoc, overObjects.mk_base, ← cancel_mono
      (fullSubcomplex (fullSubcomplex C Q : SSet.{u}) (fullMembers P Q)).ι,
      Category.assoc, Subcomplex.lift_ι, ← ι₀_comp_assoc, hR'A]
    exact overObjects.ι₀_homotopy σ
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hR'A]

end InfinityCat

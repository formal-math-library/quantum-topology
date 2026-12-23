import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Lemmas on full simplicial subsets

Membership in a full simplicial subset, maps into it, and the fact that a full simplicial
subset of a quasicategory is a quasicategory.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- A simplex lies in the full simplicial subset spanned by `P` if and only if all of its
vertices lie in `P`. -/
theorem mem_fullSubcomplex_iff {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) :
    x ∈ (fullSubcomplex X P).obj Δ ↔ ∀ v : ⦋0⦌ ⟶ Δ.unop, X.map v.op x ∈ P :=
  Iff.rfl

/-- A vertex lies in the full simplicial subset spanned by `P` if and only if it lies in
`P`. -/
theorem vertex_mem_fullSubcomplex_iff (x : X _⦋0⦌) :
    x ∈ (fullSubcomplex X P).obj (op ⦋0⦌) ↔ x ∈ P := by
  constructor
  · intro h
    have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · intro h v
    have hv : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [hv, op_id, Functor.map_id_apply]

/-- A map into `X` takes values in the full simplicial subset spanned by `P` as soon as it
sends every vertex into `P`. -/
theorem range_le_fullSubcomplex (f : Y ⟶ X) (h : ∀ y : Y _⦋0⦌, f.app _ y ∈ P) :
    SSet.Subcomplex.range f ≤ fullSubcomplex X P := by
  rintro Δ _ ⟨y, rfl⟩ v
  have := h (Y.map v.op y)
  rwa [NatTrans.naturality_apply] at this

/-- If the simplicial set underlying a subcomplex `A` of `X` is a quasicategory, then so is the
one underlying the intersection of `A` with a full simplicial subset: the filler of an inner
horn has no vertices beyond those of the horn. -/
theorem quasicategory_inf_fullSubcomplex (A : X.Subcomplex) [SSet.Quasicategory (A : SSet.{u})]
    (P : Set (X _⦋0⦌)) : SSet.Quasicategory ((A ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    have hle : A ⊓ fullSubcomplex X P ≤ A := inf_le_left
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ SSet.Subcomplex.homOfLE hle)
    have hrange : SSet.Subcomplex.range (σ ≫ A.ι) ≤ A ⊓ fullSubcomplex X P := by
      refine le_inf ?_ ?_
      · rintro Δ _ ⟨y, rfl⟩
        exact (σ.app Δ y).2
      · apply range_le_fullSubcomplex
        intro y
        have hy : y ∈ (SSet.horn (n + 2) i).obj (op ⦋0⦌) := by
          rw [SSet.horn_obj_zero]; trivial
        have h1 : (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).1 = (σ.app (op ⦋0⦌) y).1 :=
          congr_arg (fun φ => (φ.app (op ⦋0⦌) ⟨y, hy⟩).1) hσ
        have h2 := (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).2.2 (𝟙 _)
        rw [op_id, Functor.map_id_apply, h1] at h2
        exact h2
    refine ⟨SSet.Subcomplex.lift (σ ≫ A.ι) hrange, ?_⟩
    rw [← cancel_mono (A ⊓ fullSubcomplex X P).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      ← Category.assoc, ← hσ]
    rfl

/-- A full simplicial subset of a quasicategory is a quasicategory. -/
instance quasicategory_fullSubcomplex [SSet.Quasicategory X] (P : Set (X _⦋0⦌)) :
    SSet.Quasicategory (fullSubcomplex X P : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ (fullSubcomplex X P).ι)
    have hrange : SSet.Subcomplex.range σ ≤ fullSubcomplex X P := by
      apply range_le_fullSubcomplex
      intro y
      have hy : y ∈ (SSet.horn (n + 2) i).obj (op ⦋0⦌) := by
        rw [SSet.horn_obj_zero]; trivial
      have h1 : (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).1 = σ.app (op ⦋0⦌) y :=
        congr_arg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hσ
      have h2 := (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply, h1] at h2
      exact h2
    refine ⟨SSet.Subcomplex.lift σ hrange, ?_⟩
    rw [← cancel_mono (fullSubcomplex X P).ι]
    simpa using hσ

end InfinityCat

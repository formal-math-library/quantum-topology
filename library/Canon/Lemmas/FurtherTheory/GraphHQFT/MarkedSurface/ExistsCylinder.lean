/-
Every coloured surface has a cylinder.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder

/-!
# Every coloured surface has a cylinder

## Main results

* `ColouredSurface.exists_cylinder`: every coloured surface has a cylinder.
-/

open CategoryTheory TensorCat HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredSurface

open MarkedSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {r : M.marks → ℝ} {hr : M.AreSizes r} {n : ℕ} {e : M.marks ≃ Fin n}

theorem projects_of_projectsTrack {i : Fin n} {q : (M.cylinderGraph hr e).Point}
    {τ : (M.cylinderGraph hr e).Track q (.inl i)} {p : M.Point} {a : M.marks} {γ : M.Track p a}
    (h : ProjectsTrack (P := (M.cylinderGraph hr e).toXGraph) (M.product hr e) τ γ) :
    M.Projects hr e τ γ := by
  obtain ⟨δ', δ, t₀, ht₀, hδ', hδ, h, h'⟩ := h
  exact ⟨δ', δ, t₀, ht₀, hδ', hδ, h,
    fun t ht => ⟨(h' t ht).1, fun ht₁ => ⟨_, (h' t ht).2 ht₁, rfl⟩⟩⟩

variable (M hr e)

/-- The product of a coloured surface with `[0, 1]` is a cylinder. -/
def cylinderData : (M.cylinder hr e).Cylinder where
  toDiffeomorph := M.product hr e
  source_eq _ := rfl
  target_eq _ := rfl
  coupons_eq := rfl
  arc := e
  arc_eq := M.cylinder_arc_eq hr e
  framing_eq a t _ := M.cylinder_framing_eq hr e a t
  mapClass_eq := M.cylinder_mapClass_eq hr e
  colour_eq τ γ h := (projects_of_projectsTrack h).colour_eq (e.symm_apply_apply _)
  iso_eq β' β hβ τ γ h τ' γ' h' hτ hγ b hb' hb := by
    obtain ⟨δ', δ, rfl, rfl, hδ⟩ := hβ
    exact (projects_of_projectsTrack h).iso_heq (e.symm_apply_apply _) hδ
      (projects_of_projectsTrack h') hτ hb' hγ hb
  source_colourIso _ _ _ := ⟨_, rfl⟩
  target_colourIso _ _ _ := ⟨_, rfl⟩

/-- **Every coloured surface has a cylinder.** -/
theorem exists_cylinder (M : ColouredSurface S φ) :
    ∃ W : ColouredCobordism M M, Nonempty W.Cylinder := by
  obtain ⟨r, hr⟩ := M.exists_areSizes
  have := M.finite_marks.to_subtype
  exact ⟨_, ⟨M.cylinderData hr (Finite.equivFin M.marks)⟩⟩

end FurtherTheory.GraphHQFT.ColouredSurface

end

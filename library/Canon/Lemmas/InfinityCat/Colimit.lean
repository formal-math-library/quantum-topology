import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Slice

/-!
# Colimit cocones in the nerve of a preorder and under diagrams without vertices

In the nerve of a preorder colimits are least upper bounds; a colimit of a diagram without
vertices is a strongly initial vertex.

* `InfinityCat.isColimitCocone_nerve_iff`: a map `h : K ⊗ Δ[1] ⟶ nerve P` is a colimit cocone
  with vertex `x` exactly when it ends at `x` and `x` is a least upper bound of the vertices of
  the diagram that `h` starts from.
* `InfinityCat.exists_isColimitCocone_nerve`: a diagram with a least upper bound has a colimit
  cocone.
* `InfinityCat.hasColimitsOfShape_nerve_iff`: the nerve of `P` has colimits of shape `K`
  exactly when the vertices of every `K`-shaped diagram have a least upper bound.
* `InfinityCat.preservesColimitsOfShape_nerveMap_iff`: the map of nerves induced by a monotone
  map preserves colimits of shape `K` exactly when the monotone map preserves the least upper
  bounds of `K`-shaped diagrams.
* `InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty`: under a diagram without
  vertices the colimit cocones are the strongly initial vertices; so a simplicial set has
  colimits of such a shape exactly when it has a strongly initial vertex
  (`InfinityCat.hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty`).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K : SSet.{u}} {P : Type u} [Preorder P]

/-- In the nerve of a preorder, a map `h : K ⊗ Δ[1] ⟶ nerve P` is a colimit cocone with vertex
`x` exactly when it ends at `x` and `x` is a least upper bound of the vertices of the diagram
that `h` starts from. -/
theorem isColimitCocone_nerve_iff (h : K ⊗ Δ[1] ⟶ nerve P) (x : P) :
    IsColimitCocone h (nerveEquiv.symm x) ↔
      ι₁ ≫ h = const (nerveEquiv.symm x) ∧
        IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((ι₀ ≫ h).app _ k)) x := by
  have key : ∀ hx : ι₁ ≫ h = const (nerveEquiv.symm x),
      IsStronglyInitial (altSlice.coconeVertex h (nerveEquiv.symm x) hx) ↔
        IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((ι₀ ≫ h).app _ k)) x := by
    intro hx
    have hproj : nerveEquiv ((altSlice.proj (ι₀ ≫ h)).app _
        (altSlice.coconeVertex h (nerveEquiv.symm x) hx)) = x := by
      rw [altSlice.proj_app]
      exact (congrArg nerveEquiv (yonedaEquiv_const _)).trans (nerveEquiv.apply_symm_apply x)
    have hub : x ∈ upperBounds (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((ι₀ ≫ h).app _ k)) := by
      rintro _ ⟨k, rfl⟩
      refine (nerve_homotopy_le h k).trans (le_of_eq ?_)
      rw [hx]
      exact (congrArg nerveEquiv (const_app_zero (Y := nerve P) (nerveEquiv.symm x) k)).trans
        (nerveEquiv.apply_symm_apply x)
    rw [altSlice.isStronglyInitial_nerve_iff, hproj]
    constructor
    · intro hl
      exact ⟨hub, fun y hy ↦ hl y fun k ↦ hy ⟨k, rfl⟩⟩
    · rintro ⟨-, hl⟩ y hy
      exact hl (by rintro _ ⟨k, rfl⟩; exact hy k)
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨hx, (key hx).1 hs⟩
  · rintro ⟨hx, hl⟩
    exact ⟨hx, (key hx).2 hl⟩

/-- In the nerve of a preorder, a diagram with a least upper bound `x` has a colimit cocone
with vertex `x`. -/
theorem exists_isColimitCocone_nerve (p : K ⟶ nerve P) (x : P)
    (hx : IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x) :
    ∃ h : K ⊗ Δ[1] ⟶ nerve P, ι₀ ≫ h = p ∧ IsColimitCocone h (nerveEquiv.symm x) := by
  obtain ⟨h, h₀, h₁⟩ := exists_nerve_homotopy p (const (nerveEquiv.symm x)) (fun k ↦ by
    refine (hx.1 ⟨k, rfl⟩).trans (le_of_eq ?_)
    exact ((congrArg nerveEquiv (const_app_zero (Y := nerve P) (nerveEquiv.symm x) k)).trans
      (nerveEquiv.apply_symm_apply x)).symm)
  refine ⟨h, h₀, (isColimitCocone_nerve_iff h x).2 ⟨h₁, ?_⟩⟩
  rw [h₀]
  exact hx

/-- The nerve of a preorder has colimits of shape `K` exactly when the vertices of every
`K`-shaped diagram have a least upper bound. -/
theorem hasColimitsOfShape_nerve_iff (K : SSet.{u}) :
    HasColimitsOfShape K (nerve P) ↔
      ∀ p : K ⟶ nerve P, ∃ x : P, IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x := by
  constructor
  · intro hK p
    obtain ⟨h, x, rfl, hh⟩ := hK p
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact ⟨x, ((isColimitCocone_nerve_iff h x).1 hh).2⟩
  · intro hK p
    obtain ⟨x, hx⟩ := hK p
    obtain ⟨h, h₀, hh⟩ := exists_isColimitCocone_nerve p x hx
    exact ⟨h, nerveEquiv.symm x, h₀, hh⟩

/-- The map of nerves induced by a monotone map `g` preserves colimits of shape `K` exactly
when `g` preserves the least upper bounds of the vertices of `K`-shaped diagrams. -/
theorem preservesColimitsOfShape_nerveMap_iff {Q : Type u} [Preorder Q] (g : P → Q)
    (hg : Monotone g) (K : SSet.{u}) :
    PreservesColimitsOfShape K (nerveMap hg.functor) ↔
      ∀ (p : K ⟶ nerve P) (x : P),
        IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (p.app _ k)) x →
          IsLUB (Set.range fun k : K _⦋0⦌ ↦ g (nerveEquiv (p.app _ k))) (g x) := by
  have hF : ∀ x : P, (nerveMap hg.functor).app (op ⦋0⦌) (nerveEquiv.symm x) =
      nerveEquiv.symm (g x) :=
    fun x ↦ nerveMap_app_mk₀ hg.functor x
  constructor
  · intro hK p x hx
    obtain ⟨h, rfl, hh⟩ := exists_isColimitCocone_nerve p x hx
    have := hK h _ hh
    rw [hF, isColimitCocone_nerve_iff] at this
    exact this.2
  · intro hK h x hh
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    rw [isColimitCocone_nerve_iff] at hh
    rw [hF, isColimitCocone_nerve_iff]
    refine ⟨?_, hK _ x hh.2⟩
    rw [← Category.assoc, hh.1]
    exact (const_comp _ _).trans (congrArg const (hF x))

/-- Under a diagram without vertices, a map `h : K ⊗ Δ[1] ⟶ C` is a colimit cocone with vertex
`x` exactly when `x` is strongly initial. -/
theorem isColimitCocone_iff_isStronglyInitial_of_isEmpty {C : SSet.{u}} [IsEmpty (K _⦋0⦌)]
    (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) : IsColimitCocone h x ↔ IsStronglyInitial x := by
  have hx : ι₁ ≫ h = const x := hom_ext_of_isEmpty_vertex _ _
  have hproj : (altSlice.proj (ι₀ ≫ h)).app _ (altSlice.coconeVertex h x hx) = x := by
    rw [altSlice.proj_app]
    exact yonedaEquiv_const _
  have := altSlice.isIso_proj_of_isEmpty (ι₀ ≫ h)
  have key := isStronglyInitial_app_iff_of_isIso (altSlice.proj (ι₀ ≫ h))
    (altSlice.coconeVertex h x hx)
  rw [hproj] at key
  exact ⟨fun ⟨_, hs⟩ ↦ key.2 hs, fun hs ↦ ⟨hx, key.1 hs⟩⟩

/-- A simplicial set has colimits of a shape without vertices exactly when it has a strongly
initial vertex. -/
theorem hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty {C : SSet.{u}}
    [IsEmpty (K _⦋0⦌)] : HasColimitsOfShape K C ↔ ∃ x : C _⦋0⦌, IsStronglyInitial x := by
  have hK : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  constructor
  · intro hC
    obtain ⟨p⟩ := nonempty_hom_of_isEmpty (X := K) C
    obtain ⟨h, x, -, hh⟩ := hC p
    exact ⟨x, (isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).1 hh⟩
  · rintro ⟨x, hx⟩ p
    obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) C
    exact ⟨h, x, hom_ext_of_isEmpty_vertex _ _,
      (isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).2 hx⟩

end InfinityCat

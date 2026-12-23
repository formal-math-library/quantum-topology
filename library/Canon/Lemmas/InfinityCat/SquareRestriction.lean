import Canon.Lemmas.InfinityCat.ObjectRestriction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Restriction to a vertex in squares and triangles

In a family of cones on a cospan along which restriction to the cospan lifts against a
monomorphism, restriction along the edge to the right foot does so too as soon as restriction
along the left leg does.  In a family of triangles, restriction along the first edge connects
fibres if that along the long edge does and that along the last has fibres with connected spaces
of paths.

## Main results

* `InfinityCat.hasLiftingProperty_restr_square`
* `InfinityCat.hasLiftingProperty_restr_triangle`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat.LeftLocalization HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {N B : SSet.{w}} {Z : Over B}

/-- The right foot of a cone on a cospan. -/
abbrev rightFoot : Set (WithInitial WalkingCospan) :=
  {WithInitial.of WalkingCospan.right}

/-- The edge from the apex to the right foot. -/
abbrev rightEdge : Set (WithInitial WalkingCospan) :=
  {WithInitial.star, WithInitial.of WalkingCospan.right}

/-- The common end of the cospan. -/
abbrev cospanEnd : Set (WithInitial WalkingCospan) :=
  {WithInitial.of WalkingCospan.one}

/-- The left leg of the cospan. -/
abbrev leftEdge : Set (WithInitial WalkingCospan) :=
  {WithInitial.of WalkingCospan.left, WithInitial.of WalkingCospan.one}

/-- The cospan. -/
abbrev cospanPart : Set (WithInitial WalkingCospan) := {WithInitial.star}ᶜ

/-- **Restriction in a family of cones on a cospan**: the edge to the right foot is as the left
leg, when restriction to the cospan lifts. -/
theorem hasLiftingProperty_restr_square [Quiver.IsThin (WithInitial WalkingCospan)]
    (G : nerve (AsSmall.{w} (WithInitial WalkingCospan)) ⊗ N ⟶ B)
    (hZ : leftFibrations Z.hom) {A L : SSet.{w}} (i : A ⟶ L) [Mono i]
    [hc : HasLiftingProperty i
      (restr (partInclusion G (Set.subset_univ cospanPart)) Z)]
    [HasLiftingProperty i (restr (partInclusion G
      (Set.subset_insert (WithInitial.of WalkingCospan.left) cospanEnd : cospanEnd ⊆ leftEdge)) Z)] :
    HasLiftingProperty i (restr (partInclusion G
      (Set.subset_insert WithInitial.star rightFoot : rightFoot ⊆ rightEdge)) Z) := by
  let Q : Set (WithInitial WalkingCospan) :=
    {WithInitial.of WalkingCospan.right, WithInitial.of WalkingCospan.one}
  have hleft : leftEdge ⊆ cospanPart := by
    rintro x (rfl | rfl) <;> simp
  have hQ : Q ⊆ cospanPart := by
    rintro x (rfl | rfl) <;> simp
  have hrQ : rightFoot ⊆ Q := by
    rintro x rfl
    exact Or.inl rfl
  have hi : leftEdge ∩ Q = cospanEnd := by
    ext x
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rcases h with h | h <;> cases h
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inr rfl⟩
  -- the maps out of the cospan over those out of the right leg
  have hQi : HasLiftingProperty i (restr (partInclusion G hQ) Z) := by
    have : HasLiftingProperty i
        (restr (partInclusion G (Set.inter_subset_left : leftEdge ∩ Q ⊆ leftEdge)) Z) := by
      revert hi
      generalize leftEdge ∩ Q = S, (Set.inter_subset_left : leftEdge ∩ Q ⊆ leftEdge) = h
      rintro rfl
      assumption
    refine hasLiftingProperty_restr_union G (fun d x hx => ?_) hleft hQ i
    simp only [mem_objectSubcomplex_iff] at hx ⊢
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
    let F : ComposableArrows (AsSmall.{w} (WithInitial WalkingCospan)) d.unop.len := x
    have ea : AsSmall.down.obj (F.obj a) = WithInitial.of WalkingCospan.right := by
      have := hx a
      revert ha this
      generalize AsSmall.down.obj (F.obj a) = y
      rcases y with (_ | _ | _) | _ <;> simp
    have eb : AsSmall.down.obj (F.obj b) = WithInitial.of WalkingCospan.left := by
      have := hx b
      revert hb this
      generalize AsSmall.down.obj (F.obj b) = y
      rcases y with (_ | _ | _) | _ <;> simp [Q]
    rcases le_total a b with h | h
    · have f := AsSmall.down.map (F.map (homOfLE h))
      rw [ea, eb] at f
      have f' : WidePullbackShape.Hom _ _ := WithInitial.down f
      nomatch f'
    · have f := AsSmall.down.map (F.map (homOfLE h))
      rw [ea, eb] at f
      have f' : WidePullbackShape.Hom _ _ := WithInitial.down f
      nomatch f'
  have hr : (MorphismProperty.monomorphisms SSet.{w}).rlp (restr (partInclusion G hrQ) Z) := by
    refine rlp_restr_partInclusion G hZ (P := rightFoot) (Q := Q)
      (z := WithInitial.of WalkingCospan.right) (Set.mem_singleton _) hrQ ?_
    rintro q (rfl | rfl)
    exacts [⟨𝟙 _⟩, ⟨WithInitial.incl.map WalkingCospan.Hom.inr⟩]
  have h₁ := @hasLiftingProperty_restr_trans _ _ _ _ G Z _ _ _ _ _ i hrQ hQ
    (hr i (MorphismProperty.monomorphisms.infer_property i)) hQi
  have h₂ := @hasLiftingProperty_restr_trans _ _ _ _ G Z _ _ _ _ _ i (hrQ.trans hQ)
    (Set.subset_univ cospanPart) h₁ hc
  exact @hasLiftingProperty_restr_of_trans _ _ _ _ G Z _ _ _ _ _ i
    (Set.subset_insert WithInitial.star rightFoot) (Set.subset_univ rightEdge)
    (rlp_restr_partInclusion G hZ (P := rightEdge) (Q := Set.univ) (z := WithInitial.star)
      (Set.mem_insert _ _) (Set.subset_univ _)
      fun q _ => ⟨WithInitial.starInitial.to q⟩) h₂

/-- **Restriction in a family of triangles**: the first edge connects fibres when the long edge
does and the last edge does so for paths. -/
theorem hasLiftingProperty_restr_triangle (G : nerve (AsSmall.{w} (Fin 3)) ⊗ N ⟶ B)
    (hZ : leftFibrations Z.hom)
    [hlong : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{w}).Subcomplex).ι (restr (partInclusion G
      (Set.subset_insert (0 : Fin 3) {2} : ({2} : Set (Fin 3)) ⊆ {0, 2})) Z)]
    [hlast : HasLiftingProperty ((∂Δ[1] : (Δ[1] : SSet.{w}).Subcomplex).unionProd ∂Δ[1]).ι
      (restr (partInclusion G
        (Set.subset_insert (1 : Fin 3) {2} : ({2} : Set (Fin 3)) ⊆ {1, 2})) Z)] :
    HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{w}).Subcomplex).ι (restr (partInclusion G
      (Set.subset_insert (0 : Fin 3) {1} : ({1} : Set (Fin 3)) ⊆ {0, 1})) Z) := by
  let b : (∂Δ[1] : SSet.{w}) ⟶ Δ[1] := (∂Δ[1] : (Δ[1] : SSet.{w}).Subcomplex).ι
  have h₀ : ∀ {P : Set (Fin 3)} (_ : (0 : Fin 3) ∈ P),
      (MorphismProperty.monomorphisms SSet.{w}).rlp
        (restr (partInclusion G (Set.subset_univ P)) Z) := fun h =>
    rlp_restr_partInclusion G hZ h _ fun q _ => ⟨homOfLE (Fin.zero_le q)⟩
  let j₀₂ : ({2} : Set (Fin 3)) ⊆ {0, 2} := Set.subset_insert _ _
  let j₁₂ : ({2} : Set (Fin 3)) ⊆ {1, 2} := Set.subset_insert _ _
  let j₁ : ({1} : Set (Fin 3)) ⊆ {1, 2} := Set.singleton_subset_iff.2 (Or.inl rfl)
  have hb : MorphismProperty.monomorphisms SSet.{w} b :=
    MorphismProperty.monomorphisms.infer_property b
  have h₂ : HasLiftingProperty b (restr (partInclusion G (Set.subset_univ ({2} : Set (Fin 3)))) Z) :=
    @hasLiftingProperty_restr_trans _ _ _ _ G Z _ _ _ _ _ b j₀₂ (Set.subset_univ _) hlong
      (h₀ (Or.inl rfl) b hb)
  have : Fibration (restr (partInclusion G (Set.subset_univ ({1, 2} : Set (Fin 3)))) Z) :=
    hZ.fibration_precomp _ _
  have h₁₂ : HasLiftingProperty b
      (restr (partInclusion G (Set.subset_univ ({1, 2} : Set (Fin 3)))) Z) := by
    have hc : HasLiftingProperty b
        (restr (partInclusion G (Set.subset_univ ({1, 2} : Set (Fin 3)))) Z ≫
          restr (partInclusion G j₁₂) Z) := by
      rw [restr_partInclusion_comp]
      exact h₂
    exact @HigherCat.hasLiftingProperty_boundary_one_of_comp _ _ _ _ _
      (restr (partInclusion G j₁₂) Z) hc hlast
  have h₁ := rlp_restr_partInclusion G hZ (P := ({1} : Set (Fin 3)))
      (Q := ({1, 2} : Set (Fin 3))) (z := (1 : Fin 3)) rfl j₁ (by
      rintro q (rfl | rfl)
      exacts [⟨𝟙 _⟩, ⟨homOfLE (by decide)⟩]) b hb
  exact @hasLiftingProperty_restr_of_trans _ _ _ _ G Z _ _ _ _ _ b
    (Set.subset_insert (0 : Fin 3) {1}) (Set.subset_univ _) (h₀ (Or.inl rfl))
    (@hasLiftingProperty_restr_trans _ _ _ _ G Z _ _ _ _ _ b j₁ (Set.subset_univ _) h₁ h₁₂)

end InfinityCat

end

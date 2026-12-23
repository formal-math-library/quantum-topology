/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou, Nick Ward
-/
import Canon.Lemmas.InfinityCat.UnderVertex.Filling

/-!
# Spheres and prisms over a base with differences

For a map with a zero section: the simplices in a fibre with zero boundary, those among them that
bound, and the prisms with zero sides between two of them over an edge.  Also the gluing and the
extensionality of maps on a horn or a boundary times a simplicial set.

## Main definitions

* `InfinityCat.IsSphere`, `InfinityCat.IsNull`, `InfinityCat.IsPrism`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Limits
  SSet Opposite

namespace SSet

variable {n : ℕ} {T T' Y : SSet.{u}}

/-- Maps on the boundary times a simplicial set agree if they agree on every face. -/
theorem boundary.tensor_hom_ext {f g : (∂Δ[n + 1] : SSet.{u}) ⊗ T ⟶ Y}
    (h : ∀ l : Fin (n + 2), boundary.ι l ▷ T ≫ f = boundary.ι l ▷ T ≫ g) : f = g :=
  (cancel_epi (β_ T _).hom).1 <| curry_injective <| boundary.hom_ext fun l ↦ by
    rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h]

/-- Maps on the boundary of a point, times simplicial sets, agree. -/
theorem boundary.tensor_hom_ext₀ (f g : ((∂Δ[0] : SSet.{u}) ⊗ T) ⊗ T' ⟶ Y) : f = g := by
  ext n ⟨⟨⟨x, hx⟩, _⟩, _⟩
  exact absurd hx (by simp)

/-- Maps on the boundary of a point, times a simplicial set, agree. -/
theorem boundary.tensor_hom_ext₀' (f g : (∂Δ[0] : SSet.{u}) ⊗ T ⟶ Y) : f = g := by
  ext n ⟨⟨x, hx⟩, _⟩
  exact absurd hx (by simp)

/-- Maps on a horn times a simplicial set agree if they agree on every face. -/
theorem horn.tensor_hom_ext {i : Fin (n + 2)} {f g : (Λ[n + 1, i] : SSet.{u}) ⊗ T ⟶ Y}
    (h : ∀ (l : Fin (n + 2)) (hl : l ≠ i), horn.ι i l hl ▷ T ≫ f = horn.ι i l hl ▷ T ≫ g) :
    f = g :=
  (cancel_epi (β_ T _).hom).1 <| curry_injective <| horn.hom_ext' fun l hl ↦ by
    rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h l hl]

/-- A compatible family on the faces of a horn, times a simplicial set, comes from the horn. -/
theorem horn.exists_tensor_desc {i : Fin (n + 3)}
    (F : ∀ (l : Fin (n + 3)), l ≠ i → (Δ[n + 1] ⊗ T ⟶ Y))
    (h : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ▷ T ≫ F j hj =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ▷ T ≫ F k hk) :
    ∃ φ : (Λ[n + 2, i] : SSet.{u}) ⊗ T ⟶ Y,
      ∀ l hl, horn.ι i l hl ▷ T ≫ φ = F l hl := by
  have hc : horn.IsCompatible fun l hl ↦ curry ((β_ T _).hom ≫ F l hl) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h j k hj hk hjk]
  refine ⟨(β_ _ T).hom ≫ uncurry hc.desc, fun l hl ↦ ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hc.ι_desc,
    uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The horn in the boundary. -/
noncomputable def horn.toBoundary (i : Fin (n + 2)) :
    (Λ[n + 1, i] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.homOfLE fun _ s hs hsur ↦ hs (by simp [hsur.range_eq])

instance (i : Fin (n + 2)) : Mono (horn.toBoundary.{u} i) :=
  mono_of_mono_fac (show horn.toBoundary i ≫ ∂Δ[n + 1].ι = Λ[n + 1, i].ι from rfl)

/-- The horn in the boundary lies over the simplex. -/
@[reassoc (attr := simp)]
theorem horn.toBoundary_ι (i : Fin (n + 2)) :
    horn.toBoundary.{u} i ≫ ∂Δ[n + 1].ι = Λ[n + 1, i].ι :=
  rfl

/-- The faces of the horn are those of the boundary. -/
@[reassoc (attr := simp)]
theorem horn.ι_toBoundary (i l : Fin (n + 2)) (hl : l ≠ i) :
    horn.ι i l hl ≫ horn.toBoundary.{u} i = boundary.ι l :=
  (cancel_mono ∂Δ[n + 1].ι).1 (by simp)

end SSet

namespace InfinityCat

variable {U X K A B : SSet.{u}} {π : U ⟶ X} (G : SubtractionOver π) {d : ℕ}

/-- The zero map over a vertex. -/
noncomputable abbrev zeroOn (b : X _⦋0⦌) : A ⟶ U :=
  const b ≫ G.zero

/-- A simplex in the fibre over `b` with zero boundary. -/
def IsSphere (b : X _⦋0⦌) (x : Δ[d] ⟶ U) : Prop :=
  x ≫ π = const b ∧ ∂Δ[d].ι ≫ x = zeroOn G b

/-- A simplex in the fibre over `b` is the face opposite the first vertex of one with all other
faces zero. -/
def IsNull (b : X _⦋0⦌) (x : Δ[d] ⟶ U) : Prop :=
  ∃ R : Δ[d + 1] ⟶ U, R ≫ π = const b ∧ stdSimplex.δ 0 ≫ R = x ∧
    ∀ j : Fin (d + 1), stdSimplex.δ j.succ ≫ R = zeroOn G b

/-- A prism with zero sides over an edge. -/
def IsPrism (f : Δ[1] ⟶ X) (Φ : Δ[d] ⊗ Δ[1] ⟶ U) : Prop :=
  Φ ≫ π = snd _ _ ≫ f ∧ ∂Δ[d].ι ▷ Δ[1] ≫ Φ = (snd _ _ ≫ f) ≫ G.zero

variable (h : K ⊗ Δ[1] ⟶ X)

/-- The leg of a cylinder at a vertex. -/
noncomputable abbrev legEdge (k : K _⦋0⦌) : Δ[1] ⟶ X :=
  lift (const k) (𝟙 _) ≫ h

/-- The value of a cylinder at its start over a vertex. -/
noncomputable abbrev legStart (k : K _⦋0⦌) : X _⦋0⦌ :=
  (ι₀ ≫ h).app (op ⦋0⦌) k

/-- The zero family of paths over given legs. -/
noncomputable abbrev zeroPath (s : A ⟶ K) : A ⊗ Δ[1] ⟶ U :=
  (s ▷ Δ[1] ≫ h) ≫ G.zero

variable {h}

/-- The legs over a constant map. -/
theorem const_whiskerRight_comp (k : K _⦋0⦌) :
    (const k : A ⟶ K) ▷ Δ[1] ≫ h = snd _ _ ≫ legEdge h k := by
  rw [← Category.assoc (snd _ _)]
  refine congrArg (· ≫ h) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Restrictions of zero are zero. -/
theorem comp_zeroPath (s : A ⟶ K) (j : B ⟶ A) :
    j ▷ Δ[1] ≫ zeroPath G h s = zeroPath G h (j ≫ s) := by
  rw [← Category.assoc, ← comp_whiskerRight_assoc]

/-- Restrictions of the zero family over a vertex are zero. -/
theorem comp_zeroPath_const (k : K _⦋0⦌) (j : B ⟶ A) :
    j ▷ Δ[1] ≫ zeroPath G h (const k) = zeroPath G h (const k) := by
  rw [comp_zeroPath, comp_const]

/-- Zero ends at zero. -/
theorem ι₁_zeroPath {y : X _⦋0⦌} (hy : ι₁ ≫ h = const y) (s : A ⟶ K) :
    ι₁ ≫ zeroPath G h s = zeroOn G y := by
  rw [← Category.assoc, ι₁_comp_assoc, hy, comp_const]

/-- Zero over a vertex starts at zero. -/
theorem ι₀_zeroPath (k : K _⦋0⦌) :
    ι₀ ≫ zeroPath G h (const k : A ⟶ K) = zeroOn G (legStart h k) := by
  rw [← Category.assoc, ι₀_comp_assoc, const_comp]

/-- The first face of a map on the boundary that agrees on the other faces with a map defined
on the simplex agrees with it on its boundary. -/
theorem boundary_face_zero_agree {T Y : SSet.{u}} {m : ℕ}
    {f g : (∂Δ[m + 1] : SSet.{u}) ⊗ T ⟶ Y}
    (e : ∀ l : Fin (m + 1), boundary.ι l.succ ▷ T ≫ f = boundary.ι l.succ ▷ T ≫ g) :
    ∂Δ[m].ι ▷ T ≫ boundary.ι 0 ▷ T ≫ f = ∂Δ[m].ι ▷ T ≫ boundary.ι 0 ▷ T ≫ g := by
  obtain _ | m := m
  · exact boundary.tensor_hom_ext₀' _ _
  refine boundary.tensor_hom_ext fun l ↦ ?_
  have hl : boundary.ι.{u} l ≫ ∂Δ[m + 1].ι ≫ boundary.ι 0 =
      stdSimplex.δ 0 ≫ boundary.ι l.succ := by
    rw [← cancel_mono ∂Δ[m + 2].ι]
    simp only [Category.assoc, boundary.ι_ι, boundary.ι_ι_assoc]
    exact (stdSimplex.δ_comp_δ (Fin.zero_le l)).symm
  simp only [← comp_whiskerRight_assoc, hl]
  simp only [comp_whiskerRight_assoc, e l]

end InfinityCat

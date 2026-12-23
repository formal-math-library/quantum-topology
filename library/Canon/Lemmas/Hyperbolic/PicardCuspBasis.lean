/-
The six cusps of the congruence subgroup of level `2 + i` of the Picard group, as isometries.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.PicardCusps

/-!
# Meridians and longitudes of the six cusps of a congruence subgroup of the Picard group

The congruence subgroup of level `2 + i` of the Picard group acts on hyperbolic 3-space as the
group of isometries `Hyperbolic.Picard.isomGamma`. This file restates the description of its six
cusps in terms of isometries and horoballs:

* `Hyperbolic.Picard.isomMeridian i`, `Hyperbolic.Picard.isomLongitude i`: the two generators of
  the group of the `i`-th cusp, as elements of `isomGamma`;
* `Hyperbolic.Picard.cuspCoord i`: the Möbius coordinate of the horoball of the `i`-th cusp;
* `Hyperbolic.Picard.isomMeridian_apply`, `Hyperbolic.Picard.isomLongitude_apply`: in this
  coordinate the generators are the translations by `2 + i` and by `-1 + 2 i`;
* `Hyperbolic.Picard.eq_and_mem_closure_of_image_inter`: an element of the group that moves a
  point of one of the six horoballs into one of them fixes the cusp and is a product of powers of
  its two generators;
* `Hyperbolic.Picard.exists_isCompact_forall_exists_mem_isomGamma`: a compact set and the six
  horoballs together meet every orbit;
* `Hyperbolic.Picard.exists_cusp_data`: all of these together.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Picard

open UpperHalfSpace

/-- The Möbius coordinate of the horoball of the `i`-th cusp: the matrix of the representative
`cuspRep i`, with complex entries. -/
def cuspCoord (i : Fin 6) : SpecialLinearGroup (Fin 2) ℂ :=
  toSL (cuspRep i)

/-- The isometry of a matrix of the congruence subgroup belongs to `isomGamma`. -/
theorem moebius_toSL_mem_isomGamma {γ : SpecialLinearGroup (Fin 2) GaussianInt} (hγ : γ ∈ Gamma) :
    moebius (toSL γ) ∈ isomGamma :=
  ⟨γ, hγ, rfl⟩

/-- The meridian of the `i`-th cusp as an isometry of the congruence group. -/
def isomMeridian (i : Fin 6) : isomGamma :=
  ⟨moebius (toSL (cuspMeridian i)), moebius_toSL_mem_isomGamma (cuspMeridian_mem i)⟩

/-- The longitude of the `i`-th cusp as an isometry of the congruence group. -/
def isomLongitude (i : Fin 6) : isomGamma :=
  ⟨moebius (toSL (cuspLongitude i)), moebius_toSL_mem_isomGamma (cuspLongitude_mem i)⟩

/-- In the coordinate of the `i`-th cusp the meridian is the translation by `2 + i`. -/
theorem isomMeridian_apply (i : Fin 6) (p : UpperHalfSpace) :
    (isomMeridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (cuspCoord i • p) =
      cuspCoord i • UpperHalfSpace.shift (2 + I) p := by
  show moebius (toSL (cuspMeridian i)) (toSL (cuspRep i) • p) = _
  rw [moebius_apply]
  exact cuspMeridian_smul i p

/-- In the coordinate of the `i`-th cusp the longitude is the translation by `-1 + 2 i`. -/
theorem isomLongitude_apply (i : Fin 6) (p : UpperHalfSpace) :
    (isomLongitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (cuspCoord i • p) =
      cuspCoord i • UpperHalfSpace.shift (-1 + 2 * I) p := by
  show moebius (toSL (cuspLongitude i)) (toSL (cuspRep i) • p) = _
  rw [moebius_apply]
  exact cuspLongitude_smul i p

/-- An isometry of the congruence group that moves a point of the horoball of the `i`-th cusp
into the horoball of the `j`-th cusp has `i = j` and is a product of powers of the meridian and
the longitude of this cusp. -/
theorem eq_and_mem_closure_of_image_inter {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ isomGamma) {i j : Fin 6}
    (h : (γ '' horoball (cuspCoord i) ∩ horoball (cuspCoord j)).Nonempty) :
    i = j ∧ γ ∈ Subgroup.closure
      {(isomMeridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (isomLongitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  obtain ⟨G, hG, rfl⟩ := hγ
  obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨q, hq, hpq⟩⟩ := h
  have hpq' : toSL G • toSL (cuspRep i) • p = toSL (cuspRep j) • q := by
    rw [MonoidHom.comp_apply, moebius_apply] at hpq
    exact hpq.symm
  obtain ⟨hij, hmem⟩ := eq_and_mem_closure_of_smul_eq hG hp hq hpq'
  refine ⟨hij, ?_⟩
  have h2 := Subgroup.mem_map_of_mem (moebius.comp toSL) hmem
  rw [MonoidHom.map_closure, Set.image_pair] at h2
  exact h2

/-- A compact set and the horoballs of the six cusps together meet every orbit of the congruence
group. -/
theorem exists_isCompact_forall_exists_mem_isomGamma :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧
      ∀ p, ∃ γ ∈ isomGamma, γ p ∈ K ∪ ⋃ i, horoball (cuspCoord i) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_forall_exists_mem_Gamma
  refine ⟨K, hK, fun p => ?_⟩
  obtain ⟨G, hG, hp⟩ := h p
  refine ⟨moebius (toSL G), moebius_toSL_mem_isomGamma hG, ?_⟩
  rw [moebius_apply]
  rcases hp with hp | ⟨i, q, hq, hpq⟩
  · exact Or.inl hp
  · exact Or.inr (Set.mem_iUnion.2 ⟨i, q, hq, hpq.symm⟩)

/-- The six cusps of the congruence subgroup of level `2 + i` of the Picard group: in the
coordinates `cuspCoord i` the isometries `isomMeridian i` and `isomLongitude i` are the
translations by `2 + i` and `-1 + 2 i`, which are linearly independent over the real numbers; an
element of the group that moves a point of one of the six horoballs into one of them fixes the
cusp and lies in the group generated by its meridian and longitude; and a compact set together
with the six horoballs meets every orbit. -/
theorem exists_cusp_data :
    ∃ (g : Fin 6 → SpecialLinearGroup (Fin 2) ℂ) (a b : Fin 6 → ℂ),
      (∀ i, LinearIndependent ℝ ![a i, b i]) ∧
      (∀ i p, (isomMeridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (a i) p) ∧
      (∀ i p, (isomLongitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
        g i • UpperHalfSpace.shift (b i) p) ∧
      (∀ i j, ∀ γ ∈ isomGamma, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
        i = j ∧ γ ∈ Subgroup.closure
          {(isomMeridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
            (isomLongitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
      ∃ K : Set UpperHalfSpace, IsCompact K ∧
        ∀ p, ∃ γ ∈ isomGamma, γ p ∈ K ∪ ⋃ i, horoball (g i) :=
  ⟨cuspCoord, fun _ => 2 + I, fun _ => -1 + 2 * I, fun _ => linearIndependent_cusp,
    isomMeridian_apply, isomLongitude_apply, fun _ _ _ hγ h => eq_and_mem_closure_of_image_inter hγ h,
    exists_isCompact_forall_exists_mem_isomGamma⟩

end Hyperbolic.Picard

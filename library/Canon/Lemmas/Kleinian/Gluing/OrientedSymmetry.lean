/-
The mirror symmetry of oriented gluing data.
-/
import Canon.Lemmas.Kleinian.Gluing.DomainComplement
import Canon.Lemmas.Kleinian.Gluing.Normalisation
import Mathlib.SetTheory.Cardinal.Order

/-!
# The symmetry of oriented data

The oriented data of gluing data have a symmetry: a group goes to its mirror image, or to itself
by one of its reversing elements, and a disc to its second copy, or to itself by a reversing
element of its stabiliser, chosen together with that of the partner so that the pairing maps
intertwine the two.  The symmetry reverses the orientation and carries gluing homeomorphisms that
intertwine the stabilisers to themselves.

## Main definitions

* `Kleinian.Gluing.GluingData.pieceMirror`, `discMirror`: the permutations.
* `Kleinian.Gluing.GluingData.pieceSymmetry`, `discSymmetry`: the isometries.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.exists_discElements`: coherent reversing elements.
* `Kleinian.Gluing.GluingData.orientedGlue_discSymmetry`: the homeomorphisms are respected.
-/

noncomputable section

open Function Hyperbolic Set Topology
open scoped MatrixGroups OnePoint

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} (𝒢 : GluingData I J)

open Classical in
/-- A group goes to its mirror image if it has no reversing element, else to itself. -/
def pieceMirror : 𝒢.OrientedPieces → 𝒢.OrientedPieces :=
  Sum.elim (fun i => if h : 𝒢.G i ≤ orientationPreserving then .inr ⟨i, h⟩ else .inl i)
    fun i => .inl i

open Classical in
/-- A disc goes to its second copy if its stabiliser has no reversing element, else to itself. -/
def discMirror : 𝒢.OrientedDiscs → 𝒢.OrientedDiscs :=
  Sum.elim (fun j => if h : 𝒢.stab j ≤ orientationPreserving then .inr ⟨j, h⟩ else .inl j)
    fun j => .inl j

/-- The permutation of the groups is an involution. -/
theorem pieceMirror_pieceMirror (x : 𝒢.OrientedPieces) :
    𝒢.pieceMirror (𝒢.pieceMirror x) = x := by
  rcases x with i | ⟨i, hi⟩
  · by_cases h : 𝒢.G i ≤ orientationPreserving <;> simp [pieceMirror, h]
  · simp [pieceMirror, hi]

/-- The permutation of the discs is an involution. -/
theorem discMirror_discMirror (y : 𝒢.OrientedDiscs) :
    𝒢.discMirror (𝒢.discMirror y) = y := by
  rcases y with j | ⟨j, hj⟩
  · by_cases h : 𝒢.stab j ≤ orientationPreserving <;> simp [discMirror, h]
  · simp [discMirror, hj]

/-- The permutations keep the underlying group. -/
theorem pieceBase_pieceMirror (x : 𝒢.OrientedPieces) :
    𝒢.pieceBase (𝒢.pieceMirror x) = 𝒢.pieceBase x := by
  rcases x with i | ⟨i, hi⟩
  · by_cases h : 𝒢.G i ≤ orientationPreserving <;> simp [pieceMirror, pieceBase, h]
  · simp [pieceMirror, pieceBase]

/-- The permutations keep the underlying disc. -/
theorem discBase_discMirror (y : 𝒢.OrientedDiscs) :
    𝒢.discBase (𝒢.discMirror y) = 𝒢.discBase y := by
  rcases y with j | ⟨j, hj⟩
  · by_cases h : 𝒢.stab j ≤ orientationPreserving <;> simp [discMirror, discBase, h]
  · simp [discMirror, discBase]

/-- The image of a disc belongs to the image of its group. -/
theorem orientedPiece_discMirror (y : 𝒢.OrientedDiscs) :
    𝒢.orientedPiece (𝒢.discMirror y) = 𝒢.pieceMirror (𝒢.orientedPiece y) := by
  rcases y with j | ⟨j, hj⟩
  · by_cases h : 𝒢.G (𝒢.piece j) ≤ orientationPreserving
    · have h' : 𝒢.stab j ≤ orientationPreserving := inf_le_left.trans h
      simp [discMirror, orientedPiece, pieceMirror, h, h']
    · by_cases h' : 𝒢.stab j ≤ orientationPreserving <;>
        simp [discMirror, orientedPiece, pieceMirror, h, h']
  · by_cases h : 𝒢.G (𝒢.piece j) ≤ orientationPreserving <;>
      simp [discMirror, orientedPiece, pieceMirror, h]

/-- The pairing is respected. -/
theorem τ_discMirror (hv : 𝒢.IsValid) (y : 𝒢.OrientedDiscs) :
    (𝒢.oriented hv).τ (𝒢.discMirror y) = 𝒢.discMirror ((𝒢.oriented hv).τ y) := by
  rcases y with j | ⟨j, hj⟩
  · by_cases h : 𝒢.stab j ≤ orientationPreserving
    · simp [discMirror, oriented, IsValid.orientedPairing, h, hv.stab_τ_le h]
    · have h' : ¬𝒢.stab (𝒢.τ j) ≤ orientationPreserving := fun h' => h <| by
        simpa [hv.τ_τ] using hv.stab_τ_le h'
      simp [discMirror, oriented, IsValid.orientedPairing, h, h']
  · simp [discMirror, oriented, IsValid.orientedPairing]

open Classical in
/-- The element of the group in the symmetry: a reversing one if there is one. -/
def pieceElement (i : I) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  if 𝒢.G i ≤ orientationPreserving then 1 else 𝒢.reverser i

/-- It lies in the group. -/
theorem pieceElement_mem (i : I) : 𝒢.pieceElement i ∈ 𝒢.G i := by
  unfold pieceElement
  split_ifs with h
  exacts [one_mem _, 𝒢.reverser_mem h]

/-- The isometry carrying a group to its image. -/
def pieceSymmetry (x : 𝒢.OrientedPieces) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  𝒢.pieceMove (𝒢.pieceMirror x) * 𝒢.pieceElement (𝒢.pieceBase x) * (𝒢.pieceMove x)⁻¹

/-- It reverses the orientation. -/
theorem pieceSymmetry_notMem (x : 𝒢.OrientedPieces) :
    𝒢.pieceSymmetry x ∉ orientationPreserving := by
  have hr := fun i => 𝒢.reverser_notMem i
  rcases x with i | ⟨i, hi⟩
  · by_cases h : 𝒢.G i ≤ orientationPreserving <;>
      simp [pieceSymmetry, pieceMirror, pieceElement, pieceMove, pieceBase, h, hr]
  · simp [pieceSymmetry, pieceMirror, pieceElement, pieceMove, pieceBase, hi, hr]

/-- It conjugates a group into its image. -/
theorem pieceSymmetry_conj_mem_iff (hv : 𝒢.IsValid) (x : 𝒢.OrientedPieces)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    𝒢.pieceSymmetry x * g * (𝒢.pieceSymmetry x)⁻¹ ∈ (𝒢.oriented hv).G (𝒢.pieceMirror x) ↔
      g ∈ (𝒢.oriented hv).G x := by
  rw [mem_oriented_G, mem_oriented_G, 𝒢.pieceBase_pieceMirror, conj_mem_orientationPreserving_iff,
    show (𝒢.pieceMove (𝒢.pieceMirror x))⁻¹ * (𝒢.pieceSymmetry x * g * (𝒢.pieceSymmetry x)⁻¹) *
        𝒢.pieceMove (𝒢.pieceMirror x) = 𝒢.pieceElement (𝒢.pieceBase x) *
          ((𝒢.pieceMove x)⁻¹ * g * 𝒢.pieceMove x) * (𝒢.pieceElement (𝒢.pieceBase x))⁻¹ by
      simp only [pieceSymmetry]; group,
    Subgroup.mul_mem_cancel_right _ (inv_mem (𝒢.pieceElement_mem _)),
    Subgroup.mul_mem_cancel_left _ (𝒢.pieceElement_mem _)]

/-- It carries the complement of a domain to that of the image. -/
theorem pieceSymmetry_mem_compl_domain_iff (hv : 𝒢.IsValid) (x : 𝒢.OrientedPieces)
    (u : OnePoint ℂ) :
    sphereMap (𝒢.pieceSymmetry x) u ∈ ((𝒢.oriented hv).domain (𝒢.pieceMirror x))ᶜ ↔
      u ∈ ((𝒢.oriented hv).domain x)ᶜ := by
  refine not_congr ?_
  have hmem : ∀ (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (s : Set (OnePoint ℂ)) v,
      v ∈ sphereMap g '' s ↔ sphereMap g⁻¹ v ∈ s := fun g s v => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [sphereMap_inv_apply]
    · exact fun h => ⟨_, h, sphereMap_apply_inv g v⟩
  have ha := 𝒢.pieceElement_mem (𝒢.pieceBase x)
  rw [oriented_domain, oriented_domain, 𝒢.pieceBase_pieceMirror, hmem, hmem, ← sphereMap_mul,
    show (𝒢.pieceMove (𝒢.pieceMirror x))⁻¹ * 𝒢.pieceSymmetry x =
      𝒢.pieceElement (𝒢.pieceBase x) * (𝒢.pieceMove x)⁻¹ by simp only [pieceSymmetry]; group,
    sphereMap_mul]
  exact ⟨fun h => by simpa [sphereMap_inv_apply] using 𝒢.sphereMap_mem_domain (inv_mem ha) h,
    fun h => 𝒢.sphereMap_mem_domain ha h⟩

variable {𝒢}

/-- **Coherent reversing elements.**  Discs whose stabilisers have reversing elements get one
each, intertwined by the pairing maps; the others get `1`. -/
theorem IsValid.exists_discElements (hv : 𝒢.IsValid) :
    ∃ s : J → UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ j, s j ∈ 𝒢.stab j ∧
      𝒢.Carries j (s j) (s (𝒢.τ j)) ∧
      (s j ∈ orientationPreserving ↔ 𝒢.stab j ≤ orientationPreserving) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : J → J → Prop)
  have hle : ∀ j, (𝒢.stab (𝒢.τ j) ≤ orientationPreserving ↔
      𝒢.stab j ≤ orientationPreserving) := fun j =>
    ⟨fun h => by simpa [hv.τ_τ] using hv.stab_τ_le h, hv.stab_τ_le⟩
  have hex : ∀ j, ∃ r ∈ 𝒢.stab j,
      (r ∈ orientationPreserving ↔ 𝒢.stab j ≤ orientationPreserving) ∧
      (𝒢.stab j ≤ orientationPreserving → r = 1) := fun j => by
    by_cases h : 𝒢.stab j ≤ orientationPreserving
    · exact ⟨1, one_mem _, iff_of_true (one_mem _) h, fun _ => rfl⟩
    · obtain ⟨r, hr, hro⟩ := SetLike.not_le_iff_exists.1 h
      exact ⟨r, hr, iff_of_false hro h, fun h' => (h h').elim⟩
  choose r hr hro hr1 using hex
  choose c hc hcc using fun j => hv.exists_carries j (r j) (hr j)
  let s : J → UpperHalfSpace ≃ᵢ UpperHalfSpace := fun j =>
    if 𝒢.stab j ≤ orientationPreserving then 1 else if j < 𝒢.τ j then r j else c (𝒢.τ j)
  refine ⟨s, fun j => ?_⟩
  by_cases h : 𝒢.stab j ≤ orientationPreserving
  · simp only [s, h, if_true, (hle j).2 h]
    exact ⟨one_mem _, fun x _ => by simp [sphereMap_one], iff_of_true (one_mem _) trivial⟩
  have h' : ¬𝒢.stab (𝒢.τ j) ≤ orientationPreserving := (hle j).not.2 h
  rcases lt_or_gt_of_ne (hv.τ_ne j) with hlt | hlt
  · -- the partner is first: the element is carried from it
    have hs : s j = c (𝒢.τ j) ∧ s (𝒢.τ j) = r (𝒢.τ j) := by
      simp [s, h, h', hv.τ_τ, hlt, hlt.not_gt]
    rw [hs.1, hs.2]
    have hc' := hc (𝒢.τ j)
    have hcar := hcc (𝒢.τ j)
    simp only [hv.τ_τ] at hc'
    refine ⟨hc', fun x hx => ?_, iff_of_false (fun ho => ?_) h⟩
    · have hy := hv.mapsTo j hx
      have hsy : sphereMap (r (𝒢.τ j)) (𝒢.f j x) ∈ 𝒢.U (𝒢.τ j) :=
        (mem_setStabiliser.1 (hr _).2) ▸ mem_image_of_mem _ hy
      have e := hcar _ hy
      rw [hv.leftInv j x hx] at e
      rw [← e]
      have := hv.leftInv (𝒢.τ j) _ hsy
      rwa [hv.τ_τ] at this
    · exact h' ((hro _).1 ((hv.parity (hr _) hcar).2 ho))
  · have hs : s j = r j ∧ s (𝒢.τ j) = c j := by simp [s, h, h', hv.τ_τ, hlt, hlt.not_gt]
    rw [hs.1, hs.2]
    exact ⟨hr j, hcc j, hro j⟩

variable (𝒢) in
/-- The isometry carrying a disc to its image, from elements of the stabilisers. -/
def discSymmetry (s : J → UpperHalfSpace ≃ᵢ UpperHalfSpace) (y : 𝒢.OrientedDiscs) :
    UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  𝒢.discMove (𝒢.discMirror y) * s (𝒢.discBase y) * (𝒢.discMove y)⁻¹

variable {s : J → UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- It reverses the orientation. -/
theorem discSymmetry_notMem
    (hs : ∀ j, s j ∈ orientationPreserving ↔ 𝒢.stab j ≤ orientationPreserving)
    (y : 𝒢.OrientedDiscs) : 𝒢.discSymmetry s y ∉ orientationPreserving := by
  simp only [discSymmetry, mul_mem_orientationPreserving_iff, inv_mem_iff, discMove_mem_iff, hs]
  rcases y with j | ⟨j, hj⟩
  · by_cases h : 𝒢.stab j ≤ orientationPreserving <;> simp [discMirror, discBase, h]
  · simp [discMirror, discBase, hj]

/-- It carries a disc to its image. -/
theorem image_discSymmetry (hv : 𝒢.IsValid) (hs : ∀ j, s j ∈ 𝒢.stab j) (y : 𝒢.OrientedDiscs) :
    sphereMap (𝒢.discSymmetry s y) '' (𝒢.oriented hv).U y =
      (𝒢.oriented hv).U (𝒢.discMirror y) := by
  show sphereMap _ '' (sphereMap _ '' _) = sphereMap _ '' _
  rw [discSymmetry, 𝒢.discBase_discMirror, image_image]
  simp only [sphereMap_mul, sphereMap_inv_apply]
  rw [← image_image (sphereMap (𝒢.discMove (𝒢.discMirror y))), mem_setStabiliser.1 (hs _).2]

/-- Its difference from the isometry of the group lies in the group of the image. -/
theorem discSymmetry_mul_inv_mem (hv : 𝒢.IsValid)
    (hs : ∀ j, s j ∈ 𝒢.stab j ∧ (s j ∈ orientationPreserving ↔ 𝒢.stab j ≤ orientationPreserving))
    (y : 𝒢.OrientedDiscs) :
    𝒢.discSymmetry s y * (𝒢.pieceSymmetry (𝒢.orientedPiece y))⁻¹ ∈
      (𝒢.oriented hv).G ((𝒢.oriented hv).piece (𝒢.discMirror y)) := by
  rw [mem_oriented_G_piece, 𝒢.discBase_discMirror]
  refine ⟨?_, mul_mem_orientationPreserving_iff.2 (iff_of_false
    (discSymmetry_notMem (fun j => (hs j).2) y)
    fun h => 𝒢.pieceSymmetry_notMem _ (inv_mem_iff.1 h))⟩
  obtain ⟨b, hb, eb⟩ := 𝒢.exists_discMove_eq y
  obtain ⟨b', hb', eb'⟩ := 𝒢.exists_discMove_eq (𝒢.discMirror y)
  rw [𝒢.discBase_discMirror] at hb'
  rw [discSymmetry, pieceSymmetry, eb, eb', 𝒢.orientedPiece_discMirror, 𝒢.pieceBase_orientedPiece]
  have ha := 𝒢.pieceElement_mem (𝒢.piece (𝒢.discBase y))
  have hsG : s (𝒢.discBase y) ∈ 𝒢.G (𝒢.piece (𝒢.discBase y)) := (hs _).1.1
  have h := mul_mem (mul_mem (mul_mem hsG (inv_mem hb)) (inv_mem ha)) hb'
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h ⊢
  exact h

/-- **The homeomorphisms are respected.** -/
theorem orientedGlue_discSymmetry (hv : 𝒢.IsValid) (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hs : ∀ j x, Φ j (sphereMap (s j) x) = sphereMap (s (𝒢.τ j)) (Φ j x))
    (y : 𝒢.OrientedDiscs) (u : OnePoint ℂ) :
    𝒢.orientedGlue hv Φ (𝒢.discMirror y) (sphereMap (𝒢.discSymmetry s y) u) =
      sphereMap (𝒢.discSymmetry s ((𝒢.oriented hv).τ y)) (𝒢.orientedGlue hv Φ y u) := by
  simp only [orientedGlue_apply, discSymmetry, sphereMap_mul, sphereMap_inv_apply,
    𝒢.discBase_discMirror, 𝒢.τ_discMirror hv, hs, discBase_τ]

end Kleinian.Gluing.GluingData

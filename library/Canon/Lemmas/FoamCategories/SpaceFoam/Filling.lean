/-
The discs of a foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.CornerPoints
import Canon.Lemmas.FoamCategories.SpaceFoam.Filled

/-!
# The discs of a foam

The crossings and dots of a foam are discs, which are filled with pictures.  These fit the picture
that is read from the foam, also when it is seen through a motion of the plane.

## Main definitions

* `FoamCat.SpaceFoam.discColour`, `FoamCat.SpaceFoam.discPicture`: the discs and their pictures.

## Main results

* `FoamCat.SpaceFoam.fits_discPicture`, `FoamCat.SpaceFoam.isTurnable_discPicture`: the pictures
  fit into the discs and may be turned with them.
* `FoamCat.SpaceFoam.IsScan.isFilled`: they are the crossings and dots of the picture.
* `FoamCat.SpaceFoam.IsScan.nodup_discs`, `FoamCat.SpaceFoam.IsScan.mem_discs_iff`: every crossing
  and every dot is one disc.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy ShadedPlanar

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} (κ : ι → ℕ × ℕ × ℕ) (F : SpaceFoam ι)

open Classical in
/-- A crossing is a disc with four marked points, a dot a disc without marked points. -/
def discColour (q : ℂ) : Colour := if ∃ i, F.dot i = q then (false, 0) else (false, 2)

open Classical in
/-- The picture in the disc at the point `q`. -/
def discPicture (q : ℂ) : List Layer × List ℕ :=
  if h : ∃ i, F.dot i = q then
    ([([], .dot (κ h.choose).1 (κ h.choose).2.1 (κ h.choose).2.2, [])], [])
  else if h : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ F.gap p.1 q = 0 ∧ F.gap p.2 q = 0 then
    crossing h.choose.1 h.choose.2
  else crossing 0 1

variable {κ F} {N : ℕ} {φ : ℂ ≃ₜ ℂ} {x : List ℕ} {D : List Layer} {z : ℕ → ℂ} {a b : ℕ → ℕ}
  {O : Finset ℕ}

/-- The disc of a dot is filled with the dot. -/
theorem discPicture_dot {i : ι} (h : ∀ i', F.dot i' = F.dot i → i' = i) :
    F.discPicture κ (F.dot i) = ([([], .dot (κ i).1 (κ i).2.1 (κ i).2.2, [])], []) := by
  have h₁ : ∃ i', F.dot i' = F.dot i := ⟨i, rfl⟩
  rw [discPicture, dif_pos h₁, h _ h₁.choose_spec]

/-- The disc of a crossing is filled with the crossing. -/
theorem discPicture_cross {q : ℂ} {i j : ℕ} (hij : i < j) (hi : F.gap i q = 0)
    (hj : F.gap j q = 0) (h : ∀ k, k ≠ i → k ≠ j → F.gap k q ≠ 0) (hd : ∀ i, F.dot i ≠ q) :
    F.discPicture κ q = crossing i j := by
  have h₁ : ∃ p : ℕ × ℕ, p.1 < p.2 ∧ F.gap p.1 q = 0 ∧ F.gap p.2 q = 0 := ⟨(i, j), hij, hi, hj⟩
  rw [discPicture, dif_neg (not_exists.2 hd), dif_pos h₁]
  obtain ⟨h₂, h₃, h₄⟩ := h₁.choose_spec
  have key : ∀ k, F.gap k q = 0 → k = i ∨ k = j := fun k hk =>
    or_iff_not_imp_left.2 fun hi => by_contra fun hj => h k hi hj hk
  obtain ⟨h₅, h₆⟩ : h₁.choose.1 = i ∧ h₁.choose.2 = j := by
    rcases key _ h₃ with h₅ | h₅ <;> rcases key _ h₄ with h₆ | h₆ <;> omega
  rw [h₅, h₆]

/-- The pictures fit into the discs. -/
theorem fits_discPicture : Fits F.discColour (F.discPicture κ) := fun q => by
  by_cases h : ∃ i, F.dot i = q
  · rw [discPicture, discColour, dif_pos h, if_pos h]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rw [discPicture, discColour, dif_neg h, if_neg h]
    split_ifs <;> exact ⟨isPath_crossing _ _, rfl⟩

/-- The discs may be turned with their pictures. -/
theorem isTurnable_discPicture (q : ℂ) : IsTurnable O (F.discPicture κ q) := by
  rw [discPicture]
  split_ifs with h₁ h₂
  · exact isTurnable_nil _
  · exact isTurnable_crossing h₂.choose_spec.1.ne
  · exact isTurnable_crossing zero_ne_one

/-- The disc of a node of the foam seen through `φ` is filled with the node. -/
theorem IsNodeAt.isFilled {q : ℂ} {g : Node} (h : (F.comp φ).IsNodeAt κ q g) (u v : List ℕ) :
    IsNamed F.discColour ((u, g, v), φ q, (F.comp φ).turns q g) ∧
      IsFilled (F.discPicture κ) ((u, g, v), φ q, (F.comp φ).turns q g) := by
  cases g with
  | cup | cap => exact ⟨trivial, trivial⟩
  | dot c a j =>
    obtain ⟨-, i, h₁, h₂, h₃⟩ := h
    have h₄ : F.dot i = φ q := φ.symm_apply_eq.1 h₁
    refine ⟨by simp [IsNamed, discColour, ← h₄], ?_⟩
    rw [IsFilled, ← h₄, discPicture_dot fun i' hi' => h₃ i' (φ.symm_apply_eq.2 (hi'.trans h₄)), h₂]
  | cross i j =>
    obtain ⟨h₁, h₂, -, -, h₅, h₆, h₇⟩ := h
    have h₈ : ∀ i, F.dot i ≠ φ q := fun i hi => h₇ i (φ.symm_apply_eq.2 hi)
    have hij : i ≠ j := by
      rintro rfl
      exact h₅.false
    refine ⟨⟨by simp [discColour, h₈], ?_⟩, hij, ?_⟩
    · rw [turns, quarter]
      split_ifs <;> norm_num
    · rw [turns, quarter]
      rcases hij.lt_or_gt with h | h
      · rw [discPicture_cross (F := F) h h₁ h₂ h₆ h₈, if_pos h, if_pos (by split_ifs <;> decide)]
      · rw [discPicture_cross (F := F) h h₂ h₁ (fun k hj hi => h₆ k hi hj) h₈, if_neg h.not_gt,
          if_neg (by split_ifs <;> decide)]

/-- The discs are filled with the crossings and dots of the foam seen through `φ`. -/
theorem IsScan.isFilled (hs : (F.comp φ).IsScan κ x D z a b) {l : Layer × ℂ × ℕ}
    (hl : l ∈ (F.comp φ).decorate φ z D) :
    IsNamed F.discColour l ∧ IsFilled (F.discPicture κ) l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hl
  exact (hs.isNodeAt k hk).isFilled _ _

theorem discOf_eq_some {ι : Type} {l : Layer} {i j : ι} {r : ℕ} :
    discOf (l, i, r) = some j ↔ l.2.1.IsDisc ∧ i = j := by
  obtain ⟨u, g, v⟩ := l
  cases g <;> simp [discOf, Node.IsDisc]

/-- Every disc occurs once. -/
theorem IsScan.nodup_discs (hs : (F.comp φ).IsScan κ x D z a b) :
    (((F.comp φ).decorate φ z D).filterMap discOf).Nodup := by
  refine List.pairwise_filterMap.2 (List.pairwise_iff_getElem.2 fun i j hi hj hij q hq q' hq' => ?_)
  rw [length_decorate] at hj
  simp only [decorate, List.getElem_mapIdx, discOf_eq_some] at hq hq'
  rw [← hq.2, ← hq'.2]
  exact φ.injective.ne fun h => (hs.isScanned.im_lt i j hij hj).ne (congrArg _ h)

/-- The discs are the crossings and dots of the foam. -/
theorem IsScan.mem_discs_iff (hF : (F.comp φ).IsLeftDirected κ N)
    (hs : (F.comp φ).IsScan κ x D z a b) {q : ℂ} :
    q ∈ ((F.comp φ).decorate φ z D).filterMap discOf ↔ q ∈ F.corners := by
  have h : q ∈ F.corners ↔ φ.symm q ∈ (F.comp φ).corners := by
    simp [corners, comp]
  rw [h, hs.mem_corners_iff hF, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hq⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hl
    obtain ⟨h₁, h₂⟩ := discOf_eq_some.1 hq
    exact ⟨k, hk, (φ.symm_apply_eq.2 h₂.symm).symm, h₁⟩
  · rintro ⟨k, hk, h₁, h₂⟩
    exact ⟨_, List.mem_mapIdx.2 ⟨k, hk, rfl⟩,
      discOf_eq_some.2 ⟨h₂, by rw [h₁, φ.apply_symm_apply]⟩⟩

end FoamCat.SpaceFoam

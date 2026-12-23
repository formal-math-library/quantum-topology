/-
A foam seen through a motion of the plane is read as an equivalent word.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Beside
import Canon.Lemmas.FoamCategories.SpaceFoam.CarriedLevels
import Canon.Lemmas.FoamCategories.SpaceFoam.FieldMotion
import Canon.Lemmas.FoamCategories.SpaceFoam.Fields
import Canon.Lemmas.FoamCategories.SpaceFoam.Filling
import Canon.Lemmas.FoamCategories.SpaceFoam.Matched
import Canon.Lemmas.FoamCategories.SpaceFoam.Slices

/-!
# Foams seen through motions of the plane are read as equivalent words

A motion of the plane carries the regions, the seams, the crossings and the dots of a foam to those
of another one.  So the colourings of the levels of the pictures that are read from the two foams
correspond, and the pictures are equivalent.

## Main results

* `FoamCat.SpaceFoam.IsPlaneMotion.equivalent`: the pictures are equivalent.
-/

open Set FurtherNotions.PlanarIsotopy

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F F' : SpaceFoam ι} {N : ℕ} {φ : ℂ ≃ₜ ℂ}
  {x y x' y' : List ℕ} {D D' : List Layer} {z z' : ℕ → ℂ} {a b a' b' : ℕ → ℕ}

/-- The colours of a row that does not move. -/
theorem isRowAt_comp_iff {K : Type*} {h : ℂ → K} {c c' : ℕ → Prop → K} {t : ℝ}
    (ht : ∀ r, φ ⟨r, t⟩ = ⟨r, t⟩) :
    IsRowAt (F.comp φ).trace (fun q => h (φ q)) c t c' ↔ IsRowAt F.trace h c t c' := by
  have h₁ : ∀ r : ℝ, (⟨r, t⟩ : ℂ) ∈ (F.comp φ).trace ↔ (⟨r, t⟩ : ℂ) ∈ F.trace := fun r => by
    rw [mem_trace_comp, ht]
  have h₂ : row (F.comp φ).trace t = row F.trace t := Set.ext h₁
  constructor <;> rintro ⟨h₃, h₄, h₅⟩
  · refine ⟨fun r => ?_, h₂ ▸ h₄, h₂ ▸ h₅⟩
    have h₆ := h₃ r
    rwa [leftCount_eq, h₂, h₁, ht, ← leftCount_eq F.trace ⟨r, t⟩] at h₆
  · refine ⟨fun r => ?_, h₂ ▸ h₄, h₂ ▸ h₅⟩
    have h₆ := h₃ r
    rwa [leftCount_eq, h₂, h₁, ht, ← leftCount_eq F.trace ⟨r, t⟩]

/-- Below all nodes is the lowest level. -/
theorem IsScan.storey_bottom (hs : F.IsScan κ x D z a b) : storey z D.length (-1) = 0 :=
  storey_eq hs.isScanned.im_lt (Nat.zero_le _) fun k hk =>
    iff_of_false (abs_lt.1 (hs.abs_im_lt k hk)).1.not_gt (Nat.not_lt_zero k)

/-- Above all nodes is the highest level. -/
theorem IsScan.storey_top (hs : F.IsScan κ x D z a b) : storey z D.length 1 = D.length :=
  storey_eq hs.isScanned.im_lt le_rfl fun k hk => iff_of_true (abs_lt.1 (hs.abs_im_lt k hk)).2 hk

/-- Colourings of the levels are carried along by a motion of the plane. -/
theorem levelCarries_matched (hF : F.IsLeftDirected κ N) (hφ : IsPlaneMotion φ)
    (hF' : F' = F.comp φ) (hs : F.IsScan κ x D z a b) (hs' : F'.IsScan κ x D' z' a' b')
    {ν ν' : ℂ → ℂ} (hν : ν' = fun q => ν (φ q)) : LevelCarries x (F.decorate ν z D)
      (F'.decorate ν' z' D') (matched F φ z z' D.length D'.length) := by
  subst hF' hν
  refine ⟨fun k' hk' t' ht' => ?_, fun {K d e Φ} hΦ => ?_⟩
  · rw [map_fst_decorate] at ht'
    rw [length_decorate] at hk'
    rw [map_fst_decorate, length_decorate]
    exact hs.exists_matched hF hφ hs' hk' ht'
  · obtain ⟨h, c, h₁, h₂⟩ := hs.exists_isColourField hF hΦ
    obtain ⟨Φ', h₃, h₄⟩ := hs'.exists_isLevelColouring (hF.comp hφ) (h₁.comp hφ hF) c
    obtain ⟨r, hr, hfix⟩ := hφ.exists_fixed
    -- the levels below and above the square
    have key : ∀ t : ℝ, |t| = 1 → Φ' (storey z' D'.length t) = Φ (storey z D.length t) := by
      intro t ht
      have h₅ := h₄ t fun k hk he => (hs'.abs_im_lt k hk).ne (by rw [he, ht])
      rw [isRowAt_comp_iff fun s => hfix _ (.inr (by simpa [ht] using hr.le))] at h₅
      exact h₅.unique (hs.isScanned.finite_row t)
        (h₂ t fun k hk he => (hs.abs_im_lt k hk).ne (by rw [he, ht]))
    refine ⟨Φ', h₃, ?_, ?_, fun q q' hq => view_eq_of_matched hs hs' h₂ h₄ hq⟩
    · have h₅ := key (-1) (by simp)
      rwa [hs.storey_bottom, hs'.storey_bottom] at h₅
    · have h₅ := key 1 (by simp)
      rwa [hs.storey_top, hs'.storey_top, ← length_decorate, ← length_decorate] at h₅

/-- **A foam seen through a motion of the plane is read as an equivalent picture.** -/
theorem IsPlaneMotion.equivalent (hφ : IsPlaneMotion φ) (hF : F.IsLeftDirected κ N)
    (h : F.Reads κ (-1) x D 1 y) (h' : (F.comp φ).Reads κ (-1) x' D' 1 y') (O : Finset ℕ) :
    x' = x ∧ y' = y ∧ Equivalent O x y D D' := by
  obtain ⟨z, a, b, hs⟩ := hF.exists_isScan h
  obtain ⟨z', a', b', hs'⟩ := (hF.comp hφ).exists_isScan h'
  have hD := h.isPath
  have hD' := h'.isPath
  -- the ends
  have hx : x' = x := by
    have h₁ := hs.isSlice (-1) (by simp) fun k hk he => (hs.abs_im_lt k hk).ne (by simp [he])
    have h₂ := hs'.isSlice (-1) (by simp) fun k hk he => (hs'.abs_im_lt k hk).ne (by simp [he])
    rw [hs.storey_bottom] at h₁
    rw [hs'.storey_bottom] at h₂
    exact h₂.unique (h₁.comp hφ (by simp))
  subst hx
  have hy : y' = y := by
    have h₁ := hs.isSlice 1 (by simp) fun k hk he => (hs.abs_im_lt k hk).ne (by simp [he])
    have h₂ := hs'.isSlice 1 (by simp) fun k hk he => (hs'.abs_im_lt k hk).ne (by simp [he])
    rw [hs.storey_top] at h₁
    rw [hs'.storey_top] at h₂
    have h₃ := hD.take le_rfl
    have h₄ := hD'.take le_rfl
    rw [List.take_length] at h₃ h₄
    rw [hD.right_unique h₃, hD'.right_unique h₄]
    exact h₂.unique (h₁.comp hφ (by simp))
  subst hy
  refine ⟨rfl, rfl, ?_⟩
  have h₁ := levelCarries_matched hF hφ rfl hs hs' (ν := id) rfl
  have h₂ := levelCarries_matched (F' := F) (φ := φ.symm) (hF.comp hφ) hφ.symm
    (by rw [comp_comp, φ.symm_trans_self, comp_refl]) hs' hs (ν := φ) (ν' := id)
    (funext fun q => (φ.apply_symm_apply q).symm)
  rw [← flip_matched] at h₂
  have h₃ := h₁.equivalent (O := O) (0 : ℂ) (fits_discPicture (κ := κ) (F := F))
    isTurnable_discPicture
    (fun l hl => IsScan.isFilled (φ := Homeomorph.refl ℂ) hs hl) (fun l hl => hs'.isFilled hl)
    (by rwa [map_fst_decorate]) (by rwa [map_fst_decorate])
    (IsScan.nodup_discs (φ := Homeomorph.refl ℂ) hs) hs'.nodup_discs
    (fun q => (IsScan.mem_discs_iff (φ := Homeomorph.refl ℂ) hF hs).trans
      (hs'.mem_discs_iff (hF.comp hφ)).symm) h₂
    fun q q' hq => by
      rw [map_fst_decorate, map_fst_decorate]
      exact getD_eq_of_matched hs hs' hq
  rwa [map_fst_decorate, map_fst_decorate] at h₃

end FoamCat.SpaceFoam

/-
Cuffs round a cap of a plat and an outline.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CuffBelow
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CuffSlide

/-!
# Cuffs round a cap of a plat and an outline

A cuff that goes round a cap and round the side of an outline may slide along both, down to a foot
of the plat.

## Main results

* `Canon.PlatModel.spaceClass_union_cuff_eq`: the slide.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {R : Type*} [CommRing R] {K : Canon.Knot} {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {y₀ φ : ℝ} {p p' : ℝ × ℝ}

/-! ### Cuffs beside an outline -/

/-- The angles and radii of the cuffs that go round a cap and the side of an outline, or round the
cap alone, at some distance from the side. -/
def cuffRange : Set (ℝ × ℝ) :=
  Icc (1 / 2) (π + 1 / 16) ×ˢ (Ico 0 (1 / 200) ∪ Icc (1 / 100) (1 / 80))

theorem isOffCircle_outline_union (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) (hy : y₀ ^ 2 = 1) (hp : p ∈ cuffRange) :
    IsOffCircle y₀ (outline f g (topAngle false) ∪ S) p :=
  (isOffCircle_outline hf hg hy ⟨hp.1, hp.2.imp_right fun h => ⟨h.1, by linarith [h.2]⟩⟩).union
    (isOffCircle_of_isLinkIn hS hy (hp.2.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h =>
      ⟨by linarith [h.1], h.2⟩))

theorem mem_of_mem_cuffRange (hp : p ∈ cuffRange) : p ∈ Icc 0 (π + 1 / 16) ×ˢ Icc 0 (1 / 50) :=
  ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem isOffCircle_union_cuff (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) (hy : y₀ ^ 2 = 1) (hp : p ∈ cuffRange)
    (hp' : p' ∈ cuffRange) (h : p.1 ≠ p'.1) (κ : ℝ) :
    IsOffCircle y₀ (outline f g (topAngle false) ∪ S ∪ scaledCuff y₀ p.1 p.2 κ) p' :=
  (isOffCircle_outline_union hf hg hS hy hp').union (isOffCircle_scaledCuff
    (mem_of_mem_cuffRange hp).1 (mem_of_mem_cuffRange hp).2 (mem_of_mem_cuffRange hp') h)

theorem isLinkIn_union_cuff (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (hS : IsLinkIn (lowerRegion ∪ upperRegion) S)
    (hy : y₀ ^ 2 = 1) (hp : p ∈ cuffRange) (hp' : 0 < p.2) {κ : ℝ} (hκ : κ ≠ 0) :
    IsLinkIn K.1.imageᶜ (outline f g (topAngle false) ∪ S ∪ scaledCuff y₀ p.1 p.2 κ) :=
  isLinkIn_union_scaledCuff hf.image_quarterTurn_trans hK (isLinkIn_outline_union hf hg hK false hS)
    hy ⟨⟨(mem_of_mem_cuffRange hp).1.1, by linarith [(mem_of_mem_cuffRange hp).1.2]⟩, hp',
      (mem_of_mem_cuffRange hp).2.2⟩ (isOffCircle_outline_union hf hg hS hy hp) hκ

/-- **A cuff slides along a cap**, if it also goes round the outline. -/
theorem spaceClass_union_cuff_eq (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) {y₀ φ : ℝ} (hy : y₀ ^ 2 = 1)
    (hφ : φ ∈ Icc (1 / 2) 1) (hd : ∀ ρ ∈ Icc (0 : ℝ) (1 / 50), ∀ t, ∀ v ∈ S,
      v.proj ≠ straighten (axialPoint φ (1 + ρ * cos t) (y₀ + ρ * sin t))) :
    spaceClass K R A (outline f g (topAngle false) ∪ (S ∪ cuff y₀ φ (1 / 50))) =
      spaceClass K R A (outline f g (topAngle false) ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪ S) := by
  have hT := isLinkIn_outline_union hf hg hK false hS
  have hk := hf.image_quarterTurn_trans
  have hπ : φ ≤ π + 1 / 16 := by linarith [hφ.2, pi_gt_three]
  rw [← union_assoc, union_right_comm _ (cuff _ _ _), ← scaledCuff_one, ← scaledCuff_one]
  refine (spaceClass_union_scaledCuff_eq hk hK hT hy (D := {φ} ×ˢ Icc (1 / 100) (1 / 50))
    (p := (φ, 1 / 50)) (p' := (φ, 1 / 100)) ((convex_singleton φ).prod (convex_Icc _ _)) ?_ ?_
    ⟨rfl, by norm_num⟩ ⟨rfl, by norm_num⟩ one_pos one_pos).trans
    (spaceClass_union_scaledCuff_eq hk hK hT hy (D := Icc φ (π + 1 / 16) ×ˢ {1 / 100})
      (p := (φ, 1 / 100)) (p' := (π + 1 / 16, 1 / 100)) ((convex_Icc _ _).prod (convex_singleton _))
      ?_ ?_ ⟨⟨le_rfl, hπ⟩, rfl⟩ ⟨⟨hπ, le_rfl⟩, rfl⟩ one_pos one_pos)
  · rintro ⟨_, r⟩ ⟨rfl, hr⟩
    exact ⟨⟨by linarith [hφ.1], by linarith⟩, by linarith [hr.1], hr.2⟩
  · rintro ⟨_, r⟩ ⟨rfl, hr⟩
    exact (isOffCircle_outline hf hg hy ⟨⟨hφ.1, hπ⟩, .inr hr⟩).union
      (hd r ⟨by linarith [hr.1], hr.2⟩)
  · rintro ⟨α, _⟩ ⟨hα, rfl⟩
    exact ⟨⟨by linarith [hφ.1, hα.1], by linarith [hα.2]⟩, by norm_num⟩
  · rintro ⟨α, _⟩ ⟨hα, rfl⟩
    exact isOffCircle_outline_union hf hg hS hy ⟨⟨hφ.1.trans hα.1, hα.2⟩, .inr (by norm_num)⟩

end Canon.PlatModel

end

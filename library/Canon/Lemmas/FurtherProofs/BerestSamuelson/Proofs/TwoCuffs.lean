/-
Two cuffs round a cap of a plat and an outline.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.ComplementChart
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CuffAlong
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.TwoRings

/-!
# Two cuffs round a cap of a plat and an outline

The side of an outline crosses the thickened annulus of the narrow circles round a cap. So the
relation of two rings at a strand holds for cuffs that go round the cap and the side, and cuffs that
go round the cap alone. The latter are meridians.

## Main results

* `Canon.PlatModel.spaceClass_two_cuffs`: the relation.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {R : Type*} [CommRing R] {K : Canon.Knot} {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {y₀ φ : ℝ}

/-- **The relation of two rings** for cuffs round a cap: the wide ones also go round an outline, the
narrow ones do not. -/
theorem exists_two_cuffs (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) (hy : y₀ ^ 2 = 1) (hφ : φ ∈ Icc (1 / 2) 1)
    {U : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    (hU : U = outline f g (topAngle false) ∪ S) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 200),
      spaceClass K R A (U ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪ cuff y₀ φ (1 / 100)) -
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
          spaceClass K R A (U ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪ cuff y₀ φ r) +
        spaceClass K R A (U ∪ cuff y₀ (π + 1 / 16) r ∪ cuff y₀ φ r) +
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ 2 • spaceClass K R A U = 0 := by
  have hk := hf.image_quarterTurn_trans
  have hUK : IsLinkIn K.1.imageᶜ U := hU ▸ isLinkIn_outline_union hf hg hK false hS
  obtain ⟨F, hF, hF', hFm, hF0, hF1⟩ := exists_increasing (a := 1 / 16) (b := π + 1 / 8) (x := φ)
    (y := π + 1 / 16) (s := -(1 / 2)) (t := 1 / 2) (by linarith [hφ.1])
    (by linarith [hφ.2, pi_gt_three]) (by linarith) (by norm_num)
  obtain ⟨ρ, hρ, hρ', hρm, hρ0, hρ1⟩ := exists_increasing (a := 0) (b := 1 / 80) (x := 1 / 200)
    (y := 1 / 100) (s := 0) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set ψ : ℝ → ℝ := fun s => F (-s) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hF.comp contDiff_neg
  have hψ' (s : ℝ) : deriv ψ s < 0 := by
    rw [hψdef, deriv_comp_neg]
    exact neg_neg_of_pos (hF' _)
  have hP : IsAnnularChart (standardOrientation 3) (capAnnulus y₀ ψ ρ) :=
    isAnnularChart_capAnnulus hψ hψ' (fun s => ⟨by linarith [(hFm (-s)).1],
      by linarith [(hFm (-s)).2, pi_gt_three]⟩) hρ hρ' (fun h => ⟨(hρm h).1, by
        linarith [(hρm h).2]⟩) hy
  have hPK (q : EuclideanSpace ℝ (Fin 3)) : capAnnulus y₀ ψ ρ q ∉ K.1.image := by
    rw [hK, capAnnulus_eq_circle hy]
    exact circle_notMem_platSet hk hy ⟨by linarith [(hFm (-q 1)).1], by linarith [(hFm (-q 1)).2]⟩
      ⟨(hρm _).1, by linarith [(hρm (q 2)).2]⟩ _
  have hstrand := annularStrand_capAnnulus (y₀ := y₀) hψ hρ (hρ' 0).ne'
  rw [hρ0, show y₀ - 1 / 200 * y₀ = 199 / 200 * y₀ by ring] at hstrand
  have hψm (s : ℝ) : ψ s ∈ Icc (1 / 16) (π + 1 / 8) := ⟨(hFm (-s)).1.le, (hFm (-s)).2.le⟩
  have hsub : annularStrand (𝓡 3) (capAnnulus y₀ ψ ρ) (-(deriv ρ 0)⁻¹) 0 ⊆ U := by
    rw [hstrand, hU, outline_eq]
    rintro _ ⟨s, -, rfl⟩
    obtain ⟨t, ht, hside⟩ := exists_rectangle_side hy (hψm s)
    exact .inl ⟨t, by simpa only [ht] using outline_side hf hg hy (ht ▸ hψm s) hside⟩
  have hC : Disjoint (Bundle.TotalSpace.proj ''
      (U \ annularStrand (𝓡 3) (capAnnulus y₀ ψ ρ) (-(deriv ρ 0)⁻¹) 0))
      (capAnnulus y₀ ψ ρ '' {q | |q 1| < 1 ∧ |q 2| < 1}) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨v, ⟨hv, hvn⟩, rfl⟩ ⟨q, ⟨hq, -⟩, e⟩
    rw [capAnnulus_eq_circle hy] at e
    rw [hU, outline_eq] at hv
    rcases hv with ⟨t, rfl⟩ | hv
    · obtain ⟨h1, -, h2⟩ := eq_of_outlinePoint_eq hf hg hy
        (Icc_subset_Ioo_zero_pi (topAngle_mem false))
        ⟨by linarith [(hψm (q 1)).1], by linarith [(hψm (q 1)).2]⟩
        ⟨(hρm (q 2)).1.le, by linarith [(hρm (q 2)).2]⟩ e.symm
      refine hvn (hstrand ▸ ⟨q 1, abs_lt.1 hq, ?_⟩)
      have h3 := outline_side hf hg hy (t := t) (h1 ▸ hψm (q 1)) (by
        have h3 := one_sub_mul_sin_pos hy (r := ρ (q 2)) ⟨(hρm _).1, by linarith [(hρm (q 2)).2]⟩
          (2 * π * q 0 + y₀ * (π / 2))
        rw [h2, sin_neg]
        linarith)
      rw [h1] at h3
      exact h3.symm
    · exact isOffCircle_of_isLinkIn hS hy (p := (ψ (q 1), ρ (q 2)))
        ⟨(hρm _).1.le, (hρm _).2.le⟩ _ v hv e.symm
  obtain ⟨P', C', hP', hC', hL⟩ := exists_complementChart (R := R) A hP hPK hC
  -- cuffs may have any framing length
  have hα : φ ≠ π + 1 / 16 := by linarith [hφ.2, pi_gt_three]
  have hscale {T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
      (hT : IsLinkIn K.1.imageᶜ T) {p : ℝ × ℝ}
      (hp : p ∈ Icc 0 (π + 1 / 5) ×ˢ Ioc 0 (1 / 50)) (h : IsOffCircle y₀ T p) {κ κ' : ℝ}
      (hκ : 0 < κ) (hκ' : 0 < κ') : spaceClass K R A (T ∪ scaledCuff y₀ p.1 p.2 κ) =
        spaceClass K R A (T ∪ scaledCuff y₀ p.1 p.2 κ') :=
    spaceClass_union_scaledCuff_eq hk hK hT hy (convex_singleton p) (singleton_subset_iff.2 hp)
      (fun _ hq => hq ▸ h) rfl rfl hκ hκ'
  have hm {h β : ℝ} (hh : h = 1 / 2 ∨ h = -(1 / 2)) (hβ : β ∈ Icc (1 / 2) (π + 1 / 16)) :
      (β, ρ h) ∈ cuffRange := by
    rcases hh with rfl | rfl
    · exact ⟨hβ, .inr (by rw [hρ1]; norm_num)⟩
    · exact ⟨hβ, .inl ⟨(hρm _).1.le, hρ0 ▸ strictMono_of_deriv_pos hρ' (by norm_num)⟩⟩
  have hm' {h β : ℝ} (hβ : β ∈ Icc (1 / 2) (π + 1 / 16)) :
      (β, ρ h) ∈ Icc 0 (π + 1 / 5) ×ˢ Ioc 0 (1 / 50) :=
    ⟨⟨by linarith [hβ.1], by linarith [hβ.2]⟩, (hρm h).1, by linarith [(hρm h).2]⟩
  have hφ' : φ ∈ Icc (1 / 2) (π + 1 / 16) := ⟨hφ.1, by linarith [hφ.2, pi_gt_three]⟩
  have hα' : π + 1 / 16 ∈ Icc (1 / 2) (π + 1 / 16) := ⟨by linarith [pi_gt_three], le_rfl⟩
  have key (h₁ h₂ : ℝ) (hh₁ : h₁ = 1 / 2 ∨ h₁ = -(1 / 2)) (hh₂ : h₂ = 1 / 2 ∨ h₂ = -(1 / 2)) :
      ∃ L : FramedLink (𝓡 3) K.sphereComplement,
        L.support = C' ∪ annularStrand (𝓡 3) P' (-(deriv ρ 0)⁻¹) 0 ∪
          annularRing (𝓡 3) P' 1 (-(1 / 2)) h₁ ∪ annularRing (𝓡 3) P' 1 (1 / 2) h₂ ∧
        spaceClass K R A (U ∪ cuff y₀ (π + 1 / 16) (ρ h₁) ∪ cuff y₀ φ (ρ h₂)) =
          SkeinModule.mk _ R A L := by
    have hT := hL ((fun s : ℝ => spaceFramedPoint !₂[(0 : ℝ → ℝ) s, s, 0]
      (-(deriv ρ 0)⁻¹ • vertical)) '' Ioo (-1) 1 ∪
        (range fun t => spaceFramedPoint !₂[t, -(1 / 2), h₁] ((1 : ℝ) • vertical)) ∪
          range fun t => spaceFramedPoint !₂[t, 1 / 2, h₂] ((1 : ℝ) • vertical))
    simp only [image_union, image_image, ← range_comp, ← union_assoc] at hT
    change IsLinkIn _ (_ \ _ ∪ annularStrand (𝓡 3) (capAnnulus y₀ ψ ρ) (-(deriv ρ 0)⁻¹) 0 ∪
      annularRing (𝓡 3) (capAnnulus y₀ ψ ρ) 1 (-(1 / 2)) h₁ ∪
        annularRing (𝓡 3) (capAnnulus y₀ ψ ρ) 1 (1 / 2) h₂) → ∃ L, _ ∧ spaceClass K R A (_ \ _ ∪
      annularStrand (𝓡 3) (capAnnulus y₀ ψ ρ) (-(deriv ρ 0)⁻¹) 0 ∪
      annularRing (𝓡 3) (capAnnulus y₀ ψ ρ) 1 (-(1 / 2)) h₁ ∪
        annularRing (𝓡 3) (capAnnulus y₀ ψ ρ) 1 (1 / 2) h₂) = _ at hT
    rw [sdiff_union_of_subset hsub, annularRing_capAnnulus hψ hρ hy,
      annularRing_capAnnulus hψ hρ hy, one_mul, one_mul, hψdef] at hT
    simp only [neg_neg, hF0, hF1] at hT
    have ho {h h' β β' : ℝ} (hh : h = 1 / 2 ∨ h = -(1 / 2)) (hh' : h' = 1 / 2 ∨ h' = -(1 / 2))
        (hβ : β ∈ Icc (1 / 2) (π + 1 / 16)) (hβ' : β' ∈ Icc (1 / 2) (π + 1 / 16)) (hne : β ≠ β') :=
      hU ▸ isOffCircle_union_cuff hf hg hS hy (hm hh hβ) (hm hh' hβ') hne
    have hl {h β κ : ℝ} (hh : h = 1 / 2 ∨ h = -(1 / 2)) (hβ : β ∈ Icc (1 / 2) (π + 1 / 16))
        (hκ : 0 < κ) := hU ▸ isLinkIn_union_cuff hf hg hK hS hy (hm hh hβ) (hρm h).1 hκ.ne'
    obtain ⟨L, hL1, hL2⟩ := hT (isLinkIn_union_scaledCuff hk hK (hl hh₁ hα' (hρ' h₁)) hy (hm' hφ')
      (ho hh₁ hh₂ hα' hφ' hα.symm _) (hρ' h₂).ne')
    refine ⟨L, hL1, Eq.trans ?_ hL2⟩
    rw [← scaledCuff_one, ← scaledCuff_one]
    refine (hscale (hl hh₁ hα' one_pos) (hm' hφ') (ho hh₁ hh₂ hα' hφ' hα.symm _) one_pos
      (hρ' h₂)).trans ?_
    rw [union_right_comm, union_right_comm _ (scaledCuff y₀ (π + 1 / 16) _ (deriv ρ h₁))]
    exact hscale (hl hh₂ hφ' (hρ' h₂)) (hm' hα') (ho hh₂ hh₁ hφ' hα' hα _) one_pos (hρ' h₁)
  obtain ⟨L, hL0, hL0'⟩ := hL ((fun s : ℝ => spaceFramedPoint !₂[(0 : ℝ → ℝ) s, s, 0]
    (-(deriv ρ 0)⁻¹ • vertical)) '' Ioo (-1) 1) (by
      rw [image_image]
      exact (sdiff_union_of_subset hsub).symm ▸ hUK)
  rw [image_image] at hL0 hL0'
  change L.support = C' ∪ annularStrand (𝓡 3) P' (-(deriv ρ 0)⁻¹) 0 at hL0
  change spaceClass K R A (_ \ _ ∪
    annularStrand (𝓡 3) (capAnnulus y₀ ψ ρ) (-(deriv ρ 0)⁻¹) 0) = _ at hL0'
  rw [sdiff_union_of_subset hsub] at hL0'
  obtain ⟨L₁, h1, h1'⟩ := key (1 / 2) (1 / 2) (.inl rfl) (.inl rfl)
  obtain ⟨L₂, h2, h2'⟩ := key (1 / 2) (-(1 / 2)) (.inl rfl) (.inr rfl)
  obtain ⟨L₃, h3, h3'⟩ := key (-(1 / 2)) (-(1 / 2)) (.inr rfl) (.inr rfl)
  rw [← hL0] at h1 h2 h3
  rw [hρ1] at h1' h2'
  refine ⟨ρ (-(1 / 2)), ⟨(hρm _).1, hρ0 ▸ strictMono_of_deriv_pos hρ' (by norm_num)⟩, ?_⟩
  rw [h1', h2', h3', hL0']
  exact hP'.mk_two_rings A hC' (neg_ne_zero.2 (inv_ne_zero (hρ' 0).ne')) one_ne_zero hL0 h1 h2 h3

/-- **Two cuffs round a cap and an outline.** -/
theorem spaceClass_two_cuffs (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {x : Module.End R (SkeinModule K.complementOrientation R A)}
    (hx : ∀ L U, K.IsMeridianExtension L U →
      x (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) {y₀ φ : ℝ} (hy : y₀ ^ 2 = 1)
    (hφ : φ ∈ Icc (1 / 2) 1) (hd : ∀ ρ ∈ Icc (0 : ℝ) (1 / 50), ∀ t, ∀ v ∈ S,
      v.proj ≠ straighten (axialPoint φ (1 + ρ * cos t) (y₀ + ρ * sin t))) :
    spaceClass K R A (outline f g (topAngle false) ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪
          (S ∪ cuff y₀ φ (1 / 50))) -
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • x (spaceClass K R A
          (outline f g (topAngle false) ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪ S)) +
        x (x (spaceClass K R A (outline f g (topAngle false) ∪ S))) +
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ 2 •
          spaceClass K R A (outline f g (topAngle false) ∪ S) = 0 := by
  obtain ⟨r, hr, h⟩ := exists_two_cuffs (R := R) A hf hg hK hS hy hφ rfl
  have hα : φ ≠ π + 1 / 16 := by linarith [hφ.2, pi_gt_three]
  have hφ' : φ ∈ Icc (1 / 2) (π + 1 / 16) := ⟨hφ.1, by linarith [hφ.2, pi_gt_three]⟩
  have hα' : π + 1 / 16 ∈ Icc (1 / 2) (π + 1 / 16) := ⟨by linarith [pi_gt_three], le_rfl⟩
  have h0 : (π + 1 / 16, 1 / 100) ∈ cuffRange := ⟨hα', .inr (by norm_num)⟩
  have h1 {β σ : ℝ} (hβ : β ∈ Icc (1 / 2) (π + 1 / 16)) (hσ : σ ∈ Icc 0 r) : (β, σ) ∈ cuffRange :=
    ⟨hβ, .inl ⟨hσ.1, hσ.2.trans_lt hr.2⟩⟩
  have hl {p : ℝ × ℝ} (hp : p ∈ cuffRange) (hp' : 0 < p.2) :
      IsLinkIn K.1.imageᶜ (outline f g (topAngle false) ∪ S ∪ cuff y₀ p.1 p.2) :=
    scaledCuff_one y₀ _ _ ▸ isLinkIn_union_cuff hf hg hK hS hy hp hp' one_ne_zero
  have ho {p : ℝ × ℝ} (hp : p ∈ cuffRange) (hp' : p.1 = π + 1 / 16) (σ : ℝ) (hσ : σ ∈ Icc 0 r) :
      IsOffCircle y₀ (outline f g (topAngle false) ∪ S ∪ cuff y₀ p.1 p.2) (φ, σ) :=
    scaledCuff_one y₀ _ _ ▸ isOffCircle_union_cuff hf hg hS hy hp (h1 hφ' hσ)
      (hp' ▸ hα.symm) 1
  have hrm : r ∈ Ioc (0 : ℝ) (1 / 50) := ⟨hr.1, by linarith [hr.2]⟩
  have hrr : r ∈ Icc 0 r := ⟨hr.1.le, le_rfl⟩
  -- the wide cuff shrinks
  have e1 : spaceClass K R A (outline f g (topAngle false) ∪ S ∪
      cuff y₀ (π + 1 / 16) (1 / 100) ∪ cuff y₀ φ (1 / 50)) = spaceClass K R A
        (outline f g (topAngle false) ∪ S ∪ cuff y₀ (π + 1 / 16) (1 / 100) ∪
          cuff y₀ φ (1 / 100)) := by
    rw [← scaledCuff_one y₀ φ, ← scaledCuff_one y₀ φ]
    refine spaceClass_union_scaledCuff_eq hf.image_quarterTurn_trans hK (hl h0 (by norm_num)) hy
      (D := {φ} ×ˢ Icc (1 / 100) (1 / 50)) (p := (φ, 1 / 50)) (p' := (φ, 1 / 100))
      ((convex_singleton φ).prod (convex_Icc _ _)) ?_ ?_
      ⟨rfl, by norm_num⟩ ⟨rfl, by norm_num⟩ one_pos one_pos
    · rintro ⟨_, σ⟩ ⟨rfl, hσ⟩
      exact ⟨⟨by linarith [hφ.1], by linarith [hφ'.2]⟩, by linarith [hσ.1], hσ.2⟩
    · rintro ⟨_, σ⟩ ⟨rfl, hσ⟩
      have hσ' : σ ∈ Icc 0 (1 / 50) := ⟨by linarith [hσ.1], hσ.2⟩
      exact ((isOffCircle_outline hf hg hy ⟨hφ', .inr hσ⟩).union (hd σ hσ')).union
        (scaledCuff_one y₀ _ _ ▸ isOffCircle_scaledCuff (mem_of_mem_cuffRange h0).1
          (mem_of_mem_cuffRange h0).2 ⟨⟨by linarith [hφ.1], hφ'.2⟩, hσ'⟩ hα.symm)
  have e2 := apply_spaceClass_eq_union_cuff A hf hK hx (hl h0 (by norm_num)) hy
    ⟨by linarith [hφ.1], hφ'.2⟩ hrm (ho h0 rfl)
  have e3 := apply_spaceClass_eq_union_cuff A hf hK hx (isLinkIn_outline_union hf hg hK false hS) hy
    ⟨by linarith [hα'.1], hα'.2⟩ hrm fun σ hσ =>
      isOffCircle_outline_union (p := (π + 1 / 16, σ)) hf hg hS hy (h1 hα' hσ)
  have e4 := apply_spaceClass_eq_union_cuff A hf hK hx (hl (h1 hα' hrr) hr.1) hy
    ⟨by linarith [hφ.1], hφ'.2⟩ hrm (ho (h1 hα' hrr) rfl)
  rw [← union_assoc, union_right_comm _ (cuff _ _ _) S, e1, e2, e3, e4]
  exact h

end Canon.PlatModel

end

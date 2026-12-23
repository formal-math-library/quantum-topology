/-
Lemmas only: the balance of the signs of the faces near a point.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Balance
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide

/-!
# The balance of the signs

The balance at a point is the share of the signs of the faces over their share.  It lies between
minus one and one, with the ends just next to one sign only, is smooth where the share of the
sector is between seven eighths and one, and does not fall along a vector of balance slope not
negative.

## Main definitions

* `FloerLinks.Lattice.signBalance`

## Main results

* `FloerLinks.Lattice.signBalance_eq_one_iff`
* `FloerLinks.Lattice.fderiv_signBalance`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

/-- The balance of the signs at a point: their share over that of all faces. -/
def signBalance (N : ℕ) (κ : ℝ) (L : Layout) (y : Space) : ℝ :=
  signShare L.sheets L.neg (vertexNear N y) (octantOf N y) (magnified N κ (vertexNear N y) y) /
    faceShare L.sheets (vertexNear N y) (octantOf N y) (magnified N κ (vertexNear N y) y)

variable {N : ℕ} {κ : ℝ} {L : Layout} {y : Space}

/-- Next to one sign only the balance has size one, with that sign. -/
theorem signBalance_eq_one_iff
    (h : 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y)) :
    (signBalance N κ L y = 1 ↔ IsPureAt N κ L y false) ∧
      (signBalance N κ L y = -1 ↔ IsPureAt N κ L y true) := by
  rw [signBalance, div_eq_iff h.ne', one_mul, div_eq_iff h.ne', neg_one_mul,
    signShare_eq_faceShare_iff, signShare_eq_neg_faceShare_iff]
  refine ⟨⟨fun hall o p hs he hw hw' => ?_, fun hp f hf hne => ?_⟩,
    ⟨fun hall o p hs he hw hw' => ?_, fun hp f hf hne => ?_⟩⟩
  · exact iff_of_false (hall (o, p) (mem_sectorFaces.2 ⟨hs, he⟩)
      (faceWeight_ne_zero_iff.2 ⟨hw, hw'⟩)) Bool.false_ne_true
  · obtain ⟨hs, he⟩ := mem_sectorFaces.1 hf
    obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
    exact fun hn => Bool.false_ne_true ((hp _ _ hs he hw hw').1 hn)
  · exact iff_of_true (hall (o, p) (mem_sectorFaces.2 ⟨hs, he⟩)
      (faceWeight_ne_zero_iff.2 ⟨hw, hw'⟩)) rfl
  · obtain ⟨hs, he⟩ := mem_sectorFaces.1 hf
    obtain ⟨hw, hw'⟩ := faceWeight_ne_zero_iff.1 hne
    exact (hp _ _ hs he hw hw').2 rfl

/-- The balance lies between minus one and one where some face is weighted. -/
theorem abs_signBalance_le_one
    (h : 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y)) : |signBalance N κ L y| ≤ 1 := by
  rw [signBalance, abs_div, abs_of_pos h, div_le_one h]
  exact abs_signShare_le_faceShare

/-- Where the share of the sector exceeds seven eighths the balance is read at one vertex. -/
theorem eventually_signBalance_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : 7 / 8 < sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y) :
    signBalance N κ L =ᶠ[𝓝 y] fun z =>
      signShare L.sheets L.neg (vertexNear N y) (octantOf N y)
          (magnified N κ (vertexNear N y) z) /
        faceShare L.sheets (vertexNear N y) (octantOf N y)
          (magnified N κ (vertexNear N y) z) := by
  set v := vertexNear N y
  filter_upwards [eventually_isNear_latticeCoords (v := v) (isNear_nearestVertex _),
    (contDiff_sectorValue.continuous.tendsto y).eventually (lt_mem_nhds h)] with z hzv hz
  obtain ⟨a, ha, hs⟩ :=
    exists_sameSector_of_mem_closedCube hκ hκ₁ hzv hz (mem_closedCube_cubeOf N z)
  have hw : IsNear (vertexNear N z) (latticeCoords N z) := isNear_nearestVertex _
  have hn := isNear_shrinkPoint hκ hκ₁ hzv
  have hn' := isNear_shrinkPoint hκ hκ₁ hw
  show signShare _ _ _ _ (magnifyAt κ (vertexNear N z) (latticeCoords N z)) /
      faceShare _ _ _ (magnifyAt κ (vertexNear N z) (latticeCoords N z)) =
    signShare _ _ _ _ (magnifyAt κ v (latticeCoords N z)) /
      faceShare _ _ _ (magnifyAt κ v (latticeCoords N z))
  rw [← signShare_shrinkPoint hκ hκ₁ hw, ← faceShare_shrinkPoint hκ hκ₁ hw,
    ← signShare_shrinkPoint hκ hκ₁ hzv, ← faceShare_shrinkPoint hκ hκ₁ hzv,
    ← signShare_congr hs, ← faceShare_congr hs,
    signShare_eq_of_octantCube_eq (hac _) (hac _) hn hn' ha,
    faceShare_eq_of_octantCube_eq (hac _) (hac _) hn hn' ha]

/-- The differential of the balance. -/
theorem fderiv_signBalance (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : 7 / 8 < sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y)
    (h₁ : sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y < 1) :
    (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (signBalance N κ L) z) ∧
      ∀ w, 0 ≤ balanceSlope N κ L y w →
        0 ≤ fderiv ℝ (signBalance N κ L) y w := by
  set v := vertexNear N y
  set o := octantOf N y
  have hm : ContDiff ℝ ∞ fun z : Space => magnified N κ v z :=
    ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (by fun_prop))
  have hT : ContDiff ℝ ∞ fun z => signShare L.sheets L.neg v o (magnified N κ v z) :=
    contDiff_signShare.comp hm
  have hE : ContDiff ℝ ∞ fun z => faceShare L.sheets v o (magnified N κ v z) :=
    contDiff_faceShare.comp hm
  have hpos : 0 < faceShare L.sheets v o (magnified N κ v y) :=
    faceShare_pos ((by norm_num : (0 : ℝ) < 7 / 8).trans h) h₁
  have hev := eventually_signBalance_eq hκ hκ₁ hac h
  refine ⟨?_, fun w hw => ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 hev,
      hE.continuous.continuousAt.eventually_ne hpos.ne'] with z hz hz'
    exact (hT.contDiffAt.div hE.contDiffAt hz').congr_of_eventuallyEq hz
  · have hB : ContDiffAt ℝ ∞ (signBalance N κ L) y :=
      (hT.contDiffAt.div hE.contDiffAt hpos.ne').congr_of_eventuallyEq hev
    have hmul : (fun z => signBalance N κ L z * faceShare L.sheets v o (magnified N κ v z)) =ᶠ[𝓝 y]
        fun z => signShare L.sheets L.neg v o (magnified N κ v z) := by
      filter_upwards [hev, hE.continuous.continuousAt.eventually_ne hpos.ne'] with z hz hz'
      rw [hz, div_mul_cancel₀ _ hz']
    have hd := congrArg (fun f : Space →L[ℝ] ℝ => f w) (hmul.fderiv_eq (𝕜 := ℝ))
    simp only [fderiv_fun_mul (hB.differentiableAt (by simp)) (hE.differentiable (by simp) y),
      add_apply, smul_apply, smul_eq_mul] at hd
    change 0 ≤ faceShare L.sheets v o (magnified N κ v y) *
        fderiv ℝ (fun z => signShare L.sheets L.neg v o (magnified N κ v z)) y w -
      signShare L.sheets L.neg v o (magnified N κ v y) *
        fderiv ℝ (fun z => faceShare L.sheets v o (magnified N κ v z)) y w at hw
    have h0 := hmul.self_of_nhds
    simp only at h0
    rw [← hd, ← h0] at hw
    refine le_of_mul_le_mul_left ?_ (mul_pos hpos hpos)
    linarith

end FloerLinks.Lattice

end

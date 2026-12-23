/-
Lemmas only: the conditions of the comparison with a cut parent on a split lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Balanced
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Width

/-!
# The comparison with a cut parent on a split lattice

Let a piece on a subdivided lattice have as height the old indicator and near the slab as suture
function sixty four times the old sign share, with a sheet that there has positive real part and
small imaginary part, and let `u` be locally the indicator of the new sectors off the slab.  The
sign of a child is the suture function less a large multiple of the height, which has the sign of
the imaginary part of the sheet where that is not small.  With it the comparison of `u` with the
cuts of small width has all its vectors.

## Main definitions

* `FloerLinks.Lattice.childSign`
* `FloerLinks.Lattice.IsChildSetting`

## Main results

* `FloerLinks.Lattice.IsChildSetting.exists_width`
* `FloerLinks.Lattice.IsChildSetting.sign_of_pure`
* `FloerLinks.Lattice.IsChildSetting.exists_mixed`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A smooth step from `-1` at `-1 / 4` to `1` at `1 / 4`. -/
def sideStep (t : ℝ) : ℝ := 2 * Real.smoothTransition (2 * t + 1 / 2) - 1

/-- The step is smooth. -/
theorem contDiff_sideStep : ContDiff ℝ ∞ sideStep :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const

/-- The step from a quarter on. -/
theorem sideStep_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : sideStep t = 1 := by
  rw [sideStep, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The step up to minus a quarter. -/
theorem sideStep_of_le {t : ℝ} (h : t ≤ -(1 / 4)) : sideStep t = -1 := by
  rw [sideStep, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

variable {K M : ℕ} {L : Layout} {slab : Finset Vertex} {above : Vertex → Bool} {κ δ : ℝ}
  {P : Piece SphereThree} {φ : SphereThree → ℂ} {u : SphereThree → ℝ} {y : Space}

/-- The multiple of the height in the sign of a child: large, with the sign of the imaginary part
of the sheet where that is at least half the width. -/
def childFactor (φ : SphereThree → ℂ) (δ : ℝ) (x : SphereThree) : ℝ :=
  8192 * sideStep ((φ x).im / δ)

/-- The sign of a child. -/
def childSign (P : Piece SphereThree) (φ : SphereThree → ℂ) (δ : ℝ) (x : SphereThree) : ℝ :=
  P.sign x - childFactor φ δ x * P.height x

/-- The setting of the comparison: a piece on the subdivided lattice given near the slab by the
old shares, its sheet there, and a height that is locally the indicator of the new sectors off the
slab. -/
structure IsChildSetting (K M : ℕ) (L : Layout) (slab : Finset Vertex) (above : Vertex → Bool)
    (κ δ : ℝ) (P : Piece SphereThree) (φ : SphereThree → ℂ) (u : SphereThree → ℝ) : Prop where
  mesh_pos : 0 < K
  refine_pos : 0 < M
  overlap_pos : 0 < κ
  acute : ∀ w, IsAcuteAt L.sheets w
  acute_split : ∀ w, IsAcuteAt (L.split M slab above).sheets w
  still : ∀ v, L.IsStillAt M slab v
  unate : ∀ v o, ∃ Q : Set Vertex, IsUnateAt Q v ∧ ∀ a,
    SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ Q)
  side : ∀ v a b c, SameSector (L.refined M).sheets v c a →
    SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
      octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b)
  width_pos : 0 < δ
  isSheet : P.IsSheet φ
  height_form : ∀ y, 0 ≤ P.height (Canon.toSphereThree y) →
    (fun z => P.height (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) z - 15 / 16
  sign_form : ∀ y a, 0 ≤ P.height (Canon.toSphereThree y) →
    SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
    octantCube (vertexNear K y) a ∈ slab →
      (fun z => P.sign (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
        64 * signShare (L.refined M).sheets (L.refined M).neg (vertexNear K y) (octantOf K y)
          (magnified K κ (vertexNear K y) z)
  values : ∀ y a, 0 < P.height (Canon.toSphereThree y) →
    SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
    octantCube (vertexNear K y) a ∈ slab →
      0 < (φ (Canon.toSphereThree y)).re ∧
        65536 * |(φ (Canon.toSphereThree y)).im| ≤ 1 ∧
        ∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
          octantCube (vertexNear K y) b ∉ slab →
            δ / 2 ≤ |(φ (Canon.toSphereThree y)).im| ∧
              (above (octantCube (vertexNear K y) b) = true ↔
                0 < (φ (Canon.toSphereThree y)).im)
  mesh : ∀ y a, 0 < P.height (Canon.toSphereThree y) →
    SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
    octantCube (vertexNear K y) a ∈ slab →
      ‖fderiv ℝ (fun z => φ (Canon.toSphereThree z)) y‖ * (κ / K) * 6336 ≤ δ / 8
  raise : ∀ y a, 0 < P.height (Canon.toSphereThree y) →
    SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
    octantCube (vertexNear K y) a ∈ slab → ∃ Z : Space,
      0 < fderiv ℝ (fun z => (φ (Canon.toSphereThree z)).im) y Z ∧
      (∀ b p, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
        IsExposed (L.refined M).sheets (vertexNear K y) b p →
          ∀ q, OnCoarse M (vertexNear K y) q → Z (axisIndex q) = 0) ∧
      ∀ b r, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
        ¬IsExposed (L.refined M).sheets (vertexNear K y) b r →
        octantCube (vertexNear K y) b ∉ slab → octantCube (vertexNear K y) (b.flip r) ∈ slab →
          0 ≤ (if above (octantCube (vertexNear K y) b) then 1 else -1) *
            (if b.side r then 1 else -1) * Z (axisIndex r)
  edge : ∀ y, P.height (Canon.toSphereThree y) = 0 →
    (IsPureAt K κ (L.refined M) y true → P.sign (Canon.toSphereThree y) < 0) ∧
    (IsPureAt K κ (L.refined M) y false → 0 < P.sign (Canon.toSphereThree y)) ∧
    (¬IsPureAt K κ (L.refined M) y true → ¬IsPureAt K κ (L.refined M) y false → ∃ w : Space,
      (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
      fderiv ℝ (fun z => P.height (Canon.toSphereThree z)) y w = 0 ∧
      0 < fderiv ℝ (fun z => P.sign (Canon.toSphereThree z)) y w ∧
      0 ≤ balanceSlope K κ (L.refined M) y w)
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  pole : u SphereThree.northPole ≠ 0
  pole_pos : 0 < P.height SphereThree.northPole → 0 < u SphereThree.northPole
  nonneg : ∀ x, 0 ≤ u x → 0 ≤ P.height x ∧ δ ^ 2 / 8 < Piece.cutGauge φ x
  pos : ∀ x, 0 < u x → 0 < P.height x
  below : ∀ x, u x = 0 → P.height x = 0 → ∀ᶠ z in 𝓝 x, u z ≤ P.height z
  zone_form : ∀ y, 0 < P.height (Canon.toSphereThree y) → u (Canon.toSphereThree y) ≤ 0 →
    (∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
      octantCube (vertexNear K y) b ∉ slab →
      let U' := sectorValue K κ (L.split M slab above).sheets (vertexNear K y) b
      U' y ≤ 15 / 16 ∧
        (∀ w, fderiv ℝ U' y w = 0 → fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0) ∧
        ∀ w, 0 ≤ fderiv ℝ U' y w → 0 ≤ fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w) ∧
    ((∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
      octantCube (vertexNear K y) b ∈ slab) →
        fderiv ℝ (fun z => u (Canon.toSphereThree z)) y = 0)
  zero_form : ∀ y, u (Canon.toSphereThree y) = 0 → cubeOf K y ∉ slab ∧
    sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y = 15 / 16 ∧
    (fun z => u (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun z =>
      sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) z - 15 / 16

namespace IsChildSetting

variable (h : IsChildSetting K M L slab above κ δ P φ u)
include h

/-- Where the height of the children is not positive inside the piece the sector sees the slab. -/
theorem exists_slab (hH : 0 < P.height (Canon.toSphereThree y))
    (hu : u (Canon.toSphereThree y) ≤ 0) :
    ∃ a, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a ∧
      octantCube (vertexNear K y) a ∈ slab := by
  by_cases ho : octantCube (vertexNear K y) (octantOf K y) ∈ slab
  · exact ⟨_, .refl, ho⟩
  refine exists_slab_of_lt (p := magnified K κ (vertexNear K y) y) (above := above) h.refine_pos
    ((h.acute _).refine h.refine_pos (Layout.mem_refined h.refine_pos)) (h.unate _) (h.still _)
    ho ?_
  show sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y <
    sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) y
  have h₁ := (h.height_form y hH.le).eq_of_nhds
  linarith [((h.zone_form y hH hu).1 _ .refl ho).1]

/-- The facts about the sheet in a sector that sees the slab. -/
theorem near (hH : 0 < P.height (Canon.toSphereThree y)) :
    ∀ a, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) a →
      octantCube (vertexNear K y) a ∈ slab →
        0 < (φ (Canon.toSphereThree y)).re ∧
          1024 * |(64 : ℝ)| * |(φ (Canon.toSphereThree y)).im| ≤ 1 ∧
          ∀ b, SameSector (L.refined M).sheets (vertexNear K y) (octantOf K y) b →
            octantCube (vertexNear K y) b ∉ slab →
              ‖fderiv ℝ (fun z => φ (Canon.toSphereThree z)) y‖ * (κ / K) * 6336 ≤
                  |(φ (Canon.toSphereThree y)).im| / 4 ∧
                (above (octantCube (vertexNear K y) b) = true ↔
                  0 < (φ (Canon.toSphereThree y)).im) := fun a ha hs => by
  obtain ⟨hre, him, hoff⟩ := h.values y a hH ha hs
  refine ⟨hre, by rw [abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith, fun b hb hbs => ?_⟩
  obtain ⟨hlo, habove⟩ := hoff b hb hbs
  exact ⟨(h.mesh y a hH ha hs).trans (by linarith), habove⟩

/-- At a zero of the height of the children inside the piece the imaginary part is at least half
the width. -/
theorem half_le_of_zero (hH : 0 < P.height (Canon.toSphereThree y))
    (hu : u (Canon.toSphereThree y) = 0) :
    δ / 2 ≤ |(φ (Canon.toSphereThree y)).im| ∧
      (above (cubeOf K y) = true ↔ 0 < (φ (Canon.toSphereThree y)).im) := by
  obtain ⟨a, ha, hs⟩ := h.exists_slab hH hu.le
  exact (h.values y a hH ha hs).2.2 _ .refl (h.zero_form y hu).1

/-- At a point with imaginary part of half the width the factor is large with its sign. -/
theorem childFactor_of_half_le (hY : δ / 2 ≤ |(φ (Canon.toSphereThree y)).im|) :
    |childFactor φ δ (Canon.toSphereThree y)| = 8192 ∧
      0 < childFactor φ δ (Canon.toSphereThree y) * (φ (Canon.toSphereThree y)).im := by
  have hδ := h.width_pos
  rcases le_abs.1 hY with hp | hn
  · rw [childFactor, sideStep_of_ge (by rw [le_div_iff₀ hδ]; linarith), mul_one]
    exact ⟨abs_of_pos (by norm_num), mul_pos (by norm_num) (by linarith)⟩
  · rw [childFactor, sideStep_of_le (by rw [div_le_iff₀ hδ]; linarith), mul_neg_one]
    exact ⟨by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8192)],
      mul_pos_of_neg_of_neg (by norm_num) (by linarith)⟩

/-- The sign of the children is smooth. -/
theorem contMDiff_childSign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (childSign P φ δ) :=
  P.contMDiff_sign.sub ((contMDiff_const.mul (contDiff_sideStep.contMDiff.comp
    ((Complex.imCLM.contDiff.contMDiff.comp h.isSheet.contMDiff).div_const δ))).mul
      P.isCompactSide.contMDiff)

/-- On the edge of the piece and where the imaginary part is half the width the differential of
the sign is that with a constant factor. -/
theorem fderiv_childSign (hy : P.height (Canon.toSphereThree y) = 0 ∨
      δ / 2 ≤ |(φ (Canon.toSphereThree y)).im|) (w : Space) :
    fderiv ℝ (fun z => childSign P φ δ (Canon.toSphereThree z)) y w =
      fderiv ℝ (fun z => P.sign (Canon.toSphereThree z)) y w -
        childFactor φ δ (Canon.toSphereThree y) *
          fderiv ℝ (fun z => P.height (Canon.toSphereThree z)) y w := by
  set lam : Space → ℝ := fun z => childFactor φ δ (Canon.toSphereThree z)
  set H : Space → ℝ := fun z => P.height (Canon.toSphereThree z)
  set Y : Space → ℝ := fun z => (φ (Canon.toSphereThree z)).im
  have hd : ∀ {f : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (fun z => f (Canon.toSphereThree z)) y := fun hf =>
    ((hf.comp Canon.contMDiff_toSphereThree).contDiff.differentiable (by simp)) y
  have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp h.isSheet.contMDiff
  have hlam : DifferentiableAt ℝ lam y :=
    hd (f := childFactor φ δ) (contMDiff_const.mul
      (contDiff_sideStep.contMDiff.comp (hY.div_const δ)))
  have hH : DifferentiableAt ℝ H y := hd P.isCompactSide.contMDiff
  have hzero : H y • fderiv ℝ lam y = 0 := by
    rcases hy with h0 | hbig
    · rw [show H y = 0 from h0, zero_smul]
    have hYc : ContinuousAt Y y := (hd hY).continuousAt
    have hδ := h.width_pos
    have : ∀ᶠ z in 𝓝 y, lam z = lam y := by
      rcases le_abs.1 hbig with hp | hn
      · filter_upwards [hYc.eventually_mem (Ioi_mem_nhds (show δ / 4 < Y y by
          linarith [show δ / 2 ≤ Y y from hp]))] with z hz
        simp only [lam, childFactor]
        rw [sideStep_of_ge (by rw [le_div_iff₀ hδ]; linarith [show δ / 4 < Y z from hz]),
          sideStep_of_ge (by rw [le_div_iff₀ hδ]; linarith [show δ / 2 ≤ Y y from hp])]
      · filter_upwards [hYc.eventually_mem (Iio_mem_nhds (show Y y < -(δ / 4) by
          linarith [show δ / 2 ≤ -Y y from hn]))] with z hz
        simp only [lam, childFactor]
        rw [sideStep_of_le (by rw [div_le_iff₀ hδ]; linarith [show Y z < -(δ / 4) from hz]),
          sideStep_of_le (by rw [div_le_iff₀ hδ]; linarith [show δ / 2 ≤ -Y y from hn])]
    rw [(show lam =ᶠ[𝓝 y] fun _ => lam y from this).fderiv_eq, fderiv_fun_const, Pi.zero_apply,
      smul_zero]
  show fderiv ℝ (fun z => P.sign (Canon.toSphereThree z) - lam z * H z) y w = _
  rw [fderiv_fun_sub (hd P.contMDiff_sign) (hlam.fun_mul hH), fderiv_fun_mul hlam hH, hzero,
    add_zero]
  simp [lam, H]

/-- **Small widths have the vectors of the comparison.** -/
theorem exists_width :
    ∃ δ₁ > (0 : ℝ), ∀ δ' ≤ δ₁,
      (∀ x, 0 < P.height x → 0 < Piece.cutGauge φ x → u x * P.cutHeight φ δ' x ≤ 0 →
        ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ δ') x v) ∧
      (∀ x, P.cutSign φ x = 0 → (u x = 0 ∨ (0 < P.height x ∧
        0 < Piece.cutGauge φ x ∧ u x * P.cutHeight φ δ' x ≤ 0)) →
        HasFrame P φ δ' u (fun _ => ⊤) x) ∧
      ∀ x, u x = 0 → childSign P φ δ x * P.cutSign φ x ≤ 0 →
        ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧ 0 < mvfderiv (𝓡 3) (childSign P φ δ) x w ∧
          0 < Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x w -
            P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x w := by
  have hspace : ∀ x, u x = 0 ∨ (u x ≤ 0 ∧ 0 < P.height x) →
      ∃ y, Canon.toSphereThree y = x := fun x hx => by
    have : x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      rintro rfl
      exact hx.elim h.pole fun h' => (h.pole_pos h'.2).not_ge h'.1
    exact this
  have hS := h.contMDiff_childSign
  refine exists_width_of_zone h.isSheet (g₀ := δ ^ 2 / 8)
    (by linarith [pow_pos h.width_pos 2]) h.contMDiff hS h.pole h.nonneg h.pos h.below
    (fun x _ hH => by simp [childSign, hH]) (fun x hu hH hT => ?_) (fun x hu hH hG => ?_)
    fun x hu hH hle => ?_
  · obtain ⟨y, rfl⟩ := hspace x (.inl hu)
    obtain ⟨hn, hp, hm⟩ := h.edge y hH
    obtain ⟨w, -, hwH, hwT, -⟩ :=
      hm (fun h' => (hn h').ne hT) fun h' => (hp h').ne' hT
    refine ⟨pushForward y w, ?_, ?_, ?_⟩
    · rwa [← fderiv_comp_toSphereThree P.isCompactSide.contMDiff]
    · rwa [← fderiv_comp_toSphereThree P.contMDiff_sign]
    · rwa [← fderiv_comp_toSphereThree hS, h.fderiv_childSign (.inl hH), hwH, mul_zero, sub_zero]
  · obtain ⟨y, rfl⟩ := hspace x (.inr ⟨hu, hH⟩)
    obtain ⟨a, ha, hs⟩ := h.exists_slab hH hu
    obtain ⟨hU, hU0⟩ := h.zone_form y hH hu
    exact exists_zone_frame h.refine_pos h.mesh_pos h.overlap_pos h.acute (h.acute_split _)
      (h.still _) (h.unate _) h.isSheet h.contMDiff hH hG (h.height_form y hH.le)
      (h.sign_form y a hH.le ha hs) hU hU0 (h.near hH) fun b => h.raise y b hH
  · obtain ⟨y, rfl⟩ := hspace x (.inl hu)
    obtain ⟨a, ha, hs⟩ := h.exists_slab hH hu.le
    obtain ⟨hcube, hu15, hform⟩ := h.zero_form y hu
    obtain ⟨hY, -⟩ := h.half_le_of_zero hH hu
    obtain ⟨hlam, hlamY⟩ := h.childFactor_of_half_le hY
    exact exists_same_frame h.refine_pos h.mesh_pos h.overlap_pos h.acute (h.acute_split _)
      (h.still _) (h.unate _) hcube h.isSheet h.contMDiff hH (h.height_form y hH.le)
      (h.sign_form y a hH.le ha hs) hu15
      (fun w hw => by rwa [hform.fderiv_eq, fderiv_sub_const]) (h.near hH) hS rfl
      (h.fderiv_childSign (.inr hY)) (by rw [hlam]; norm_num) hlamY hle

/-- **Next to faces of one sign the sign of the children is theirs.** -/
theorem sign_of_pure (hu : u (Canon.toSphereThree y) = 0) {b : Bool}
    (hpure : IsPureAt K κ (L.split M slab above) y b) :
    if b = true then childSign P φ δ (Canon.toSphereThree y) < 0
    else 0 < childSign P φ δ (Canon.toSphereThree y) := by
  obtain ⟨hcube, hu15, -⟩ := h.zero_form y hu
  rcases (h.nonneg _ hu.ge).1.eq_or_lt with hH | hH
  · have hold := isPureAt_refined_of_split h.refine_pos h.acute (h.still _)
      (by rw [hu15]; norm_num) hpure
    obtain ⟨hn, hp, -⟩ := h.edge y hH.symm
    rw [childSign, ← hH, mul_zero, sub_zero]
    cases b
    · simpa using hp hold
    · simpa using hn hold
  obtain ⟨a, ha, hs⟩ := h.exists_slab hH hu.le
  obtain ⟨hY, habove⟩ := h.half_le_of_zero hH hu
  exact sign_of_isPureAt_split h.refine_pos h.acute (h.still _) (h.side _) hcube
    (by norm_num : (0 : ℝ) < 64) hu15 hH (h.height_form y hH.le).eq_of_nhds
    (h.sign_form y a hH.le ha hs).eq_of_nhds habove (h.childFactor_of_half_le hY).2 hpure

/-- **Where both signs are near the sign of the children grows along a tangent that keeps the
balance.** -/
theorem exists_mixed (hu : u (Canon.toSphereThree y) = 0)
    (hneg : ¬IsPureAt K κ (L.split M slab above) y true)
    (hpos : ¬IsPureAt K κ (L.split M slab above) y false) :
    ∃ w : Space, (∀ q, ¬IsInOverlap K κ y q → w (axisIndex q) = 0) ∧
      fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 ∧
      0 < fderiv ℝ (fun z => childSign P φ δ (Canon.toSphereThree z)) y w ∧
      0 ≤ balanceSlope K κ (L.split M slab above) y w := by
  obtain ⟨hcube, hu15, hform⟩ := h.zero_form y hu
  have hH0 := (h.nonneg _ hu.ge).1
  refine exists_balanced_frame (c := 64) h.refine_pos h.mesh_pos h.overlap_pos h.acute
    (h.acute_split _) (h.still _) (h.side _) hcube hu15
    (fun w hw => by rwa [hform.fderiv_eq, fderiv_sub_const]) (h.height_form y hH0)
    (h.fderiv_childSign ?_) (fun hH => ?_) (fun hH => (h.edge y hH).2.2) hneg hpos
  · exact hH0.eq_or_lt.imp Eq.symm fun hH => (h.half_le_of_zero hH hu).1
  · obtain ⟨a, ha, hs⟩ := h.exists_slab hH hu.le
    obtain ⟨hY, habove⟩ := h.half_le_of_zero hH hu
    obtain ⟨hlam, hlamY⟩ := h.childFactor_of_half_le hY
    refine ⟨?_, habove.trans (pos_iff_pos_of_mul_pos hlamY).symm, h.sign_form y a hH.le ha hs⟩
    rw [hlam]
    norm_num

end IsChildSetting

end FloerLinks.Lattice

end

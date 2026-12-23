/-
The maps of the models onto the pieces of the genus-one trisection of the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Slice
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Turn
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Trisection.Manifold

/-!
# The three pieces

The piece `c` of the 4-sphere consists of the points whose `bipolar` number lies in the sector
`c`.  The turn of `HandleCalculus.Stabilising.openingChange` carries the half sphere `0 ≤ h` onto
the piece `0`, the turn of `middleChange` carries `|x| ≤ 1/4`, a copy of `Trisection.model 1`,
onto the piece `1`, and the reflection of `h` exchanges the pieces `0` and `2`.

* `HandleCalculus.Stabilising.piece`: the pieces.
* `HandleCalculus.Stabilising.IsOpening.image_sliceMap`, `IsOpening.injOn_sliceMap`: the
  properties of a turn.
* `HandleCalculus.Stabilising.isOpening_zero`, `isOpening_one`: the two turns open the pieces.
-/

open Set Metric Filter
open scoped Real ContDiff Manifold Topology
open Trisection.SphereTrisection (S4 plane)

noncomputable section

namespace HandleCalculus.Stabilising

/-- Four-dimensional Euclidean space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The number `bipolar` of a point of the sphere. -/
def bip (p : S4) : ℂ := bipolar (spaceCoord (p : E5))

/-- The piece `c`. -/
def piece (c : Fin 3) : Set S4 := {p | plane (bip p) ∈ Trisection.sector c}

theorem plane_smul_dirPoint (r θ : ℝ) : plane (r • dirPoint θ) = Trisection.polar r θ := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [plane, Trisection.polar, dirPoint]

theorem plane_injective : Function.Injective plane := fun w w' h =>
  Complex.ext (by simpa [plane] using congrArg (fun v => v.ofLp 0) h)
    (by simpa [plane] using congrArg (fun v => v.ofLp 1) h)

theorem plane_zero_mem_sector (c : Fin 3) : plane 0 ∈ Trisection.sector c := by
  refine ⟨0, 2 * π * (c : ℝ) / 3, le_rfl, le_rfl, ?_, ?_⟩
  · gcongr; linarith
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [plane, Trisection.polar]

/-- A sector is an interval of angles. -/
theorem plane_mem_sector_iff {c : Fin 3} {m : ℝ} {w : ℂ} (hw : w ≠ 0)
    (h : Icc (2 * π * (c : ℝ) / 3) (2 * π * ((c : ℝ) + 1) / 3) ⊆ Ioc (m - π) (m + π)) :
    plane w ∈ Trisection.sector c ↔
      angle m w ∈ Icc (2 * π * (c : ℝ) / 3) (2 * π * ((c : ℝ) + 1) / 3) := by
  constructor
  · rintro ⟨r, θ, hr, h1, h2, he⟩
    rw [← plane_smul_dirPoint] at he
    obtain rfl := plane_injective he
    rcases hr.eq_or_lt with rfl | hr
    · simp at hw
    · rw [angle_smul_dirPoint hr (h ⟨h1, h2⟩)]
      exact ⟨h1, h2⟩
  · intro hm
    refine ⟨‖w‖, angle m w, norm_nonneg w, hm.1, hm.2, ?_⟩
    rw [← plane_smul_dirPoint, norm_smul_dirPoint_angle]

theorem plane_mem_sector_zero_iff {w : ℂ} (hw : w ≠ 0) :
    plane w ∈ Trisection.sector 0 ↔ angle (π / 2) w ∈ Icc 0 (2 * π / 3) := by
  have h := plane_mem_sector_iff (c := 0) (m := π / 2) hw fun θ hθ => by
    simp at hθ
    constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  simpa using h

theorem plane_mem_sector_one_iff {w : ℂ} (hw : w ≠ 0) :
    plane w ∈ Trisection.sector 1 ↔ angle π w ∈ Icc (2 * π / 3) (4 * π / 3) := by
  have h := plane_mem_sector_iff (c := 1) (m := π) hw fun θ hθ => by
    simp at hθ
    constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  simpa [show 2 * π * ((1 : ℝ) + 1) / 3 = 4 * π / 3 by ring] using h

/-- Conjugation exchanges the sectors `0` and `2`. -/
theorem plane_conj_mem_sector_iff (w : ℂ) :
    (plane (starRingEnd ℂ w) ∈ Trisection.sector 0 ↔ plane w ∈ Trisection.sector 2) ∧
      (plane (starRingEnd ℂ w) ∈ Trisection.sector 1 ↔ plane w ∈ Trisection.sector 1) ∧
      (plane (starRingEnd ℂ w) ∈ Trisection.sector 2 ↔ plane w ∈ Trisection.sector 0) := by
  have key : ∀ (c d : Fin 3), (d : ℝ) = 2 - c → ∀ w : ℂ, plane w ∈ Trisection.sector c →
      plane (starRingEnd ℂ w) ∈ Trisection.sector d := by
    rintro c d hd w ⟨r, θ, hr, h1, h2, he⟩
    refine ⟨r, 2 * π - θ, hr, ?_, ?_, ?_⟩
    · rw [hd]; linarith
    · rw [hd]; linarith
    · rw [← plane_smul_dirPoint] at he ⊢
      rw [plane_injective he]
      congr 1
      refine Complex.ext ?_ ?_ <;> simp [dirPoint]
  refine ⟨⟨fun h => ?_, key 2 0 (by norm_num) w⟩, ⟨fun h => ?_, key 1 1 (by norm_num) w⟩,
    ⟨fun h => ?_, key 0 2 (by norm_num) w⟩⟩
  · simpa using key 0 2 (by norm_num) _ h
  · simpa using key 1 1 (by norm_num) _ h
  · simpa using key 2 0 (by norm_num) _ h

/-- The reflection of the last coordinate. -/
def mirror (p : S4) : S4 :=
  ⟨assemble (zCoord (p : E5)) ((spaceCoord (p : E5)).1, -(spaceCoord (p : E5)).2), by
    have h := norm_zCoord_sq p
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_assemble_sq]
    simp only [heightSq, neg_sq] at h ⊢
    linarith⟩

theorem spaceCoord_mirror (p : S4) :
    spaceCoord (mirror p : E5) = ((spaceCoord (p : E5)).1, -(spaceCoord (p : E5)).2) :=
  spaceCoord_assemble _ _

theorem mirror_mirror (p : S4) : mirror (mirror p) = p := by
  refine Subtype.ext ?_
  rw [show (mirror (mirror p) : E5) = assemble (zCoord (mirror p : E5))
    ((spaceCoord (mirror p : E5)).1, -(spaceCoord (mirror p : E5)).2) from rfl, spaceCoord_mirror,
    show zCoord (mirror p : E5) = zCoord (p : E5) from zCoord_assemble _ _]
  simp [assemble_eta]

theorem bip_mirror (p : S4) : bip (mirror p) = starRingEnd ℂ (bip p) := by
  rw [bip, bip, spaceCoord_mirror]
  refine Complex.ext ?_ ?_ <;> simp [bipolar, heightSq]

theorem contMDiff_mirror : ContMDiff (𝓡 4) (𝓡 4) ∞ mirror := by
  refine ContMDiff.codRestrict_sphere (f := fun p : S4 => assemble (zCoord (p : E5))
    ((spaceCoord (p : E5)).1, -(spaceCoord (p : E5)).2)) ?_ fun p => (mirror p).2
  exact (contDiff_assemble.comp (contDiff_zCoord.prodMk
    (contDiff_spaceCoord.fst.prodMk contDiff_spaceCoord.snd.neg))).contMDiff.comp
      contMDiff_coe_sphere

/-- The reflection as a diffeomorphism. -/
def mirrorDiffeo : S4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4 where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  contMDiff_toFun := contMDiff_mirror
  contMDiff_invFun := contMDiff_mirror

/-- The reflection maps the pieces onto the reflected ones. -/
theorem image_mirror_piece :
    mirror '' piece 0 = piece 2 ∧ mirror '' piece 1 = piece 1 ∧ mirror '' piece 2 = piece 0 := by
  have e : ∀ s : Set S4, mirror '' s = mirror ⁻¹' s :=
    congrFun (image_eq_preimage_of_inverse mirror_mirror mirror_mirror)
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> ext p <;> simp only [piece, mem_preimage, mem_ofPred_eq,
    bip_mirror]
  · exact (plane_conj_mem_sector_iff _).1
  · exact (plane_conj_mem_sector_iff _).2.1
  · exact (plane_conj_mem_sector_iff _).2.2

/-- A diffeomorphism of space that carries the region `R` onto `R'` off the circle and fixes the
circle. -/
structure IsOpening (F : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞)
    (R R' : Set (ℂ × ℝ)) : Prop where
  fixed : IsFixedOutside F
  apply_circle : ∀ x, bipolar x = 0 → F x = x ∧ F.symm x = x
  map_source : ∀ x ∈ R, heightSq x ≤ 1 → bipolar x ≠ 0 →
    x ∈ F.source ∧ F x ∈ R' ∧ bipolar (F x) ≠ 0
  map_target : ∀ x ∈ R', heightSq x ≤ 1 → bipolar x ≠ 0 →
    x ∈ F.target ∧ F.symm x ∈ R ∧ bipolar (F.symm x) ≠ 0

theorem sliceMap_eq_self {F : ℂ × ℝ → ℂ × ℝ} {p : S4}
    (h : F (spaceCoord (p : E5)) = spaceCoord (p : E5)) : sliceMap F p = p := by
  have e : sliceVal F p = p := by
    unfold sliceVal
    split_ifs with h1
    · rw [h, div_self (by linarith), Real.sqrt_one, one_smul, assemble_eta]
    · rfl
  refine Subtype.ext ?_
  rw [sliceMap, e, Schoenflies.coe_sphereRetraction (ne_zero_of_mem_unit_sphere p),
    norm_eq_of_mem_sphere p, inv_one, one_smul]

namespace IsOpening

variable {F : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞}
  {R R' : Set (ℂ × ℝ)}

theorem symm (h : IsOpening F R R') : IsOpening F.symm R' R :=
  ⟨h.fixed.symm, fun x hx => (h.apply_circle x hx).symm, h.map_target, h.map_source⟩

theorem sliceMap_spec (h : IsOpening F R R') {p : S4} (hp : spaceCoord (p : E5) ∈ R) :
    spaceCoord (sliceMap F p : E5) ∈ R' ∨ bip p = 0 ∧ sliceMap F p = p := by
  by_cases h0 : bip p = 0
  · exact Or.inr ⟨h0, sliceMap_eq_self (h.apply_circle _ h0).1⟩
  · obtain ⟨hs, hR, -⟩ := h.map_source _ hp (heightSq_spaceCoord_le_one p) h0
    exact Or.inl (h.fixed.spaceCoord_sliceMap hs ▸ hR)

theorem bip_eq_zero_iff (h : IsOpening F R R') {p : S4} (hp : spaceCoord (p : E5) ∈ R) :
    bip (sliceMap F p) = 0 ↔ bip p = 0 := by
  by_cases h0 : bip p = 0
  · simp [sliceMap_eq_self (h.apply_circle _ h0).1, h0]
  · obtain ⟨hs, -, hne⟩ := h.map_source _ hp (heightSq_spaceCoord_le_one p) h0
    rw [bip, h.fixed.spaceCoord_sliceMap hs]
    exact iff_of_false hne h0

theorem sliceMap_sliceMap (h : IsOpening F R R') {p : S4} (hp : spaceCoord (p : E5) ∈ R) :
    sliceMap F.symm (sliceMap F p) = p := by
  by_cases h0 : bip p = 0
  · rw [sliceMap_eq_self (h.apply_circle _ h0).1, sliceMap_eq_self (h.apply_circle _ h0).2]
  · exact h.fixed.sliceMap_sliceMap (h.map_source _ hp (heightSq_spaceCoord_le_one p) h0).1

theorem image_sliceMap (h : IsOpening F R R')
    (hR : ∀ x, bipolar x = 0 → x ∈ R) (hR' : ∀ x, bipolar x = 0 → x ∈ R') :
    sliceMap F '' {p : S4 | spaceCoord (p : E5) ∈ R} = {p : S4 | spaceCoord (p : E5) ∈ R'} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases h.sliceMap_spec hq with hm | ⟨h0, e⟩
    · exact hm
    · rw [mem_ofPred_eq, e]; exact hR' _ h0
  · intro hp
    refine ⟨sliceMap F.symm p, ?_, h.symm.sliceMap_sliceMap hp⟩
    rcases h.symm.sliceMap_spec hp with hm | ⟨h0, e⟩
    · exact hm
    · rw [mem_ofPred_eq, e]; exact hR _ h0

theorem injOn_sliceMap (h : IsOpening F R R') :
    InjOn (sliceMap F) {p : S4 | spaceCoord (p : E5) ∈ R} := fun p hp q hq e => by
  rw [← h.sliceMap_sliceMap hp, e, h.sliceMap_sliceMap hq]

theorem isLocalDiffeomorphAt (h : IsOpening F R R') {p : S4} (hp : spaceCoord (p : E5) ∈ R)
    (h0 : bip p ≠ 0) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (sliceMap F) p :=
  ⟨sliceExtension F h.fixed, (h.map_source _ hp (heightSq_spaceCoord_le_one p) h0).1,
    fun _ _ => rfl⟩

end IsOpening

theorem mem_branchDomain_of_angle {m : ℝ} {w : ℂ} (hw : w ≠ 0)
    (h : angle m w < m + π) : w ∈ branchDomain m := by
  rw [← norm_smul_dirPoint_angle m w]
  exact smul_dirPoint_mem_branchDomain (norm_pos_iff.2 hw) ⟨(angle_mem_Ioc m w).1, h⟩

theorem pointDomain_of_angle {v : ℂ} {β β' : ℝ} (hβ : pointDomain (v, β))
    (h0 : β' = 0 → β = 0) (h1 : -(2 * π) < β') (h2 : β' < 2 * π) :
    pointDomain (v, β') := by
  unfold pointDomain at hβ ⊢
  rcases (Real.cos_le_one β').lt_or_eq with h | h
  · linarith [one_le_radius v]
  · have := h0 ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).1 h)
    subst this
    simpa [h] using hβ

theorem pointDomain_of_bipolar {m : ℝ} {x : ℂ × ℝ} (h0 : bipolar x ≠ 0) :
    pointDomain (vec x, angle m (bipolar x)) := by
  rw [pointDomain, pointDomain_vec_angle m h0]
  exact div_pos (by positivity [core_pos]) (norm_pos_iff.2 h0)

/-- A point of the circle is in each region. -/
theorem mem_of_bipolar_eq_zero {x : ℂ × ℝ} (hx : bipolar x = 0) :
    x.2 = 0 ∧ heightSq x = core ^ 2 ∧ ∀ c, plane (bipolar x) ∈ Trisection.sector c := by
  have h1 := congrArg Complex.re hx
  have h2 := congrArg Complex.im hx
  simp [bipolar, core_ne_zero] at h1 h2
  exact ⟨h2, by linarith, fun c => hx ▸ plane_zero_mem_sector c⟩

/-- The turn that opens the half space onto the piece `0`. -/
theorem isOpening_zero :
    IsOpening (turnDiffeo (π / 2) openingChange) {x | 0 ≤ x.2}
      {x | plane (bipolar x) ∈ Trisection.sector 0} := by
  have hpi := Real.pi_pos
  refine ⟨⟨fun x _ hx => turnMap_far _ (fun C β hC hβ => openAngle_of_le hC hβ) hx,
    fun x _ hx => turnMap_far _ (fun C β hC hβ => closeAngle_of_le hC hβ) hx⟩,
    fun x hx => ⟨if_pos hx, if_pos hx⟩, fun x hx _ h0 => ?_, fun x hx _ h0 => ?_⟩
  · obtain ⟨-, hs⟩ := cos_angle_eq (π / 2) h0
    have hsin : 0 ≤ Real.sin (angle (π / 2) (bipolar x)) := by
      rw [hs]; exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two core_pos.le) hx) (norm_nonneg _)
    have hmem := angle_mem_Ioc (π / 2) (bipolar x)
    have h1 : 0 ≤ angle (π / 2) (bipolar x) := by
      by_contra! hlt
      linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hmem.1])]
    have h2 : angle (π / 2) (bipolar x) ≤ π := by
      by_contra! hlt
      have := Real.sin_neg_of_neg_of_neg_pi_lt
        (x := angle (π / 2) (bipolar x) - 2 * π) (by linarith [hmem.2]) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
    have hn : newAngle (π / 2) openingChange x ∈ Icc 0 (2 * π / 3) :=
      ⟨le_openAngle_iff.2 ((closeAngle_zero _).le.trans h1),
        openAngle_le_iff.2 (h2.trans (closeAngle_two_pi_div_three _).ge)⟩
    have hq : pointDomain (vec x, newAngle (π / 2) openingChange x) :=
      pointDomain_of_angle (pointDomain_of_bipolar h0) (fun e => by
        have h := congrArg (closeAngle (radius (vec x))) e
        rwa [newAngle, openingChange, closeAngle_openAngle, closeAngle_zero] at h)
        (by linarith [hn.1]) (by linarith [hn.2])
    have hm : newAngle (π / 2) openingChange x ∈ Ioo (π / 2 - π) (π / 2 + π) :=
      ⟨by linarith [hn.1], by linarith [hn.2]⟩
    obtain ⟨h0', -, ha⟩ := turnMap_coords h0 hq (Ioo_subset_Ioc_self hm)
    exact ⟨⟨mem_branchDomain_of_angle h0 (by linarith), hq, hm⟩,
      (plane_mem_sector_zero_iff h0').2 (ha ▸ hn), h0'⟩
  · have hn := (plane_mem_sector_zero_iff h0).1 hx
    have h1 : newAngle (π / 2) openingChange.symm x ∈ Icc 0 π :=
      ⟨(closeAngle_zero (radius (vec x))).ge.trans ((strictMono_closeAngle _).monotone hn.1),
        ((strictMono_closeAngle _).monotone hn.2).trans (closeAngle_two_pi_div_three _).le⟩
    have hq : pointDomain (vec x, newAngle (π / 2) openingChange.symm x) :=
      pointDomain_of_angle (pointDomain_of_bipolar h0)
        (fun e => (strictMono_closeAngle (radius (vec x))).injective
          (e.trans (closeAngle_zero _).symm))
        (by linarith [h1.1]) (by linarith [h1.2])
    have hm : newAngle (π / 2) openingChange.symm x ∈ Ioo (π / 2 - π) (π / 2 + π) :=
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    obtain ⟨h0', -, ha⟩ := turnMap_coords h0 hq (Ioo_subset_Ioc_self hm)
    refine ⟨⟨mem_branchDomain_of_angle h0 (by linarith [hn.2]), hq, hm⟩, ?_, h0'⟩
    change 0 ≤ (turnMap (π / 2) openingChange.symm x).2
    have hs := (cos_angle_eq (π / 2) h0').2
    rw [ha, eq_div_iff (norm_ne_zero_iff.2 h0')] at hs
    have := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1.1 h1.2)
      (norm_nonneg (bipolar (turnMap (π / 2) openingChange.symm x)))
    rw [hs] at this
    exact nonneg_of_mul_nonneg_right this (by positivity [core_pos])

/-- The identity of an open set of space. -/
def idOn (U : Set (ℂ × ℝ)) (hU : IsOpen U) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun := id
  invFun := id
  source := U
  target := U
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl
  open_source := hU
  open_target := hU
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

/-- The inner half of the unit ball. -/
def innerBall : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ :=
  idOn {x | heightSq x < 1 / 2} (isOpen_lt contDiff_heightSq.continuous continuous_const)

/-- The linear turn around `π`, restricted to the inner half of the ball. -/
def middleTurn : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ :=
  (innerBall.trans (turnDiffeo π middleChange)).trans innerBall

/-- The turn around `π` that carries the ball onto the piece `1`. -/
theorem isOpening_one :
    IsOpening middleTurn {x | (bipolar x).re ≤ 0}
      {x | plane (bipolar x) ∈ Trisection.sector 1} := by
  have hpi := Real.pi_pos
  have hc := core_pos
  have hlow : ∀ x : ℂ × ℝ, (bipolar x).re ≤ 0 → heightSq x < 1 / 2 := fun x hx => by
    simp [bipolar, core] at hx
    linarith
  refine ⟨⟨fun x hx h => absurd hx.1.1 (not_lt.2 h.le),
    fun x hx h => absurd hx.1 (not_lt.2 h.le)⟩,
    fun x hx => ⟨if_pos hx, if_pos hx⟩, fun x hx _ h0 => ?_, fun x hx _ h0 => ?_⟩
  · obtain ⟨hcs, -⟩ := cos_angle_eq π h0
    have hcos : Real.cos (angle π (bipolar x)) ≤ 0 := by
      rw [hcs]; exact div_nonpos_of_nonpos_of_nonneg (by simpa [bipolar] using hx) (norm_nonneg _)
    have hmem := angle_mem_Ioc π (bipolar x)
    have h1 : π / 2 ≤ angle π (bipolar x) := by
      by_contra! hlt
      linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hlt⟩]
    have h2 : angle π (bipolar x) ≤ 3 * π / 2 := by
      by_contra! hlt
      have := Real.cos_pos_of_mem_Ioo (x := angle π (bipolar x) - 2 * π)
        ⟨by linarith, by linarith [hmem.2]⟩
      rw [Real.cos_sub_two_pi] at this
      linarith
    have hn : newAngle π middleChange x ∈ Icc (2 * π / 3) (4 * π / 3) := by
      constructor <;> simp only [newAngle, middleChange] <;> linarith
    have hcos' : Real.cos (newAngle π middleChange x) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hn.1]) (by linarith [hn.2])
    have hq : pointDomain (vec x, newAngle π middleChange x) := by
      unfold pointDomain
      linarith [one_le_radius (vec x)]
    have hm : newAngle π middleChange x ∈ Ioo (π - π) (π + π) :=
      ⟨by linarith [hn.1], by linarith [hn.2]⟩
    obtain ⟨h0', -, ha⟩ := turnMap_coords h0 hq (Ioo_subset_Ioc_self hm)
    have hlow' : heightSq (turnMap π middleChange x) < 1 / 2 := by
      refine hlow _ ?_
      rw [← norm_smul_dirPoint_angle π (bipolar _), ha]
      simpa [dirPoint] using mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hcos'.le
    have hb : bipolar x ∈ branchDomain π := mem_branchDomain_of_angle h0 (by linarith)
    exact ⟨⟨⟨hlow x hx, hb, hq, hm⟩, hlow'⟩,
      (plane_mem_sector_one_iff h0').2 (ha ▸ hn), h0'⟩
  · have hn := (plane_mem_sector_one_iff h0).1 hx
    have h1 : newAngle π middleChange.symm x ∈ Icc (π / 2) (3 * π / 2) := by
      constructor <;> simp only [newAngle, middleChange, AngleChange.symm] <;>
        linarith [hn.1, hn.2]
    have hcos' : Real.cos (newAngle π middleChange.symm x) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h1.1 (by linarith [h1.2])
    have hq : pointDomain (vec x, newAngle π middleChange.symm x) := by
      unfold pointDomain
      linarith [one_le_radius (vec x)]
    have hm : newAngle π middleChange.symm x ∈ Ioo (π - π) (π + π) :=
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    obtain ⟨h0', -, ha⟩ := turnMap_coords h0 hq (Ioo_subset_Ioc_self hm)
    have hre' : (bipolar (turnMap π middleChange.symm x)).re ≤ 0 := by
      rw [← norm_smul_dirPoint_angle π (bipolar _), ha]
      simpa [dirPoint] using mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hcos'
    have hre : (bipolar x).re ≤ 0 := by
      rw [← norm_smul_dirPoint_angle π (bipolar x)]
      simpa [dirPoint] using mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hn.1])
          (by linarith [hn.2] : angle π (bipolar x) ≤ π + π / 2))
    have hb : bipolar x ∈ branchDomain π := mem_branchDomain_of_angle h0 (by linarith [hn.2])
    exact ⟨⟨hlow x hre, ⟨hb, hq, hm⟩,
      hlow _ hre'⟩, hre', h0'⟩

end HandleCalculus.Stabilising

end

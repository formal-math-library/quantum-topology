/-
Isotopies of the front face deform the picture of a framed link.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap
import Canon.Lemmas.FurtherNotions.KirbyValue.HeightChange
import Canon.Lemmas.FurtherNotions.KirbyValue.LocalMotion
import Canon.Lemmas.FurtherNotions.KirbyValue.PictureMap
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.CarriedFeet
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Heights

/-!
# Pictures and isotopies of the front face

An isotopy of the front face of a relative handlebody moves the 1-handles, the height of the ceiling
and a family of bands.  It is read in the cube and corrected by changes of heights there, so that it
moves neither the bottom nor the top of the cube.  So it deforms the ribbon graph that is the
picture of the family of bands.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsFaceIsotopy.exists_motion`: the motion of the cube.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCarriedTo.picture_eq_map`: the picture of the
  image.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCarriedTo.isDeformableTo`: the deformation.
-/

open Set Function Metric Topology RibbonGraphB CategoryTheory
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open Handlebody

variable {s t : ℕ} {h h' : ℝ} {F : ℝ → Space → Space}

/-! ### The motion of the cube -/

/-- The ceiling is moved by a smooth path and stays above the floor. -/
theorem Handlebody.IsFaceIsotopy.exists_shift (hF : IsFaceIsotopy s t h h' F) (hh : 0 < h) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ c 1 = h' - h ∧ (∀ r, 0 < h + c r) ∧
      ∀ r p, h ≤ p 2 → F r p = raise (c r) p := by
  obtain ⟨c, hc, hcF⟩ := hF.ceiling
  have hp : ∀ r, F r (EuclideanSpace.single 2 h) = raise (c r) (EuclideanSpace.single 2 h) :=
    fun r => hcF r _ (Or.inl (by simp))
  have hcr : ∀ r, F r (EuclideanSpace.single 2 h) 2 = h + c r := fun r => by
    rw [hp, raise_apply_two]
    simp
  refine ⟨c, ?_, ?_, hc, fun r => ?_, fun r p hp => hcF r p (Or.inl hp)⟩
  · rw [show c = fun r => F r (EuclideanSpace.single 2 h) 2 - h from funext fun r => by
      rw [hcr, add_sub_cancel_left]]
    exact (contDiff_euclidean.1 (hF.contDiff.comp (contDiff_id.prodMk contDiff_const)) 2).sub
      contDiff_const
  · have e := hcr 0
    rw [hF.zero] at e
    simpa using e
  · by_contra! hle
    have e := (hF.bijective r).1 (hF.floor r _ (Or.inl ((hcr r).trans_le hle)))
    have e' := hcr r
    rw [e] at e'
    simp at e'
    linarith

/-- A point strictly between the levels `-1` and `h + 1` stays between them, while the upper level
is moved with the ceiling. -/
theorem Handlebody.IsFaceIsotopy.apply_mem (hF : IsFaceIsotopy s t h h' F) {r z : ℝ}
    (hc : ∀ p, h ≤ p 2 → F r p = raise z p) {p : Space} (hp : -1 < p 2) (hp' : p 2 < h + 1) :
    -1 < F r p 2 ∧ F r p 2 < h + z + 1 := by
  constructor
  · by_contra! hle
    rw [(hF.bijective r).1 (hF.floor r _ (Or.inl (hle.trans (by norm_num))))] at hle
    linarith
  · by_contra! hle
    have e := hc (raise (-z) (F r p)) (by rw [raise_apply_two]; linarith)
    rw [raise_raise, neg_add_cancel, raise_zero, id] at e
    have e' := congrArg (fun p : Space => p 2) ((hF.bijective r).1 e)
    beta_reduce at e'
    rw [raise_apply_two] at e'
    linarith

/-- An isotopy of the front face, read in the cube and corrected by changes of heights, is a motion
of the column over the open square which keeps the points near the bottom and the top of the cube.
-/
theorem Handlebody.IsFaceIsotopy.exists_motion (hF : IsFaceIsotopy s t h h' F) (hh : 0 < h) :
    ∃ (f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (w : ℝ → ℝ) (η : ℝ), 0 < η ∧ ContDiff ℝ ∞ w ∧
      (∀ z, 0 < deriv w z) ∧ w 0 = 0 ∧ w 1 = 1 ∧ ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ column) ∧
      (∀ q ∈ column, f 0 q = q) ∧
      (∀ r, ∀ q ∈ column, q.2.2 < η ∨ 1 - η < q.2.2 → f r q = q) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, InjOn (f r) column ∧ (∀ q ∈ column, Injective (fderiv ℝ (f r) q)) ∧
        ∀ q ∈ openCube, f r q ∈ openCube) ∧
      f 1 = heightMap w ∘ inCube h h' (F 1) := by
  obtain ⟨c, hc, hc0, hc1, hpos, hcF⟩ := hF.exists_shift hh
  have h2 : 0 < h + 2 := by linarith
  have hr2 : ∀ r, 2 < h + c r + 2 := fun r => by linarith [hpos r]
  set ρ : ℝ → ℝ := fun r => (h + c r + 2) / (h + 2)
  have hρ : ContDiff ℝ ∞ ρ := ((contDiff_const.add hc).add contDiff_const).div_const _
  have hρpos : ∀ r, 0 < ρ r := fun r => div_pos (by linarith [hr2 r]) h2
  obtain ⟨b, hb⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hρ.continuous.continuousOn
  obtain ⟨W, ε, hε, hW, hW1, hWd, hWlo, hWhi⟩ := KirbyValue.exists_rescaling b
  have hW' : ∀ r, ContDiff ℝ ∞ (W r) := fun r => hW.comp (contDiff_const.prodMk contDiff_id)
  have hWr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y, 0 < deriv (W (ρ r)) y := fun r hr =>
    hWd _ (hρpos r) (hb (mem_image_of_mem _ hr))
  have hW0 : ∀ r, W r 0 = 0 := fun r => by rw [hWlo r 0 hε.le, mul_zero]
  have hW1' : ∀ r, W r 1 = 1 := fun r => by
    rw [hWhi r 1 (by linarith), sub_self, mul_zero, sub_zero]
  have hi : ∀ r, Injective (F r) := fun r => (hF.bijective r).1
  refine ⟨fun r => heightMap (W (ρ r)) ∘ inCube h (h + c r) (F r), W (ρ 1), min 1 (2 * ε) / (h + 2),
    by positivity, hW' _, hWr 1 (by simp), hW0 _, hW1' _, ?_, fun q hq => ?_, fun r q hq hη => ?_,
    fun r hr => ⟨?_, fun q hq => ?_, fun q hq => ?_⟩, ?_⟩
  · have hP : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => F z.1 (fromCube h z.2)) (univ ×ˢ column) :=
      hF.contDiff.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
        ((contDiffOn_fromCube h).comp contDiff_snd.contDiffOn fun _ hx => hx.2))
    have hPi : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => F z.1 (fromCube h z.2) i)
        (univ ×ˢ column) := contDiffOn_euclidean.1 hP
    refine (contDiff_toUnitInterval.comp_contDiffOn (hPi 1).neg).prodMk
      ((contDiff_toUnitInterval.comp_contDiffOn (hPi 0)).prodMk (hW.comp_contDiffOn
        ((hρ.comp contDiff_fst).contDiffOn.prodMk (((hPi 2).add contDiffOn_const).div
          ((contDiff_const.add (hc.comp contDiff_fst)).add contDiff_const).contDiffOn
          fun z _ => ?_))))
    exact (by linarith [hr2 z.1] : (0 : ℝ) < h + c z.1 + 2).ne'
  · have e : ρ 0 = 1 := by
      show (h + c 0 + 2) / (h + 2) = 1
      rw [hc0, add_zero, div_self h2.ne']
    show heightMap (W (ρ 0)) (inCube h (h + c 0) (F 0) q) = q
    rw [hc0, add_zero, hF.zero, e, inCube, id, toCube_fromCube hh hq, heightMap, hW1]
  · obtain ⟨p, rfl⟩ : ∃ p, toCube h p = q := ⟨_, toCube_fromCube hh hq⟩
    have hη' : (p 2 + 1) / (h + 2) < min 1 (2 * ε) / (h + 2) ∨
      1 - min 1 (2 * ε) / (h + 2) < (p 2 + 1) / (h + 2) := hη
    have h3 := hr2 r
    show heightMap (W (ρ r)) (inCube h (h + c r) (F r) (toCube h p)) = _
    rw [inCube_toCube hh]
    rcases hη' with hη | hη
    · rw [div_lt_div_iff_of_pos_right h2, lt_min_iff] at hη
      rw [hF.floor r p (Or.inl (show p 2 ≤ 0 by linarith))]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show W (ρ r) ((p 2 + 1) / (h + c r + 2)) = (p 2 + 1) / (h + 2)
      rw [hWlo _ _ ((div_le_iff₀ (by linarith)).2 (by nlinarith))]
      show (h + c r + 2) / (h + 2) * _ = _
      field_simp
    · rw [one_sub_div h2.ne', div_lt_div_iff_of_pos_right h2, sub_lt_comm, lt_min_iff] at hη
      rw [hcF r p (by linarith)]
      refine Prod.ext (by simp [heightMap, toCube]) (Prod.ext (by simp [heightMap, toCube]) ?_)
      show W (ρ r) ((raise (c r) p 2 + 1) / (h + c r + 2)) = (p 2 + 1) / (h + 2)
      have e : 1 - (p 2 + c r + 1) / (h + c r + 2) = (h + 1 - p 2) / (h + c r + 2) := by
        field_simp
        ring
      rw [raise_apply_two, hWhi, e]
      · show 1 - (h + c r + 2) / (h + 2) * _ = _
        field_simp
        ring
      · rw [sub_le_comm, e]
        exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
  · exact (heightMap_injective (strictMono_of_deriv_pos (hWr r hr)).injective).comp_injOn
      (injOn_inCube hh (hpos r) (hi r))
  · obtain ⟨G, hG, hl, -⟩ := hF.exists_inverse r
    intro v v' e
    have hd := fun v => fderiv_heightMap_comp ((hW' (ρ r)).differentiable (by simp) _)
      (differentiableAt_inCube h (h + c r) (hF.contDiff_apply r) hq) v
    exact injective_fderiv_inCube hh (hpos r) (hF.contDiff_apply r) hG hl hq
      (heightLin_injective (hWr r hr _).ne' ((hd v).symm.trans (e.trans (hd v'))))
  · obtain ⟨p, rfl⟩ : ∃ p, toCube h p = q := ⟨_, toCube_fromCube hh ⟨hq.1.1, hq.1.2⟩⟩
    rw [toCube_mem_openCube_iff hh] at hq
    refine heightMap_mem_openCube (strictMono_of_deriv_pos (hWr r hr)) (hW0 _) (hW1' _) ?_
    rw [inCube_toCube hh, toCube_mem_openCube_iff (hpos r)]
    exact hF.apply_mem (hcF r) hq.1 hq.2
  · beta_reduce
    rw [hc1, add_sub_cancel]

/-! ### The picture of the image -/

namespace Handlebody.IsFaceIsotopy

variable {i : ℕ}

/-- An isotopy of the front face keeps the feet on the floor. -/
theorem carriesFeet_floor (hF : IsFaceIsotopy s t h h' F) (hi : i < s) :
    CarriesFeet (F 1) (standardFoot i 0) (standardFoot i 0) := fun b v hv =>
  (hF.floor 1 _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)).symm

/-- An isotopy of the front face carries the feet on the ceiling to those on the new ceiling. -/
theorem carriesFeet_ceiling (hF : IsFaceIsotopy s t h h' F) (hi : i < t) :
    CarriesFeet (F 1) (standardFoot i h) (standardFoot i h') := fun b _ hv =>
  (hF.apply_standardFoot hi b hv).symm

/-- The legs below the floor are not moved. -/
theorem apply_floor (hF : IsFaceIsotopy s t h h' F) (e : Bool) {z : ℝ} (hz : z < 0) :
    F 1 (raise z (standardFoot i 0 e 0)) = raise z (standardFoot i 0 e 0) ∧
      fderiv ℝ (F 1) (raise z (standardFoot i 0 e 0)) = ContinuousLinearMap.id ℝ Space := by
  have hp : raise z (standardFoot i 0 e 0) 2 < 0 := by
    rwa [raise_apply_two, standardFoot_zero_two, zero_add]
  have h1 : F 1 =ᶠ[𝓝 (raise z (standardFoot i 0 e 0))] id := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const :
      IsOpen {p : Space | p 2 < 0}).mem_nhds hp] with q hq
    exact hF.floor 1 q (Or.inl (le_of_lt hq))
  exact ⟨h1.eq_of_nhds, h1.fderiv_eq.trans fderiv_id⟩

/-- The legs above the ceiling are moved with it. -/
theorem apply_ceiling (hF : IsFaceIsotopy s t h h' F) (e : Bool) {z : ℝ} (hz : 0 < z) :
    F 1 (raise z (standardFoot i h e 0)) = raise z (standardFoot i h' e 0) ∧
      fderiv ℝ (F 1) (raise z (standardFoot i h e 0)) = ContinuousLinearMap.id ℝ Space := by
  have hp : h < raise z (standardFoot i h e 0) 2 := by
    rwa [raise_apply_two, standardFoot_zero_two, lt_add_iff_pos_right]
  have h1 : F 1 =ᶠ[𝓝 (raise z (standardFoot i h e 0))] raise (h' - h) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop) :
      IsOpen {p : Space | h < p 2}).mem_nhds hp] with q hq
    exact hF.apply_eq_raise (Or.inl (le_of_lt hq))
  have h2 := congrFun (congrFun (raise_standardFoot (h' - h) i h) e) 0
  rw [add_sub_cancel] at h2
  refine ⟨?_, h1.fderiv_eq.trans (fderiv_raise _ _)⟩
  rw [h1.eq_of_nhds, raise_raise, add_comm z, ← raise_raise, h2]

end Handlebody.IsFaceIsotopy

namespace OneHandlebody.IsCarriedTo

variable {V V' : OneHandlebody s t} {ρ ρ' : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {p τ ν : Space}

/-- An isotopy of the front face carries the points of a picture to those of the picture of the
image. -/
theorem isPicturePoint (h : V.IsCarriedTo V' (F 1)) (hF : IsFaceIsotopy s t V.height V'.height F)
    (hρ : V.IsCut ρ)
    (hcc : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' →
      ∀ e, ρ' φ' e = ρ φ e) (hp : V.IsPicturePoint ρ g p τ ν) :
    V'.IsPicturePoint ρ' (fun i q => (h.isEmbedding hF).map (g i q)) (F 1 p) (fderiv ℝ (F 1) p τ)
      (fderiv ℝ (F 1) p ν) := by
  have hi := (hF.bijective 1).1
  induction hp with
  | @outside p τ ν hv hp =>
    refine .outside (Region.IsFrame.apply (a := id) (f := F 1)
      (((h.isEmbedding hF).isFrame_comp_iff hi).2 hv) (hF.contDiff_apply 1)) ?_
    rintro φ' hφ' e ⟨w, hw, hwp⟩
    obtain ⟨φ, hφ, hφφ'⟩ := h.exists_feet' hF hφ'
    rw [hcc φ hφ φ' hφ' hφφ'] at hw
    rw [hφφ' e (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (hρ.mem φ hφ e).2.le) hw)] at hwp
    exact hp φ hφ e ⟨w, hw, hi hwp⟩
  | @floor i hi e z hz hz' =>
    have hφ : standardFoot i 0 ∈ V.region.feet := Or.inl (Or.inl ⟨i, hi, rfl⟩)
    obtain ⟨h1, h2⟩ := hF.apply_floor (i := i) e (z := z)
      (by linarith [(hρ.mem _ hφ e).1])
    rw [h1, h2]
    exact .floor hi hz
      (by rwa [hcc _ hφ _ (Or.inl (Or.inl ⟨i, hi, rfl⟩)) (hF.carriesFeet_floor hi)])
  | @ceiling i hi e z hz hz' =>
    have hφ : standardFoot i V.height ∈ V.region.feet := Or.inr ⟨i, hi, rfl⟩
    obtain ⟨h1, h2⟩ := hF.apply_ceiling (i := i) e (z := z)
      (by linarith [(hρ.mem _ hφ e).1])
    rw [h1, h2]
    exact .ceiling hi (by rwa [hcc _ hφ _ (Or.inr ⟨i, hi, rfl⟩) (hF.carriesFeet_ceiling hi)]) hz'

/-- Every point of the picture of the image is the image of a point of the picture. -/
theorem exists_isPicturePoint (h : V.IsCarriedTo V' (F 1))
    (hF : IsFaceIsotopy s t V.height V'.height F)
    (hρ : V.IsCut ρ)
    (hcc : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' →
      ∀ e, ρ' φ' e = ρ φ e)
    (hp : V'.IsPicturePoint ρ' (fun i q => (h.isEmbedding hF).map (g i q)) p τ ν) :
    ∃ p' τ' ν', V.IsPicturePoint ρ g p' τ' ν' ∧ F 1 p' = p ∧ fderiv ℝ (F 1) p' τ' = τ ∧
      fderiv ℝ (F 1) p' ν' = ν := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨G, hG, hl, hr⟩ := hF.exists_inverse 1
  induction hp with
  | @outside p τ ν hv hp =>
    rw [← hr.comp_eq_id, (h.isEmbedding hF).isFrame_comp_iff hl.injective] at hv
    have hd : ∀ w, fderiv ℝ (F 1) (G p) (fderiv ℝ G p w) = w := fun w => by
      have h3 := fderiv_comp p ((hF.contDiff_apply 1).differentiable hn (G p))
        (hG.differentiable hn p)
      rw [hr.comp_eq_id, fderiv_id] at h3
      exact (DFunLike.congr_fun h3 w).symm
    refine ⟨_, _, _, .outside (Region.IsFrame.apply (a := id) (f := G) hv hG) ?_, hr p, hd τ, hd ν⟩
    rintro φ hφ e ⟨w, hw, hwp⟩
    obtain ⟨φ', hφ', hφφ'⟩ := h.exists_feet hF hφ
    refine hp φ' hφ' e ⟨w, by rwa [hcc φ hφ φ' hφ' hφφ'], ?_⟩
    rw [hφφ' e (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (hρ.mem φ hφ e).2.le) hw), comp_apply, hwp, hr p]
  | @floor i hi e z hz hz' =>
    have hφ : standardFoot i 0 ∈ V.region.feet := Or.inl (Or.inl ⟨i, hi, rfl⟩)
    rw [hcc _ hφ _ (Or.inl (Or.inl ⟨i, hi, rfl⟩)) (hF.carriesFeet_floor hi)] at hz'
    obtain ⟨h1, h2⟩ := hF.apply_floor (i := i) e (z := z)
      (by linarith [(hρ.mem _ hφ e).1])
    exact ⟨_, _, _, .floor hi hz hz', h1, by rw [h2]; rfl, by rw [h2]; rfl⟩
  | @ceiling i hi e z hz hz' =>
    have hφ : standardFoot i V.height ∈ V.region.feet := Or.inr ⟨i, hi, rfl⟩
    rw [hcc _ hφ _ (Or.inr ⟨i, hi, rfl⟩) (hF.carriesFeet_ceiling hi)] at hz
    obtain ⟨h1, h2⟩ := hF.apply_ceiling (i := i) e (z := z)
      (by linarith [(hρ.mem _ hφ e).1])
    exact ⟨_, _, _, .ceiling hi hz hz', h1, by rw [h2]; rfl, by rw [h2]; rfl⟩

/-- **The picture of the image** of a family of bands under an isotopy of the front face. -/
theorem picture_eq_map {C : Type*} [Category C] (X : C) {u u' : AttachingMap → Bool → Arrow C}
    (h : V.IsCarriedTo V' (F 1)) (hF : IsFaceIsotopy s t V.height V'.height F)
    (hρ : V.IsCut ρ)
    (hcu : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' →
      ρ' φ' = ρ φ ∧ u' φ' = u φ) :
    V'.picture ρ' (fun i q => (h.isEmbedding hF).map (g i q)) X u' =
      (V.picture ρ g X u).map (inCube V.height V'.height (F 1)) := by
  have hcc : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' →
      ∀ e, ρ' φ' e = ρ φ e := fun φ hφ φ' hφ' h e => by
    rw [(hcu φ hφ φ' hφ' h).1]
  refine Prod.ext (picture_fst_eq_map X u u' (hF.contDiff_apply 1)
    (h.isPicturePoint hF hρ hcc) (h.exists_isPicturePoint hF hρ hcc)) ?_
  have key : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' → ∀ e,
      ((unitSquare.domRestrict fun q =>
        toCube V'.height (φ' e (couponSquare (ρ' φ' e) e q)), u' φ' e) :
          (unitSquare → ℝ × ℝ × ℝ) × Arrow C) =
      (inCube V.height V'.height (F 1) ∘ unitSquare.domRestrict fun q =>
        toCube V.height (φ e (couponSquare (ρ φ e) e q)), u φ e) := by
    intro φ hφ φ' hφ' hφφ' e
    have h3 := hρ.mem φ hφ e
    refine Prod.ext (funext fun q => ?_) (congrFun (hcu φ hφ φ' hφ' hφφ').2 e)
    show toCube V'.height (φ' e (couponSquare (ρ' φ' e) e q)) =
      inCube V.height V'.height (F 1) (toCube V.height _)
    rw [inCube_toCube V.height_pos, hcc φ hφ φ' hφ' hφφ', hφφ' e (mem_closedBall_zero_iff.2
      ((norm_couponSquare_le (by linarith [h3.1]) e q.2).trans h3.2.le))]
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨φ', hφ', e, rfl⟩
    obtain ⟨φ, hφ, hφφ'⟩ := h.exists_feet' hF hφ'
    exact ⟨_, ⟨φ, hφ, e, rfl⟩, (key φ hφ φ' hφ' hφφ' e).symm⟩
  · rintro _ ⟨_, ⟨φ, hφ, e, rfl⟩, rfl⟩
    obtain ⟨φ', hφ', hφφ'⟩ := h.exists_feet hF hφ
    exact ⟨φ', hφ', e, (key φ hφ φ' hφ' hφφ' e).symm⟩

/-- **Isotopies of the front face deform the picture.**  An isotopy of the front face carries the
1-handles of `V` to those of `V'`, and the radii of the cut and the colours of the coupons agree at
corresponding feet.  Then a ribbon graph that is the picture of a family of bands in `V` can be
deformed into every one that is the picture of its image in `V'`. -/
theorem isDeformableTo {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {X : C}
    {u u' : AttachingMap → Bool → Arrow C} {D D' : Diagram (footBoundary X s) (footBoundary X t)}
    (h : V.IsCarriedTo V' (F 1)) (hF : IsFaceIsotopy s t V.height V'.height F)
    (hρ : V.IsCut ρ)
    (hcu : ∀ φ ∈ V.region.feet, ∀ φ' ∈ V'.region.feet, CarriesFeet (F 1) φ φ' →
      ρ' φ' = ρ φ ∧ u' φ' = u φ)
    (hD : V.IsDrawn ρ g X u D)
    (hD' : V'.IsDrawn ρ' (fun i q => (h.isEmbedding hF).map (g i q)) X u' D') :
    D.IsDeformableTo D' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨f, w, η, hη, hw, hwd, hw0, hw1, hf, hf0, hfix, hfr, hf1⟩ := hF.exists_motion V.height_pos
  have hsupp : D.support ⊆ column := fun q hq =>
    (D.mem_openSquare_and_mem_Icc_of_mem_support hq).1
  have hE : (D'.mapHeight hw hwd hw0 hw1).figure = D.figure.map (f 1) := by
    have hDD' : D'.figure = D.figure.map (inCube V.height V'.height (F 1)) :=
      hD'.trans ((h.picture_eq_map X hF hρ hcu).trans (congrArg _ hD.symm))
    rw [Diagram.figure_mapHeight, hDD', hf1]
    refine Prod.ext ?_ ?_
    · refine (image_image _ _ _).trans (image_congr fun z hz => ?_)
      rw [fderiv_comp z.1 ((contDiff_heightMap hw).differentiable hn _)
        (differentiableAt_inCube _ _ (hF.contDiff_apply 1)
          (hsupp (D.fst_mem_support_of_mem_figure hz)))]
      rfl
    · exact image_image _ _ _
  refine (KirbyValue.isDeformableTo_of_localMotion isOpen_column hsupp hf hf0
    (V := {q | q.2.2 < η} ∪ {q | 1 - η < q.2.2}) ?_ (fun r q hq => hfix r q hq.2 hq.1)
    (fun r hr => (hfr r hr).1.mono hsupp) (fun r hr q hq => (hfr r hr).2.1 q (hsupp hq))
    (fun r hr q hq => ?_) hE).trans (KirbyValue.isDeformableTo_mapHeight D' hw hwd hw0 hw1).symm
  · exact (isOpen_lt (by fun_prop) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop))
  · by_cases hq' : q.2.2 < η ∨ 1 - η < q.2.2
    · exact Or.inr hq'
    · rw [not_or, not_lt, not_lt] at hq'
      exact Or.inl ((hfr r hr).2.2 q ⟨hsupp hq, by linarith, by linarith⟩)

end OneHandlebody.IsCarriedTo

end FurtherNotions.RelativeHandlebody

end

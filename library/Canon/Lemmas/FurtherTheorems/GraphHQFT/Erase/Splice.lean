/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local

/-!
# Spliced arcs

Two arcs with a coupon between them, which they pass in its middle third, are spliced to one arc.

## Main definitions

* `FurtherTheorems.GraphHQFT.threeBoxes`: two long boxes with a short one between them.
* `FurtherTheorems.GraphHQFT.spliceHeight`: the heights along the spliced arc.

## Main results

* `FurtherTheorems.GraphHQFT.exists_splice`: the spliced arc is a thick box.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The point with changed height. -/
def lift (τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, τ p.2.1, p.2.2)

theorem contDiff_lift {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) : ContDiff ℝ ∞ (lift τ) :=
  ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (hτ.comp (by fun_prop)) (by fun_prop))

theorem det_fderiv_lift {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (p : ℝ × ℝ × ℝ) :
    (fderiv ℝ (lift τ) p).det = deriv τ p.2.1 := by
  have h : HasFDerivAt (lift τ) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((deriv τ p.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    hasFDerivAt_fst.prodMk
      (((hτ.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]

/-- The height at which the coupon on a spliced arc starts: below the middle of the arc
(`some false`), above it (`some true`) or around it (`none`). -/
def spliceStart : Option Bool → ℝ
  | some false => 1 / 6
  | some true => 2 / 3
  | none => 1 / 3

/-- The height at which the coupon on a spliced arc ends. -/
def spliceEnd : Option Bool → ℝ
  | some false => 1 / 3
  | some true => 5 / 6
  | none => 2 / 3

theorem spliceStart_mem (m : Option Bool) : spliceStart m ∈ Ioo 0 (spliceEnd m) := by
  rcases m with _ | _ | _ <;> norm_num [spliceStart, spliceEnd]

theorem spliceEnd_lt (m : Option Bool) : spliceEnd m < 1 := by
  rcases m with _ | _ | _ <;> norm_num [spliceEnd]

theorem exists_spliceHeight (m : Option Bool) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ t, 0 < deriv φ t) ∧ (∀ t ≤ 3 / 4 * spliceStart m, φ t = 3 * t - 3) ∧
    (∀ t ∈ Icc (spliceStart m) (spliceEnd m),
      φ t = (t - spliceStart m) / (spliceEnd m - spliceStart m)) ∧
    ∀ t, 1 - 3 / 4 * (1 - spliceEnd m) ≤ t → φ t = 3 * t + 1 := by
  have hd : ∀ a b : ℝ, 0 < a → ∀ t, 0 < deriv (fun t => a * t + b) t := fun a b ha t => by
    simpa using ha
  obtain ⟨h₀, h₁⟩ := spliceStart_mem m
  have h₂ := spliceEnd_lt m
  have hm : ∀ t, (t - spliceStart m) / (spliceEnd m - spliceStart m) =
      1 / (spliceEnd m - spliceStart m) * t + -(spliceStart m / (spliceEnd m - spliceStart m)) :=
    fun t => by ring
  have ha : 0 < 1 / (spliceEnd m - spliceStart m) := one_div_pos.2 (sub_pos.2 h₁)
  obtain ⟨φ, h₃, h₄, h₅, h₆⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 3 / 4 * spliceStart m) (b := spliceStart m) (by linarith)
    (f₀ := fun t => 3 * t + -3) (f₁ := fun t => 1 / (spliceEnd m - spliceStart m) * t +
      -(spliceStart m / (spliceEnd m - spliceStart m)))
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) (by fun_prop) (by fun_prop)
    (fun t _ => hd _ _ (by norm_num) t) (fun t _ => hd _ _ ha t) (fun t ht => by
      rcases m with _ | _ | _ <;> norm_num [spliceStart, spliceEnd] at ht ⊢ <;>
        linarith [ht.1, ht.2])
  obtain ⟨ψ, h₇, h₈, h₉, h₁₀⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := spliceEnd m) (b := 1 - 3 / 4 * (1 - spliceEnd m)) (by linarith)
    (f₀ := φ) (f₁ := fun t => 3 * t + 1)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) h₃.contDiffOn (by fun_prop)
    (fun t _ => h₄ t) (fun t _ => hd _ _ (by norm_num) t) (fun t ht => by
      rw [h₆ t (h₁.le.trans ht.1)]
      rcases m with _ | _ | _ <;> norm_num [spliceStart, spliceEnd] at ht ⊢ <;>
        linarith [ht.1, ht.2])
  refine ⟨ψ, h₇, h₈, fun t ht => ?_, fun t ht => ?_, h₁₀⟩
  · rw [h₉ t (by linarith), h₅ t ht, sub_eq_add_neg]
  · rw [h₉ t ht.2, h₆ t ht.1, hm]

/-- The heights along a spliced arc, between `-3` and `4`.  The coupon is between `0` and `1`, the
arcs are above and below it. -/
def spliceHeight (m : Option Bool) : ℝ → ℝ :=
  (exists_spliceHeight m).choose

variable {m : Option Bool}

theorem contDiff_spliceHeight (m : Option Bool) : ContDiff ℝ ∞ (spliceHeight m) :=
  (exists_spliceHeight m).choose_spec.1

theorem deriv_spliceHeight_pos (m : Option Bool) (t : ℝ) : 0 < deriv (spliceHeight m) t :=
  (exists_spliceHeight m).choose_spec.2.1 t

theorem strictMono_spliceHeight (m : Option Bool) : StrictMono (spliceHeight m) :=
  strictMono_of_deriv_pos (deriv_spliceHeight_pos m)

/-- Near the lower end the spliced arc is the lower arc. -/
theorem spliceHeight_of_le {t : ℝ} (h : t ≤ 3 / 4 * spliceStart m) : spliceHeight m t = 3 * t - 3 :=
  (exists_spliceHeight m).choose_spec.2.2.1 t h

/-- The part of the spliced arc in the coupon. -/
theorem spliceHeight_of_mem {t : ℝ} (h : t ∈ Icc (spliceStart m) (spliceEnd m)) :
    spliceHeight m t = (t - spliceStart m) / (spliceEnd m - spliceStart m) :=
  (exists_spliceHeight m).choose_spec.2.2.2.1 t h

/-- Near the upper end the spliced arc is the upper arc. -/
theorem spliceHeight_of_ge {t : ℝ} (h : 1 - 3 / 4 * (1 - spliceEnd m) ≤ t) :
    spliceHeight m t = 3 * t + 1 :=
  (exists_spliceHeight m).choose_spec.2.2.2.2 t h

theorem spliceHeight_zero (m : Option Bool) : spliceHeight m 0 = -3 :=
  (spliceHeight_of_le (by linarith [(spliceStart_mem m).1])).trans (by simp)

theorem spliceHeight_one (m : Option Bool) : spliceHeight m 1 = 4 :=
  (spliceHeight_of_ge (by linarith [spliceEnd_lt m])).trans (by norm_num)

theorem spliceHeight_mem (m : Option Bool) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    spliceHeight m t ∈ Icc (-3 : ℝ) 4 :=
  ⟨spliceHeight_zero m ▸ (strictMono_spliceHeight m).monotone h.1,
    spliceHeight_one m ▸ (strictMono_spliceHeight m).monotone h.2⟩

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f c g : ℝ × ℝ × ℝ → W.W}

/-- The box `f`, below it the box `c` and below this the box `g`.  The boxes `f` and `g` are three
times as long as `c`. -/
def threeBoxes (f c g : ℝ × ℝ × ℝ → W.W) (p : ℝ × ℝ × ℝ) : W.W :=
  if 1 ≤ p.2.1 then f (lift (fun t => (t - 1) / 3) p)
  else if 0 ≤ p.2.1 then c p
  else g (lift (fun t => 1 + t / 3) p)

/-- The points of three boxes on the line over a place. -/
theorem exists_threeBoxes {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (-3 : ℝ) 4) :
    (∃ t ∈ Icc (0 : ℝ) 1, threeBoxes f c g p = f (p.1, t, p.2.2) ∧ (t = 1 → p.2.1 = 4)) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, threeBoxes f c g p = c (p.1, t, p.2.2)) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, threeBoxes f c g p = g (p.1, t, p.2.2) ∧ (t = 0 → p.2.1 = -3) := by
  rw [threeBoxes]
  split_ifs with h1 h0
  · exact .inl ⟨_, ⟨by linarith, by linarith [hp.2]⟩, rfl, fun h => by linarith⟩
  · exact .inr (.inl ⟨_, ⟨h0, by linarith⟩, rfl⟩)
  · exact .inr (.inr ⟨_, ⟨by linarith [hp.1], by linarith⟩, rfl, fun h => by linarith⟩)

theorem injOn_threeBoxes (hf : InjOn f box) (hc : InjOn c box) (hg : InjOn g box)
    (hfc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, f (s, 0, z) = c (s, 1, z))
    (hfc' : ∀ p ∈ box, ∀ q ∈ box, f p = c q → p.2.1 = 0)
    (hgc' : ∀ p ∈ box, ∀ q ∈ box, g p = c q → p.2.1 = 1)
    (hfg : Disjoint (f '' box) (g '' box)) : InjOn (threeBoxes f c g) (slab (-3) 4) := by
  have hup : ∀ p ∈ slab (-3) 4, 1 ≤ p.2.1 → lift (fun t => (t - 1) / 3) p ∈ box := fun p hp h =>
    ⟨hp.1, ⟨by simp only [lift]; linarith, by simp only [lift]; linarith [hp.2.1.2]⟩, hp.2.2⟩
  have hlow : ∀ p ∈ slab (-3) 4, p.2.1 < 0 → lift (fun t => 1 + t / 3) p ∈ box := fun p hp h =>
    ⟨hp.1, ⟨by simp only [lift]; linarith [hp.2.1.1], by simp only [lift]; linarith⟩, hp.2.2⟩
  have hmid : ∀ p ∈ slab (-3) 4, 0 ≤ p.2.1 → ¬ 1 ≤ p.2.1 → p ∈ box := fun p hp h0 h1 =>
    ⟨hp.1, ⟨h0, (not_le.1 h1).le⟩, hp.2.2⟩
  -- the upper box and the middle one
  have key : ∀ p ∈ slab (-3) 4, 1 ≤ p.2.1 → ∀ q ∈ box, f (lift (fun t => (t - 1) / 3) p) = c q →
      p = q := fun p hp h1 q hq e => by
    have h0 : (p.2.1 - 1) / 3 = 0 := hfc' _ (hup p hp h1) q hq e
    have hp1 : p.2.1 = 1 := by linarith
    refine hc ⟨hp.1, ⟨by rw [hp1]; norm_num, hp1.le⟩, hp.2.2⟩ hq (Eq.trans ?_ e)
    rw [lift, h0, hfc p.1 hp.1 p.2.2 hp.2.2, ← hp1]
  intro p hp q hq e
  rw [threeBoxes, threeBoxes] at e
  split_ifs at e with h1 h1' h0' h0 h1' h0' h1' h0'
  · have := hf (hup p hp h1) (hup q hq h1') e
    simp only [lift, Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext (by linarith [this.2.1]) this.2.2)
  · exact key p hp h1 q (hmid q hq h0' h1') e
  · exact (disjoint_left.1 hfg (mem_image_of_mem f (hup p hp h1))
      (e ▸ mem_image_of_mem g (hlow q hq (not_le.1 h0')))).elim
  · exact (key q hq h1' p (hmid p hp h0 h1) e.symm).symm
  · exact hc (hmid p hp h0 h1) (hmid q hq h0' h1') e
  · have := hgc' _ (hlow q hq (not_le.1 h0')) p (hmid p hp h0 h1) e.symm
    simp only [lift] at this
    exact (h0' (by linarith)).elim
  · exact (disjoint_left.1 hfg (mem_image_of_mem f (hup q hq h1'))
      (e ▸ mem_image_of_mem g (hlow p hp (not_le.1 h0)))).elim
  · have := hgc' _ (hlow p hp (not_le.1 h0)) q (hmid q hq h0' h1') e
    simp only [lift] at this
    exact (h0 (by linarith)).elim
  · have := hg (hlow p hp (not_le.1 h0)) (hlow q hq (not_le.1 h0')) e
    simp only [lift, Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext (by linarith [this.2.1]) this.2.2)

/-- **Splicing.**  A thick box `f`, a shorter one `c` that begins at its lower level and a third one
`g` that begins at the lower level of `c` form a thick box. -/
theorem exists_splice (hf : IsThick W F f) (hc : IsThick W ∅ c) (hg : IsThick W F' g)
    (hF : false ∉ F) (hF' : true ∉ F')
    (hfc : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      f (s, t, z) = c (s, 1 + 3 * t, z))
    (hgc : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      g (s, 1 + t, z) = c (s, 3 * t, z))
    (hfc' : ∀ p ∈ box, ∀ q ∈ box, f p = c q → p.2.1 = 0)
    (hgc' : ∀ p ∈ box, ∀ q ∈ box, g p = c q → p.2.1 = 1)
    (hfg : Disjoint (f '' box) (g '' box)) (m : Option Bool) :
    ∃ h, IsThick W (F ∪ F') h ∧
      ∀ p ∈ column, h p = threeBoxes f c g (lift (spliceHeight m) p) := by
  obtain ⟨ηf, hηf, -, hf₀⟩ := exists_isRegularAt hf
  obtain ⟨ηc, hηc, hci, hc₀⟩ := exists_isRegularAt hc
  obtain ⟨ηg, hηg, -, hg₀⟩ := exists_isRegularAt hg
  obtain ⟨δ₁, hδ₁, hfc⟩ := hfc
  obtain ⟨δ₂, hδ₂, hgc⟩ := hgc
  set up : ℝ → ℝ := fun t => (t - 1) / 3
  set low : ℝ → ℝ := fun t => 1 + t / 3
  have hup : ContDiff ℝ ∞ up := by fun_prop
  have hlow : ContDiff ℝ ∞ low := by fun_prop
  have hupd : ∀ t, 0 < deriv up t := fun t => by simp [up]
  have hlowd : ∀ t, 0 < deriv low t := fun t => by simp [low]
  obtain ⟨r, hr, hrf, hrc, hrg, hr₁, hr₂, hr4⟩ : ∃ r > 0, r < ηf ∧ r < ηc ∧ r < ηg ∧ r < δ₁ ∧
      r < δ₂ ∧ r < 1 / 4 := by
    obtain ⟨r, h0, h⟩ := exists_between (lt_min hηf (lt_min hηc (lt_min hηg (lt_min hδ₁
      (lt_min hδ₂ (by norm_num : (0 : ℝ) < 1 / 4))))))
    simp only [lt_min_iff] at h
    exact ⟨r, h0, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hf₁ : ∀ p ∈ column, 1 - r ≤ p.2.1 → p.2.1 < 4 → IsRegularAt (f ∘ lift up) p :=
    fun p hp h0 h1 => (hf₀ (lift up p) ⟨⟨hp.1, trivial, hp.2.2⟩, ⟨by
      simp only [lift, up]
      linarith, by
      simp only [lift, up]
      linarith⟩, fun h => (hF h).elim, fun _ => by
      simp only [lift, up]
      linarith⟩).comp (contDiff_lift hup) (by rw [det_fderiv_lift hup]; exact hupd _)
  have hc₁ : ∀ p ∈ column, -r ≤ p.2.1 → p.2.1 ≤ 1 + r → IsRegularAt c p := fun p hp h0 h1 =>
    hc₀ p ⟨hp, ⟨by linarith, by linarith⟩, fun h => h.elim, fun h => h.elim⟩
  have hg₁ : ∀ p ∈ column, -3 < p.2.1 → p.2.1 ≤ r → IsRegularAt (g ∘ lift low) p :=
    fun p hp h0 h1 => (hg₀ (lift low p) ⟨⟨hp.1, trivial, hp.2.2⟩, ⟨by
      simp only [lift, low]
      linarith, by
      simp only [lift, low]
      linarith⟩, fun _ => by
      simp only [lift, low]
      linarith, fun h => (hF' h).elim⟩).comp (contDiff_lift hlow)
        (by rw [det_fderiv_lift hlow]; exact hlowd _)
  have hcol : ∀ {a b : ℝ} {p : ℝ × ℝ × ℝ}, p ∈ slab a b → p ∈ column := fun hp =>
    ⟨hp.1, trivial, hp.2.2⟩
  have hfce : EqOn (f ∘ lift up) c (slab (1 - r) (1 + r)) := fun p hp => by
    refine (hfc p.1 hp.1 p.2.2 hp.2.2 (up p.2.1) (abs_lt.2 ⟨?_, ?_⟩)).trans
      (congrArg c (Prod.ext rfl (Prod.ext ?_ rfl)))
    · simp only [up]
      linarith [hp.2.1.1]
    · simp only [up]
      linarith [hp.2.1.2]
    · simp only [up]
      ring
  have hgce : EqOn c (g ∘ lift low) (slab (-r) r) := fun p hp => by
    refine .symm ((hgc p.1 hp.1 p.2.2 hp.2.2 (p.2.1 / 3) (abs_lt.2 ⟨?_, ?_⟩)).trans
      (congrArg c (Prod.ext rfl (Prod.ext ?_ rfl))))
    · linarith [hp.2.1.1]
    · linarith [hp.2.1.2]
    · simp only
      ring
  have hci' : InjOn c (slab (-r) (1 + r)) := by
    refine InjOn.mono (fun p hp => ?_) hci
    exact ⟨hcol hp, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, fun h => h.elim,
      fun h => h.elim⟩
  have hsub : ∀ {a b a' b' : ℝ}, a' ≤ a → b ≤ b' → slab a b ⊆ slab a' b' := fun ha hb =>
    prod_mono le_rfl (prod_mono (Icc_subset_Icc ha hb) le_rfl)
  obtain ⟨k, k₁, k₂, k₃, k₄⟩ := exists_join_isRegularAt (a := 1 - r) (b := 1 + r) (by linarith)
    (fun p hp => hf₁ p (hcol hp) hp.2.1.1 (by linarith [hp.2.1.2]))
    (fun p hp => hc₁ p (hcol hp) (by linarith [hp.2.1.1]) hp.2.1.2) hfce
    (hci'.mono (hsub (by linarith) le_rfl))
  have hkc : ∀ p ∈ slab (-r) r, k =ᶠ[𝓝 p] c := fun p hp =>
    k₄ p (hcol hp) (by linarith [hp.2.1.2])
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_join_isRegularAt (a := -r) (b := r) (f := k) (by linarith)
    (fun p hp => (hc₁ p (hcol hp) hp.2.1.1 (by linarith [hp.2.1.2])).congr (hkc p hp))
    (fun p hp => hg₁ p (hcol hp) (by linarith [hp.2.1.1]) hp.2.1.2)
    (fun p hp => (hkc p hp).self_of_nhds.trans (hgce hp))
    ((hci'.mono (hsub le_rfl (by linarith))).congr hgce)
  -- the values of the joined map
  have hh : ∀ p ∈ column, h p = threeBoxes f c g p := fun p hp => by
    rw [threeBoxes]
    split_ifs with h1 h0
    · refine (h₃ p hp (by linarith)).self_of_nhds.trans ?_
      rcases le_total (1 + r) p.2.1 with h | h
      · exact (k₃ p hp h).self_of_nhds
      · exact k₁ ⟨hp.1, ⟨by linarith, h⟩, hp.2.2⟩
    · have hk : k p = c p := by
        rcases le_total p.2.1 (1 - r) with h | h
        · exact (k₄ p hp h).self_of_nhds
        · have hp' : p ∈ slab (1 - r) (1 + r) := ⟨hp.1, ⟨h, by linarith⟩, hp.2.2⟩
          exact (k₁ hp').trans (hfce hp')
      refine Eq.trans ?_ hk
      rcases le_total r p.2.1 with h | h
      · exact (h₃ p hp h).self_of_nhds
      · exact h₁ ⟨hp.1, ⟨by linarith, h⟩, hp.2.2⟩
    · rcases le_total p.2.1 (-r) with h | h
      · exact (h₄ p hp h).self_of_nhds
      · have hp' : p ∈ slab (-r) r := ⟨hp.1, ⟨h, by linarith⟩, hp.2.2⟩
        exact (h₁ hp').trans ((hkc p hp').self_of_nhds.trans (hgce hp'))
  refine ⟨h ∘ lift (spliceHeight m), isThick_of_nhds (fun p hp q hq he => ?_) fun p hp => ?_,
    fun p hp => hh _ ⟨hp.1, trivial, hp.2.2⟩⟩
  · have hb : ∀ p ∈ box, lift (spliceHeight m) p ∈ slab (-3) 4 := fun p hp =>
      ⟨hp.1, spliceHeight_mem m hp.2.1, hp.2.2⟩
    have he' := injOn_threeBoxes hf.injOn_box hc.injOn_box hg.injOn_box
      (fun s hs z hz => by simpa using hfc s hs z hz 0 (by simpa using hδ₁)) hfc' hgc' hfg
      (hb p hp) (hb q hq) ((hh _ (hcol (hb p hp))).symm.trans (he.trans (hh _ (hcol (hb q hq)))))
    simp only [lift, Prod.mk.injEq] at he'
    exact Prod.ext he'.1 (Prod.ext ((strictMono_spliceHeight m).injective he'.2.1) he'.2.2)
  · have ht : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
    have hl := (contDiff_lift (contDiff_spliceHeight m)).continuous.continuousAt (x := p)
    have hP : lift (spliceHeight m) p ∈ column := ⟨hp.1, trivial, hp.2.2⟩
    rcases hp.2.1.1.eq_or_lt with h0 | h0
    · refine exists_nhds_of_isThick hg hp ?_ fun i hi => ?_
      · have hle : p.2.1 < 3 / 4 * spliceStart m := by
          linarith [(spliceStart_mem m).1]
        have hPr : (lift (spliceHeight m) p).2.1 ≤ -r := by
          simp only [lift, spliceHeight_of_le hle.le]
          linarith
        filter_upwards [hl.eventually (h₄ _ hP hPr), (isOpen_Iio.preimage ht).mem_nhds hle]
          with q hq hq'
        refine hq.trans (congrArg g (Prod.ext rfl (Prod.ext ?_ rfl)))
        simp only [lift, low, spliceHeight_of_le (le_of_lt hq')]
        ring
      · obtain rfl : i = false := by
          cases i
          exacts [rfl, (zero_ne_one (h0.trans hi)).elim]
        simp [hF]
    rcases hp.2.1.2.eq_or_lt with h1 | h1
    · refine exists_nhds_of_isThick hf hp ?_ fun i hi => ?_
      · have hle : 1 - 3 / 4 * (1 - spliceEnd m) < p.2.1 := by
          linarith [spliceEnd_lt m]
        have hPr : 1 + r ≤ (lift (spliceHeight m) p).2.1 := by
          simp only [lift, spliceHeight_of_ge hle.le]
          linarith
        have hhf := (h₃ _ hP (by linarith)).trans (k₃ _ hP hPr)
        filter_upwards [hl.eventually hhf, (isOpen_Ioi.preimage ht).mem_nhds hle] with q hq hq'
        refine hq.trans (congrArg f (Prod.ext rfl (Prod.ext ?_ rfl)))
        simp only [lift, up, spliceHeight_of_ge (le_of_lt hq')]
        ring
      · obtain rfl : i = true := by
          cases i
          exacts [(zero_ne_one (hi.symm.trans h1)).elim, rfl]
        simp [hF']
    have h4 : (lift (spliceHeight m) p).2.1 < 4 := by
      refine (strictMono_spliceHeight m h1).trans_le ?_
      exact (spliceHeight_mem m ⟨zero_le_one, le_rfl⟩).2
    have h3 : -3 < (lift (spliceHeight m) p).2.1 := by
      refine lt_of_le_of_lt ?_ (strictMono_spliceHeight m h0)
      exact (spliceHeight_mem m ⟨le_rfl, zero_le_one⟩).1
    have hr : IsRegularAt h (lift (spliceHeight m) p) := by
      generalize lift (spliceHeight m) p = P at hP h3 h4
      rcases le_total P.2.1 (-r) with hl | hl
      · exact (hg₁ P hP h3 (by linarith)).congr (h₄ P hP hl)
      rcases le_total P.2.1 r with hl' | hl'
      · exact h₂ P ⟨hP.1, ⟨hl, hl'⟩, hP.2.2⟩
      refine IsRegularAt.congr ?_ (h₃ P hP hl')
      rcases le_total P.2.1 (1 - r) with hu | hu
      · exact (hc₁ P hP hl (by linarith)).congr (k₄ P hP hu)
      rcases le_total P.2.1 (1 + r) with hu' | hu'
      · exact k₂ P ⟨hP.1, ⟨hu, hu'⟩, hP.2.2⟩
      · exact (hf₁ P hP hu h4).congr (k₃ P hP hu')
    exact (hr.comp (contDiff_lift (contDiff_spliceHeight m)) (by
      rw [det_fderiv_lift (contDiff_spliceHeight m)]
      exact deriv_spliceHeight_pos m _)).exists_nhds ⟨h0, h1⟩

end FurtherTheorems.GraphHQFT

end

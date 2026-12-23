/-
The roll of a corner at the end of the move as a curve in the cube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.RollProfile
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackColumn
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackCorners

/-!
# The roll of a corner in the cube

At the end of the move the roll of a corner lies in the plane of its vertex, above the crossing.
In the upper half of the cube it is a smooth curve from the slot of the exit to that of the next
entry with exactly one nondegenerate maximum of the height.

## Main results

* `LatticeConjectures.Skein.StackProfile.contDiff_cutHeight`: the height in the top layer along
  a roll.
* `LatticeConjectures.Skein.ThickGraph.exists_capCurve`: the cap round a corner in the cube.
-/

open CombinatorialMapB Set RibbonGraphB Real Filter Function
open LatticeConjectures.Modular (isExit)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u w

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- The height of the ends of chords grows with the time, and reaches a height at its time. -/
theorem image_legHeight {Y Y' : ℝ} (hY : Y ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hY' : Y' ∈ Icc (1 / 2 : ℝ) (3 / 2)) (h : Y < Y') :
    crossTime Y < crossTime Y' ∧
      legHeight '' Icc (crossTime Y) (crossTime Y') = Icc Y Y' ∧
      legHeight '' Icc (-crossTime Y') (-crossTime Y) = Icc Y Y' := by
  obtain ⟨e, h1, -⟩ := crossTime_spec hY
  obtain ⟨e', h1', -⟩ := crossTime_spec hY'
  have hlt : crossTime Y < crossTime Y' := by
    by_contra hc
    have h2 := (legHeight_le_iff hY).2 (show |crossTime Y'| ≤ crossTime Y by
      rw [abs_of_nonneg (by linarith)]; exact not_lt.1 hc)
    linarith [e'.symm.trans_le h2]
  have hcont : Continuous legHeight :=
    continuous_const.add ((contDiff_squash (n := 1)).continuous.comp (by fun_prop))
  have hmono : MonotoneOn legHeight (Ici 0) := fun a ha b hb hab =>
    add_le_add le_rfl (strictMono_squash.monotone (sub_le_sub_right
      (pow_le_pow_left₀ ha hab 2) 2))
  have heven : ∀ w, legHeight (-w) = legHeight w := fun w => by simp [legHeight]
  refine ⟨hlt, ?_, ?_⟩
  · rw [hcont.continuousOn.image_Icc_of_monotoneOn hlt.le
      (hmono.mono fun a ha => mem_Ici.2 (by linarith [ha.1])), e, e']
  · rw [hcont.continuousOn.image_Icc_of_antitoneOn (by linarith) fun a ha b hb hab => ?_,
      heven, heven, e, e']
    rw [← heven a, ← heven b]
    exact hmono (mem_Ici.2 (by linarith [hb.2])) (mem_Ici.2 (by linarith [ha.2])) (by linarith)

/-- The velocity of the height of an end of a chord has the sign of the time. -/
theorem exists_hasDerivAt_legHeight (w : ℝ) :
    ∃ c > 0, HasDerivAt legHeight (c * w) w := by
  refine ⟨2 / π * (1 / (1 + (w ^ 2 - 2) ^ 2)) * 2, mul_pos (squash_deriv_pos _) two_pos, ?_⟩
  refine (((hasDerivAt_squash _).comp w (((hasDerivAt_id w).pow 2).sub_const 2)).const_add 1
    ).congr_deriv ?_
  simp
  ring

namespace StackProfile

/-- The place in the top layer of a height of the roll is in the range of the profile. -/
theorem loweredHeight_squash_mem (K : StackProfile) (hK : 17 / 16 < K.upright 1) (x : ℝ) :
    loweredHeight (1 + squash x) ∈ Ioo (0 : ℝ) (17 / 16) ∧
      loweredHeight (1 + squash x) ∈ range K.upright := by
  have h := squash_mem_Ioo x
  have h₁ : loweredHeight (1 + squash x) < 17 / 16 :=
    (loweredHeight_mem ⟨by linarith [h.1], by linarith [h.2]⟩).2
  have h₀ := strictMono_loweredHeight (show (0 : ℝ) < 1 + squash x by linarith [h.1])
  rw [loweredHeight_of_le (by norm_num)] at h₀
  exact ⟨⟨h₀, h₁⟩, K.mem_range_upright ⟨h₀.le, by linarith⟩⟩

/-- The height in the top layer is a smooth function with positive velocity of the first
coordinate of the roll. -/
theorem contDiff_cutHeight (K : StackProfile) (hK : 17 / 16 < K.upright 1) :
    ContDiff ℝ ∞ (fun x => 2 * K.heightAt (loweredHeight (1 + squash x)) - 1) ∧
      ∀ x, 0 < deriv (fun x => 2 * K.heightAt (loweredHeight (1 + squash x)) - 1) x := by
  have hr := fun x => (K.loweredHeight_squash_mem hK x).2
  have hls := contDiff_loweredHeight
  refine ⟨contDiff_iff_contDiffAt.2 fun x => (contDiffAt_const.mul
    ((K.contDiffAt_heightAt (hr x)).1.comp x
      (hls.comp (contDiff_const.add contDiff_squash)).contDiffAt)).sub contDiffAt_const,
    fun x => ?_⟩
  have h₁ : HasDerivAt (fun x => 1 + squash x) (2 / π * (1 / (1 + x ^ 2))) x :=
    (hasDerivAt_squash x).const_add 1
  have h₂ := (hls.differentiable (by simp) (1 + squash x)).hasDerivAt
  obtain ⟨h₃, h₃'⟩ := K.contDiffAt_heightAt (hr x)
  have h₄ : HasDerivAt (fun x => K.heightAt (loweredHeight (1 + squash x)))
      (deriv K.heightAt (loweredHeight (1 + squash x)) *
        (deriv loweredHeight (1 + squash x) * (2 / π * (1 / (1 + x ^ 2))))) x :=
    HasDerivAt.comp (h₂ := K.heightAt) (h := fun x => loweredHeight (1 + squash x)) x
      (h₃.differentiableAt (by simp)).hasDerivAt
      (HasDerivAt.comp (h₂ := loweredHeight) (h := fun x => 1 + squash x) x h₂ h₁)
  rw [((h₄.const_mul 2).sub_const 1).deriv]
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_loweredHeight (1 + squash x)
  have : 0 < deriv loweredHeight (1 + squash x) := hc'.deriv ▸ hc
  have := squash_deriv_pos x
  positivity

end StackProfile

namespace ThickGraph

variable {G : ThickGraph Γ}

/-- The roll keeps to the middle half of the place of its corner. -/
theorem abs_sheetSign_mul_squash_roll_le (y : Γ.SidePoint L.mid L.corner) (x : ℝ) :
    |sheetSign y * squash (roll (height (1 / 2)) x).2| ≤ 1 / 2 := by
  have hρ : 0 < height (1 / 2) := height_pos ⟨by norm_num, by norm_num⟩
  have hh : |(roll (height (1 / 2)) x).2| ≤ height (1 / 2) := by
    simp only [roll, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (abs_cos_le_one _)
  have e : squash (height (1 / 2)) = 1 / 2 := squash_height ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  have h₃ := strictMono_squash.monotone h₁
  have h₄ := strictMono_squash.monotone h₂
  rw [squash_neg, e] at h₃
  rw [e] at h₄
  rcases sheetSign_cases y with e' | e' <;> simp only [e', abs_le] <;>
    constructor <;> linarith

/-- The place of a corner is spread out by its roll. -/
theorem cornerTilt_mul_sheetSign_ne_zero (y : Γ.SidePoint L.mid L.corner) :
    G.cornerTilt L y ≠ 0 ∧ sheetSign y ≠ 0 := by
  have hg := (G.collarGap_spec L).1
  refine ⟨?_, by rcases sheetSign_cases y with e | e <;> norm_num [e]⟩
  cases he : isExit L y <;> rcases sheetSign_cases y with e' | e' <;>
    simp [cornerTilt, he, e', hg.ne']

/-- Between the ends of a cap the roll is above the crossing. -/
theorem lt_loweredHeight_roll_fst {x : ℝ}
    (hx : x ∈ Ioo (-√(6 - crossTime (61 / 64) ^ 2)) √(6 - crossTime (61 / 64) ^ 2)) :
    (61 / 64 : ℝ) < loweredHeight (1 + squash (roll (height (1 / 2)) x).1) := by
  obtain ⟨e₁, hw1, hw1'⟩ := crossTime_spec (Y := 61 / 64) (by norm_num)
  have hρ : 0 < height (1 / 2) := height_pos ⟨by norm_num, by norm_num⟩
  have hsq : √(6 - crossTime (61 / 64) ^ 2) ^ 2 = 6 - crossTime (61 / 64) ^ 2 :=
    sq_sqrt (by nlinarith)
  have h₃ : crossTime (61 / 64) ^ 2 - 2 < (roll (height (1 / 2)) x).1 := by
    refine lt_of_lt_of_le ?_ (le_roll_fst hρ.le _)
    nlinarith [sq_lt_sq' hx.1 hx.2]
  have h₄ := strictMono_loweredHeight (add_lt_add_right (strictMono_squash h₃) 1)
  rw [show 1 + squash (crossTime (61 / 64) ^ 2 - 2) = legHeight (crossTime (61 / 64)) from rfl,
    e₁, loweredHeight_of_le (by norm_num)] at h₄
  exact h₄

/-- At the middle of its roll a corner moves sideways. -/
theorem exists_hasDerivAt_cornerPlace (y : Γ.SidePoint L.mid L.corner) :
    ∃ c ≠ 0, HasDerivAt
      (fun x => G.cornerSlot L y (sheetSign y * squash (roll (height (1 / 2)) x).2)) c 0 := by
  have hρ : 0 < height (1 / 2) := height_pos ⟨by norm_num, by norm_num⟩
  have h₁ : HasDerivAt (fun x => (roll (height (1 / 2)) x).2)
      (-(height (1 / 2) * deriv turning 0)) 0 := by
    refine ((hasDerivAt_turning 0).cos.const_mul _).congr_deriv ?_
    rw [turning_zero, sin_pi_div_two]
    ring
  obtain ⟨htilt, hσ⟩ := cornerTilt_mul_sheetSign_ne_zero (G := G) y
  exact ⟨_, mul_ne_zero htilt (mul_ne_zero hσ (mul_ne_zero (squash_deriv_pos _).ne'
      (neg_ne_zero.2 (mul_ne_zero hρ.ne' (deriv_turning_pos (by norm_num)).ne')))),
    ((((hasDerivAt_squash _).comp 0 h₁).const_mul (sheetSign y)).const_mul
      (G.cornerTilt L y)).const_add _⟩

/-- A roll passes through each point once. -/
theorem eq_of_roll_eq (y : Γ.SidePoint L.mid L.corner) {x x' : ℝ}
    (h : G.cornerSlot L y (sheetSign y * squash (roll (height (1 / 2)) x).2) =
      G.cornerSlot L y (sheetSign y * squash (roll (height (1 / 2)) x').2))
    (h' : loweredHeight (1 + squash (roll (height (1 / 2)) x).1) =
      loweredHeight (1 + squash (roll (height (1 / 2)) x').1)) : x = x' := by
  have hρ : 0 < height (1 / 2) := height_pos ⟨by norm_num, by norm_num⟩
  obtain ⟨htilt, hσ⟩ := cornerTilt_mul_sheetSign_ne_zero (G := G) y
  simp only [cornerSlot, add_right_inj] at h
  refine (roll_injective hρ hρ (Prod.ext (strictMono_squash.injective ?_)
    (strictMono_squash.injective (mul_left_cancel₀ hσ (mul_left_cancel₀ htilt h))))).2
  exact add_left_cancel (strictMono_loweredHeight.injective h')

/-- Before and after the turn a point on the roll stands over the slots of the two ends. -/
theorem eq_slot_of_rollMove (K : StackProfile) {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true)
    {w r t : ℝ} (hw : w ∈ Ioo (1 : ℝ) (31 / 10))
    (h : (K.across r, K.upright ((1 + t) / 2), (0 : ℝ)) = G.rollMove L 1 y w) :
    (w ≤ 81 / 40 → r = K.rowAt (G.slotEnd L y) ∧
      t = 2 * K.heightAt (loweredHeight (legHeight w)) - 1) ∧
    (83 / 40 ≤ w → r = K.rowAt (G.slotEnd L (joinPoint y)) ∧
      t = 2 * K.heightAt (loweredHeight (legHeight (41 / 10 - w))) - 1) := by
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rw [rollMove_one_of_le hy ⟨hw.1.le, hle⟩, Prod.mk.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1, K.rowAt_across, K.heightAt_upright]
    exact ⟨rfl, by ring⟩
  · have h' := rollMove_one_sub (G := G) hy (w := 41 / 10 - w)
      ⟨by linarith [hw.2], by linarith⟩
    rw [sub_sub_cancel] at h'
    rw [h', Prod.mk.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1, K.rowAt_across, K.heightAt_upright]
    exact ⟨rfl, by ring⟩

/-- **The cap round a corner in the cube**: from the crossing of the exit `y` to that of the next
entry, over one interval of the place of the corner, with one nondegenerate maximum of the
height. -/
theorem exists_capCurve (K : StackProfile) (hK : 17 / 16 < K.upright 1) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu' : ∀ s, 0 < deriv u s)
    (hum : ∀ s, u s ∈ Ioo (crossTime (15 / 16)) (41 / 10 - crossTime (15 / 16)))
    (hu0 : u 0 = crossTime (61 / 64)) (hu1 : u 1 = 41 / 10 - crossTime (61 / 64))
    {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) :
    ∃ r t : ℝ → ℝ, ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ t ∧
      (∀ s, (K.across (r s), K.upright ((1 + t s) / 2), (0 : ℝ)) = G.rollMove L 1 y (u s)) ∧
      (∀ s, r s ∈ Ioo (0 : ℝ) 1 ∧
        |K.across (r s) - cornerBase (G.pointAcross y)| ≤ G.collarGap L / 32) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, t s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s, deriv t s = 0 → deriv r s ≠ 0) ∧
      (∀ s, deriv t s = 0 → iteratedDeriv 2 t s < 0) ∧
      (∀ s s', deriv t s = 0 → deriv t s' = 0 → s = s') ∧
      (∀ s s', r s = r s' → t s = t s' → s = s') ∧
      ((r 0 = K.rowAt (G.slotEnd L y) ∧ ∀ᶠ s in 𝓝 (0 : ℝ), r s = r 0) ∧
        r 1 = K.rowAt (G.slotEnd L (joinPoint y)) ∧ ∀ᶠ s in 𝓝 (1 : ℝ), r s = r 1) ∧
      t 0 = 0 ∧ t 1 = 0 := by
  obtain ⟨ea, ha, ha'⟩ := crossTime_spec (Y := 15 / 16) (by norm_num)
  obtain ⟨e₁, hw1, hw1'⟩ := crossTime_spec (Y := 61 / 64) (by norm_num)
  have haw : crossTime (15 / 16) < crossTime (61 / 64) := (image_legHeight
    (by norm_num) (by norm_num) (by norm_num)).1
  have hwide : ∀ s, u s ∈ Ioo (1 : ℝ) (31 / 10) := fun s =>
    ⟨by linarith [(hum s).1], by linarith [(hum s).2]⟩
  have hρ : 0 < height (1 / 2) := height_pos ⟨by norm_num, by norm_num⟩
  set ρ := height (1 / 2) with hρdef
  set τ : ℝ → ℝ := fun s => rollTime (u s) with hτ
  have hτs : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun s =>
    (exists_hasDerivAt_rollTime_of_mem (hwide s)).1.comp s hu.contDiffAt
  have hτ' : ∀ s, 0 < deriv τ s := fun s => by
    obtain ⟨c, hc, hd⟩ := (exists_hasDerivAt_rollTime_of_mem (hwide s)).2
    have hd' : HasDerivAt τ _ s := hd.comp s (hu.differentiable (by simp) s).hasDerivAt
    rw [hd'.deriv]
    exact mul_pos hc (hu' s)
  -- the place
  set z : ℝ → ℝ := fun x => sheetSign y * squash (roll ρ x).2 with hz
  have hzmem : ∀ x, |z x| ≤ 1 / 2 := abs_sheetSign_mul_squash_roll_le y
  have hbox : ∀ x, G.cornerSlot L y (z x) ∈ Ioo (-(95 / 64) : ℝ) (11 / 8) := fun x =>
    cornerSlot_mem_box hy ((hzmem x).trans (by norm_num))
  set r : ℝ → ℝ := fun s => K.rowAt (G.cornerSlot L y (z (τ s))) with hr
  set φ : ℝ → ℝ := fun x => 2 * K.heightAt (loweredHeight (1 + squash x)) - 1 with hφ
  set t : ℝ → ℝ := fun s => φ ((roll ρ (τ s)).1) with ht
  have hlow := fun x => (K.loweredHeight_squash_mem hK x).1
  have hrange := fun x => (K.loweredHeight_squash_mem hK x).2
  obtain ⟨hφs, hφ'⟩ : ContDiff ℝ ∞ φ ∧ ∀ x, 0 < deriv φ x := K.contDiff_cutHeight hK
  have hzs : ContDiff ℝ ∞ z := contDiff_const.mul (contDiff_squash.comp
    (contDiff_const.mul (contDiff_cos.comp contDiff_turning)))
  have hslot : ContDiff ℝ ∞ fun x => G.cornerSlot L y (z x) :=
    contDiff_const.add (contDiff_const.mul hzs)
  have hrs : ContDiff ℝ ∞ r := contDiff_iff_contDiffAt.2 fun s =>
    ContDiffAt.comp (g := K.rowAt) (f := fun s => G.cornerSlot L y (z (τ s))) s
      (K.contDiffAt_rowAt (K.mem_range_across (Ioo_subset_Icc_self (hbox _)))).1
      (hslot.comp hτs).contDiffAt
  have hts : ContDiff ℝ ∞ t := hφs.comp ((contDiff_roll_fst ρ).comp hτs)
  have hprof := fun s => iteratedDeriv_two_profile hφs (contDiff_roll_fst ρ) hτs
    (hφ' ((roll ρ (τ s)).1)) (hτ' s)
  have hzero : ∀ s, deriv t s = 0 → τ s = 0 := fun s h =>
    (deriv_roll_fst_eq_zero hρ).1 ((hprof s).1.1 h)
  have hτinj : Function.Injective τ := (strictMono_of_deriv_pos hτ').injective
  have hat : ∀ s, K.upright ((1 + t s) / 2) = loweredHeight (1 + squash (roll ρ (τ s)).1) :=
    fun s => by
      simp only [ht, hφ]
      rw [show ∀ h : ℝ, (1 + (2 * h - 1)) / 2 = h from fun h => by ring,
        K.upright_heightAt (hrange _)]
  have hax : ∀ s, K.across (r s) = G.cornerSlot L y (z (τ s)) := fun s =>
    K.across_rowAt (K.mem_range_across (Ioo_subset_Icc_self (hbox _)))
  have hroll : ∀ s, (K.across (r s), K.upright ((1 + t s) / 2), (0 : ℝ)) =
      G.rollMove L 1 y (u s) := fun s => by
    rw [rollMove_one, hax, hat]
    rfl
  have hends : ∀ s, (u s ≤ 81 / 40 → r s = K.rowAt (G.slotEnd L y) ∧
        t s = 2 * K.heightAt (loweredHeight (legHeight (u s))) - 1) ∧
      (83 / 40 ≤ u s → r s = K.rowAt (G.slotEnd L (joinPoint y)) ∧
        t s = 2 * K.heightAt (loweredHeight (legHeight (41 / 10 - u s))) - 1) :=
    fun s => eq_slot_of_rollMove K hy (hwide s) (hroll s)
  have hbot : 2 * K.heightAt (loweredHeight (61 / 64)) - 1 = 0 := by
    rw [loweredHeight_of_le (by norm_num), ← K.upright_half, K.heightAt_upright]
    norm_num
  have h0 := (hends 0).1 (by rw [hu0]; linarith)
  have h1 := (hends 1).2 (by rw [hu1]; linarith)
  refine ⟨r, t, hrs, hts, hroll, fun s => ⟨K.rowAt_mem_Ioo (hbox _), ?_⟩, fun s hs => ?_,
    fun s h => ?_, fun s h => ?_, fun s s' h h' => hτinj ((hzero s h).trans (hzero s' h').symm),
    fun s s' h h' => hτinj ?_, ⟨⟨h0.1, ?_⟩, h1.1, ?_⟩, ?_, ?_⟩
  · rw [hax, cornerSlot, add_sub_cancel_left]
    exact abs_cornerTilt_mul_le y (hzmem _)
  · refine K.heightAt_mem_Ioo ⟨?_, by linarith [(hlow (roll ρ (τ s)).1).2]⟩
    have hm := strictMonoOn_rollTime_Ioo
    have humono := strictMono_of_deriv_pos hu'
    have h₁ : τ 0 < τ s := hm (hwide 0) (hwide s) (humono hs.1)
    have h₂ : τ s < τ 1 := hm (hwide s) (hwide 1) (humono hs.2)
    simp only [τ] at h₁ h₂
    rw [hu0, rollTime_of_le (by linarith)] at h₁
    rw [hu1, rollTime_of_ge (w := 41 / 10 - crossTime (61 / 64)) (by linarith),
      sub_sub_cancel] at h₂
    exact lt_loweredHeight_roll_fst ⟨h₁, h₂⟩
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_cornerPlace (G := G) y
    rw [← hzero s h] at hd
    obtain ⟨h₃, h₃'⟩ := K.contDiffAt_rowAt (K.mem_range_across
      (Ioo_subset_Icc_self (hbox (τ s))))
    have hd' : HasDerivAt r _ s :=
      HasDerivAt.comp (h₂ := K.rowAt) (h := fun s => G.cornerSlot L y (z (τ s))) s
        (h₃.differentiableAt (by simp)).hasDerivAt (HasDerivAt.comp
          (h₂ := fun x => G.cornerSlot L y (z x)) (h := τ) s hd
          (hτs.differentiable (by simp) s).hasDerivAt)
    rw [hd'.deriv]
    exact mul_ne_zero h₃'.ne' (mul_ne_zero hc (hτ' s).ne')
  · rw [(hprof s).2 ((hprof s).1.1 h), hzero s h]
    exact mul_neg_of_pos_of_neg (mul_pos (hφ' _) (pow_pos (hτ' s) 2)) (deriv_deriv_roll_fst hρ)
  · exact eq_of_roll_eq (G := G) y (show G.cornerSlot L y (z (τ s)) = G.cornerSlot L y (z (τ s')) by
      rw [← hax, ← hax, h]) (by rw [← hat, ← hat, h'])
  · filter_upwards [hu.continuous.continuousAt.eventually
      (eventually_lt_nhds (show u 0 < 81 / 40 by rw [hu0]; linarith))] with s hs
    rw [h0.1, ((hends s).1 hs.le).1]
  · filter_upwards [hu.continuous.continuousAt.eventually
      (eventually_gt_nhds (show 83 / 40 < u 1 by rw [hu1]; linarith))] with s hs
    rw [h1.1, ((hends s).2 hs.le).1]
  · rw [h0.2, hu0, e₁, hbot]
  · rw [h1.2, hu1, sub_sub_cancel, e₁, hbot]

end ThickGraph

end LatticeConjectures.Skein

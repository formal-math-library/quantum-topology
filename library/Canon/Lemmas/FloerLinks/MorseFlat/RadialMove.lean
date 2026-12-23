/-
Homeomorphisms of the plane that move a star-shaped curve about the origin onto another one.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle

/-!
# Radial moves of the plane

Along each ray from the origin the radius `α` is moved to the radius `β`, linearly on the two sides
of it, and nothing moves from the radius `r` on.  When `α` and `β` are zero for the same parameters
this is a homeomorphism of the plane that depends continuously on the parameters.  It carries the
level of a foam of a birth onto a level of a flat birth, also at the apex.

## Main definitions

* `FloerLinks.MorseFlat.moveRadius r α β`: the move on one ray.
* `FloerLinks.MorseFlat.RayScale`: a bounded positive function of the direction.
* `FloerLinks.MorseFlat.radialMove`: the homeomorphism.

## Main results

* `FloerLinks.MorseFlat.continuous_radialMove`: continuity in the parameters and the point.
* `FloerLinks.MorseFlat.eucl_radialMove`: the radius of a moved point.
-/

open FoamCat.RoundCircle

noncomputable section

namespace FloerLinks.MorseFlat

/-- The move of a ray that takes `α` to `β` and keeps `0` and everything from `r` on. -/
def moveRadius (r α β x : ℝ) : ℝ := x + (β - α) * max 0 (min (x / α) ((r - x) / (r - α)))

variable {r α β x : ℝ}

theorem moveRadius_of_le (hαr : α < r) (hx : r ≤ x) : moveRadius r α β x = x := by
  have h : (r - x) / (r - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [moveRadius, max_eq_left ((min_le_right _ _).trans h), mul_zero, add_zero]

theorem moveRadius_inner (hαr : α < r) (hx0 : 0 ≤ x) (hxα : x ≤ α) (hα : 0 < α) :
    moveRadius r α β x = x / α * β := by
  have h1 : x / α ≤ 1 := (div_le_one hα).2 hxα
  have h2 : 1 ≤ (r - x) / (r - α) := (one_le_div (sub_pos.2 hαr)).2 (by linarith)
  rw [moveRadius, min_eq_left (h1.trans h2), max_eq_right (div_nonneg hx0 hα.le)]
  field_simp
  ring

theorem moveRadius_outer (hα : 0 < α) (hαr : α < r) (hαx : α ≤ x) (hxr : x ≤ r) :
    moveRadius r α β x = β + (x - α) / (r - α) * (r - β) := by
  have h1 : 1 ≤ x / α := (one_le_div hα).2 hαx
  have h2 : (r - x) / (r - α) ≤ 1 := (div_le_one (sub_pos.2 hαr)).2 (by linarith)
  have h3 : r - α ≠ 0 := (sub_pos.2 hαr).ne'
  rw [moveRadius, min_eq_right (h2.trans h1),
    max_eq_right (div_nonneg (by linarith) (by linarith))]
  field_simp
  ring

theorem moveRadius_zero_zero (x : ℝ) : moveRadius r 0 0 x = x := by simp [moveRadius]

theorem moveRadius_self (hα : 0 ≤ α) (hαr : α < r) (hβ : α = 0 → β = 0) :
    moveRadius r α β α = β := by
  rcases hα.eq_or_lt with h | h
  · rw [hβ h.symm, ← h, moveRadius_zero_zero]
  · rw [moveRadius_inner hαr hα le_rfl h, div_self h.ne', one_mul]

/-- The inverse move exchanges the two radii. -/
theorem moveRadius_moveRadius (hα : 0 ≤ α) (hαr : α < r) (hβ : 0 ≤ β) (hβr : β < r)
    (h0 : α = 0 ↔ β = 0) (hx : 0 ≤ x) :
    moveRadius r β α (moveRadius r α β x) = x := by
  rcases hα.eq_or_lt with h | hαp
  · rw [h0.1 h.symm, ← h, moveRadius_zero_zero, moveRadius_zero_zero]
  have hβp : 0 < β := hβ.lt_of_ne' fun h => hαp.ne' (h0.2 h)
  rcases le_total x α with hxα | hαx
  · rw [moveRadius_inner hαr hx hxα hαp, moveRadius_inner hβr (by positivity)
      (mul_le_of_le_one_left hβ ((div_le_one hαp).2 hxα)) hβp]
    field_simp
  · rcases le_total x r with hxr | hrx
    · have hd : 0 ≤ (x - α) / (r - α) := div_nonneg (by linarith) (by linarith)
      have hd1 : (x - α) / (r - α) ≤ 1 := (div_le_one (sub_pos.2 hαr)).2 (by linarith)
      rw [moveRadius_outer hαp hαr hαx hxr, moveRadius_outer hβp hβr
        (le_add_of_nonneg_right (mul_nonneg hd (by linarith))) (by nlinarith)]
      have h1 : r - α ≠ 0 := (sub_pos.2 hαr).ne'
      have h2 : r - β ≠ 0 := (sub_pos.2 hβr).ne'
      field_simp
      ring
    · rw [moveRadius_of_le hαr hrx, moveRadius_of_le hβr hrx]

theorem abs_moveRadius_sub_le (hx : 0 ≤ x) (hα : 0 ≤ α) :
    |moveRadius r α β x - x| ≤ |β - α| * (x / α) := by
  rw [moveRadius, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (le_max_left 0 (min (x / α) ((r - x) / (r - α))))]
  exact mul_le_mul_of_nonneg_left (max_le (div_nonneg hx hα) (min_le_left _ _)) (abs_nonneg _)

theorem abs_moveRadius_sub_le' (hx : 0 ≤ x) (hαr : α < r) :
    |moveRadius r α β x - x| ≤ |β - α| := by
  rw [moveRadius, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (le_max_left 0 (min (x / α) ((r - x) / (r - α))))]
  refine mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one ?_)
  rcases le_or_gt x α with h | h
  · refine (min_le_left _ _).trans ?_
    rcases hx.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact (div_le_one (h0.trans_le h)).2 h
  · exact (min_le_right _ _).trans ((div_le_one (sub_pos.2 hαr)).2 (by linarith))

theorem moveRadius_zero : moveRadius r α β 0 = 0 := by
  have h : min (0 / α) ((r - 0) / (r - α)) ≤ 0 := (min_le_left _ _).trans (by simp)
  rw [moveRadius, max_eq_left h]
  ring

theorem moveRadius_nonneg (hα : 0 ≤ α) (hαr : α < r) (hβ : 0 ≤ β) (hβr : β < r)
    (h0 : α = 0 ↔ β = 0) (hx : 0 ≤ x) : 0 ≤ moveRadius r α β x := by
  rcases hα.eq_or_lt with h | h
  · rw [h0.1 h.symm, ← h, moveRadius_zero_zero]
    exact hx
  rcases le_total x α with hxα | hαx
  · rw [moveRadius_inner hαr hx hxα h]
    positivity
  rcases le_total x r with hxr | hrx
  · rw [moveRadius_outer h hαr hαx hxr]
    exact add_nonneg hβ (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))
  · rw [moveRadius_of_le hαr hrx]
    exact hx

theorem moveRadius_pos (hα : 0 ≤ α) (hαr : α < r) (hβ : 0 ≤ β) (hβr : β < r)
    (h0 : α = 0 ↔ β = 0) (hx : 0 < x) : 0 < moveRadius r α β x :=
  (moveRadius_nonneg hα hαr hβ hβr h0 hx.le).lt_of_ne' fun h => hx.ne' <| by
    rw [← moveRadius_moveRadius hα hαr hβ hβr h0 hx.le, h, moveRadius_zero]

/-- The move is continuous in the radii and the point, wherever the radii stay below `r` and
vanish together. -/
theorem continuousAt_moveRadius {ι : Type*} [TopologicalSpace ι] {a b c : ι → ℝ} {i : ι}
    (ha : ContinuousAt a i) (hb : ContinuousAt b i) (hc : ContinuousAt c i)
    (hpos : ∀ j, 0 ≤ c j) (har : ∀ j, a j < r) (h0 : a i = 0 → b i = 0) :
    ContinuousAt (fun j => moveRadius r (a j) (b j) (c j)) i := by
  by_cases h : a i = 0
  · have e : moveRadius r (a i) (b i) (c i) = c i := by rw [h, h0 h, moveRadius_zero_zero]
    rw [ContinuousAt, e]
    have hd : Filter.Tendsto (fun j => |b j - a j|) (nhds i) (nhds 0) := by
      simpa [h, h0 h] using ((hb.sub ha).abs).tendsto
    have := squeeze_zero_norm (f := fun j => moveRadius r (a j) (b j) (c j) - c j)
      (fun j => by simpa [Real.norm_eq_abs] using abs_moveRadius_sub_le' (β := b j) (hpos j) (har j))
      hd
    simpa using this.add hc.tendsto
  · exact hc.add ((hb.sub ha).mul (continuousAt_const.max ((hc.div ha h).min
      ((continuousAt_const.sub hc).div (continuousAt_const.sub ha)
        (sub_pos.2 (har i)).ne'))))

/-- A function of the direction, continuous away from the origin, with values in `[1 / 2, 1]`. -/
structure RayScale where
  /-- The function. -/
  toFun : ℝ × ℝ → ℝ
  /-- It does not see the distance from the origin. -/
  smul' : ∀ {s : ℝ}, 0 < s → ∀ q, toFun (s • q) = toFun q
  /-- It is continuous away from the origin. -/
  continuousAt' : ∀ {q}, q ≠ 0 → ContinuousAt toFun q
  /-- It is at least one half. -/
  half_le' : ∀ q, 1 / 2 ≤ toFun q
  /-- It is at most one. -/
  le_one' : ∀ q, toFun q ≤ 1

/-- The round circle. -/
def RayScale.round : RayScale where
  toFun _ := 1
  smul' _ _ := rfl
  continuousAt' _ := continuousAt_const
  half_le' _ := by norm_num
  le_one' _ := le_rfl

open Classical in
/-- The diamond: the ratio of the Euclidean norm and the sum of the absolute values. -/
def RayScale.diamond : RayScale where
  toFun q := if q = 0 then 1 else eucl q / taxi q
  smul' {s} hs q := by
    rcases eq_or_ne q 0 with rfl | h
    · simp
    · rw [if_neg (smul_ne_zero hs.ne' h), if_neg h, eucl_smul hs.le, taxi_smul hs.le,
        mul_div_mul_left _ _ hs.ne']
  continuousAt' {q} hq := by
    refine (continuous_eucl.continuousAt.div continuous_taxi.continuousAt
      fun h => hq (taxi_eq_zero h)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hq] with x hx
    exact (if_neg hx).symm
  half_le' q := by
    split_ifs with h
    · norm_num
    have ht : 0 < taxi q := (taxi_nonneg q).lt_of_ne' fun e => h (taxi_eq_zero e)
    rw [le_div_iff₀ ht]
    have h1 : |q.1| ≤ eucl q := Real.abs_le_sqrt (by nlinarith [sq_nonneg q.2])
    have h2 : |q.2| ≤ eucl q := Real.abs_le_sqrt (by nlinarith [sq_nonneg q.1])
    unfold taxi
    linarith
  le_one' q := by
    split_ifs with h
    · exact le_rfl
    exact div_le_one_of_le₀ (eucl_le_taxi q) (taxi_nonneg q)

/-- The radii `a` and `b` of two curves of the given shapes: nonnegative, below `r`, and zero
together. -/
structure RadiiOK (r : ℝ) (a b : ℝ) : Prop where
  /-- The first is not negative. -/
  nonneg_left : 0 ≤ a
  /-- The second is not negative. -/
  nonneg_right : 0 ≤ b
  /-- The first is below `r`. -/
  lt_left : a < r
  /-- The second is below `r`. -/
  lt_right : b < r
  /-- They vanish together. -/
  zero_iff : a = 0 ↔ b = 0

theorem RadiiOK.symm {a b : ℝ} (h : RadiiOK r a b) : RadiiOK r b a :=
  ⟨h.nonneg_right, h.nonneg_left, h.lt_right, h.lt_left, h.zero_iff.symm⟩

variable {a b : ℝ} (κ μ : RayScale)

theorem RadiiOK.scaled (h : RadiiOK r a b) (q : ℝ × ℝ) :
    RadiiOK r (a * κ.toFun q) (b * μ.toFun q) := by
  have hk := κ.half_le' q
  have hm := μ.half_le' q
  refine ⟨mul_nonneg h.nonneg_left (by linarith), mul_nonneg h.nonneg_right (by linarith),
    (mul_le_of_le_one_right h.nonneg_left (κ.le_one' q)).trans_lt h.lt_left,
    (mul_le_of_le_one_right h.nonneg_right (μ.le_one' q)).trans_lt h.lt_right, ?_⟩
  rw [mul_eq_zero_iff_right (by linarith), mul_eq_zero_iff_right (by linarith), h.zero_iff]

/-- The radial move of the plane. -/
def radialMap (r a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (moveRadius r (a * κ.toFun q) (b * μ.toFun q) (eucl q) / eucl q) • q

theorem eucl_zero : eucl (0 : ℝ × ℝ) = 0 := by simp [eucl]

theorem eucl_nonneg (q : ℝ × ℝ) : 0 ≤ eucl q := Real.sqrt_nonneg _

theorem eucl_radialMap (h : RadiiOK r a b) (q : ℝ × ℝ) :
    eucl (radialMap κ μ r a b q) = moveRadius r (a * κ.toFun q) (b * μ.toFun q) (eucl q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [radialMap, eucl_zero, moveRadius_zero]
  · have hs := h.scaled κ μ q
    rw [radialMap, eucl_smul (div_nonneg (moveRadius_nonneg hs.nonneg_left hs.lt_left
      hs.nonneg_right hs.lt_right hs.zero_iff (eucl_nonneg q)) (eucl_nonneg q)),
      div_mul_cancel₀ _ (eucl_pos hq).ne']

theorem radialMap_of_le (h : RadiiOK r a b) {q : ℝ × ℝ} (hq : r ≤ eucl q) :
    radialMap κ μ r a b q = q := by
  have hs := h.scaled κ μ q
  have hr : 0 < eucl q := (h.nonneg_left.trans_lt h.lt_left).trans_le hq
  rw [radialMap, moveRadius_of_le hs.lt_left hq, div_self hr.ne', one_smul]

theorem radialMap_radialMap (h : RadiiOK r a b) (q : ℝ × ℝ) :
    radialMap μ κ r b a (radialMap κ μ r a b q) = q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [radialMap]
  have hs := h.scaled κ μ q
  have hx : 0 < moveRadius r (a * κ.toFun q) (b * μ.toFun q) (eucl q) :=
    moveRadius_pos hs.nonneg_left hs.lt_left hs.nonneg_right hs.lt_right hs.zero_iff (eucl_pos hq)
  have hc : 0 < moveRadius r (a * κ.toFun q) (b * μ.toFun q) (eucl q) / eucl q :=
    div_pos hx (eucl_pos hq)
  show (moveRadius r (b * μ.toFun (radialMap κ μ r a b q)) (a * κ.toFun (radialMap κ μ r a b q))
    (eucl (radialMap κ μ r a b q)) / eucl (radialMap κ μ r a b q)) • radialMap κ μ r a b q = q
  rw [eucl_radialMap κ μ h, radialMap, κ.smul' hc, μ.smul' hc,
    moveRadius_moveRadius hs.nonneg_left hs.lt_left hs.nonneg_right hs.lt_right hs.zero_iff
      (eucl_nonneg q), smul_smul, div_mul_div_cancel₀ hx.ne', div_self (eucl_pos hq).ne', one_smul]

variable {ι : Type*} [TopologicalSpace ι] {A B : ι → ℝ}

theorem continuous_radialMap (hA : Continuous A) (hB : Continuous B)
    (h : ∀ i, RadiiOK r (A i) (B i)) :
    Continuous fun p : ι × (ℝ × ℝ) => radialMap κ μ r (A p.1) (B p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hAp : ContinuousAt (fun y : ι × (ℝ × ℝ) => A y.1) p := (hA.comp continuous_fst).continuousAt
  have hBp : ContinuousAt (fun y : ι × (ℝ × ℝ) => B y.1) p := (hB.comp continuous_fst).continuousAt
  have hE : ContinuousAt (fun y : ι × (ℝ × ℝ) => eucl y.2) p :=
    (continuous_eucl.comp continuous_snd).continuousAt
  by_cases hp : p.2 = 0
  · -- the radius of a moved point tends to zero
    have hrad : Filter.Tendsto (fun y : ι × (ℝ × ℝ) =>
        eucl (radialMap κ μ r (A y.1) (B y.1) y.2)) (nhds p) (nhds 0) := by
      simp only [eucl_radialMap κ μ (h _)]
      have hsum : ∀ y : ι × (ℝ × ℝ),
          |B y.1 * μ.toFun y.2 - A y.1 * κ.toFun y.2| ≤ A y.1 + B y.1 := fun y => by
        have h1 := (h y.1).scaled κ μ y.2
        refine abs_le.2 ⟨?_, ?_⟩ <;>
          nlinarith [h1.nonneg_left, h1.nonneg_right, (h y.1).nonneg_left, (h y.1).nonneg_right,
            κ.le_one' y.2, μ.le_one' y.2]
      have hdiff : Filter.Tendsto (fun y : ι × (ℝ × ℝ) =>
          moveRadius r (A y.1 * κ.toFun y.2) (B y.1 * μ.toFun y.2) (eucl y.2) - eucl y.2)
          (nhds p) (nhds 0) := by
        rcases (h p.1).nonneg_left.eq_or_lt with hz | hz
        · refine squeeze_zero_norm (fun y => ?_) (a := fun y => A y.1 + B y.1) ?_
          · rw [Real.norm_eq_abs]
            exact (abs_moveRadius_sub_le' (eucl_nonneg _) ((h y.1).scaled κ μ y.2).lt_left).trans
              (hsum y)
          · simpa [Pi.add_def, ← hz, (h p.1).zero_iff.1 hz.symm] using (hAp.add hBp).tendsto
        · have hev : ∀ᶠ y in nhds p, A p.1 / 2 < A y.1 :=
            hAp.eventually_const_lt (by linarith)
          refine squeeze_zero_norm'
            (a := fun y => (A y.1 + B y.1) * (eucl y.2 / (A p.1 / 4))) ?_ ?_
          · filter_upwards [hev] with y hy
            rw [Real.norm_eq_abs]
            refine (abs_moveRadius_sub_le (eucl_nonneg _)
              ((h y.1).scaled κ μ y.2).nonneg_left).trans ?_
            refine mul_le_mul (hsum y) (div_le_div_of_nonneg_left (eucl_nonneg _) (by linarith)
              ?_) (div_nonneg (eucl_nonneg _) ((h y.1).scaled κ μ y.2).nonneg_left)
              (add_nonneg (h y.1).nonneg_left (h y.1).nonneg_right)
            nlinarith [κ.half_le' y.2]
          · simpa [Pi.add_def, Pi.mul_def, hp, eucl_zero] using ((hAp.add hBp).mul (hE.div_const (A p.1 / 4))).tendsto
      simpa [hp, eucl_zero] using hdiff.add hE.tendsto
    rw [ContinuousAt, show radialMap κ μ r (A p.1) (B p.1) p.2 = 0 by rw [hp]; simp [radialMap]]
    refine squeeze_zero_norm (fun y => ?_) hrad
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  · refine ContinuousAt.smul (ContinuousAt.div ?_ hE (eucl_pos hp).ne') continuousAt_snd
    refine continuousAt_moveRadius (hAp.mul ((κ.continuousAt' hp).comp continuousAt_snd))
      (hBp.mul ((μ.continuousAt' hp).comp continuousAt_snd)) hE (fun y => eucl_nonneg _)
      (fun y => ((h y.1).scaled κ μ y.2).lt_left) fun e => ?_
    exact ((h p.1).scaled κ μ p.2).zero_iff.1 e

/-- The radial move as a homeomorphism. -/
def radialMove (h : RadiiOK r a b) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := radialMap κ μ r a b
  invFun := radialMap μ κ r b a
  left_inv := radialMap_radialMap κ μ h
  right_inv := radialMap_radialMap μ κ h.symm
  continuous_toFun := (continuous_radialMap κ μ (ι := Unit) continuous_const continuous_const
    fun _ => h).comp (Continuous.prodMk_right ())
  continuous_invFun := (continuous_radialMap μ κ (ι := Unit) continuous_const continuous_const
    fun _ => h.symm).comp (Continuous.prodMk_right ())

theorem eucl_radialMove (h : RadiiOK r a b) (q : ℝ × ℝ) :
    eucl (radialMove κ μ h q) = moveRadius r (a * κ.toFun q) (b * μ.toFun q) (eucl q) :=
  eucl_radialMap κ μ h q

theorem continuous_radialMove (hA : Continuous A) (hB : Continuous B)
    (h : ∀ i, RadiiOK r (A i) (B i)) :
    Continuous fun p : ι × (ℝ × ℝ) => radialMove κ μ (h p.1) p.2 :=
  continuous_radialMap κ μ hA hB h

theorem radialMove_of_le (h : RadiiOK r a b) {q : ℝ × ℝ} (hq : r ≤ eucl q) :
    radialMove κ μ h q = q :=
  radialMap_of_le κ μ h hq

/-- The move carries the curve of radius `a` onto the curve of radius `b`. -/
theorem radialMove_symm_mem_iff (h : RadiiOK r a b) (p : ℝ × ℝ) :
    eucl ((radialMove κ μ h).symm p) = a * κ.toFun ((radialMove κ μ h).symm p) ↔
      eucl p = b * μ.toFun p := by
  show eucl (radialMap μ κ r b a p) = a * κ.toFun (radialMap μ κ r b a p) ↔ _
  rcases eq_or_ne p 0 with rfl | hp
  · have hk := (lt_of_lt_of_le one_half_pos (κ.half_le' 0)).ne'
    have hm := (lt_of_lt_of_le one_half_pos (μ.half_le' 0)).ne'
    simp [radialMap, eucl_zero, eq_comm (a := (0 : ℝ)), mul_eq_zero, h.zero_iff, hk, hm]
  have hs := (h.scaled κ μ p).symm
  have hc : 0 < moveRadius r (b * μ.toFun p) (a * κ.toFun p) (eucl p) / eucl p :=
    div_pos (moveRadius_pos hs.nonneg_left hs.lt_left hs.nonneg_right hs.lt_right hs.zero_iff
      (eucl_pos hp)) (eucl_pos hp)
  rw [eucl_radialMap μ κ h.symm, radialMap, κ.smul' hc]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← moveRadius_moveRadius hs.nonneg_left hs.lt_left hs.nonneg_right hs.lt_right hs.zero_iff
      (eucl_nonneg p), e]
    exact moveRadius_self hs.nonneg_right hs.lt_right hs.zero_iff.2
  · rw [e, moveRadius_self hs.nonneg_left hs.lt_left hs.zero_iff.1]

end FloerLinks.MorseFlat

end

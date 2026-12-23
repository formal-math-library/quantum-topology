/-
Lemmas only: the slope of the smoothed indicator of a sector.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Weights
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The slope of a sector

The smoothed indicator of an acute sector at a vertex does not decrease along a vector that
nowhere points along the direction of the sector, and decreases strictly along the direction
where it is neither zero nor one.

## Main results

* `FloerLinks.Lattice.hasDerivAt_sectorFun`: the slope along a line.
* `FloerLinks.Lattice.sectorFun_le_sectorFun_add`: growth against the direction.
* `FloerLinks.Lattice.fderiv_sectorFun_pos`: strict growth against the direction.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The step rises strictly within its width. -/
theorem deriv_step_pos {t : ℝ} (h₁ : -1 / 4 < t) (h₂ : t < 1 / 4) : 0 < deriv step t := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * t + 1 / 2 := ⟨_, rfl⟩
  have h3 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hp := expNegInvGlue.pos_of_pos (show (0 : ℝ) < x by linarith)
  have hq := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 - x by linarith)
  have hd : HasDerivAt Real.smoothTransition _ x :=
    (hg x).div ((hg x).add h3) (Real.smoothTransition.pos_denom x).ne'
  have hs : HasDerivAt step _ t :=
    (hx ▸ hd).comp t (((hasDerivAt_id t).const_mul 2).add_const (1 / 2))
  rw [hs.deriv]
  subst hx
  refine mul_pos (div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom _) 2)) (by norm_num)
  have e₁ : 0 < (2 * t + 1 / 2)⁻¹ ^ 2 * expNegInvGlue (2 * t + 1 / 2) * expNegInvGlue
    (1 - (2 * t + 1 / 2)) :=
    mul_pos (mul_pos (pow_pos (inv_pos.2 (by linarith)) 2) hp) hq
  have e₂ : 0 ≤ (1 - (2 * t + 1 / 2))⁻¹ ^ 2 * expNegInvGlue (1 - (2 * t + 1 / 2)) * expNegInvGlue
    (2 * t + 1 / 2) := by positivity
  show 0 < _ * (expNegInvGlue (2 * t + 1 / 2) + expNegInvGlue (1 - (2 * t + 1 / 2))) -
    expNegInvGlue (2 * t + 1 / 2) * (_ + _)
  nlinarith

/-- The sign of a side. -/
def sideSgn (up : Bool) : ℝ := if up then 1 else -1

/-- The square of a sign of a side is one. -/
theorem sideSgn_mul_self (up : Bool) : sideSgn up * sideSgn up = 1 := by
  cases up <;> norm_num [sideSgn]

/-- A side weight is the step of the coordinate towards that side. -/
theorem sideWeight_eq_step (up : Bool) (t : ℝ) : sideWeight up t = step (sideSgn up * t) := by
  cases up <;> simp [sideWeight, sideSgn, step_neg]

/-- The slope of a side weight. -/
theorem hasDerivAt_sideWeight (up : Bool) (t : ℝ) :
    HasDerivAt (sideWeight up) (sideSgn up * deriv step t) t := by
  have h := ((contDiff_step.differentiable (by simp)) t).hasDerivAt
  cases up
  · show HasDerivAt (fun t => 1 - step t) _ t
    simpa [sideSgn] using h.const_sub 1
  · show HasDerivAt (fun t => step t) _ t
    simpa [sideSgn] using h

/-- Coordinates along a line. -/
theorem pointCoord_add_smul (q : Plane) (p e : ℝ × ℝ × ℝ) (t : ℝ) :
    pointCoord q (p + t • e) = pointCoord q p + t * pointCoord q e := by
  cases q <;> rfl

variable (sheets : Set Square) (v : Vertex) (o : Octant)

/-- The octants of a sector. -/
def sector : Finset Octant :=
  open Classical in univ.filter fun o' => SameSector sheets v o o'

/-- The smoothed indicator of a sector at its vertex. -/
def sectorFun (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ o' ∈ sector sheets v o, octantWeight v o' p

/-- The weights of an octant on the axes other than one. -/
def crossWeight (q : Plane) (o' : Octant) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∏ r ∈ planes.erase q, sideWeight (o'.side r) (pointCoord r p - normalCoord r v)

/-- The weight of the exposed faces of a sector on one axis. -/
def exposedWeight (q : Plane) (p : ℝ × ℝ × ℝ) : ℝ :=
  open Classical in
  ∑ o' ∈ (sector sheets v o).filter (fun o' => IsExposed sheets v o' q), crossWeight v q o' p

variable {sheets v o}

/-- Membership in a sector. -/
theorem mem_sector {o' : Octant} : o' ∈ sector sheets v o ↔ SameSector sheets v o o' := by
  simp [sector]

/-- Weights on the other axes are not negative. -/
theorem crossWeight_nonneg (q : Plane) (o' : Octant) (p : ℝ × ℝ × ℝ) :
    0 ≤ crossWeight v q o' p :=
  prod_nonneg fun _ _ => sideWeight_nonneg _ _

/-- Exposed weights are not negative. -/
theorem exposedWeight_nonneg (q : Plane) (p : ℝ × ℝ × ℝ) : 0 ≤ exposedWeight sheets v o q p :=
  sum_nonneg fun _ _ => crossWeight_nonneg _ _ _

/-- Sector functions are smooth. -/
theorem contDiff_sectorFun : ContDiff ℝ ∞ (sectorFun sheets v o) :=
  ContDiff.sum fun o' _ => contDiff_octantWeight v o'

/-- A sector function is not negative. -/
theorem sectorFun_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ sectorFun sheets v o p :=
  sum_nonneg fun _ _ => octantWeight_nonneg _ _ _

/-- A sector function is at most one. -/
theorem sectorFun_le_one (p : ℝ × ℝ × ℝ) : sectorFun sheets v o p ≤ 1 :=
  (sum_le_univ_sum_of_nonneg fun o' => octantWeight_nonneg v o' p).trans_eq (sum_octantWeight v p)

/-- A sum of signed weights over a sector reduces to the exposed faces. -/
theorem sum_sideSgn_crossWeight {d : Plane → ℤ} (hd : IsDirection sheets v o d) (q : Plane)
    (p : ℝ × ℝ × ℝ) :
    ∑ o' ∈ sector sheets v o, sideSgn (o'.side q) * crossWeight v q o' p =
      -(d q : ℝ) * exposedWeight sheets v o q p := by
  classical
  rw [exposedWeight, mul_sum, ← sum_filter_add_sum_filter_not (sector sheets v o)
    (fun o' => IsExposed sheets v o' q)]
  have h0 : ∑ o' ∈ (sector sheets v o).filter (fun o' => ¬IsExposed sheets v o' q),
      sideSgn (o'.side q) * crossWeight v q o' p = 0 := by
    refine sum_involution (fun o' _ => o'.flip q) (fun o' _ => ?_) (fun o' _ _ => ?_)
      (fun o' ho => ?_) fun o' _ => Octant.flip_flip o' q
    · have : crossWeight v q (o'.flip q) p = crossWeight v q o' p :=
        prod_congr rfl fun r hr => by rw [Octant.side_flip_of_ne _ (ne_of_mem_erase hr)]
      rw [this, Octant.side_flip_self]
      cases o'.side q <;> simp [sideSgn]
    · intro e
      simpa using congrArg (fun a : Octant => a.side q) e
    · simp only [mem_filter, mem_sector] at ho ⊢
      exact ⟨ho.1.trans (SameSector.flip ho.2), fun he => ho.2 (isExposed_flip_iff.1 he)⟩
  rw [h0, add_zero]
  refine sum_congr rfl fun o' ho => ?_
  simp only [mem_filter, mem_sector] at ho
  rw [hd.2 o' q ho.1 ho.2]
  cases o'.side q <;> simp [sideSgn]

/-- **The slope of a sector along a line.** -/
theorem hasDerivAt_sectorFun {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (p e : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => sectorFun sheets v o (p + t • e))
      (-∑ q ∈ planes, pointCoord q e * d q *
        (deriv step (pointCoord q (p + t • e) - normalCoord q v) *
          exposedWeight sheets v o q (p + t • e))) t := by
  have h1 : ∀ (o' : Octant), HasDerivAt (fun t : ℝ => octantWeight v o' (p + t • e))
      (∑ q ∈ planes, crossWeight v q o' (p + t • e) *
        (sideSgn (o'.side q) * deriv step (pointCoord q (p + t • e) - normalCoord q v) *
          pointCoord q e)) t := fun o' => by
    have hl : ∀ q ∈ planes, HasDerivAt
        (fun t : ℝ => sideWeight (o'.side q) (pointCoord q (p + t • e) - normalCoord q v))
        (sideSgn (o'.side q) * deriv step (pointCoord q (p + t • e) - normalCoord q v) *
          pointCoord q e) t := fun q _ =>
      (hasDerivAt_sideWeight _ _).comp t (((((hasDerivAt_id' t).mul_const (pointCoord q e))
        |>.const_add (pointCoord q p)).sub_const (normalCoord q v : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by simp [pointCoord_add_smul]) |>.congr_deriv
          (one_mul _))
    simpa [octantWeight, crossWeight, smul_eq_mul] using HasDerivAt.fun_finsetProd hl
  refine ((HasDerivAt.fun_sum fun o' _ => h1 o').congr_deriv ?_)
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [show -(pointCoord q e * d q * (deriv step (pointCoord q (p + t • e) - normalCoord q v) *
      exposedWeight sheets v o q (p + t • e))) =
    pointCoord q e * deriv step (pointCoord q (p + t • e) - normalCoord q v) *
      (-(d q : ℝ) * exposedWeight sheets v o q (p + t • e)) by ring,
    ← sum_sideSgn_crossWeight hd q, mul_sum]
  exact sum_congr rfl fun o' _ => by ring

/-- **Growth against the direction.** -/
theorem sectorFun_le_sectorFun_add {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (p : ℝ × ℝ × ℝ) {e : ℝ × ℝ × ℝ} (he : ∀ q, pointCoord q e * d q ≤ 0) {s t : ℝ}
    (hst : s ≤ t) : sectorFun sheets v o (p + s • e) ≤ sectorFun sheets v o (p + t • e) :=
  monotone_of_hasDerivAt_nonneg (fun u => hasDerivAt_sectorFun hd p e u)
    (fun _ => neg_nonneg.2 (sum_nonpos fun q _ => mul_nonpos_of_nonpos_of_nonneg (he q)
      (mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg q _)))) hst

/-- A direction as a vector. -/
def directionVec (d : Plane → ℤ) : ℝ × ℝ × ℝ := (d .yz, d .xz, d .xy)

/-- The coordinates of a direction. -/
theorem pointCoord_directionVec (d : Plane → ℤ) (q : Plane) :
    pointCoord q (directionVec d) = d q := by
  cases q <;> rfl

/-- Where a sector function is strictly between zero and one a weighted step leaves the sector. -/
theorem exists_weighted_exit {p : ℝ × ℝ × ℝ} (h₀ : 0 < sectorFun sheets v o p)
    (h₁ : sectorFun sheets v o p < 1) :
    ∃ a q, SameSector sheets v o a ∧ IsExposed sheets v a q ∧
      0 < octantWeight v a p ∧ 0 < octantWeight v (a.flip q) p := by
  classical
  obtain ⟨a, ha, hwa⟩ := exists_ne_zero_of_sum_ne_zero h₀.ne'
  obtain ⟨b, hb, hwb⟩ : ∃ b, b ∉ sector sheets v o ∧ octantWeight v b p ≠ 0 := by
    by_contra! hn
    refine h₁.ne ?_
    rw [← sum_octantWeight v p, sectorFun]
    exact sum_subset (subset_univ _) fun b _ hb => hn b hb
  set S : Octant → Prop := fun c => ∀ r, sideWeight (c.side r)
    (pointCoord r p - normalCoord r v) ≠ 0 with hS
  have pos : ∀ {c}, S c → 0 < octantWeight v c p := fun hc =>
    prod_pos fun r _ => (sideWeight_nonneg _ _).lt_of_ne' (hc r)
  have step' : ∀ c q, S c → S (c.flip q) → SameSector sheets v o c →
      ¬SameSector sheets v o (c.flip q) → ∃ a q, SameSector sheets v o a ∧
        IsExposed sheets v a q ∧ 0 < octantWeight v a p ∧ 0 < octantWeight v (a.flip q) p :=
    fun c q hc hc' hs hs' =>
      ⟨c, q, hs, by_contra fun he => hs' (hs.trans (SameSector.flip he)), pos hc, pos hc'⟩
  have key : ∀ c c', S c → S c' → SameSector sheets v o c → ¬SameSector sheets v o c' →
      ∀ q, (∀ r, r ≠ q → c.side r = c'.side r) → ∃ a q, SameSector sheets v o a ∧
        IsExposed sheets v a q ∧ 0 < octantWeight v a p ∧ 0 < octantWeight v (a.flip q) p := by
    intro c c' hc hc' hs hs' q hq
    by_cases e : c.side q = c'.side q
    · exact absurd (Octant.ext_side (fun r => (eq_or_ne r q).elim (fun h => h ▸ e) (hq r)) ▸ hs) hs'
    · have : c' = c.flip q := Octant.ext_side fun r => by
        rcases eq_or_ne r q with rfl | hr
        · rw [Octant.side_flip_self]
          exact Bool.eq_not.2 (Ne.symm e)
        · rw [Octant.side_flip_of_ne _ hr, hq r hr]
      subst this
      exact step' c q hc hc' hs hs'
  have hSa : S a := fun r => prod_ne_zero_iff.1 hwa r (mem_planes r)
  have hSb : S b := fun r => prod_ne_zero_iff.1 hwb r (mem_planes r)
  have hb' : ¬SameSector sheets v o b := fun h => hb (mem_sector.2 h)
  have hsa := mem_sector.1 ha
  let c₁ : Octant := (b.1, a.2.1, a.2.2)
  let c₂ : Octant := (b.1, b.2.1, a.2.2)
  have hS₁ : S c₁ := fun r => by cases r; exacts [hSa .xy, hSa .xz, hSb .yz]
  have hS₂ : S c₂ := fun r => by cases r; exacts [hSa .xy, hSb .xz, hSb .yz]
  by_cases h₁' : SameSector sheets v o c₁
  swap
  · exact key a c₁ hSa hS₁ hsa h₁' .yz fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  by_cases h₂' : SameSector sheets v o c₂
  swap
  · exact key c₁ c₂ hS₁ hS₂ h₁' h₂' .xz fun r hr => by
      cases r <;> first | rfl | exact absurd rfl hr
  exact key c₂ b hS₂ hSb h₂' hb' .xy fun r hr => by cases r <;> first | rfl | exact absurd rfl hr

/-- **Strict growth against the direction.** -/
theorem fderiv_sectorFun_pos {d : Plane → ℤ} (hd : IsDirection sheets v o d) {p e : ℝ × ℝ × ℝ}
    (h₀ : 0 < sectorFun sheets v o p) (h₁ : sectorFun sheets v o p < 1)
    (hW : ∀ q, d q ≠ 0 → pointCoord q e * d q < 0) :
    0 < fderiv ℝ (sectorFun sheets v o) p e := by
  classical
  have hf : HasFDerivAt (sectorFun sheets v o) (fderiv ℝ (sectorFun sheets v o) p)
      ((fun t : ℝ => p + t • e) 0) := by
    simpa using (contDiff_sectorFun.differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  have h2 : HasDerivAt (fun t : ℝ => sectorFun sheets v o (p + t • e))
      (fderiv ℝ (sectorFun sheets v o) p e) 0 :=
    hf.comp_hasDerivAt (f := fun t : ℝ => p + t • e) (0 : ℝ) hl
  rw [h2.unique (hasDerivAt_sectorFun hd p e 0), zero_smul, add_zero, ← sum_neg_distrib]
  obtain ⟨a, q, hs, he, hw, hw'⟩ := exists_weighted_exit h₀ h₁
  have hle : ∀ r, 0 ≤ -(pointCoord r e * d r) := fun r => neg_nonneg.2 <| by
    rcases eq_or_ne (d r) 0 with h | h
    · simp [h]
    · exact (hW r h).le
  refine sum_pos' (fun r _ => by
    rw [← neg_mul]
    exact mul_nonneg (hle r) (mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg r p)))
    ⟨q, mem_planes q, ?_⟩
  rw [← neg_mul]
  refine mul_pos (neg_pos.2 (hW q ?_)) (mul_pos ?_ ?_)
  · rw [hd.2 a q hs he]
    cases a.side q <;> simp
  · set x := pointCoord q p - (normalCoord q v : ℝ)
    have hx : ∀ c : Octant, 0 < octantWeight v c p → sideWeight (c.side q) x ≠ 0 := fun c hc =>
      prod_ne_zero_iff.1 hc.ne' q (mem_planes q)
    have hxa := hx a hw
    have hxb := hx _ hw'
    rw [Octant.side_flip_self] at hxb
    have both : step x ≠ 0 ∧ 1 - step x ≠ 0 := by
      cases hc : a.side q <;> simp [sideWeight, hc] at hxa hxb <;> exact ⟨by assumption, by
        assumption⟩
    refine deriv_step_pos (lt_of_not_ge fun h => both.1 (step_of_le h))
      (lt_of_not_ge fun h => both.2 (by rw [step_of_ge h, sub_self]))
  · exact sum_pos' (fun _ _ => crossWeight_nonneg _ _ _) ⟨a, mem_filter.2 ⟨mem_sector.2 hs, he⟩,
      prod_pos fun r _ => (sideWeight_nonneg _ _).lt_of_ne'
        (prod_ne_zero_iff.1 hw.ne' r (mem_planes r))⟩

/-- **Strict decrease along the direction.** -/
theorem fderiv_sectorFun_neg {d : Plane → ℤ} (hd : IsDirection sheets v o d) {p : ℝ × ℝ × ℝ}
    (h₀ : 0 < sectorFun sheets v o p) (h₁ : sectorFun sheets v o p < 1) :
    fderiv ℝ (sectorFun sheets v o) p (directionVec d) < 0 := by
  have h := fderiv_sectorFun_pos hd h₀ h₁ (e := -directionVec d) fun q hq => by
    have : pointCoord q (-directionVec d) = -(d q : ℝ) := by
      rw [← pointCoord_directionVec]; cases q <;> rfl
    rw [this, neg_mul, neg_lt_zero, mul_self_pos]
    exact_mod_cast hq
  rw [map_neg, neg_pos] at h
  exact h

end FloerLinks.Lattice

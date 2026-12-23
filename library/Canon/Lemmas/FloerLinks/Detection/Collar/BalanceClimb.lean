/-
Lemmas only: where almost all weighted faces have one sign their balance can be moved back.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Field
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Flux
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.MixedTangent
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlanarSector
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare

/-!
# Climbing the balance near one end

On the level `15 / 16` of a sector let the faces of sign `a` have a very small part of the share
of all faces.  Each of their weights then has a factor close to the end of its step, where the
step grows much faster than in proportion.  So a vector that moves just the coordinates close to
the ends of the steps towards the planes, corrected along the direction of the sector to keep to
the level, raises `a` times the balance at a rate in proportion to that part.  The bounds are the
same for all sheets.

## Main results

* `FloerLinks.Lattice.deriv_step_eq`: the slope of the step.
* `FloerLinks.Lattice.le_faceShare_of_mem_level`: the share of all faces on the level.
* `FloerLinks.Lattice.exists_balanceClimb`: the climb.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-! ### The step near its ends -/

/-- **The slope of the step.** -/
theorem deriv_step_eq (t : ℝ) :
    deriv step t = 2 * step t * (1 - step t) *
      (1 / (2 * t + 1 / 2) ^ 2 + 1 / (1 / 2 - 2 * t) ^ 2) := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * t + 1 / 2 := ⟨_, rfl⟩
  have h3 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hden := (Real.smoothTransition.pos_denom x).ne'
  have hd : HasDerivAt Real.smoothTransition _ x := (hg x).div ((hg x).add h3) hden
  have hs : HasDerivAt step _ t :=
    (hx ▸ hd).comp t (((hasDerivAt_id t).const_mul 2).add_const (1 / 2))
  have e : (1 : ℝ) / 2 - 2 * t = 1 - (2 * t + 1 / 2) := by ring
  rw [hs.deriv, step, Real.smoothTransition, e]
  subst hx
  have key : ∀ X Y r s : ℝ, X + Y ≠ 0 →
      (r * X * (X + Y) - X * (r * X + s * Y * -1)) / (X + Y) ^ 2 * (2 * 1) =
        2 * (X / (X + Y)) * (1 - X / (X + Y)) * (r + s) := fun X Y r s h => by
    field_simp
    ring
  rw [key _ _ _ _ hden, inv_pow, inv_pow, one_div ((2 * t + 1 / 2) ^ 2),
    one_div ((1 - (2 * t + 1 / 2)) ^ 2)]

/-- The slope of the step is even. -/
theorem deriv_step_neg (t : ℝ) : deriv step (-t) = deriv step t := by
  have h := ((contDiff_step.differentiable (by simp)) t).hasDerivAt.const_sub 1
  have h' := ((contDiff_step.differentiable (by simp)) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have e : step ∘ Neg.neg = fun s => 1 - step s := funext fun s => step_neg s
  rw [e] at h'
  linarith [h.unique h']

/-- The step grows much faster than in proportion near its lower end. -/
theorem step_div_sq_le_deriv_step {t : ℝ} (h₁ : -1 / 4 < t) (h₂ : t ≤ 0) :
    step t / (2 * t + 1 / 2) ^ 2 ≤ deriv step t := by
  rw [deriv_step_eq]
  have hx : (0 : ℝ) < 2 * t + 1 / 2 := by linarith
  have hy : (0 : ℝ) < 1 / 2 - 2 * t := by linarith
  have hs : step t ≤ 1 / 2 := by
    have h0 := step_neg 0
    rw [neg_zero] at h0
    linarith [monotone_step h₂]
  rw [← mul_one_div]
  refine mul_le_mul ?_ (le_add_of_nonneg_right (by positivity)) (by positivity) ?_
  · nlinarith [step_nonneg t]
  · nlinarith [step_nonneg t]

/-- Away from both ends the step grows at most in proportion. -/
theorem deriv_step_le_step {x₀ t : ℝ} (hx₀ : 0 < x₀) (h : |t| ≤ 1 / 4 - x₀ / 2) :
    deriv step t ≤ 4 / x₀ ^ 2 * step t := by
  obtain ⟨hl, hr⟩ := abs_le.1 h
  rw [deriv_step_eq]
  have h1 : 1 / (2 * t + 1 / 2) ^ 2 ≤ 1 / x₀ ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx₀.le (by linarith) 2)
  have h2 : 1 / (1 / 2 - 2 * t) ^ 2 ≤ 1 / x₀ ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx₀.le (by linarith) 2)
  calc 2 * step t * (1 - step t) * (1 / (2 * t + 1 / 2) ^ 2 + 1 / (1 / 2 - 2 * t) ^ 2)
      ≤ 2 * step t * 1 * (1 / x₀ ^ 2 + 1 / x₀ ^ 2) := by
        refine mul_le_mul ?_ (add_le_add h1 h2) (by positivity) (by
          linarith [step_nonneg t])
        exact mul_le_mul_of_nonneg_left (by linarith [step_nonneg t])
          (by linarith [step_nonneg t])
    _ = 4 / x₀ ^ 2 * step t := by ring

/-- The constant bounding the slope of the step. -/
def slopeBound : ℝ := 480 * Real.exp 2

/-- Close to both ends the slope of the step is very small. -/
theorem deriv_step_le_cube {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (h₂ : x₀ ≤ 1 / 2)
    (h : 1 / 4 - x₀ / 2 ≤ |t|) : deriv step t ≤ slopeBound * x₀ ^ 3 := by
  have hC : 0 ≤ slopeBound * x₀ ^ 3 := by unfold slopeBound; positivity
  rcases le_or_gt (1 / 4) |t| with ht | ht
  · rwa [deriv_step_eq_zero ht]
  suffices key : ∀ s, -1 / 4 < s → s ≤ x₀ / 2 - 1 / 4 → deriv step s ≤ slopeBound * x₀ ^ 3 by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h ht
      rw [← deriv_step_neg]
      exact key _ (by linarith) (by linarith)
    · rw [abs_of_nonpos h0] at h ht
      exact key _ (by linarith) (by linarith)
  intro s hs₁ hs₂
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * s + 1 / 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by linarith
  have hxle : x ≤ x₀ := by linarith
  have hglue : ∀ y : ℝ, 0 < y → expNegInvGlue y = Real.exp (-y⁻¹) := fun y hy => by
    simp [expNegInvGlue, not_le.2 hy]
  -- the step is below any power of the distance from its end
  have hstep : step s ≤ 120 * x ^ 5 * Real.exp 2 := by
    have hp := Real.pow_div_factorial_le_exp (x := x⁻¹) (inv_nonneg.2 hx0.le) 5
    have hg : expNegInvGlue x ≤ 120 * x ^ 5 := by
      rw [hglue x hx0, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), mul_inv,
        ← inv_pow]
      refine le_trans (le_of_eq ?_) hp
      norm_num [Nat.factorial]
      ring
    have hden : Real.exp (-2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
      rw [hglue (1 - x) (by linarith)]
      have : Real.exp (-2) ≤ Real.exp (-(1 - x)⁻¹) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      linarith [expNegInvGlue.nonneg x]
    rw [step, ← hx, Real.smoothTransition, div_le_iff₀ ((Real.exp_pos _).trans_le hden)]
    refine hg.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hden (by positivity)))
    rw [mul_assoc, ← Real.exp_add]
    norm_num
  rw [deriv_step_eq, ← hx]
  have h3 : x ^ 3 ≤ x₀ ^ 3 := pow_le_pow_left₀ hx0.le hxle 3
  have h1 : 1 / (1 / 2 - 2 * s) ^ 2 ≤ 1 / x ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le (by linarith) 2)
  calc 2 * step s * (1 - step s) * (1 / x ^ 2 + 1 / (1 / 2 - 2 * s) ^ 2)
      ≤ 2 * step s * 1 * (1 / x ^ 2 + 1 / x ^ 2) := by
        refine mul_le_mul ?_ (add_le_add le_rfl h1) (by positivity) (by linarith [step_nonneg s])
        exact mul_le_mul_of_nonneg_left (by linarith [step_nonneg s]) (by linarith [step_nonneg s])
    _ ≤ 2 * (120 * x ^ 5 * Real.exp 2) * 1 * (1 / x ^ 2 + 1 / x ^ 2) := by gcongr
    _ = slopeBound * x ^ 3 := by
        unfold slopeBound
        field_simp
        ring
    _ ≤ slopeBound * x₀ ^ 3 := mul_le_mul_of_nonneg_left h3 (by unfold slopeBound; positivity)

/-- The slope of the step is bounded. -/
theorem deriv_step_le_slopeBound (t : ℝ) : deriv step t ≤ slopeBound / 8 := by
  refine (deriv_step_le_cube (x₀ := 1 / 2) (by norm_num) le_rfl (by norm_num)).trans_eq ?_
  ring

/-! ### Bounds on the level -/

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o : Octant}
  {p : ℝ × ℝ × ℝ} {d : Plane → ℤ}

/-- Between an octant of a sector and one off it a step with their sides leaves the sector. -/
theorem exists_exposed_between {a b : Octant} (ha : SameSector sheets v o a)
    (hb : ¬SameSector sheets v o b) : ∃ c q, SameSector sheets v o c ∧ IsExposed sheets v c q ∧
      ∀ r, (c.side r = a.side r ∨ c.side r = b.side r) ∧
        ((c.flip q).side r = a.side r ∨ (c.flip q).side r = b.side r) := by
  have key : ∀ c c' q, SameSector sheets v o c → ¬SameSector sheets v o c' →
      (∀ r, r ≠ q → c.side r = c'.side r) →
      (∀ r, c.side r = a.side r ∨ c.side r = b.side r) →
      (∀ r, c'.side r = a.side r ∨ c'.side r = b.side r) →
      ∃ c q, SameSector sheets v o c ∧ IsExposed sheets v c q ∧
        ∀ r, (c.side r = a.side r ∨ c.side r = b.side r) ∧
          ((c.flip q).side r = a.side r ∨ (c.flip q).side r = b.side r) := by
    intro c c' q hc hc' hq h h'
    have hne : c.side q ≠ c'.side q := fun e => hc' (Octant.ext_side (fun r =>
      (eq_or_ne r q).elim (fun hr => hr ▸ e) (hq r)) ▸ hc)
    obtain rfl : c' = c.flip q := Octant.ext_side fun r => by
      rcases eq_or_ne r q with rfl | hr
      · rw [Octant.side_flip_self]
        exact Bool.eq_not.2 hne.symm
      · rw [Octant.side_flip_of_ne _ hr, hq r hr]
    exact ⟨c, q, hc, by_contra fun he => hc' (hc.trans (SameSector.flip he)),
      fun r => ⟨h r, h' r⟩⟩
  by_cases h₁ : SameSector sheets v o (b.1, a.2.1, a.2.2)
  swap
  · exact key a _ .yz ha h₁ (fun r hr => by cases r <;> first | rfl | exact absurd rfl hr)
      (fun r => .inl rfl) fun r => by cases r <;> simp [Octant.side]
  by_cases h₂ : SameSector sheets v o (b.1, b.2.1, a.2.2)
  swap
  · exact key _ _ .xz h₁ h₂ (fun r hr => by cases r <;> first | rfl | exact absurd rfl hr)
      (fun r => by cases r <;> simp [Octant.side]) fun r => by cases r <;> simp [Octant.side]
  exact key _ b .xy h₂ hb (fun r hr => by cases r <;> first | rfl | exact absurd rfl hr)
    (fun r => by cases r <;> simp [Octant.side]) fun r => .inr rfl

/-- On the level a face is heavily weighted on both sides. -/
theorem exists_heavy_exit (hF : sectorFun sheets v o p = 15 / 16) :
    ∃ c q, SameSector sheets v o c ∧ IsExposed sheets v c q ∧ ∀ r,
      1 / 128 ≤ sideWeight (c.side r) (pointCoord r p - normalCoord r v) ∧
      1 / 128 ≤ sideWeight ((c.flip q).side r) (pointCoord r p - normalCoord r v) := by
  classical
  have hw : ∀ b r, octantWeight v b p ≤
      sideWeight (b.side r) (pointCoord r p - normalCoord r v) := fun b r => by
    rw [octantWeight, ← mul_prod_erase planes _ (mem_planes r)]
    exact mul_le_of_le_one_right (sideWeight_nonneg _ _)
      (prod_le_one (fun _ _ => sideWeight_nonneg _ _) fun _ _ => sideWeight_le_one _ _)
  obtain ⟨a, ha, hwa⟩ : ∃ a ∈ sector sheets v o, 1 / 128 ≤ octantWeight v a p := by
    by_contra! h
    have : sectorFun sheets v o p ≤ 8 * (1 / 128) := by
      refine (sum_le_card_nsmul _ _ (1 / 128) fun a ha => (h a ha).le).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_univ _).trans_eq (by simp)) (by norm_num)
    linarith
  obtain ⟨b, hb, hwb⟩ : ∃ b ∈ (sector sheets v o)ᶜ, 1 / 128 ≤ octantWeight v b p := by
    by_contra! h
    have hs := sum_octantWeight v p
    rw [← sum_add_sum_compl (sector sheets v o), ← sectorFun, hF] at hs
    have hne : ((sector sheets v o)ᶜ).Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at hs
      norm_num at hs
    have : ∑ b ∈ (sector sheets v o)ᶜ, octantWeight v b p < 8 * (1 / 128) := by
      refine (sum_lt_sum_of_nonempty hne h).trans_le ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_univ _).trans_eq (by simp)) (by norm_num)
    linarith
  obtain ⟨c, q, hc, he, hsides⟩ := exists_exposed_between (b := b) (mem_sector.1 ha)
    fun h => by simp [mem_sector, h] at hb
  refine ⟨c, q, hc, he, fun r => ⟨?_, ?_⟩⟩
  · rcases (hsides r).1 with e | e <;> rw [e]
    exacts [hwa.trans (hw a r), hwb.trans (hw b r)]
  · rcases (hsides r).2 with e | e <;> rw [e]
    exacts [hwa.trans (hw a r), hwb.trans (hw b r)]

/-- **The share of all faces on the level.** -/
theorem le_faceShare_of_mem_level (hF : sectorFun sheets v o p = 15 / 16) :
    (1 / 128 : ℝ) ^ 4 ≤ faceShare sheets v o p := by
  obtain ⟨c, q, hc, he, hw⟩ := exists_heavy_exit hF
  have hle : faceWeight v c q p ≤ faceShare sheets v o p :=
    single_le_sum (s := sectorFaces sheets v o)
      (f := fun f : Octant × Plane => faceWeight v f.1 f.2 p)
      (fun f _ => mul_nonneg (octantWeight_nonneg _ _ _) (sideWeight_nonneg _ _))
      (a := (c, q)) (mem_sectorFaces.2 ⟨hc, he⟩)
  refine le_trans ?_ hle
  rw [faceWeight]
  have h := (hw q).2
  rw [Octant.side_flip_self] at h
  rw [pow_succ]
  refine mul_le_mul ?_ h (by norm_num) (octantWeight_nonneg _ _ _)
  calc (1 / 128 : ℝ) ^ 3 = ∏ _r ∈ planes, (1 / 128 : ℝ) := by
        rw [prod_const, show planes.card = 3 by rfl]
    _ ≤ octantWeight v c p := prod_le_prod (fun _ _ => by norm_num) fun r _ => (hw r).1

/-- A sector has at most twenty-four faces. -/
theorem card_sectorFaces_le : (sectorFaces sheets v o).card ≤ 24 := by
  classical
  rw [sectorFaces]
  refine (card_filter_le _ _).trans ?_
  rw [card_product, show planes.card = 3 by rfl]
  exact Nat.mul_le_mul_right 3 ((card_le_univ _).trans_eq rfl)

/-- The share of all faces is at most twenty-four. -/
theorem faceShare_le : faceShare sheets v o p ≤ 24 := by
  refine (sum_le_card_nsmul _ _ 1 fun f _ => ?_).trans ?_
  · exact mul_le_one₀ (prod_le_one (fun _ _ => sideWeight_nonneg _ _)
      fun _ _ => sideWeight_le_one _ _) (sideWeight_nonneg _ _) (sideWeight_le_one _ _)
  · rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_sectorFaces_le

/-- **The slope of the indicator against the direction on the level.** -/
theorem le_sum_deriv_step_exposedWeight (hF : sectorFun sheets v o p = 15 / 16) :
    (1 / 128 : ℝ) ^ 3 ≤ ∑ q ∈ planes,
      deriv step (pointCoord q p - normalCoord q v) * exposedWeight sheets v o q p := by
  classical
  obtain ⟨c, q, hc, he, hw⟩ := exists_heavy_exit hF
  refine le_trans ?_ (single_le_sum (fun r _ => mul_nonneg monotone_step.deriv_nonneg
    (exposedWeight_nonneg r p)) (mem_planes q))
  set t := pointCoord q p - (normalCoord q v : ℝ)
  have hboth : 1 / 128 ≤ step t ∧ 1 / 128 ≤ 1 - step t := by
    obtain ⟨h₁, h₂⟩ := hw q
    rw [Octant.side_flip_self] at h₂
    cases hs : c.side q <;> simp only [hs, sideWeight, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true] at h₁ h₂
    exacts [⟨h₂, h₁⟩, ⟨h₁, h₂⟩]
  have ht₁ : -1 / 4 < t := lt_of_not_ge fun h => by
    rw [step_of_le h] at hboth; norm_num at hboth
  have ht₂ : t < 1 / 4 := lt_of_not_ge fun h => by
    rw [step_of_ge h] at hboth; norm_num at hboth
  have hslope : 1 / 128 ≤ deriv step t := by
    rw [deriv_step_eq]
    have hR : 1 ≤ 1 / (2 * t + 1 / 2) ^ 2 + 1 / (1 / 2 - 2 * t) ^ 2 := by
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [le_div_iff₀ (by nlinarith)]
      nlinarith
    refine le_trans ?_ (le_mul_of_one_le_right (by nlinarith) hR)
    nlinarith [mul_nonneg (sub_nonneg.2 hboth.1) (sub_nonneg.2 hboth.2)]
  rw [pow_succ']
  refine mul_le_mul hslope ?_ (by norm_num) monotone_step.deriv_nonneg
  refine le_trans ?_ (single_le_sum (fun o' _ => crossWeight_nonneg q o' p)
    (mem_filter.2 ⟨mem_sector.2 hc, he⟩))
  calc (1 / 128 : ℝ) ^ 2 = ∏ _r ∈ planes.erase q, (1 / 128 : ℝ) := by
        rw [prod_const, show (planes.erase q).card = 2 by cases q <;> rfl]
    _ ≤ crossWeight v q c p := prod_le_prod (fun _ _ => by norm_num) fun r _ => (hw r).1

/-- An exposed weight is at most eight. -/
theorem exposedWeight_le (q : Plane) : exposedWeight sheets v o q p ≤ 8 := by
  classical
  refine (sum_le_card_nsmul _ _ 1 fun c _ => prod_le_one (fun _ _ => sideWeight_nonneg _ _)
    fun _ _ => sideWeight_le_one _ _).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast (card_le_univ _).trans_eq (by simp)

/-! ### The climb -/

/-- Coordinates of a corrected vector. -/
theorem pointCoord_sub_smul (q : Plane) (u W : ℝ × ℝ × ℝ) (k : ℝ) :
    pointCoord q (u - k • W) = pointCoord q u - k * pointCoord q W := by
  cases q <;> rfl

/-- The slope of the weight of a face along a vector, between its bounds. -/
theorem exists_hasDerivAt_faceWeight {a : Octant} {r : Plane} {w : ℝ × ℝ × ℝ} {B K ζ : ℝ}
    (hlow : ∀ up q, -sideWeight up (pointCoord q p - normalCoord q v) ≤
      sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w)
    (hB : ∀ up q, |sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w| ≤ B)
    (hend : ∀ up q, sideSgn up * (pointCoord q p - normalCoord q v) ≤ ζ →
      K * sideWeight up (pointCoord q p - normalCoord q v) ≤
        sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w) :
    ∃ D, HasDerivAt (fun s : ℝ => faceWeight v a r (p + s • w)) D 0 ∧ |D| ≤ 4 * B ∧
      (faceWeight v a r p < step ζ ^ 4 → (K - 3) * faceWeight v a r p ≤ D) := by
  set g : Bool → Plane → ℝ → ℝ := fun up q s =>
    sideWeight up (pointCoord q (p + s • w) - normalCoord q v) with hg
  set g₀ : Bool → Plane → ℝ := fun up q => sideWeight up (pointCoord q p - normalCoord q v)
  set D : Bool → Plane → ℝ := fun up q =>
    sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w
  have hd : ∀ up q, HasDerivAt (g up q) (D up q) 0 := fun up q => by
    have h := (hasDerivAt_sideWeight up (pointCoord q p - normalCoord q v)).comp_of_eq (0 : ℝ)
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (pointCoord q w)).const_add
        (pointCoord q p)).sub_const (normalCoord q v : ℝ)) (by simp)
    simp only [one_mul] at h
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [hg, pointCoord_add_smul])
  have hsplit : ∀ y, faceWeight v a r y = sideWeight (a.side .yz)
      (pointCoord .yz y - normalCoord .yz v) * sideWeight (a.side .xz)
      (pointCoord .xz y - normalCoord .xz v) * sideWeight (a.side .xy)
      (pointCoord .xy y - normalCoord .xy v) *
        sideWeight (!a.side r) (pointCoord r y - normalCoord r v) := fun y => by
    simp only [faceWeight, octantWeight, planes]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    ring
  have h0 : ∀ up q, g up q 0 = g₀ up q := fun up q => by simp [hg, g₀]
  have hD := (((hd (a.side .yz) .yz).mul (hd (a.side .xz) .xz)).mul (hd (a.side .xy) .xy)).mul
    (hd (!a.side r) r)
  simp only [Pi.mul_apply, h0] at hD
  refine ⟨_, hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    show faceWeight v a r (p + s • w) = _
    rw [hsplit]; rfl), ?_, fun hsmall => ?_⟩
  · have hg1 : ∀ up q, |g₀ up q| ≤ 1 := fun up q => by
      rw [abs_of_nonneg (sideWeight_nonneg _ _)]
      exact sideWeight_le_one _ _
    have h4 : ∀ {x y z w' b : ℝ}, |x| ≤ b → |y| ≤ 1 → |z| ≤ 1 → |w'| ≤ 1 →
        |x * y * z * w'| ≤ b := fun {x y z w' b} hx hy hz hw => by
      simp only [abs_mul]
      calc |x| * |y| * |z| * |w'| ≤ |x| * 1 * 1 * 1 := by gcongr
        _ ≤ b := by simpa using hx
    have t₁ := h4 (hB (a.side .yz) .yz) (hg1 (a.side .xz) .xz) (hg1 (a.side .xy) .xy)
      (hg1 (!a.side r) r)
    have t₂ := h4 (hB (a.side .xz) .xz) (hg1 (a.side .yz) .yz) (hg1 (a.side .xy) .xy)
      (hg1 (!a.side r) r)
    have t₃ := h4 (hB (a.side .xy) .xy) (hg1 (a.side .yz) .yz) (hg1 (a.side .xz) .xz)
      (hg1 (!a.side r) r)
    have t₄ := h4 (hB (!a.side r) r) (hg1 (a.side .yz) .yz) (hg1 (a.side .xz) .xz)
      (hg1 (a.side .xy) .xy)
    rw [abs_le] at t₁ t₂ t₃ t₄ ⊢
    constructor <;> linarith
  · rw [hsplit p] at hsmall ⊢
    have n₁ := sideWeight_nonneg (a.side .yz) (pointCoord .yz p - normalCoord .yz v)
    have n₂ := sideWeight_nonneg (a.side .xz) (pointCoord .xz p - normalCoord .xz v)
    have n₃ := sideWeight_nonneg (a.side .xy) (pointCoord .xy p - normalCoord .xy v)
    have n₄ := sideWeight_nonneg (!a.side r) (pointCoord r p - normalCoord r v)
    have l₁ := mul_le_mul_of_nonneg_right (hlow (a.side .yz) .yz)
      (mul_nonneg (mul_nonneg n₂ n₃) n₄)
    have l₂ := mul_le_mul_of_nonneg_right (hlow (a.side .xz) .xz)
      (mul_nonneg (mul_nonneg n₁ n₃) n₄)
    have l₃ := mul_le_mul_of_nonneg_right (hlow (a.side .xy) .xy)
      (mul_nonneg (mul_nonneg n₁ n₂) n₄)
    have l₄ := mul_le_mul_of_nonneg_right (hlow (!a.side r) r)
      (mul_nonneg (mul_nonneg n₁ n₂) n₃)
    have hsome : sideSgn (a.side .yz) * (pointCoord .yz p - normalCoord .yz v) ≤ ζ ∨
        sideSgn (a.side .xz) * (pointCoord .xz p - normalCoord .xz v) ≤ ζ ∨
        sideSgn (a.side .xy) * (pointCoord .xy p - normalCoord .xy v) ≤ ζ ∨
        sideSgn (!a.side r) * (pointCoord r p - normalCoord r v) ≤ ζ := by
      by_contra! h
      obtain ⟨e₁, e₂, e₃, e₄⟩ := h
      refine hsmall.not_ge ?_
      simp only [sideWeight_eq_step]
      rw [show step ζ ^ 4 = step ζ * step ζ * step ζ * step ζ by ring]
      gcongr <;>
        first
          | exact monotone_step (le_of_lt ‹_›)
          | exact step_nonneg _
          | exact mul_nonneg (step_nonneg _) (step_nonneg _)
          | exact mul_nonneg (mul_nonneg (step_nonneg _) (step_nonneg _)) (step_nonneg _)
    simp only [g₀, D] at *
    rcases hsome with e | e | e | e
    · nlinarith [mul_le_mul_of_nonneg_right (hend _ _ e) (mul_nonneg (mul_nonneg n₂ n₃) n₄),
        l₂, l₃, l₄]
    · nlinarith [mul_le_mul_of_nonneg_right (hend _ _ e) (mul_nonneg (mul_nonneg n₁ n₃) n₄),
        l₁, l₃, l₄]
    · nlinarith [mul_le_mul_of_nonneg_right (hend _ _ e) (mul_nonneg (mul_nonneg n₁ n₂) n₄),
        l₁, l₂, l₄]
    · nlinarith [mul_le_mul_of_nonneg_right (hend _ _ e) (mul_nonneg (mul_nonneg n₁ n₂) n₃),
        l₁, l₂, l₃]

/-- The bound on the slope of the step is at least one. -/
theorem one_le_slopeBound : 1 ≤ slopeBound := by
  unfold slopeBound
  linarith [Real.add_one_le_exp (2 : ℝ)]

/-- Moving the coordinates near the ends of the steps towards the planes and back to the level
along `W` raises each factor of a weight near the lower end of its step fast, and lowers no factor
fast. -/
theorem exists_climbVector {x₀ : ℝ} (hx₀ : 0 < x₀) (hxh : x₀ ≤ 1 / 4)
    (hxA1 : 96 * 128 ^ 3 * slopeBound * x₀ ≤ 1) (hd : IsDirection sheets v o d) {W : ℝ × ℝ × ℝ}
    (hW : ∀ q, |pointCoord q W| ≤ 1)
    (hWd : ∀ q, deriv step (pointCoord q p - normalCoord q v) * exposedWeight sheets v o q p ≠ 0 →
      pointCoord q W = -(d q : ℝ))
    (hF : sectorFun sheets v o p = 15 / 16) :
    ∃ u w : ℝ × ℝ × ℝ, w = u - (fderiv ℝ (sectorFun sheets v o) p u /
        fderiv ℝ (sectorFun sheets v o) p W) • W ∧
      0 < fderiv ℝ (sectorFun sheets v o) p W ∧ (∀ q, |pointCoord q u| ≤ 1) ∧
      (∀ q, pointCoord q u ≠ 0 → 1 / 4 - x₀ / 2 ≤ |pointCoord q p - normalCoord q v| ∧
        |pointCoord q p - normalCoord q v| < 1 / 4 ∧
        pointCoord q u * (pointCoord q p - normalCoord q v) < 0) ∧
      (∀ up q, -sideWeight up (pointCoord q p - normalCoord q v) ≤
        sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w) ∧
      (∀ up q, |sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w| ≤
        slopeBound / 8 * (3 / 2)) ∧
      ∀ up q, sideSgn up * (pointCoord q p - normalCoord q v) ≤ -(1 / 4 - x₀ / 2) →
        1 / (2 * x₀) * sideWeight up (pointCoord q p - normalCoord q v) ≤
          sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w := by
  have hC : (1 : ℝ) ≤ slopeBound := one_le_slopeBound
  set θ₀ := 1 / 4 - x₀ / 2 with hθ₀
  classical
  set t : Plane → ℝ := fun q => pointCoord q p - normalCoord q v with ht
  set u : ℝ × ℝ × ℝ := ofCoord fun q =>
    if θ₀ ≤ |t q| ∧ |t q| < 1 / 4 then (if 0 ≤ t q then -1 else 1) else 0 with hu_def
  have hu1 : ∀ q, |pointCoord q u| ≤ 1 := fun q => by
    rw [hu_def, pointCoord_ofCoord]
    split_ifs <;> norm_num
  have hu0 : ∀ q, pointCoord q u ≠ 0 → θ₀ ≤ |t q| ∧ |t q| < 1 / 4 ∧
      pointCoord q u * t q < 0 := fun q hq => by
    rw [hu_def, pointCoord_ofCoord] at hq ⊢
    split_ifs at hq ⊢ with h₁ h₂
    · refine ⟨h₁.1, h₁.2, ?_⟩
      have := h₁.1
      rw [abs_of_nonneg h₂] at this
      linarith
    · exact ⟨h₁.1, h₁.2, by linarith⟩
    · exact absurd rfl hq
  set F := fderiv ℝ (sectorFun sheets v o) p
  have hd2 : ∀ q, exposedWeight sheets v o q p ≠ 0 → (d q : ℝ) * d q = 1 := fun q hq => by
    obtain ⟨b, hb, -⟩ := exists_ne_zero_of_sum_ne_zero hq
    rw [mem_filter, mem_sector] at hb
    rw [hd.2 b q hb.1 hb.2]
    cases b.side q <;> simp
  have hFW : F W = ∑ q ∈ planes, deriv step (t q) * exposedWeight sheets v o q p := by
    rw [show F W = _ from fderiv_sectorFun_apply hd W]
    refine sum_congr rfl fun q _ => ?_
    by_cases h0 : deriv step (t q) * exposedWeight sheets v o q p = 0
    · simp only [ht] at h0 ⊢
      rw [h0, mul_zero]
    · rw [hWd q h0, show -(-(d q : ℝ) * d q) = (d q : ℝ) * d q by ring,
        hd2 q (right_ne_zero_of_mul h0), one_mul]
  have hFW' : (1 / 128 : ℝ) ^ 3 ≤ F W := hFW ▸ le_sum_deriv_step_exposedWeight hF
  have hFWpos : 0 < F W := lt_of_lt_of_le (by norm_num) hFW'
  set k := F u / F W with hk
  have hη : ∀ q, θ₀ ≤ |t q| → deriv step (t q) ≤ slopeBound * x₀ ^ 3 := fun q hq =>
    deriv_step_le_cube hx₀.le (by linarith) hq
  have hdd : ∀ q, |(d q : ℝ)| ≤ 1 := fun q => by
    by_cases h : ∃ b, SameSector sheets v o b ∧ IsExposed sheets v b q
    · obtain ⟨b, hb, hbe⟩ := h
      rw [hd.2 b q hb hbe]
      cases b.side q <;> simp
    · rw [(hd.1 q).2 fun b hb hbe => h ⟨b, hb, hbe⟩]
      simp
  have hFu : |F u| ≤ 24 * (slopeBound * x₀ ^ 3) := by
    rw [show F u = _ from fderiv_sectorFun_apply hd u]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (8 * (slopeBound * x₀ ^ 3))
      fun q _ => ?_).trans_eq ?_)
    · rcases eq_or_ne (pointCoord q u) 0 with h0 | h0
      · rw [h0, zero_mul, neg_zero, zero_mul, abs_zero]
        positivity
      · rw [abs_mul, abs_neg, abs_mul, abs_mul,
          abs_of_nonneg (monotone_step.deriv_nonneg), abs_of_nonneg (exposedWeight_nonneg q p)]
        calc |pointCoord q u| * |(d q : ℝ)| * (deriv step (t q) * exposedWeight sheets v o q p)
            ≤ 1 * 1 * (slopeBound * x₀ ^ 3 * 8) := by
              gcongr
              · exact mul_nonneg monotone_step.deriv_nonneg (exposedWeight_nonneg q p)
              · exact hu1 q
              · exact hdd q
              · exact exposedWeight_nonneg q p
              · exact hη q (hu0 q h0).1
              · exact exposedWeight_le q
          _ = 8 * (slopeBound * x₀ ^ 3) := by ring
    · rw [nsmul_eq_mul, show planes.card = 3 by rfl]
      push_cast
      ring
  have hk1 : |k| ≤ 24 * 128 ^ 3 * slopeBound * x₀ ^ 3 := by
    rw [hk, abs_div, abs_of_pos hFWpos, div_le_iff₀ hFWpos]
    refine hFu.trans ?_
    have h8 : 0 ≤ slopeBound * x₀ ^ 3 := by positivity
    nlinarith [hFW', h8]
  have hx31 : x₀ ^ 3 ≤ x₀ := pow_le_of_le_one hx₀.le (by linarith) (by norm_num)
  have hCx : slopeBound * x₀ ^ 3 ≤ slopeBound * x₀ := mul_le_mul_of_nonneg_left hx31 (by linarith)
  have hk2 : |k| ≤ 1 / 2 := hk1.trans (by linarith)
  have hk3 : |k| * (4 / x₀ ^ 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hk1 (by positivity)).trans ?_
    calc 24 * 128 ^ 3 * slopeBound * x₀ ^ 3 * (4 / x₀ ^ 2) =
        96 * 128 ^ 3 * slopeBound * x₀ := by field_simp; ring
      _ ≤ 1 := hxA1
  have hηsmall : slopeBound * x₀ ^ 3 ≤ 1 / 4 := by linarith
  set w := u - k • W
  have hw : ∀ q, |pointCoord q w| ≤ 3 / 2 := fun q => by
    rw [pointCoord_sub_smul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |k| * |pointCoord q W| ≤ |k| * 1 := mul_le_mul_of_nonneg_left (hW q) (abs_nonneg _)
    linarith [hu1 q]
  -- the factors of the weights
  have hlow : ∀ up q, -sideWeight up (t q) ≤
      sideSgn up * deriv step (t q) * pointCoord q w := fun up q => by
    have hsg : |sideSgn up| = 1 := by cases up <;> simp [sideSgn]
    by_cases hout : 1 / 4 ≤ |t q|
    · rw [deriv_step_eq_zero hout, mul_zero, zero_mul]
      linarith [sideWeight_nonneg up (t q)]
    push Not at hout
    have hkW : |k * pointCoord q W| ≤ |k| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hW q)
    rw [sideWeight_eq_step]
    have hev : deriv step (sideSgn up * t q) = deriv step (t q) := by
      cases up <;> simp [sideSgn, deriv_step_neg]
    by_cases hthr : θ₀ ≤ |t q|
    · rcases le_total (sideSgn up * t q) 0 with hneg | hpos
      · refine le_trans (neg_nonpos.2 (step_nonneg _)) ?_
        rw [mul_right_comm]
        refine mul_nonneg ?_ monotone_step.deriv_nonneg
        rw [pointCoord_sub_smul, hu_def, pointCoord_ofCoord, if_pos ⟨hthr, hout⟩]
        obtain ⟨k₁, k₂⟩ := abs_le.1 hkW
        cases up <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true] at hneg ⊢ <;>
          split_ifs with h0
        · linarith
        · exfalso; linarith
        · exfalso; rw [abs_of_nonneg h0] at hthr; linarith
        · linarith
      · have h12 : 1 / 2 ≤ step (sideSgn up * t q) := by
          have h0 := step_neg 0
          rw [neg_zero] at h0
          linarith [monotone_step hpos]
        have : |sideSgn up * deriv step (t q) * pointCoord q w| ≤ 1 / 4 * (3 / 2) := by
          rw [abs_mul, abs_mul, hsg, one_mul, abs_of_nonneg monotone_step.deriv_nonneg]
          exact mul_le_mul ((hη q hthr).trans hηsmall) (hw q) (abs_nonneg _) (by norm_num)
        linarith [(abs_le.1 this).1]
    · push Not at hthr
      have hu00 : pointCoord q u = 0 := by
        rw [hu_def, pointCoord_ofCoord, if_neg fun h => h.1.not_gt hthr]
      have hslope := deriv_step_le_step hx₀ (t := sideSgn up * t q)
        (by rw [abs_mul, hsg, one_mul]; exact hthr.le)
      rw [hev] at hslope
      have : |sideSgn up * deriv step (t q) * pointCoord q w| ≤ step (sideSgn up * t q) := by
        rw [abs_mul, abs_mul, hsg, one_mul, abs_of_nonneg monotone_step.deriv_nonneg,
          pointCoord_sub_smul, hu00, zero_sub, abs_neg]
        calc deriv step (t q) * |k * pointCoord q W|
            ≤ 4 / x₀ ^ 2 * step (sideSgn up * t q) * |k| :=
              mul_le_mul hslope hkW (abs_nonneg _) (monotone_step.deriv_nonneg.trans hslope)
          _ = |k| * (4 / x₀ ^ 2) * step (sideSgn up * t q) := by ring
          _ ≤ 1 * step (sideSgn up * t q) := mul_le_mul_of_nonneg_right hk3 (step_nonneg _)
          _ = _ := one_mul _
      linarith [(abs_le.1 this).1]
  have hend : ∀ up q, sideSgn up * t q ≤ -θ₀ →
      1 / (2 * x₀) * sideWeight up (t q) ≤ sideSgn up * deriv step (t q) * pointCoord q w := by
    intro up q hle
    rw [sideWeight_eq_step]
    rcases le_or_gt (sideSgn up * t q) (-1 / 4) with hout | hout
    · have : 1 / 4 ≤ |t q| := by
        cases up <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true] at hout <;>
          rw [le_abs] <;> [left; right] <;> linarith
      rw [deriv_step_eq_zero this, step_of_le hout]
      simp
    obtain ⟨s, hs⟩ : ∃ s, sideSgn up * t q = s := ⟨_, rfl⟩
    rw [hs] at hle hout ⊢
    have habs : |t q| = -s := by
      have : |s| = |t q| := by rw [← hs, abs_mul]; cases up <;> simp [sideSgn]
      rw [← this, abs_of_nonpos (by linarith)]
    have hev : deriv step (t q) = deriv step s := by
      rw [← hs]; cases up <;> simp [sideSgn, deriv_step_neg]
    have hwq : 1 / 2 ≤ sideSgn up * pointCoord q w := by
      have hkW : |k * pointCoord q W| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hW q)).trans hk2
      obtain ⟨k₁, k₂⟩ := abs_le.1 hkW
      rw [pointCoord_sub_smul, hu_def, pointCoord_ofCoord,
        if_pos ⟨by linarith, by linarith⟩]
      cases up <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true] at hs ⊢ <;>
        split_ifs <;> linarith
    rw [hev, mul_right_comm]
    have hsx : 0 < 2 * s + 1 / 2 := by linarith
    have hlog := step_div_sq_le_deriv_step (t := s) (by linarith) (by linarith)
    have hmain : 1 / x₀ * step s ≤ deriv step s := by
      refine le_trans ?_ hlog
      rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_left (step_nonneg _) (by positivity) ?_
      nlinarith
    calc 1 / (2 * x₀) * step s = 1 / 2 * (1 / x₀ * step s) := by field_simp
      _ ≤ sideSgn up * pointCoord q w * deriv step s :=
        mul_le_mul hwq hmain (by positivity [step_nonneg s]) (by linarith)
  have hB : ∀ up q, |sideSgn up * deriv step (t q) * pointCoord q w| ≤
      slopeBound / 8 * (3 / 2) := fun up q => by
    rw [abs_mul, abs_mul, show |sideSgn up| = 1 by cases up <;> simp [sideSgn], one_mul,
      abs_of_nonneg monotone_step.deriv_nonneg]
    exact mul_le_mul (deriv_step_le_slopeBound _) (hw q) (abs_nonneg _) (by positivity)
  exact ⟨u, w, rfl, hFWpos, hu1, hu0, hlow, hB, hend⟩

/-- With such bounds on the factors the balance rises. -/
theorem le_fderiv_balance {a δ K ζ : ℝ} {w : ℝ × ℝ × ℝ} (ha : a = 1 ∨ a = -1) (hδ : 0 < δ)
    (hζ : 0 < step ζ) (hK : (18 * slopeBound + 1) * 128 ^ 4 ≤ K - 3)
    (hF : sectorFun sheets v o p = 15 / 16)
    (hlo : -1 + δ ≤ a * (signShare sheets neg v o p / faceShare sheets v o p))
    (hhi : a * (signShare sheets neg v o p / faceShare sheets v o p) ≤ -(1 - step ζ ^ 4 / 25))
    (hlow : ∀ up q, -sideWeight up (pointCoord q p - normalCoord q v) ≤
      sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w)
    (hB : ∀ up q, |sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w| ≤
      slopeBound / 8 * (3 / 2))
    (hend : ∀ up q, sideSgn up * (pointCoord q p - normalCoord q v) ≤ ζ →
      K * sideWeight up (pointCoord q p - normalCoord q v) ≤
        sideSgn up * deriv step (pointCoord q p - normalCoord q v) * pointCoord q w) :
    δ / 25 ≤ a * fderiv ℝ (fun z => signShare sheets neg v o z / faceShare sheets v o z) p w := by
  classical
  have hC : (1 : ℝ) ≤ slopeBound := one_le_slopeBound
  choose D hD hDabs hDend using fun f : Octant × Plane =>
    exists_hasDerivAt_faceWeight (a := f.1) (r := f.2) hlow hB hend
  -- the shares and their slopes
  set S := sectorFaces sheets v o
  set T := S.filter fun f => faceUnit sheets neg v f.1 f.2 = a
  set E := faceShare sheets v o p with hE
  set Ea := ∑ f ∈ T, faceWeight v f.1 f.2 p
  set DE := ∑ f ∈ S, D f
  set DA := ∑ f ∈ T, D f
  have hunit : ∀ f : Octant × Plane, faceUnit sheets neg v f.1 f.2 =
      a * ((if faceUnit sheets neg v f.1 f.2 = a then 2 else 0) - 1) := fun f => by
    rcases faceUnit_unit (sheets := sheets) (neg := neg) (v := v) f.1 f.2 with e | e <;>
      rcases ha with rfl | rfl <;> norm_num [e]
  have hlin : ∀ x : Octant × Plane → ℝ, ∑ f ∈ S, faceUnit sheets neg v f.1 f.2 * x f =
      a * (2 * ∑ f ∈ T, x f - ∑ f ∈ S, x f) := fun x => by
    rw [mul_sum, sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    conv_lhs => rw [hunit f]
    split_ifs <;> ring
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hσ : signShare sheets neg v o p = a * (2 * Ea - E) :=
    hlin fun f => faceWeight v f.1 f.2 p
  have hEpos : 0 < E := lt_of_lt_of_le (by norm_num) (le_faceShare_of_mem_level hF)
  have hbal : a * (signShare sheets neg v o p / E) = 2 * (Ea / E) - 1 := by
    rw [hσ, mul_div_assoc', ← mul_assoc, haa, one_mul, sub_div, div_self hEpos.ne',
      mul_div_assoc]
  rw [hbal] at hlo hhi
  have hsmall : ∀ f ∈ T, faceWeight v f.1 f.2 p < step ζ ^ 4 := fun f hf => by
    refine lt_of_le_of_lt (single_le_sum (f := fun g : Octant × Plane => faceWeight v g.1 g.2 p)
      (fun g _ => ?_) hf) ?_
    · exact mul_nonneg (octantWeight_nonneg _ _ _) (sideWeight_nonneg _ _)
    · have h2 : Ea / E ≤ step ζ ^ 4 / 50 := by linarith
      rw [div_le_iff₀ hEpos] at h2
      have := mul_le_mul_of_nonneg_left (faceShare_le (sheets := sheets) (v := v) (o := o) (p := p))
        (show 0 ≤ step ζ ^ 4 / 50 by positivity)
      linarith [pow_pos hζ 4]
  have hDA : (K - 3) * Ea ≤ DA := by
    rw [mul_sum]
    exact sum_le_sum fun f hf => hDend f (hsmall f hf)
  have hDE : DE ≤ 18 * slopeBound := by
    refine (sum_le_card_nsmul _ _ _ fun f _ => (le_abs_self _).trans (hDabs f)).trans ?_
    rw [nsmul_eq_mul]
    have hc : (S.card : ℝ) ≤ 24 := by exact_mod_cast card_sectorFaces_le
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    ring
  -- the slope of the balance
  have hdσ : DifferentiableAt ℝ (signShare sheets neg v o) p :=
    contDiff_signShare.differentiable (by simp) p
  have hdE : DifferentiableAt ℝ (faceShare sheets v o) p :=
    contDiff_faceShare.differentiable (by simp) p
  have hdiff : DifferentiableAt ℝ
      (fun z => signShare sheets neg v o z / faceShare sheets v o z) p := by
    simpa only [div_eq_mul_inv] using hdσ.fun_mul (hdE.fun_inv hEpos.ne')
  have hline : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  have hsign : HasDerivAt (fun s : ℝ => signShare sheets neg v o (p + s • w))
      (a * (2 * DA - DE)) 0 := by
    rw [← hlin D]
    exact HasDerivAt.fun_sum fun f _ => (hD f).const_mul _
  have hface : HasDerivAt (fun s : ℝ => faceShare sheets v o (p + s • w)) DE 0 :=
    HasDerivAt.fun_sum fun f _ => hD f
  have hquot := hsign.fun_div hface (by simpa using hEpos.ne')
  simp only [zero_smul, add_zero] at hquot
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => p + s • w) (0 : ℝ)
    hline (by simp)
  have hval := hcomp.unique hquot
  rw [hval, hσ, show a * ((a * (2 * DA - DE) * E - a * (2 * Ea - E) * DE) / E ^ 2) =
    (a * a) * (2 * (DA * E - Ea * DE) / E ^ 2) by ring, haa, one_mul]
  have hEa0 : 0 ≤ Ea :=
    sum_nonneg fun g _ => mul_nonneg (octantWeight_nonneg _ _ _) (sideWeight_nonneg _ _)
  have hX : 1 ≤ (K - 3) * E - DE := by
    have h1 := mul_le_mul hK (le_faceShare_of_mem_level hF) (by norm_num)
      (le_trans (by positivity) hK)
    linarith
  have hnum : Ea ≤ DA * E - Ea * DE := by
    nlinarith [mul_le_mul_of_nonneg_right hDA hEpos.le, mul_le_mul_of_nonneg_left hX hEa0]
  have hE25 : E ≤ 25 := faceShare_le.trans (by norm_num)
  calc δ / 25 ≤ δ / E := div_le_div_of_nonneg_left hδ.le hEpos hE25
    _ ≤ 2 * (Ea / E) / E := div_le_div_of_nonneg_right (by linarith) hEpos.le
    _ = 2 * Ea / E ^ 2 := by field_simp
    _ ≤ 2 * (DA * E - Ea * DE) / E ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **The balance climbs back near its end.**  For every bound below a quarter there is a balance
beyond which, on the level, moving the coordinates beyond that bound towards the planes and then
back to the level along `W` raises `a` times the balance at a positive rate, uniformly away from
the end. -/
theorem exists_balanceClimb {θ : ℝ} (hθ : θ < 1 / 4) :
    ∃ c < (1 : ℝ), ∀ δ > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ {sheets : Set Square} {neg : Square → Bool}
      {v : Vertex} {o : Octant} {d : Plane → ℤ} {p W : ℝ × ℝ × ℝ} {a : ℝ},
      (a = 1 ∨ a = -1) → IsDirection sheets v o d → (∀ q, |pointCoord q W| ≤ 1) →
      (∀ q, deriv step (pointCoord q p - normalCoord q v) * exposedWeight sheets v o q p ≠ 0 →
        pointCoord q W = -(d q : ℝ)) →
      sectorFun sheets v o p = 15 / 16 →
      -1 + δ ≤ a * (signShare sheets neg v o p / faceShare sheets v o p) →
      a * (signShare sheets neg v o p / faceShare sheets v o p) ≤ -c →
      ∃ u : ℝ × ℝ × ℝ, (∀ q, |pointCoord q u| ≤ 1) ∧
        (∀ q, pointCoord q u ≠ 0 → θ ≤ |pointCoord q p - normalCoord q v| ∧
          |pointCoord q p - normalCoord q v| < 1 / 4 ∧
          pointCoord q u * (pointCoord q p - normalCoord q v) < 0) ∧
        u ≠ 0 ∧ 0 < fderiv ℝ (sectorFun sheets v o) p W ∧
        lam ≤ a * fderiv ℝ (fun z => signShare sheets neg v o z / faceShare sheets v o z) p
          (u - (fderiv ℝ (sectorFun sheets v o) p u /
            fderiv ℝ (sectorFun sheets v o) p W) • W) := by
  have hC : (1 : ℝ) ≤ slopeBound := one_le_slopeBound
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max (96 * 128 ^ 3 * slopeBound)
    (2 * (3 + (18 * slopeBound + 1) * 128 ^ 4)) := ⟨_, rfl⟩
  have hA₁ : 96 * 128 ^ 3 * slopeBound ≤ A := hA ▸ le_max_left _ _
  have hA₂ : 2 * (3 + (18 * slopeBound + 1) * 128 ^ 4) ≤ A := hA ▸ le_max_right _ _
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA₂
  obtain ⟨x₀, hx₀, hxθ, hxA, hxh⟩ : ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 / 2 - 2 * θ ∧ x₀ * A ≤ 1 ∧
      x₀ ≤ 1 / 4 :=
    ⟨min (1 / 2 - 2 * θ) (min (1 / A) (1 / 4)),
      lt_min (by linarith) (lt_min (by positivity) (by norm_num)), min_le_left _ _,
      (le_div_iff₀ hApos).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set θ₀ := 1 / 4 - x₀ / 2 with hθ₀
  have hζ : 0 < step (-θ₀) := Real.smoothTransition.pos_of_pos (by linarith)
  have hζ1 : step (-θ₀) ≤ 1 := step_le_one _
  refine ⟨1 - step (-θ₀) ^ 4 / 25, by linarith [pow_pos hζ 4], fun δ hδ => ⟨δ / 25, by positivity,
    fun {sheets neg v o d p W a} ha hd hW hWd hF hlo hhi => ?_⟩⟩
  have hxA1 : 96 * 128 ^ 3 * slopeBound * x₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hA₁ hx₀.le).trans (by linarith)
  have hK : (18 * slopeBound + 1) * 128 ^ 4 ≤ 1 / (2 * x₀) - 3 := by
    have : 2 * (3 + (18 * slopeBound + 1) * 128 ^ 4) * x₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hA₂ hx₀.le).trans (by linarith)
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨u, w, hw, hFW, hu1, hu0, hlow, hB, hend⟩ :=
    exists_climbVector hx₀ hxh hxA1 hd hW hWd hF
  have hrate := le_fderiv_balance ha hδ hζ hK hF hlo hhi hlow hB hend
  rw [hw] at hrate
  refine ⟨u, hu1, fun q hq => ?_, fun h0 => ?_, hFW, hrate⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hu0 q hq
    exact ⟨by linarith, h₂, h₃⟩
  · simp [h0] at hrate
    linarith

end FloerLinks.Lattice

end

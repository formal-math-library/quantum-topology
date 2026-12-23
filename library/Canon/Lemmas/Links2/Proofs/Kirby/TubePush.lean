/-
A map of the open ball that pushes the cones over the tubes of a link inwards.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.FurtherNotions.SpinSurface.ConeMap
import Canon.Models.InvarianceOfDomain.Final
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureNeighbourhood

/-!
# Pushing the tubes of a link inwards

A handle `ℂ × ℂ` is attached to the open ball along the whole open tube of a component of a link,
a handle `D² × D²` along the closed unit tube.  The two are compared by a map of `ℂ × ℂ` that keeps
the first coordinate and shortens the second one: into the open unit disc where the first coordinate
lies in the disc, and not at all far from there.  In the cones over the tubes this is a bijection of
the open ball that is continuous, and the identity off the cones.

## Main definitions

* `Published2.Links.Kirby.push`: the map of a handle.
* `Published2.Links.Kirby.pushBall`: the map of the ball.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Published2.Links.Kirby

open Canon.Link (collarRadius collarRadius_mem collarRadius_lt_iff collarRadius_le_iff
  collarRadius_nonneg)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### The map of a handle -/

/-- The factor by which a vector of length `r` is shortened, at the height `s`. -/
def pushFactor (s r : ℝ) : ℝ := max (1 + r)⁻¹ (min 1 (s * (1 + r)))

/-- No vector is shortened to zero. -/
theorem pushFactor_pos (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 < pushFactor s r :=
  lt_max_of_lt_left (by positivity)

/-- At negative heights the plane is shrunk onto the open unit disc. -/
theorem pushFactor_of_nonpos {s r : ℝ} (hs : s ≤ 0) (hr : 0 ≤ r) :
    pushFactor s r = (1 + r)⁻¹ :=
  max_eq_left (((min_le_right _ _).trans
    (mul_nonpos_of_nonpos_of_nonneg hs (by positivity))).trans (by positivity))

/-- Long vectors are not moved at positive heights. -/
theorem pushFactor_of_one_le {s r : ℝ} (hr : 0 ≤ r) (h : 1 ≤ s * (1 + r)) :
    pushFactor s r = 1 := by
  rw [pushFactor, min_eq_left h]
  exact max_eq_right (inv_le_one_of_one_le₀ (by linarith))

/-- The lengths stay in order. -/
theorem strictMonoOn_pushFactor_mul (s : ℝ) :
    StrictMonoOn (fun r => pushFactor s r * r) (Ici 0) := by
  intro a ha b hb hab
  have ha : 0 ≤ a := ha
  have hb : 0 ≤ b := hb
  have h1 : (1 + a)⁻¹ * a < (1 + b)⁻¹ * b := by
    rw [inv_mul_lt_iff₀ (by linarith), ← mul_assoc, mul_comm (1 + a), mul_assoc,
      lt_inv_mul_iff₀ (by linarith)]
    nlinarith
  show pushFactor s a * a < pushFactor s b * b
  rcases le_or_gt s 0 with hs | hs
  · rwa [pushFactor_of_nonpos hs ha, pushFactor_of_nonpos hs hb]
  rw [pushFactor, pushFactor, max_mul_of_nonneg _ _ ha, max_mul_of_nonneg _ _ hb,
    min_mul_of_nonneg _ _ ha, min_mul_of_nonneg _ _ hb]
  exact max_lt_max h1 (min_lt_min (by linarith)
    (mul_lt_mul'' (mul_lt_mul_of_pos_left (by linarith) hs) hab (by positivity) ha))

/-- The factor depends continuously on the height and the length. -/
theorem continuous_pushFactor_abs : Continuous fun x : ℝ × ℝ => pushFactor x.1 |x.2| :=
  ((continuous_const.add continuous_snd.abs).inv₀ fun x =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x.2)).ne').max
    (continuous_const.min (continuous_fst.mul (continuous_const.add continuous_snd.abs)))

/-- Every length is attained at positive heights, and every length below one at the others. -/
theorem exists_pushFactor_mul_eq {s t : ℝ} (ht : 0 ≤ t) (h : 0 < s ∨ t < 1) :
    ∃ r, 0 ≤ r ∧ pushFactor s r * r = t := by
  rcases le_or_gt s 0 with hs | hs
  · have ht1 : 0 < 1 - t := sub_pos.2 (h.resolve_left hs.not_gt)
    refine ⟨t / (1 - t), by positivity, ?_⟩
    rw [pushFactor_of_nonpos hs (by positivity)]
    field_simp
    ring
  · have hR : 0 ≤ max t s⁻¹ := ht.trans (le_max_left _ _)
    have hc : ContinuousOn (fun r => pushFactor s |r| * r) (Icc 0 (max t s⁻¹)) :=
      ((continuous_pushFactor_abs.comp (continuous_const.prodMk continuous_id)).mul
        continuous_id).continuousOn
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hR hc (show t ∈ _ from ⟨by simpa using ht, by
      have h1 : 1 ≤ s * (1 + max t s⁻¹) := by
        have := mul_le_mul_of_nonneg_left (le_max_right t s⁻¹) hs.le
        rw [mul_inv_cancel₀ hs.ne'] at this
        linarith
      show t ≤ pushFactor s |max t s⁻¹| * max t s⁻¹
      rw [abs_of_nonneg hR, pushFactor_of_one_le hR h1, one_mul]
      exact le_max_left _ _⟩)
    have he : pushFactor s |r| * r = t := he
    exact ⟨r, hr.1, by rwa [abs_of_nonneg hr.1] at he⟩

/-- The map of a handle `ℂ × ℂ` that shortens the second coordinate: into the open unit disc for
first coordinates in the unit disc, and less and less further outside. -/
def push (p : ℂ × ℂ) : ℂ × ℂ := (p.1, pushFactor (‖p.1‖ - 1) ‖p.2‖ • p.2)

@[simp] theorem push_fst (p : ℂ × ℂ) : (push p).1 = p.1 := rfl

/-- The length of the second coordinate after the push. -/
theorem norm_push_snd (p : ℂ × ℂ) :
    ‖(push p).2‖ = pushFactor (‖p.1‖ - 1) ‖p.2‖ * ‖p.2‖ := by
  rw [push, norm_smul, Real.norm_of_nonneg (pushFactor_pos _ (norm_nonneg _)).le]

/-- The push is continuous. -/
theorem continuous_push : Continuous push := by
  have h := continuous_pushFactor_abs.comp
    ((continuous_fst.norm.sub continuous_const).prodMk continuous_snd.norm :
      Continuous fun p : ℂ × ℂ => (‖p.1‖ - 1, ‖p.2‖))
  simp only [Function.comp_def, abs_norm] at h
  exact continuous_fst.prodMk (h.smul continuous_snd)

/-- Over the unit disc the second coordinate is carried into the open unit disc. -/
theorem norm_push_snd_lt {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1) : ‖(push p).2‖ < 1 := by
  rw [norm_push_snd, pushFactor_of_nonpos (sub_nonpos.2 hp) (norm_nonneg _),
    inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- Far from the core nothing is moved. -/
theorem push_eq_self {p : ℂ × ℂ} (h : 1 ≤ (‖p.1‖ - 1) * (1 + ‖p.2‖)) : push p = p :=
  Prod.ext rfl (by rw [push, pushFactor_of_one_le (norm_nonneg _) h, one_smul])

/-- The push is injective. -/
theorem push_injective : Function.Injective push := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1 : p.1 = q.1 := h1
  have hn := congrArg norm h2
  rw [norm_push_snd, norm_push_snd, h1] at hn
  have hr := (strictMonoOn_pushFactor_mul _).injOn (norm_nonneg p.2) (norm_nonneg q.2) hn
  simp only [push, h1, hr] at h2
  exact Prod.ext h1 (smul_right_injective ℂ (pushFactor_pos _ (norm_nonneg _)).ne' h2)

/-- The points attained. -/
theorem exists_push_eq {q : ℂ × ℂ} (hq : 1 < ‖q.1‖ ∨ ‖q.2‖ < 1) : ∃ p, push p = q := by
  obtain ⟨r, hr, he⟩ := exists_pushFactor_mul_eq (s := ‖q.1‖ - 1) (norm_nonneg q.2)
    (hq.imp_left sub_pos.2)
  rcases eq_or_ne q.2 0 with h0 | h0
  · exact ⟨q, Prod.ext rfl (by rw [push, h0, smul_zero])⟩
  have hn : 0 < ‖q.2‖ := norm_pos_iff.2 h0
  have hp : ‖(r / ‖q.2‖) • q.2‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  refine ⟨(q.1, (r / ‖q.2‖) • q.2), Prod.ext rfl ?_⟩
  show pushFactor (‖q.1‖ - 1) ‖(r / ‖q.2‖) • q.2‖ • (r / ‖q.2‖) • q.2 = q.2
  rw [hp, smul_smul, ← mul_div_assoc, he, div_self hn.ne', one_smul]

/-! ### The map of the ball -/

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube L)

/-- The point of the cone over the tube at which a handle has the given coordinates. -/
def conePoint (i : Fin n) (p : ℂ × ℂ) : E4 :=
  collarRadius ‖p.1‖ • (T i (Complex.arg p.1, p.2) : E4)

/-- The norm of a point of the cone depends on the first coordinate only. -/
theorem norm_conePoint (i : Fin n) (p : ℂ × ℂ) : ‖conePoint T i p‖ = collarRadius ‖p.1‖ := by
  rw [conePoint, norm_smul, mem_sphere_zero_iff_norm.1 (T i _).2, mul_one,
    Real.norm_of_nonneg (collarRadius_nonneg _)]

/-- The cones over the tubes are disjoint and embedded. -/
theorem conePoint_injective {i j : Fin n} {p q : ℂ × ℂ} (hp : 1 < ‖p.1‖) (hq : 1 < ‖q.1‖)
    (h : conePoint T i p = conePoint T j q) : i = j ∧ p = q := by
  have hn := congrArg norm h
  rw [norm_conePoint, norm_conePoint] at hn
  have hpq : ‖p.1‖ = ‖q.1‖ := le_antisymm
    ((collarRadius_le_iff (by linarith) (by linarith)).1 hn.ge)
    ((collarRadius_le_iff (by linarith) (by linarith)).1 hn.le)
  rw [conePoint, conePoint, hpq] at h
  obtain ⟨hij, h2, k, hk⟩ := T.injective' i j _ _ _ _ (Subtype.ext (smul_right_injective E4
    (lt_trans (by positivity) (collarRadius_mem hq).1).ne' h))
  refine ⟨hij, Prod.ext ?_ h2⟩
  have h3 : Complex.exp (Complex.arg p.1 * Complex.I) =
      Complex.exp (Complex.arg q.1 * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by rw [eq_add_of_sub_eq hk]; push_cast; ring⟩
  rw [← Complex.norm_mul_exp_arg_mul_I p.1, h3, hpq, Complex.norm_mul_exp_arg_mul_I]

/-- The points of the cones depend continuously on the coordinates. -/
theorem continuousOn_conePoint (i : Fin n) :
    ContinuousOn (conePoint T i) {p : ℂ × ℂ | 1 ≤ ‖p.1‖} := by
  have h0 : {p : ℂ × ℂ | 1 ≤ ‖p.1‖} ⊆ {p | p.1 ≠ 0} := fun p hp => norm_pos_iff.1
    (lt_of_lt_of_le one_pos hp)
  have hr : ContinuousOn (fun q : ℂ × ℂ => collarRadius ‖q.1‖) {q | 1 ≤ ‖q.1‖} :=
    ((((continuous_fst.norm.continuousOn (s := {q : ℂ × ℂ | 1 ≤ ‖q.1‖})).pow 2).inv₀
      fun q hq => pow_ne_zero 2 (lt_of_lt_of_le one_pos hq).ne').const_add 1
        |>.div_const 2).sqrt
  exact hr.smul (continuous_subtype_val.comp_continuousOn
    ((FurtherNotions.SpinSurface.continuousOn_apply_arg T i).mono h0))

open scoped Classical in
/-- The map of the open unit ball: in the cones over the tubes the coordinates of the handles are
pushed, and the other points are fixed. It fixes the unit sphere, where it is not continuous and not
used. -/
def pushBall (x : E4) : E4 :=
  if h : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = x then
    conePoint T h.choose (push h.choose_spec.choose) else x

/-- In the cones the coordinates are pushed. -/
theorem pushBall_conePoint (i : Fin n) {p : ℂ × ℂ} (hp : 1 < ‖p.1‖) :
    pushBall T (conePoint T i p) = conePoint T i (push p) := by
  have h : ∃ (j : Fin n) (q : ℂ × ℂ), 1 < ‖q.1‖ ∧ conePoint T j q = conePoint T i p :=
    ⟨i, p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := conePoint_injective T h.choose_spec.choose_spec.1 hp
    h.choose_spec.choose_spec.2
  exact (dif_pos h).trans (congrArg₂ (fun j q => conePoint T j (push q)) h1 h2)

/-- Off the cones nothing is moved. -/
theorem pushBall_of_notMem {x : E4}
    (h : ∀ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ → conePoint T i p ≠ x) : pushBall T x = x :=
  dif_neg fun ⟨i, p, hp, he⟩ => h i p hp he

/-- Norms are kept. -/
theorem norm_pushBall (x : E4) : ‖pushBall T x‖ = ‖x‖ := by
  by_cases h : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := h
    rw [pushBall_conePoint T i hp, norm_conePoint, norm_conePoint, push_fst]
  · push Not at h
    rw [pushBall_of_notMem T h]

/-- The map of the ball is injective. -/
theorem pushBall_injective : Function.Injective (pushBall T) := by
  have key : ∀ (i : Fin n) (p : ℂ × ℂ) (y : E4), 1 < ‖p.1‖ →
      pushBall T (conePoint T i p) = pushBall T y → conePoint T i p = y := by
    intro i p y hp e
    rw [pushBall_conePoint T i hp] at e
    by_cases h : ∃ (j : Fin n) (q : ℂ × ℂ), 1 < ‖q.1‖ ∧ conePoint T j q = y
    · obtain ⟨j, q, hq, rfl⟩ := h
      rw [pushBall_conePoint T j hq] at e
      obtain ⟨rfl, h2⟩ := conePoint_injective T (by simpa) (by simpa) e
      rw [push_injective h2]
    · push Not at h
      rw [pushBall_of_notMem T h] at e
      exact absurd e (h i _ (by simpa))
  intro x y e
  by_cases hx : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    exact key i p y hp e
  by_cases hy : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = y
  · obtain ⟨i, p, hp, rfl⟩ := hy
    exact (key i p x hp e.symm).symm
  push Not at hx hy
  rwa [pushBall_of_notMem T hx, pushBall_of_notMem T hy] at e

/-- The map of the ball is surjective. -/
theorem pushBall_surjective : Function.Surjective (pushBall T) := fun x => by
  by_cases hx : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = x
  · obtain ⟨i, q, hq, rfl⟩ := hx
    obtain ⟨p, rfl⟩ := exists_push_eq (Or.inl hq)
    exact ⟨_, pushBall_conePoint T i hq⟩
  · push Not at hx
    exact ⟨x, pushBall_of_notMem T hx⟩

/-- The open ball is carried onto itself. -/
theorem image_pushBall : pushBall T '' ball 0 1 = ball 0 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [mem_ball_zero_iff, norm_pushBall, ← mem_ball_zero_iff]
  · intro hx
    obtain ⟨y, rfl⟩ := pushBall_surjective T x
    exact ⟨y, by rwa [mem_ball_zero_iff, norm_pushBall, ← mem_ball_zero_iff] at hx, rfl⟩

/-- The map of the ball is continuous. -/
theorem continuousOn_pushBall : ContinuousOn (pushBall T) (ball 0 1) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := h
    let U : Set (ℂ × ℂ) := {q | 1 < ‖q.1‖}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
    have hc : ContinuousOn (conePoint T i) U :=
      (continuousOn_conePoint T i).mono fun q hq => le_of_lt (α := ℝ) hq
    have he := InvarianceOfDomain.isOpenEmbedding_domRestrict (E := ℂ × ℂ) (F := E4)
      (by simp [Complex.finrank_real_complex]) hU hc
      fun p hp q hq e => (conePoint_injective T hp hq e).2
    refine (he.continuousAt_iff (x := ⟨p, hp⟩)).1 (Continuous.continuousAt ?_)
    have h1 : Continuous fun q : U => conePoint T i (push q) :=
      hc.comp_continuous (continuous_push.comp continuous_subtype_val) fun q => q.2
    exact h1.congr fun q => (pushBall_conePoint T i q.2).symm
  · push Not at h
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    -- near `x` only a compact part of the cones is moved
    obtain ⟨ρ, hρ, hxρ⟩ : ∃ ρ, 1 < ρ ∧ ‖x‖ < collarRadius ρ := by
      have ht : ∀ᶠ r in 𝓝 (1 : ℝ), ‖x‖ < collarRadius r :=
        Canon.Link.continuous_collarRadius_comp.eventually_const_lt
          (by rwa [Canon.Link.collarRadius_one])
      exact ((eventually_nhdsWithin_of_forall (s := Ioi (1 : ℝ)) fun _ h => h).and
        (nhdsWithin_le_nhds ht)).exists
    let K : Set E4 := ⋃ i, conePoint T i ''
      {p | p.1 ∈ closedBall (0 : ℂ) 2 \ ball 0 ρ ∧ p.2 ∈ closedBall (0 : ℂ) (ρ - 1)⁻¹}
    have hK : IsCompact K := isCompact_iUnion fun i =>
      (((isCompact_closedBall _ _).diff isOpen_ball).prod
        (isCompact_closedBall _ _)).image_of_continuousOn
          ((continuousOn_conePoint T i).mono fun p hp => by
            have := hp.1.2
            rw [mem_ball_zero_iff, not_lt] at this
            exact hρ.le.trans this)
    have hxK : x ∉ K := fun hm => by
      obtain ⟨i, p, ⟨⟨-, hp⟩, -⟩, he⟩ := mem_iUnion.1 hm
      rw [mem_ball_zero_iff, not_lt] at hp
      exact h i p (hρ.trans_le hp) he
    refine continuousAt_id.congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK,
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxρ)] with y hyK hyρ
    by_cases hy : ∃ (i : Fin n) (p : ℂ × ℂ), 1 < ‖p.1‖ ∧ conePoint T i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [mem_ball_zero_iff, norm_conePoint, collarRadius_lt_iff (by linarith) (by linarith)] at hyρ
      rw [pushBall_conePoint T i hp, push_eq_self, id]
      by_contra hlt
      rw [not_le] at hlt
      refine hyK (mem_iUnion.2 ⟨i, p, ⟨⟨mem_closedBall_zero_iff.2 ?_, ?_⟩,
        mem_closedBall_zero_iff.2 ?_⟩, rfl⟩)
      · nlinarith [norm_nonneg p.2]
      · rw [mem_ball_zero_iff, not_lt]
        exact hyρ.le
      · rw [← one_div, le_div_iff₀ (by linarith)]
        nlinarith [norm_nonneg p.2]
    · push Not at hy
      exact (pushBall_of_notMem T hy).symm

end Published2.Links.Kirby

end

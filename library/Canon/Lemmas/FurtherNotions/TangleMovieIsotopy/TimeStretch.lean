/-
A change of the time over two discs, by which a sphere and a cap exchange their turns.
-/
import Canon.Lemmas.Manifold.TimeChange
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.BirthAt
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.SphereLevels

/-!
# Changes of the time over two discs

A circle is born and dies over one disc, and another circle is born over a second disc.  The order
of these events is free: over the first disc they are delayed, over the second one they are
advanced, and in between the two changes of the time fade away.

## Main definitions and results

* `FurtherNotions.bornTime`: the time of a cap whose circle is born between relabellings.
* `FurtherNotions.thenStill`: a time after which nothing happens for a while.
* `FurtherNotions.exists_timeMotion`: the motion that exchanges the order of the events.
-/

open Diagram Function Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-! ### Times -/

/-- The time of a cap while its circle is born, between relabellings. -/
noncomputable def bornTime : ℝ → ℝ :=
  inTurn (inTurn (fun _ => 0) (inTurn (inTurn (fun _ => 0) id) fun _ => 1)) fun _ => 1

/-- The time `f`, followed `n` times by the constant `a`, each of them in one half of the time. -/
noncomputable def thenStill (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (fun f => inTurn f fun _ => a)^[n] f

theorem thenStill_succ (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    thenStill (n + 1) a f t = if 2 ^ (n + 1) * t ≤ 1 then f (2 ^ (n + 1) * t) else a := by
  induction n generalizing t with
  | zero =>
    have h : t ≤ 1 / 2 ↔ 2 * t ≤ 1 := by constructor <;> intro h <;> linarith
    simp [thenStill, inTurn, ← h]
  | succ n ih =>
    have h : thenStill (n + 2) a f t = inTurn (thenStill (n + 1) a f) (fun _ => a) t := by
      rw [thenStill, iterate_succ_apply']
      rfl
    have h2 : (2 : ℝ) ^ (n + 2) * t = 2 ^ (n + 1) * (2 * t) := by ring
    rw [h, inTurn, ih, h2]
    split_ifs with h3 h4 h4 <;> try rfl
    have h5 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ one_le_two
    nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2 * t by linarith)]

theorem continuous_bornTime : Continuous bornTime := by
  refine continuous_inTurn (continuous_inTurn continuous_const (continuous_inTurn
    (continuous_inTurn continuous_const continuous_id rfl) continuous_const ?_) ?_)
      continuous_const ?_ <;> norm_num [inTurn]

theorem bornTime_lt {t : ℝ} (ht : t < 11 / 32) : bornTime t < 1 / 2 := by
  simp only [bornTime, inTurn, id]
  split_ifs <;> linarith

theorem lt_bornTime {t : ℝ} (ht : 11 / 32 < t) : 1 / 2 < bornTime t := by
  simp only [bornTime, inTurn, id]
  split_ifs <;> linarith

theorem bornTime_eq_one {t : ℝ} (ht : 3 / 8 ≤ t) : bornTime t = 1 := by
  simp only [bornTime, inTurn, id]
  split_ifs <;> linarith

/-- An increasing change of the time that stretches an interval by the factor `m` and moves nothing
before `0` and after `1`. -/
theorem exists_timeChange {a b m : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hm : 0 < m)
    (hmb : m * b < 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) ∧
      ∀ t ∈ Icc a b, θ t = m * t := by
  obtain ⟨f, hf, hf', hf0, hfa⟩ := exists_glue_affine (f := id) contDiff_id (fun t => by simp) hm 0
    ha (by simpa using mul_pos hm ha)
  obtain ⟨g, hg, hg', hgb, hg1⟩ := exists_glue_affine hf hf' one_pos 0 hb
    (by rw [hfa b hab]; linarith)
  refine ⟨g, hg, hg', fun t ht => ht.elim (fun ht => ?_) fun ht => ?_, fun t ht => ?_⟩
  · rw [hgb t (ht.trans (ha.le.trans hab)), hf0 t ht, id]
  · rw [hg1 t ht, one_mul, add_zero]
  · rw [hgb t ht.2, hfa t ht.1, add_zero]

/-! ### Changes of the time -/

/-- **A change of the time** that depends on the place is a diffeomorphism. -/
theorem exists_diffeomorph_of_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {σ : E × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ x t, 0 < deriv (fun t => σ (x, t)) t) (hs : ∀ x, Surjective fun t => σ (x, t)) :
    ∃ ψ : (E × ℝ) ≃ₘ⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ), ∀ p, ψ p = (p.1, σ p) := by
  obtain ⟨j, hj⟩ := Manifold.exists_diffeomorph_time (I := 𝓘(ℝ, E)) (σ := σ)
    (by rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]) hσ' hs
  have hd : ∀ g : ℝ × E → ℝ × E, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ g →
      ContDiff ℝ ∞ g := fun g hg => by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hg
  have hj' := hd _ j.symm.contMDiff
  refine ⟨{
    toFun := fun p => (p.1, σ p)
    invFun := fun p => (p.1, (j.symm (p.2, p.1)).1)
    left_inv := fun p => ?_
    right_inv := fun p => ?_
    contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_fst.prodMk hσ)
    contMDiff_invFun := contMDiff_iff_contDiff.2
      (contDiff_fst.prodMk (hj'.comp (contDiff_snd.prodMk contDiff_fst)).fst) }, fun p => rfl⟩
  · have h : j.symm (σ p, p.1) = (p.2, p.1) := by rw [← hj (p.2, p.1), j.symm_apply_apply]
    exact Prod.ext rfl (congrArg Prod.fst h)
  · have h := j.apply_symm_apply (p.2, p.1)
    rw [hj] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext rfl (Eq.trans ?_ h1)
    exact congrArg σ (Prod.ext h2.symm rfl)

/-- A smooth function on space that is `1` over the disc of radius `2` around the point `(a, 0)` and
`0` outside a larger disc. -/
private noncomputable def near (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - smoothStep 4 5 ((x 0 - a) ^ 2 + x 1 ^ 2)

private theorem contDiff_near (a : ℝ) : ContDiff ℝ ∞ (near a) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.sub ((contDiff_smoothStep 4 5).comp
    ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2)))

private theorem near_eq_one {a : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : (x 0 - a) ^ 2 + x 1 ^ 2 ≤ 4) : near a x = 1 := by
  rw [near, smoothStep_of_le (by norm_num) h, sub_zero]

private theorem near_eq_zero {a : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : 5 ≤ (x 0 - a) ^ 2 + x 1 ^ 2) : near a x = 0 := by
  rw [near, smoothStep_of_ge (by norm_num) h, sub_self]

private theorem near_mem (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : near a x ∈ Icc 0 1 :=
  ⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩

/-- The disc of radius `r` around `(a, 0)` in coordinates. -/
private theorem mem_vertCylinder_iff {a r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ vertCylinder (Metric.closedBall !₂[a, 0] r) ↔ (x 0 - a) ^ 2 + x 1 ^ 2 ≤ r ^ 2 := by
  rw [vertCylinder, mem_preimage, mem_closedBall_iff_norm,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp [vertProj]

private theorem zero_eq : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

/-- There is no circle at a negative level. -/
private theorem not_isLevel {a : ℝ} (ha : a < 0) (x : EuclideanSpace ℝ (Fin 3)) : ¬IsLevel a x :=
  fun h => by nlinarith [h.2, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **A sphere and a cap exchange their turns.**  Over the disc of radius `2` around the origin a
circle is born and dies, and over the disc around `(5, 0)` another one is born.  A motion of the
times leads from the order in which the sphere comes first to that in which the cap comes first. -/
theorem exists_timeMotion :
    ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧
      (∀ u, ∀ p ∉ vertCylinder (Metric.closedBall 0 10) ×ˢ Ioo 0 1, ψ u p = p) ∧
      (∀ u p, (ψ u p).1 = p.1) ∧
      (∀ x ∈ vertCylinder (Metric.closedBall 0 2), ∀ t,
        IsLevel (capProfile (thenStill 3 0 sphereTime t)) x ↔
          IsLevel (capProfile (sphereTime (ψ 1 (x, t)).2)) x) ∧
      ∀ x ∈ vertCylinder (Metric.closedBall !₂[5, 0] 2), ∀ t,
        IsLevel (capProfile (bornTime t)) (x - toR3 !₂[5, 0]) ↔
          IsLevel (capProfile (thenStill 6 1 bornTime (ψ 1 (x, t)).2)) (x - toR3 !₂[5, 0]) := by
  obtain ⟨θ, hθ, hθ', hθ0, hθm⟩ := exists_timeChange (a := 11 / 2048) (b := 11 / 256) (m := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η, hη, hη', hη0, hηm⟩ := exists_timeChange (a := 11 / 32) (b := 3 / 8) (m := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mθ := strictMono_of_deriv_pos hθ'
  have mη := strictMono_of_deriv_pos hη'
  let σ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun u p => p.2 + (smoothStep 0 1 u *
    near 0 p.1 * (θ p.2 - p.2) + smoothStep 0 1 u * near 5 p.1 * (η p.2 - p.2))
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => σ q.1 q.2 := by
    have h1 : ∀ a, ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        smoothStep 0 1 q.1 * near a q.2.1 := fun a =>
      ((contDiff_smoothStep 0 1).comp contDiff_fst).mul
        ((contDiff_near a).comp contDiff_snd.fst)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => q.2.2 := contDiff_snd.snd
    exact h2.add (((h1 0).mul ((hθ.comp h2).sub h2)).add ((h1 5).mul ((hη.comp h2).sub h2)))
  -- the two discs are disjoint
  have hdisj : ∀ x, near 0 x = 0 ∨ near 5 x = 0 := fun x => by
    by_cases h : 5 ≤ (x 0 - 0) ^ 2 + x 1 ^ 2
    · exact .inl (near_eq_zero h)
    · exact .inr (near_eq_zero (by nlinarith [sq_nonneg (x 0 - 5 / 2), sq_nonneg (x 1)]))
  have hfix : ∀ u x t, t ≤ 0 ∨ 1 ≤ t → σ u (x, t) = t := fun u x t ht => by
    simp [σ, hθ0 t ht, hη0 t ht]
  have hpos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ d, 0 < d → 0 < 1 + c * (d - 1) := fun c hc d hd => by
    rcases le_total c (1 / 2) with h | h <;> nlinarith [hc.1, hc.2, mul_nonneg hc.1 hd.le]
  have hσ' : ∀ u x t, 0 < deriv (fun t => σ u (x, t)) t := by
    intro u x t
    have hc : ∀ a, smoothStep 0 1 u * near a x ∈ Icc (0 : ℝ) 1 := fun a =>
      ⟨mul_nonneg (smoothStep_nonneg _ _ _) (near_mem a x).1,
        mul_le_one₀ (smoothStep_le_one _ _ _) (near_mem a x).1 (near_mem a x).2⟩
    have hd : HasDerivAt (fun t => σ u (x, t)) (1 + (smoothStep 0 1 u * near 0 x *
        (deriv θ t - 1) + smoothStep 0 1 u * near 5 x * (deriv η t - 1))) t :=
      (hasDerivAt_id t).add (((((hθ.differentiable (by simp)) t).hasDerivAt.sub
        (hasDerivAt_id t)).const_mul (smoothStep 0 1 u * near 0 x)).add
          ((((hη.differentiable (by simp)) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul
            (smoothStep 0 1 u * near 5 x)))
    rw [hd.deriv]
    rcases hdisj x with h | h
    · simpa [h] using hpos _ (hc 5) _ (hη' t)
    · simpa [h] using hpos _ (hc 0) _ (hθ' t)
  have hsurj : ∀ u x, Surjective fun t => σ u (x, t) := by
    intro u x y
    by_cases hy : y ≤ 0 ∨ 1 ≤ y
    · exact ⟨y, hfix u x y hy⟩
    rw [not_or, not_le, not_le] at hy
    have hcont : Continuous fun t => σ u (x, t) :=
      (hσ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).continuous
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show y ∈ Icc (σ u (x, 0)) (σ u (x, 1)) by
        rw [hfix u x 0 (.inl le_rfl), hfix u x 1 (.inr le_rfl)]
        exact ⟨hy.1.le, hy.2.le⟩)
    exact ⟨t, ht⟩
  choose ψ hψ using fun u => exists_diffeomorph_of_time (σ := σ u)
    (hσ.comp (contDiff_const.prodMk contDiff_id)) (hσ' u) (hsurj u)
  have h₀ : ∀ x ∈ vertCylinder (Metric.closedBall 0 2), ∀ t, (ψ 1 (x, t)).2 = θ t := by
    intro x hx t
    rw [zero_eq, mem_vertCylinder_iff zero_le_two] at hx
    have h1 : near 0 x = 1 := near_eq_one (by linarith)
    have h2 : near 5 x = 0 := (hdisj x).resolve_left (by simp [h1])
    simp [hψ, σ, h1, h2, smoothStep_of_ge]
  have h₅ : ∀ x ∈ vertCylinder (Metric.closedBall !₂[5, 0] 2), ∀ t, (ψ 1 (x, t)).2 = η t := by
    intro x hx t
    rw [mem_vertCylinder_iff zero_le_two] at hx
    have h1 : near 5 x = 1 := near_eq_one (by linarith)
    have h2 : near 0 x = 0 := (hdisj x).resolve_right (by simp [h1])
    simp [hψ, σ, h1, h2, smoothStep_of_ge]
  refine ⟨ψ, ?_, fun p => ?_, fun u p hp => ?_, fun u p => by rw [hψ], fun x hx t => ?_,
    fun x hx t => ?_⟩
  · simp only [hψ]
    exact contDiff_snd.fst.prodMk hσ
  · rw [hψ]
    exact Prod.ext rfl (by simp [σ, smoothStep_of_le])
  · rw [hψ]
    refine Prod.ext rfl ?_
    by_cases ht : p.2 ≤ 0 ∨ 1 ≤ p.2
    · exact hfix u p.1 p.2 ht
    rw [not_or, not_le, not_le] at ht
    have h : p.1 ∉ vertCylinder (Metric.closedBall 0 10) := fun h => hp ⟨h, ht⟩
    rw [zero_eq, mem_vertCylinder_iff (by norm_num), not_le] at h
    have h1 : near 0 p.1 = 0 := near_eq_zero (by linarith)
    have h2 : near 5 p.1 = 0 := near_eq_zero (by nlinarith [sq_nonneg (p.1 0 - 10)])
    simp [σ, h1, h2]
  · rw [h₀ x hx, thenStill_succ, show (2 : ℝ) ^ (2 + 1) = 8 by norm_num]
    have h1 : 11 / 256 ≤ θ t → 11 / 2048 ≤ t := fun h => mθ.le_iff_le.1
      (((hθm _ ⟨le_rfl, by norm_num⟩).trans (by norm_num)).trans_le h)
    have h2 : θ t ≤ 11 / 32 → t ≤ 11 / 256 := fun h => mθ.le_iff_le.1
      (h.trans_eq ((hθm _ ⟨by norm_num, le_rfl⟩).trans (by norm_num)).symm)
    by_cases ht : t ∈ Icc (11 / 2048) (11 / 256)
    · rw [hθm t ht, if_pos (by linarith [ht.2])]
    refine iff_of_false (not_isLevel (capProfile_neg ?_) x) (not_isLevel (capProfile_neg
      (sphereTime_lt fun h => ht ⟨h1 h.1, h2 h.2⟩)) x)
    split_ifs
    · exact sphereTime_lt fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
    · norm_num
  · rw [h₅ x hx, thenStill_succ, show (2 : ℝ) ^ (5 + 1) = 64 by norm_num]
    rcases lt_or_ge t (11 / 32) with ht | ht
    · have h : η t < 11 / 2048 := (mη ht).trans_eq
        ((hηm _ ⟨le_rfl, by norm_num⟩).trans (by norm_num))
      refine iff_of_false (not_isLevel (capProfile_neg (bornTime_lt ht)) _)
        (not_isLevel (capProfile_neg ?_) _)
      rw [if_pos (by linarith)]
      exact bornTime_lt (by linarith)
    rcases le_or_gt t (3 / 8) with ht' | ht'
    · rw [hηm t ⟨ht, ht'⟩, show 64 * (1 / 64 * t) = t by ring, if_pos (by linarith)]
    · have h : 3 / 512 < η t :=
        ((hηm _ ⟨by norm_num, le_rfl⟩).trans (by norm_num)).symm.trans_lt (mη ht')
      rw [bornTime_eq_one ht'.le]
      split_ifs
      · rw [bornTime_eq_one (by linarith)]
      · rfl

end FurtherNotions

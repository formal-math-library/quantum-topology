/-
Flat connections on a ball without a line or without a line and a half-line ending on it.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Intertwiner
import Mathlib.Analysis.Convex.Star

/-!
# The monodromy round a line

In a ball of `ℝ³` let `corner b` be the line `v₁ = v₂ = 0` and, if `b` holds, the half-line
`v₀ = v₂ = 0`, `v₁ ≥ 0` that ends on it.  A flat `SU(2)` connection on the complement has a
parallel frame off the half-plane `v₂ = 0`, `v₁ ≥ 0` and one near each part of the half-plane.
Above the half-plane they agree, below it they differ by constants: the monodromy.  It determines
the holonomies round the line and the half-line, and between two connections with conjugate
monodromies there are intertwiners.

## Main definitions

* `FurtherProofs.InstantonKnot.Model.IsLineMonodromy`: the frames and the monodromy.
* `FurtherProofs.InstantonKnot.Model.IsIntertwinerPair`: two orthogonal intertwiners.

## Main results

* `FurtherProofs.InstantonKnot.Model.exists_isLineMonodromy`: flat connections have a monodromy.
* `FurtherProofs.InstantonKnot.Model.IsLineMonodromy.eq_mul_of_line`: the holonomy round the line.
* `FurtherProofs.InstantonKnot.Model.IsLineMonodromy.eq_mul_of_halfLine`: the holonomy round the
  half-line.
* `FurtherProofs.InstantonKnot.Model.IsLineMonodromy.exists_isIntertwinerPair`: two intertwiners.
-/

open scoped Quaternion RealInnerProductSpace Real
open Set Metric SingularInstanton FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

/-- The line `v₁ = v₂ = 0` of `ℝ³` and, if `b` holds, the half-line `v₀ = v₂ = 0`, `v₁ ≥ 0`. -/
def corner (b : Prop) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 2 = 0 ∧ (v 1 = 0 ∨ b ∧ v 0 = 0 ∧ 0 ≤ v 1)}

/-- The part of a ball off the half-plane `v₂ = 0`, `v₁ ≥ 0`. -/
def slitBall (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ball 0 r ∩ {v | v 2 ≠ 0 ∨ v 1 < 0}

/-- The part of a ball where `v₁` is positive and, if `b` holds, `v₀` has the sign `s`. -/
def sideBall (b : Prop) (r s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ball 0 r ∩ {v | 0 < v 1 ∧ (b → 0 < s * v 0)}

variable {b : Prop} {r s : ℝ}

/-- The slit ball is open. -/
theorem isOpen_slitBall : IsOpen (slitBall r) :=
  isOpen_ball.inter ((isOpen_ne_fun (f := fun v : EuclideanSpace ℝ (Fin 3) => v 2) (by fun_prop)
    continuous_const).union (isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => v 1) (by fun_prop)
      continuous_const))

theorem isOpen_sideBall : IsOpen (sideBall b r s) := by
  by_cases hb : b
  · simp only [sideBall, hb, true_imp_iff]
    exact isOpen_ball.inter ((isOpen_lt continuous_const
      (g := fun v : EuclideanSpace ℝ (Fin 3) => v 1) (by fun_prop)).inter
        (isOpen_lt continuous_const (g := fun v : EuclideanSpace ℝ (Fin 3) => s * v 0)
          (by fun_prop)))
  · simp only [sideBall, hb, false_imp_iff, and_true]
    exact isOpen_ball.inter (isOpen_lt continuous_const
      (g := fun v : EuclideanSpace ℝ (Fin 3) => v 1) (by fun_prop))

theorem convex_sideBall : Convex ℝ (sideBall b r s) := by
  refine (convex_ball _ _).inter fun v hv w hw a c ha hc hac => ?_
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + c * y := fun hx hy => by
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show c = 1 by linarith] using hy
    · have := mul_pos ha hx
      have := mul_nonneg hc hy.le
      linarith
  refine ⟨by simpa using key hv.1 hw.1, fun hb => ?_⟩
  have := key (hv.2 hb) (hw.2 hb)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

theorem starConvex_slitBall (hr : 0 < r) :
    StarConvex ℝ (EuclideanSpace.single 1 (-(r / 2))) (slitBall r) := by
  intro v hv a c ha hc hac
  have h0 : (EuclideanSpace.single 1 (-(r / 2)) : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := by
    rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  refine ⟨convex_ball _ _ h0 hv.1 ha hc hac, ?_⟩
  rcases hc.eq_or_lt with rfl | hc
  · right
    simp [show a = 1 by linarith, hr]
  rcases hv.2 with h | h
  · left
    simp [hc.ne', h]
  · right
    have h1 := mul_neg_of_pos_of_neg hc h
    have h2 := mul_nonneg ha (half_pos hr).le
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true]
    linarith

theorem ball_diff_corner_subset {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 r \ corner b) :
    v ∈ slitBall r ∨ v ∈ sideBall b r 1 ∨ v ∈ sideBall b r (-1) := by
  by_cases h : v 2 ≠ 0 ∨ v 1 < 0
  · exact .inl ⟨hv.1, h⟩
  rw [not_or, not_not, not_lt] at h
  have h1 : 0 < v 1 := h.2.lt_of_ne' fun h1 => hv.2 ⟨h.1, .inl h1⟩
  by_cases hb : b ∧ v 0 < 0
  · exact .inr (.inr ⟨hv.1, h1, fun _ => by linarith [hb.2]⟩)
  · refine .inr (.inl ⟨hv.1, h1, fun hb' => ?_⟩)
    rw [one_mul]
    exact (not_lt.1 fun h0 => hb ⟨hb', h0⟩).lt_of_ne' fun h0 => hv.2 ⟨h.1, .inr ⟨hb', h0, h.2⟩⟩

theorem slitBall_subset : slitBall r ⊆ ball 0 r \ corner b := fun _ hv =>
  ⟨hv.1, fun h => hv.2.elim (fun h2 => h2 h.1) fun h1 => h.2.elim (fun h' => h1.ne h') fun h' =>
    h1.not_ge h'.2.2⟩

theorem sideBall_subset : sideBall b r s ⊆ ball 0 r \ corner b := fun v hv =>
  ⟨hv.1, fun h => h.2.elim (fun h' => hv.2.1.ne' h') fun h' => by simpa [h'.2.1] using hv.2.2 h'.1⟩

/-- The frames `g₀` off the half-plane and `g s` on the sides of the connection `α` agree above the
half-plane `v₂ = 0`, `v₁ ≥ 0` and differ below it by the constants `k s`. -/
structure IsLineMonodromy (α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ])
    (b : Prop) (r : ℝ) (g₀ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ])
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (k : ℝ → ℍ[ℝ]) : Prop where
  slit : IsFrameAlong (.id ℝ _) α (slitBall r) g₀
  side (s : ℝ) : IsFrameAlong (.id ℝ _) α (sideBall b r s) (g s)
  norm_eq_one (s : ℝ) : ‖k s‖ = 1
  above {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} : v ∈ sideBall b r s → 0 < v 2 → g s v = g₀ v
  below {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} : v ∈ sideBall b r s → v 2 < 0 → g s v = g₀ v * k s

variable {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]}

/-- Two frames on a connected open set differ by a constant. -/
theorem exists_eq_mul_of_isPreconnected {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℍ[ℝ]} {U W : Set F} {g g' : F → ℍ[ℝ]} (hα : IsConnectionOn α W)
    (hU : IsOpen U) (hc : IsPreconnected U) (hUW : U ⊆ W) (hg : IsFrameAlong (.id ℝ F) α U g)
    (hg' : IsFrameAlong (.id ℝ F) α U g') : ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ ∀ v ∈ U, g' v = g v * k := by
  obtain rfl | ⟨v₀, hv₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨1, by simp, by simp⟩
  refine ⟨star (g v₀) * g' v₀, by
    rw [norm_mul, norm_star, hg.norm_eq_one _ hv₀, hg'.norm_eq_one _ hv₀, one_mul], fun v hv => ?_⟩
  simpa using hg.eq_mul_of_isPreconnected (x := 0)
    ⟨hα.contDiffOn.mono hUW, fun x v hx => hα.re x v (hUW hx)⟩ hU hg' hU hc (by simp) hv₀ hv

/-- A flat connection on a star-shaped open set has a frame. -/
theorem exists_isFrameAlong_of_starConvex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {α : F → F →L[ℝ] ℍ[ℝ]} {U W : Set F} {c : F} (hα : IsConnectionOn α W)
    (hflat : ∀ x ∈ W, ∀ v w, formCurvature α x v w = 0) (hU : IsOpen U) (hUW : U ⊆ W)
    (hc : StarConvex ℝ c U) : ∃ g, IsFrameAlong (.id ℝ F) α U g := by
  refine (exists_isFrameAlong (j := .id ℝ F) (σ := fun y => y - c) (h := fun _ => 1)
    ⟨hα.contDiffOn.mono hUW, fun y v hy => hα.re y v (hUW hy)⟩ hU (fun y hy => hflat y (hUW hy))
    (fun y s => add_sub_right_comm y s c) (contDiff_id.sub contDiff_const) (fun y hy τ hτ => ?_)
    contDiffOn_const (by simp)).imp fun g hg => hg.1
  have h := hc.add_smul_sub_mem hy hτ.1 hτ.2
  convert h using 1
  simp only [ContinuousLinearMap.id_apply, sub_smul, one_smul]
  abel

/-- **Monodromy.**  A flat connection has frames as above. -/
theorem exists_isLineMonodromy (hr : 0 < r) (hα : IsConnectionOn α (ball 0 r \ corner b))
    (hflat : ∀ x ∈ ball 0 r \ corner b, ∀ v w, formCurvature α x v w = 0) :
    ∃ g₀ g k, IsLineMonodromy α b r g₀ g k := by
  obtain ⟨g₀, h₀⟩ := exists_isFrameAlong_of_starConvex hα hflat isOpen_slitBall slitBall_subset
    (starConvex_slitBall hr)
  have hup : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hlow : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have key : ∀ s, ∃ g k, IsFrameAlong (.id ℝ _) α (sideBall b r s) g ∧ ‖k‖ = 1 ∧
      (∀ v ∈ sideBall b r s, 0 < v 2 → g v = g₀ v) ∧
        ∀ v ∈ sideBall b r s, v 2 < 0 → g v = g₀ v * k := by
    intro s
    obtain ⟨f, hf⟩ : ∃ f, IsFrameAlong (.id ℝ _) α (sideBall b r s) f := by
      obtain he | ⟨c, hc⟩ := (sideBall b r s).eq_empty_or_nonempty
      · exact ⟨g₀, by simp [he], by simp [he], by simp [he]⟩
      · exact exists_isFrameAlong_of_starConvex hα hflat isOpen_sideBall sideBall_subset
          (convex_sideBall.starConvex hc)
    have hsub : ∀ {P : Set (EuclideanSpace ℝ (Fin 3))}, (∀ v ∈ P, v 2 ≠ 0) →
        sideBall b r s ∩ P ⊆ slitBall r := fun hP v hv => ⟨hv.1.1, .inl (hP v hv.2)⟩
    obtain ⟨a, ha, h1⟩ := exists_eq_mul_of_isPreconnected hα (isOpen_sideBall.inter hup)
      (convex_sideBall.inter (convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin 3) => v 2)
        ⟨by simp, by simp⟩ 0)).isPreconnected (inter_subset_left.trans sideBall_subset)
      (hf.mono inter_subset_left) (h₀.mono (hsub fun v hv => ne_of_gt hv))
    have hg := hf.mul_const isOpen_sideBall ha
    obtain ⟨k, hk, h2⟩ := exists_eq_mul_of_isPreconnected hα (isOpen_sideBall.inter hlow)
      (convex_sideBall.inter (convex_halfSpace_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => v 2)
        ⟨by simp, by simp⟩ 0)).isPreconnected (inter_subset_left.trans sideBall_subset)
      (h₀.mono (hsub fun v hv => ne_of_lt hv)) (hg.mono inter_subset_left)
    exact ⟨_, k, hg, hk, fun v hv h => (h1 v ⟨hv, h⟩).symm, fun v hv h => h2 v ⟨hv, h⟩⟩
  choose g k h1 h2 h3 h4 using key
  exact ⟨g₀, g, k, h₀, h1, h2, fun {s v} => h3 s v, fun {s v} => h4 s v⟩

/-- Intertwiners are determined locally. -/
theorem isIntertwiner_of_forall_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α β : F → F →L[ℝ] ℍ[ℝ]} {W : Set F} {u : F → ℍ[ℝ]}
    (h : ∀ v ∈ W, ∃ U, IsOpen U ∧ v ∈ U ∧ IsIntertwiner α β U u) : IsIntertwiner α β W u := by
  refine ⟨fun v hv => ?_, fun v w hv => ?_⟩
  · obtain ⟨U, hU, hvU, hu⟩ := h v hv
    exact (hu.contDiffOn.contDiffAt (hU.mem_nhds hvU)).contDiffWithinAt
  · obtain ⟨U, -, hvU, hu⟩ := h v hv
    exact hu.fderiv_eq v w hvU

variable {α' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]}
  {g₀ g₀' : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {g g' : ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
  {k k' : ℝ → ℍ[ℝ]}

/-- **Intertwiners from the monodromy.**  A unit quaternion which carries one monodromy to the other
one gives an intertwiner. -/
theorem IsLineMonodromy.exists_isIntertwiner (hα' : IsConnectionOn α' (ball 0 r \ corner b))
    (h : IsLineMonodromy α b r g₀ g k) (h' : IsLineMonodromy α' b r g₀' g' k') :
    ∃ f f' : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ],
      (∀ v ∈ ball 0 r \ corner b, ‖f v‖ = 1 ∧ ‖f' v‖ = 1) ∧
      ∀ q : ℍ[ℝ], ‖q‖ = 1 → (∀ s, s = 1 ∨ b ∧ s = -1 → k s * q = q * k' s) →
        IsIntertwiner α α' (ball 0 r \ corner b) fun v => f v * q * star (f' v) := by
  classical
  let F (g₀ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ])
      (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
    if v ∈ slitBall r then g₀ v else if v ∈ sideBall b r 1 then g 1 v else g (-1) v
  have hF : ∀ {α g₀ g k}, IsLineMonodromy α b r g₀ g k →
      ∀ v ∈ ball 0 r \ corner b, ‖F g₀ g v‖ = 1 := by
    intro α g₀ g k h v hv
    simp only [F]
    split_ifs with h1 h2
    · exact h.slit.norm_eq_one v h1
    · exact (h.side 1).norm_eq_one v h2
    · exact (h.side (-1)).norm_eq_one v (((ball_diff_corner_subset hv).resolve_left h1).resolve_left
        h2)
  refine ⟨F g₀ g, F g₀' g', fun v hv => ⟨hF h v hv, hF h' v hv⟩, fun q hq hk =>
    isIntertwiner_of_forall_mem fun v hv => ?_⟩
  have hre : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))}, U ⊆ ball 0 r \ corner b →
      ∀ x ∈ U, ∀ w, (α' x w).re = 0 := fun hU x hx w => hα'.re x w (hU hx)
  by_cases h0 : v ∈ slitBall r
  · exact ⟨_, isOpen_slitBall, h0, ((h.slit.mul_const isOpen_slitBall hq).isIntertwiner
      isOpen_slitBall h'.slit (hre slitBall_subset)).congr isOpen_slitBall fun w hw => by
        simp only [F, if_pos hw]⟩
  -- on a side
  have hside : ∀ s, s = 1 ∨ b ∧ s = -1 → ∀ w ∈ sideBall b r s, w ∈ slitBall r →
      F g₀ g w * q * star (F g₀' g' w) = g s w * q * star (g' s w) := by
    intro s hs w hw hw0
    simp only [F, if_pos hw0]
    rcases lt_trichotomy (w 2) 0 with h2 | h2 | h2
    · rw [h.below hw h2, h'.below hw h2, star_mul, ← mul_assoc, mul_assoc (g₀ w) (k s) q, hk s hs,
        mul_assoc (g₀ w) _ (star (k' s)), mul_assoc q, mul_star_of_norm_eq_one (h'.norm_eq_one s),
        mul_one]
    · exact absurd hw0.2 (by simp [h2, hw.2.1.le])
    · rw [h.above hw h2, h'.above hw h2]
  have hint : ∀ s, IsIntertwiner α α' (sideBall b r s) fun v => g s v * q * star (g' s v) :=
    fun s => ((h.side s).mul_const isOpen_sideBall hq).isIntertwiner isOpen_sideBall (h'.side s)
      (hre sideBall_subset)
  by_cases h1 : v ∈ sideBall b r 1
  · refine ⟨_, isOpen_sideBall, h1, (hint 1).congr isOpen_sideBall fun w hw => ?_⟩
    by_cases hw0 : w ∈ slitBall r
    · exact hside 1 (.inl rfl) w hw hw0
    · simp only [F, if_neg hw0, if_pos hw]
  · have h2 := ((ball_diff_corner_subset hv).resolve_left h0).resolve_left h1
    have hb : b := by
      by_contra hb
      exact h1 ⟨h2.1, h2.2.1, fun h => absurd h hb⟩
    refine ⟨_, isOpen_sideBall, h2, (hint (-1)).congr isOpen_sideBall fun w hw => ?_⟩
    by_cases hw0 : w ∈ slitBall r
    · exact hside (-1) (.inr ⟨hb, rfl⟩) w hw hw0
    · have hw1 : w ∉ sideBall b r 1 := fun h => by linarith [h.2.2 hb, hw.2.2 hb]
      simp only [F, if_neg hw0, if_neg hw1]

section Holonomy

variable {ℓ ℓ' : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℍ[ℝ]}

/-- Along a curve in the domain of a frame a solution of the equation of parallel transport is a
constant multiple of the frame. -/
theorem _root_.FurtherProofs.PropertyP.IsFrameAlong.star_mul_eq_along {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : F → F →L[ℝ] ℍ[ℝ]} {U : Set F} {g : F → ℍ[ℝ]}
    (hg : IsFrameAlong (.id ℝ F) α U g) (hU : IsOpen U) (hre : ∀ x ∈ U, ∀ v, (α x v).re = 0)
    {ℓ ℓ' : ℝ → F} {u : ℝ → ℍ[ℝ]} (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hu : ∀ t, HasDerivAt u (-(α (ℓ t) (ℓ' t)) * u t) t) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ℓ t ∈ U) :
    star (g (ℓ b)) * u b = star (g (ℓ a)) * u a := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => star (g (ℓ t)) * u t) 0 t := fun t ht => by
    have h1 := ((hg.contDiffOn.contDiffAt (hU.mem_nhds (h t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hℓ t)
    refine ((hasDerivAt_star h1).mul (hu t)).congr_deriv ?_
    have h2 := hg.fderiv_eq (ℓ t) (ℓ' t) (h t ht)
    rw [ContinuousLinearMap.id_apply] at h2
    rw [h2, star_neg, star_mul, Quaternion.star_eq_neg.2 (hre _ (h t ht) _)]
    simp [mul_assoc]
  exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

/-- The sine is positive on the first half of the circle and negative on the second one. -/
theorem sin_pos_and_neg : (∀ t ∈ Ioo 0 π, 0 < Real.sin t) ∧ ∀ t ∈ Ioo π (2 * π), Real.sin t < 0 :=
  ⟨fun _ => Real.sin_pos_of_mem_Ioo, fun t ht => by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])⟩

/-- The holonomy round the line is conjugate to the inverse of the monodromy. -/
theorem IsLineMonodromy.eq_mul_of_line (h : IsLineMonodromy α b r g₀ g k)
    (hα : IsConnectionOn α (ball 0 r \ corner b)) (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hu : ∀ t, HasDerivAt u (-(α (ℓ t) (ℓ' t)) * u t) t) (hu0 : u 0 = 1) {c ρ : ℝ} (hρ : 0 < ρ)
    (hc : b → 0 < s * c) (hr : ∀ t, ℓ t ∈ ball 0 r) (h0 : ∀ t, ℓ t 0 = c)
    (h1 : ∀ t, ℓ t 1 = ρ * Real.cos t) (h2 : ∀ t, ℓ t 2 = ρ * Real.sin t) :
    ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ u (2 * π) = w * star (k s) * star w := by
  have hπ := Real.pi_pos
  have hside : ∀ t, 0 < Real.cos t → ℓ t ∈ sideBall b r s := fun t ht =>
    ⟨hr t, by rw [mem_ofPred_eq, h0, h1]; exact ⟨by positivity, hc⟩⟩
  have hslit : ∀ t, Real.sin t ≠ 0 ∨ Real.cos t < 0 → ℓ t ∈ slitBall r := fun t ht =>
    ⟨hr t, by
      rw [mem_ofPred_eq, h1, h2]
      exact ht.imp (mul_ne_zero hρ.ne') (mul_neg_of_pos_of_neg hρ)⟩
  have s1 := (h.side s).star_mul_eq_along isOpen_sideBall
    (fun x hx v => hα.re x v (sideBall_subset hx)) hℓ hu (a := 0) (b := π / 4) (by positivity)
      fun t ht => hside t (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have s2 := h.slit.star_mul_eq_along isOpen_slitBall
    (fun x hx v => hα.re x v (slitBall_subset hx)) hℓ hu (a := π / 4) (b := 7 * π / 4)
    (by linarith) fun t ht => hslit t (by
      rcases lt_trichotomy t π with h | rfl | h
      · exact .inl (sin_pos_and_neg.1 t ⟨by linarith [ht.1], h⟩).ne'
      · exact .inr (by simp)
      · exact .inl (sin_pos_and_neg.2 t ⟨h, by linarith [ht.2]⟩).ne)
  have hcos : ∀ t ∈ Icc (7 * π / 4) (2 * π), 0 < Real.cos t := fun t ht => by
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have s3 := (h.side s).star_mul_eq_along isOpen_sideBall
    (fun x hx v => hα.re x v (sideBall_subset hx)) hℓ hu (a := 7 * π / 4) (b := 2 * π)
    (by linarith) fun t ht => hside t (hcos t ht)
  have hend : ℓ (2 * π) = ℓ 0 := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [h.above (hside _ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)) (by
    rw [h2]
    exact mul_pos hρ (sin_pos_and_neg.1 _ ⟨by positivity, by linarith⟩)), hu0, mul_one] at s1
  rw [h.below (hside _ (hcos _ ⟨le_rfl, by linarith⟩)) (by
    rw [h2]
    exact mul_neg_of_pos_of_neg hρ (sin_pos_and_neg.2 _ ⟨by linarith, by linarith⟩)), hend,
    star_mul, mul_assoc, s2, s1] at s3
  have h3 : ‖g s (ℓ 0)‖ = 1 := (h.side s).norm_eq_one _ (hside 0 (by simp))
  refine ⟨_, h3, ?_⟩
  rw [mul_assoc, ← s3, ← mul_assoc, mul_star_of_norm_eq_one h3, one_mul]

/-- The holonomy round the half-line is conjugate to the quotient of the monodromies on the two
sides. -/
theorem IsLineMonodromy.eq_mul_of_halfLine (h : IsLineMonodromy α b r g₀ g k)
    (hα : IsConnectionOn α (ball 0 r \ corner b)) (hℓ : ∀ t, HasDerivAt ℓ (ℓ' t) t)
    (hu : ∀ t, HasDerivAt u (-(α (ℓ t) (ℓ' t)) * u t) t) (hu0 : u 0 = 1) {c ρ : ℝ} (hρ : 0 < ρ)
    (hc : 0 < c) (hr : ∀ t, ℓ t ∈ ball 0 r) (h0 : ∀ t, ℓ t 0 = ρ * Real.cos t)
    (h1 : ∀ t, ℓ t 1 = c) (h2 : ∀ t, ℓ t 2 = ρ * Real.sin t) :
    ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ u (2 * π) = w * (star (k 1) * k (-1)) * star w := by
  have hπ := Real.pi_pos
  have hside : ∀ s t, 0 < s * Real.cos t → ℓ t ∈ sideBall b r s := fun s t ht =>
    ⟨hr t, by
      rw [mem_ofPred_eq, h0, h1, mul_left_comm]
      exact ⟨hc, fun _ => mul_pos hρ ht⟩⟩
  have hslit : ∀ t, Real.sin t ≠ 0 → ℓ t ∈ slitBall r := fun t ht =>
    ⟨hr t, by
      rw [mem_ofPred_eq, h2]
      exact .inl (mul_ne_zero hρ.ne' ht)⟩
  have hpos : ∀ t ∈ Icc 0 (π / 4), ℓ t ∈ sideBall b r 1 := fun t ht => hside 1 t (by
    rw [one_mul]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hneg : ∀ t ∈ Icc (3 * π / 4) (5 * π / 4), ℓ t ∈ sideBall b r (-1) := fun t ht =>
    hside (-1) t (by
      rw [neg_one_mul, neg_pos]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2]))
  have hpos' : ∀ t ∈ Icc (7 * π / 4) (2 * π), ℓ t ∈ sideBall b r 1 := fun t ht => hside 1 t (by
    rw [one_mul, ← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hstep : ∀ s {t t' : ℝ}, t ≤ t' → (∀ x ∈ Icc t t', ℓ x ∈ sideBall b r s) →
      star (g s (ℓ t')) * u t' = star (g s (ℓ t)) * u t := fun s _ _ =>
    (h.side s).star_mul_eq_along isOpen_sideBall (fun x hx v => hα.re x v (sideBall_subset hx)) hℓ
      hu
  have hstep₀ : ∀ {t t' : ℝ}, t ≤ t' → (∀ x ∈ Icc t t', Real.sin x ≠ 0) →
      star (g₀ (ℓ t')) * u t' = star (g₀ (ℓ t)) * u t := fun htt ht =>
    h.slit.star_mul_eq_along isOpen_slitBall (fun x hx v => hα.re x v (slitBall_subset hx)) hℓ
      hu htt fun x hx => hslit x (ht x hx)
  have hup : ∀ t ∈ Ioo 0 π, 0 < ℓ t 2 := fun t ht => by
    rw [h2]
    exact mul_pos hρ (sin_pos_and_neg.1 t ht)
  have hlow : ∀ t ∈ Ioo π (2 * π), ℓ t 2 < 0 := fun t ht => by
    rw [h2]
    exact mul_neg_of_pos_of_neg hρ (sin_pos_and_neg.2 t ht)
  have s1 := hstep 1 (by positivity) hpos
  have s2 := hstep₀ (t := π / 4) (t' := 3 * π / 4) (by linarith) fun t ht =>
    (sin_pos_and_neg.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have s3 := hstep (-1) (by linarith) hneg
  have s4 := hstep₀ (t := 5 * π / 4) (t' := 7 * π / 4) (by linarith) fun t ht =>
    (sin_pos_and_neg.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne
  have s5 := hstep 1 (by linarith) hpos'
  have hend : ℓ (2 * π) = ℓ 0 := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [h.above (hpos _ ⟨by positivity, le_rfl⟩) (hup _ ⟨by positivity, by linarith⟩), hu0,
    mul_one] at s1
  rw [h.above (hneg _ ⟨le_rfl, by linarith⟩) (hup _ ⟨by positivity, by linarith⟩), s2, s1,
    h.below (hneg _ ⟨by linarith, le_rfl⟩) (hlow _ ⟨by linarith, by linarith⟩), star_mul,
    mul_assoc] at s3
  rw [h.below (hpos' _ ⟨le_rfl, by linarith⟩) (hlow _ ⟨by linarith, by linarith⟩), hend, star_mul,
    mul_assoc, s4] at s5
  have h3 : ‖g 1 (ℓ 0)‖ = 1 := (h.side 1).norm_eq_one _ (hpos 0 ⟨le_rfl, by positivity⟩)
  refine ⟨_, h3, ?_⟩
  rw [← one_mul (u (2 * π)), ← mul_star_of_norm_eq_one h3, mul_assoc, s5, mul_assoc, mul_assoc,
    ← s3, ← mul_assoc (k (-1)), mul_star_of_norm_eq_one (h.norm_eq_one _), one_mul]

end Holonomy

/-- Two imaginary quaternions of norm one are conjugate. -/
theorem exists_mul_eq_mul {p p' : ℍ[ℝ]} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (h : p.re = 0)
    (h' : p'.re = 0) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ p * q = q * p' := by
  have hsq : ∀ {p : ℍ[ℝ]}, ‖p‖ = 1 → p.re = 0 → p * p = -1 := fun {p} hp h => by
    have h1 := Quaternion.self_mul_star p
    rw [Quaternion.star_eq_neg.2 h, mul_neg, Quaternion.normSq_eq_norm_mul_self, hp, mul_one,
      Quaternion.coe_one] at h1
    rw [← h1, neg_neg]
  obtain ⟨q, hq⟩ : ∃ q : ℍ[ℝ], q - p * q * p' ≠ 0 := by
    by_contra! hc
    have h1 : ∀ q, p * q = -(q * p') := fun q => by
      conv_lhs => rw [sub_eq_zero.1 (hc q)]
      rw [← mul_assoc, ← mul_assoc, hsq hp h, neg_one_mul, neg_mul]
    have h2 : ∀ q, p * q = q * p := fun q => by
      have := h1 1
      rw [mul_one, one_mul] at this
      rw [h1, this, mul_neg]
    have a := congrArg (fun q : ℍ[ℝ] => q.imJ) (h2 (imUnit 0))
    have b := congrArg (fun q : ℍ[ℝ] => q.imK) (h2 (imUnit 0))
    have c := congrArg (fun q : ℍ[ℝ] => q.imK) (h2 (imUnit 1))
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at a b c
    simp [imUnit] at a b c
    have : p = 0 := QuaternionAlgebra.ext h (by change p.imI = 0; linarith)
      (by change p.imJ = 0; linarith) (by change p.imK = 0; linarith)
    simp [this] at hp
  refine ⟨‖q - p * q * p'‖⁻¹ • (q - p * q * p'), by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)], ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, hsq hp h,
    mul_assoc _ p' p', hsq hp' h', neg_one_mul, neg_mul, mul_neg_one, sub_neg_eq_add,
    sub_neg_eq_add, add_comm]

/-- Two intertwiners which at each point are two orthogonal quaternions of norm one. -/
structure IsIntertwinerPair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α β : F → F →L[ℝ] ℍ[ℝ]) (W : Set F) (u v : F → ℍ[ℝ]) : Prop where
  left : IsIntertwiner α β W u
  right : IsIntertwiner α β W v
  norm_left {x : F} : x ∈ W → ‖u x‖ = 1
  norm_right {x : F} : x ∈ W → ‖v x‖ = 1
  inner_eq_zero {x : F} : x ∈ W → ⟪u x, v x⟫ = 0

/-- **Two intertwiners.**  Between two connections whose monodromy round the line is imaginary, or
`-1`, and `-1` round the half-line, there are two orthogonal intertwiners. -/
theorem IsLineMonodromy.exists_isIntertwinerPair (hα' : IsConnectionOn α' (ball 0 r \ corner b))
    (h : IsLineMonodromy α b r g₀ g k) (h' : IsLineMonodromy α' b r g₀' g' k')
    (hk : (k 1).re = 0 ∧ (k' 1).re = 0 ∧ (b → k (-1) = -k 1 ∧ k' (-1) = -k' 1) ∨
      ¬b ∧ k 1 = -1 ∧ k' 1 = -1) :
    ∃ u v, IsIntertwinerPair α α' (ball 0 r \ corner b) u v := by
  obtain ⟨f, f', hf, hu⟩ := h.exists_isIntertwiner hα' h'
  obtain ⟨q, q', hq, hq', ho, hkq, hkq'⟩ : ∃ q q' : ℍ[ℝ], ‖q‖ = 1 ∧ ‖q'‖ = 1 ∧ ⟪q, q'⟫ = 0 ∧
      (∀ s, s = 1 ∨ b ∧ s = -1 → k s * q = q * k' s) ∧
        ∀ s, s = 1 ∨ b ∧ s = -1 → k s * q' = q' * k' s := by
    rcases hk with ⟨h1, h1', h2⟩ | ⟨hb, h1, h1'⟩
    · obtain ⟨q, hq, hkq⟩ := exists_mul_eq_mul (h.norm_eq_one 1) (h'.norm_eq_one 1) h1 h1'
      refine ⟨q, k 1 * q, hq, by rw [norm_mul, h.norm_eq_one, hq, one_mul], by
        rw [real_inner_comm, inner_mul_self_eq_zero h1], ?_, ?_⟩
      · rintro s (rfl | ⟨hb, rfl⟩)
        · exact hkq
        · rw [(h2 hb).1, (h2 hb).2, neg_mul, hkq, mul_neg]
      · rintro s (rfl | ⟨hb, rfl⟩)
        · rw [mul_assoc, ← hkq]
        · rw [(h2 hb).1, (h2 hb).2, neg_mul, mul_neg, mul_assoc, ← hkq]
    · refine ⟨1, imUnit 0, norm_one, norm_imUnit 0, by
        simp [Quaternion.inner_def, re_imUnit], ?_, ?_⟩ <;>
      · rintro s (rfl | ⟨hb', -⟩)
        · simp [h1, h1']
        · exact absurd hb' hb
  refine ⟨_, _, hu q hq hkq, hu q' hq' hkq', fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · simp [hf _ hx, hq]
  · simp [hf _ hx, hq']
  · rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two] at ho ⊢
    rw [← sub_mul, ← mul_sub, ← ho]
    simp [hf _ hx]

end FurtherProofs.InstantonKnot.Model

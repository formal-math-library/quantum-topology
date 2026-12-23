/-
The lifted resting braid with its elliptic strand is the closed braid of the word with the axis.
-/
import Canon.Lemmas.Braid.ConfLoop.PassOver
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.EllipseStrand
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.InnerReading

/-!
# The word read by the strands with the ellipse

Away from the rest the ellipse is pulled inside all strands where it is above them.  It then reads
`FloerLinks.GrigsbyNi.axisWord`: inwards under the lifted and over the other strands just after
the angle `0`, innermost during the word, and outwards over all just before the full turn.

## Main results

* `FloerLinks.GrigsbyNi.exists_isClosedBraid_axisWord`.
-/

noncomputable section

open Braid Braid.ClosedBraid Real
open scoped ContDiff Manifold

namespace FloerLinks.GrigsbyNi

variable {m n : ℕ} {θ₀ θ : ℝ}

/-- The radius of the ellipse pulled inside behind the axis. -/
def foldedRadius (m : ℕ) (θ₀ θ : ℝ) : ℝ :=
  plateau (-(1 / 2)) 0 θ * ellipseRadius m θ₀ θ + (1 - plateau (-(1 / 2)) 0 θ) * (1 / 2)

/-- The radii of all strands, the ellipse folded. -/
def foldedRadii (m : ℕ) (θ₀ : ℝ) (r : Fin m → ℝ → ℝ) : Option (Fin m) → ℝ → ℝ
  | none => foldedRadius m θ₀
  | some k => r k

/-- Near the angle zero nothing is folded. -/
theorem foldedRadius_of_cos_nonneg (h : 0 ≤ cos θ) :
    foldedRadius m θ₀ θ = ellipseRadius m θ₀ θ := by
  rw [foldedRadius, plateau_of_ge (by norm_num) h]
  ring

/-- Outside the middle of the rest the folded ellipse is inside all strands. -/
theorem foldedRadius_lt_one (hθ₀ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) (h : cos θ ≤ cos (θ₀ / 2)) :
    foldedRadius m θ₀ θ < 1 := by
  rcases le_or_gt (cos θ) (-(1 / 2)) with hθ | hθ
  · rw [foldedRadius, plateau_of_le (by norm_num) hθ]
    norm_num
  · have hs := sin_half_le_abs_sin hθ₀ h hθ.le
    have hs0 : 0 < sin (θ₀ / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2, pi_gt_three])
    have hU : ellipseRadius m θ₀ θ < 1 := by
      rw [ellipseRadius, flatness_mul, div_lt_one (ellipseNorm_pos (flatness_pos hθ₀).ne')]
      linarith [abs_sin_le_ellipseNorm (e := flatness m θ₀) (θ := θ)]
    obtain ⟨h0, h1⟩ := plateau_mem (-(1 / 2)) 0 θ
    rw [foldedRadius]
    rcases h0.lt_or_eq with hp | hp
    · linarith [mul_lt_mul_of_pos_left hU hp]
    · rw [← hp]; norm_num

/-- The half axis is less than `1`. -/
theorem flatness_lt_one : flatness m θ₀ < 1 := by
  rw [flatness, div_lt_one (by positivity)]
  linarith [sin_le_one (θ₀ / 2), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- In a quarter turn the radius of the ellipse falls. -/
theorem strictAntiOn_ellipseRadius (hθ₀ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    StrictAntiOn (ellipseRadius m θ₀) (Set.Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  set e := flatness m θ₀ with he
  have he0 : 0 < e := flatness_pos hθ₀
  have he1 : e < 1 := flatness_lt_one
  have hs : sin x < sin y :=
    strictMonoOn_sin ⟨by linarith [hx.1, pi_pos], hx.2⟩ ⟨by linarith [hy.1, pi_pos], hy.2⟩ hxy
  have hs0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  have hq : ellipseNorm e x < ellipseNorm e y := by
    refine (sq_lt_sq₀ (ellipseNorm_pos he0.ne').le (ellipseNorm_pos he0.ne').le).1 ?_
    rw [ellipseNorm_sq, ellipseNorm_sq, cos_sq', cos_sq']
    have h1 : 0 < (1 - e ^ 2) * (sin y ^ 2 - sin x ^ 2) :=
      mul_pos (by nlinarith) (by nlinarith)
    linarith
  exact div_lt_div_of_pos_left (mul_pos he0 (by positivity)) (ellipseNorm_pos he0.ne') hq

/-- Just after the angle zero the ellipse is below the lifted and above the other strands. -/
theorem ellipseHeight_mem (hθ₀ : θ₀ ∈ Set.Ioc (0 : ℝ) 1) (hθ : θ ∈ Set.Ioo 0 π) :
    1 ≤ ellipseHeight m θ₀ θ ∧ ellipseHeight m θ₀ θ < (m : ℝ) + 2 := by
  have hq := ellipseNorm_pos (θ := θ) (flatness_pos (m := m) hθ₀).ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : sin θ / ellipseNorm (flatness m θ₀) θ ≤ 1 :=
    (div_le_one hq).2 ((le_abs_self _).trans abs_sin_le_ellipseNorm)
  have h2 := div_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) hq
  rw [ellipseHeight]
  constructor <;> nlinarith

variable {w : List (Fin (m - 1) × Bool)} {r z : Fin m → ℝ → ℝ}

/-- The folded strands are homotopic to the strands with the ellipse. -/
theorem confHomotopic_folded (h : IsRestingLoop (strandPerm w) θ₀ r z) :
    ConfHomotopic (Equiv.optionCongr (strandPerm w)) (withEllipseRadius m θ₀ r)
      (withEllipseHeight m n θ₀ r z) (foldedRadii m θ₀ r) (withEllipseHeight m n θ₀ r z) := by
  have hc := isConfLoop_withEllipse (n := n) h
  have key : ∀ θ k, 0 < (ellipseRadius m θ₀ θ - r k θ) * (foldedRadius m θ₀ θ - r k θ) ∨
      ellipseHeight m θ₀ θ ≠
        liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z k θ := by
    intro θ k
    by_cases hθ : cos θ ≤ cos θ₀
    · refine Or.inr fun e => ?_
      rw [liftHeight_of_le h.angle hθ, ellipseHeight] at e
      have hq := ellipseNorm_pos (θ := θ) (flatness_pos (m := m) h.angle).ne'
      have h1 : sin θ / ellipseNorm (flatness m θ₀) θ ≤ 1 :=
        (div_le_one hq).2 ((le_abs_self _).trans abs_sin_le_ellipseNorm)
      nlinarith [(abs_le.1 (h.abs_le k θ)).2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · rw [not_le] at hθ
      rw [foldedRadius_of_cos_nonneg (le_trans (cos_rest_nonneg h.angle) hθ.le)]
      by_cases hr : ellipseRadius m θ₀ θ = r k θ
      · exact Or.inr (ellipse_apart h k θ hr)
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hr))
  refine ConfHomotopic.of_pattern hc ?_ hc.contDiff_z ?_ ?_ hc.shift_z fun θ a b hab => ?_
  · rintro (- | k)
    · exact ((contDiff_plateau _ _).mul (contDiff_ellipseRadius h.angle)).add
        ((contDiff_const.sub (contDiff_plateau _ _)).mul contDiff_const)
    · exact h.conf.contDiff_r k
  · rintro (- | k) θ
    · obtain ⟨h0, h1⟩ := plateau_mem (-(1 / 2)) 0 θ
      have := ellipseRadius_pos (m := m) (θ := θ) h.angle
      show 0 < foldedRadius m θ₀ θ
      rw [foldedRadius]
      rcases h0.lt_or_eq with hp | hp
      · nlinarith
      · rw [← hp]; norm_num
    · exact h.conf.pos k θ
  · rintro (- | k) θ
    · show foldedRadius m θ₀ (θ + 2 * π) = foldedRadius m θ₀ θ
      rw [foldedRadius, foldedRadius, plateau_add_two_pi, ellipse_add_two_pi.1]
    · exact h.conf.shift_r k θ
  · rcases a with - | a <;> rcases b with - | b
    · exact absurd rfl hab
    · exact (key θ b).imp id fun hz => mul_self_pos.2 (sub_ne_zero.2 hz)
    · exact (key θ a).imp (fun hp => hp.trans_le (le_of_eq (by
        simp [withEllipseRadius, foldedRadii]; ring)))
        fun hz => mul_self_pos.2 (sub_ne_zero.2 (Ne.symm hz))
    · rcases hc.ne_or_ne θ hab with hr | hz
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hr))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 hz))

/-- Where the cosine is at most that of `δ`. -/
theorem cos_le_of_mem_Icc {δ : ℝ} (h0 : 0 ≤ δ) (hθ : θ ∈ Set.Icc δ (2 * π - δ)) :
    cos θ ≤ cos δ := by
  rcases le_total θ π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi h0 h hθ.1
  · rw [← cos_two_pi_sub θ]
    exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [hθ.2])

/-- A rest just before the full turn. -/
theorem IsRestingLoop.rest_before {σ : Equiv.Perm (Fin m)} (h : IsRestingLoop σ θ₀ r z)
    (hθ : θ ∈ Set.Icc (2 * π - θ₀) (2 * π)) (k : Fin m) :
    r k θ = (m : ℝ) - (σ k : ℕ) ∧ z k θ = 0 := by
  have e : θ = θ - 2 * π + 2 * π := by ring
  rw [e, h.conf.shift_r, h.conf.shift_z]
  exact h.rest _ _ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])

/-- **The folded strands read the word with the axis.** -/
theorem readsOn_folded (hm₀ : 0 < m) (h : IsRestingLoop (strandPerm w) θ₀ r z)
    (hread : ReadsOn r z w (Equiv.refl (Fin m)) θ₀ (2 * π - θ₀)) :
    ReadsOn (foldedRadii m θ₀ r) (withEllipseHeight m n θ₀ r z) (axisWord w n)
      (outerSlots (Equiv.refl (Fin m))) 0 (2 * π) := by
  set R := foldedRadii m θ₀ r with hR
  set Z := withEllipseHeight m n θ₀ r z with hZ
  set a := (m : ℝ) - n + 1 / 2
  set D := (m : ℝ) + 2 with hD
  have hθ₀ := h.angle
  have hπ := pi_gt_three
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha0 : 0 < θ₀ / 2 := by linarith [hθ₀.1]
  have hc := (confHomotopic_folded (n := n) h).isConfLoop_right
  have hquarter : ∀ {x : ℝ}, x ∈ Set.Icc 0 (θ₀ / 2) → x ∈ Set.Icc 0 (π / 2) := fun hx =>
    ⟨hx.1, by linarith [hx.2, hθ₀.2]⟩
  have hcos0 : ∀ {x : ℝ}, x ∈ Set.Icc 0 (π / 2) → 0 ≤ cos x := fun hx =>
    cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have hfold : Set.EqOn (R none) (ellipseRadius m θ₀) (Set.Icc 0 (θ₀ / 2)) := fun x hx =>
    foldedRadius_of_cos_nonneg (hcos0 (hquarter hx))
  have hout0 : R none 0 = (m : ℝ) + 1 := by
    rw [hfold ⟨le_rfl, ha0.le⟩, ellipseRadius, ellipseNorm]
    simp [(flatness_pos (m := m) hθ₀).le, (flatness_pos (m := m) hθ₀).ne']
  have hzlow : ∀ {x : ℝ}, |x| ≤ θ₀ / 2 → ∀ k,
      Z (some k) x = D * (if (k : ℕ) < n then 1 else 0) := fun hx k => by
    have h1 := h.rest k _ (hx.trans (by linarith))
    show liftHeight a D θ₀ r z k _ = _
    rw [liftHeight_of_ge hθ₀ (cos_le_cos_of_abs_le (by linarith [hθ₀.2]) hx), h1.1, h1.2, zero_add,
      liftLevel_slot]
  -- inwards
  have hanti : StrictAntiOn (R none) (Set.Icc 0 (θ₀ / 2)) :=
    ((strictAntiOn_ellipseRadius hθ₀).mono fun x hx => hquarter hx).congr hfold.symm
  have hin : R none (θ₀ / 2) < 1 := foldedRadius_lt_one hθ₀ le_rfl
  obtain ⟨hread1, hslots1⟩ := readsOn_inward (R := R) (Z := Z) (n := n) ha0
    (hc.continuous_r none) hanti (by linarith) hin
    (fun x hx k => (h.rest k x (by rw [abs_of_nonneg hx.1]; linarith [hx.2])).1)
    (fun x hx k => by
      obtain ⟨h1, h2⟩ := ellipseHeight_mem (m := m) hθ₀
        (show x ∈ Set.Ioo 0 π from ⟨hx.1, by linarith [hx.2, hθ₀.2]⟩)
      rw [hzlow (by rw [abs_of_pos hx.1]; exact hx.2) k]
      show if _ then ellipseHeight m θ₀ x < _ else _ < ellipseHeight m θ₀ x
      split_ifs <;> simp only [mul_one, mul_zero] <;> linarith)
  -- the word, with the strand of the axis inside
  have hinner : ∀ x ∈ Set.Icc (θ₀ / 2) (2 * π - θ₀ / 2), ∀ k, R none x < R (some k) x :=
    fun x hx k => (foldedRadius_lt_one hθ₀ (cos_le_of_mem_Icc ha0.le hx)).trans_le
      (h.one_le k x)
  have hidle : IdleOn r (Equiv.refl (Fin m)) (θ₀ / 2) θ₀ := fun x hx i j hij => by
    rw [(h.rest i x (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).1,
      (h.rest j x (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).1]
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    linarith
  have hperm : ∀ k, slotsAfter w (Equiv.refl (Fin m)) k = strandPerm w k := fun k =>
    ((readsOn_strandPos w).monodromy_eq (isConfLoop_strandPos w) k).symm
  have hidle' : IdleOn r (slotsAfter w (Equiv.refl (Fin m))) (2 * π - θ₀) (2 * π - θ₀ / 2) :=
    fun x hx i j hij => by
    rw [(h.rest_before (θ := x) ⟨hx.1, by linarith [hx.2]⟩ i).1,
      (h.rest_before (θ := x) ⟨hx.1, by linarith [hx.2]⟩ j).1]
    rw [hperm, hperm] at hij
    have : ((strandPerm w i : ℕ) : ℝ) + 1 ≤ (strandPerm w j : ℕ) := by exact_mod_cast hij
    linarith
  have hlifted : ReadsOn r (fun k => Z (some k)) w (Equiv.refl (Fin m)) θ₀ (2 * π - θ₀) :=
    hread.congr (fun x hx k => rfl) fun x hx k =>
      liftHeight_of_le hθ₀ (cos_le_of_mem_Icc hθ₀.1.le hx) k
  have hread2 : ReadsOn R Z (w.map liftLetter) (innerSlots (Equiv.refl (Fin m))) (θ₀ / 2)
      (2 * π - θ₀ / 2) :=
    readsOn_liftLetter ((hlifted.extend_left (by linarith) hidle).extend_right
      (by linarith) hidle') hinner
  -- outwards
  set e₂ := innerSlots (slotsAfter w (Equiv.refl (Fin m))) with he₂
  have hslots2 : slotsAfter (w.map liftLetter) (innerSlots (Equiv.refl (Fin m))) = e₂ :=
    slotsAfter_map_liftLetter w _
  have hrefl : ∀ x, R none (2 * π - x) = R none x := fun x => by
    simp [hR, foldedRadii, foldedRadius, plateau, ellipseRadius, ellipseNorm]
  obtain ⟨τ, hτ, hτR⟩ : ∃ τ ∈ Set.Ioo 0 (θ₀ / 2), R none τ = (m : ℝ) + 1 / 2 :=
    intermediate_value_Ioo' ha0.le (hc.continuous_r none).continuousOn
      ⟨hin.trans (show (1 : ℝ) < (m : ℝ) + 1 / 2 by
          linarith [(show (1 : ℝ) ≤ m by exact_mod_cast hm₀)]),
        hout0.ge.trans_lt' (show (m : ℝ) + 1 / 2 < (m : ℝ) + 1 by linarith)⟩
  have hmem : ∀ {x}, x ∈ Set.Icc (2 * π - θ₀ / 2) (2 * π) →
      x ∈ Set.Icc (2 * π - θ₀) (2 * π) := fun hx => ⟨by linarith [hx.1], hx.2⟩
  have hback : ∀ {x}, x ∈ Set.Icc (2 * π - θ₀ / 2) (2 * π) → 2 * π - x ∈ Set.Icc 0 (θ₀ / 2) :=
    fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hαβ : 2 * π - θ₀ / 2 < 2 * π - τ := by linarith [hτ.2]
  have hsub : ∀ {x}, x ∈ Set.Icc (2 * π - θ₀ / 2) (2 * π - τ) →
      x ∈ Set.Icc (2 * π - θ₀ / 2) (2 * π) := fun hx => ⟨hx.1, by linarith [hx.2, hτ.1]⟩
  have hrk : ∀ {x}, x ∈ Set.Icc (2 * π - θ₀ / 2) (2 * π) → ∀ k,
      R (some k) x = (m : ℝ) - (strandPerm w k : ℕ) := fun hx k =>
    (h.rest_before (hmem hx) k).1
  obtain ⟨v, hv, hread3⟩ := exists_readsOn_of_pass_over (r := R) (z := Z) (none : Option (Fin m))
    (β := 2 * π - τ) hc.continuous_r (fun b hb => by
      obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 hb
      rw [hrefl, hτR, hrk (hsub ⟨hαβ.le, le_rfl⟩)]
      have : (0 : ℝ) ≤ (strandPerm w k : ℕ) := Nat.cast_nonneg _
      linarith) m (2 * π - θ₀ / 2) e₂ hαβ (by simp [he₂, innerSlots_none])
    (fun i j hij => hread2.idle_end i j (by rwa [hslots2]))
    (fun x hx b b' hb hb' hlt => by
      obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 hb
      obtain ⟨k', rfl⟩ := Option.ne_none_iff_exists'.1 hb'
      rw [hrk (hsub hx), hrk (hsub hx)]
      rwa [hrk (hsub ⟨le_rfl, hαβ.le⟩), hrk (hsub ⟨le_rfl, hαβ.le⟩)] at hlt)
    (fun b hb x hx y hy hxy => by
      obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 hb
      simp only
      rw [hrk (hsub hx), hrk (hsub hy), ← hrefl x, ← hrefl y]
      linarith [hanti (hback (hsub hy)) (hback (hsub hx)) (by linarith)])
    (fun x hx b hb => by
      obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 hb
      have hneg : sin x < 0 := by
        rw [← sin_sub_two_pi x]
        exact sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.2, hτ.1])
          (by linarith [hx.1, hθ₀.2])
      have h1 : D < ellipseHeight m θ₀ x := by
        have := div_neg_of_neg_of_pos hneg
          (ellipseNorm_pos (θ := x) (flatness_pos (m := m) hθ₀).ne')
        rw [ellipseHeight, hD]
        nlinarith
      show Z (some k) x < ellipseHeight m θ₀ x
      have e := hc.shift_z (some k) (x - 2 * π)
      rw [sub_add_cancel] at e
      refine lt_of_eq_of_lt (e.trans (hzlow
        (by rw [abs_of_nonpos (by linarith [(hsub hx).2])]; linarith [hx.1])
        (strandPerm w k))) ?_
      split_ifs <;> simp only [mul_one, mul_zero] <;> linarith)
  have hvw : v = outwardWord m := by
    refine List.map_injective_iff.2 (fun p q hpq => Prod.ext (Fin.ext (Prod.mk.inj hpq).1)
      (Prod.mk.inj hpq).2) (hv.trans (List.ext_getElem (by simp [outwardWord]) fun i h1 h2 => ?_))
    simp [outwardWord, List.getElem_reverse]
  subst hvw
  have hlast : IdleOn R (slotsAfter (outwardWord m) e₂) (2 * π - τ) (2 * π) := by
    intro x hx i j hij
    have hx' : x ∈ Set.Icc (2 * π - θ₀ / 2) (2 * π) := ⟨by linarith [hx.1, hτ.2], hx.2⟩
    have hend := hread3.idle_end i j hij
    have hU : ∀ k, R (some k) x < R none x := fun k => by
      rw [hrk hx', ← hrefl x]
      have h1 := hanti.antitoneOn (hback hx') ⟨hτ.1.le, hτ.2.le⟩
        (show 2 * π - x ≤ τ by linarith [hx.1])
      have : (0 : ℝ) ≤ (strandPerm w k : ℕ) := Nat.cast_nonneg _
      linarith
    rcases i with - | i <;> rcases j with - | j
    · exact absurd hij (lt_irrefl _)
    · exact hU j
    · rw [hrefl, hτR, hrk (hsub ⟨hαβ.le, le_rfl⟩)] at hend
      have : (0 : ℝ) ≤ (strandPerm w i : ℕ) := Nat.cast_nonneg _
      linarith
    · rw [hrk hx', hrk hx']
      rwa [hrk (hsub ⟨hαβ.le, le_rfl⟩), hrk (hsub ⟨hαβ.le, le_rfl⟩)] at hend
  rw [← hslots1] at hread2 hslots2
  refine (hread1.append hread2).append ?_
  rw [slotsAfter_append, hslots2]
  exact hread3.extend_right (by linarith [hτ.1]) hlast

/-- **The strands with the ellipse close to the word with the axis.** -/
theorem exists_isClosedBraid_axisWord (hm₀ : 0 < m) (h : IsRestingLoop (strandPerm w) θ₀ r z)
    (hread : ReadsOn r z w (Equiv.refl (Fin m)) θ₀ (2 * π - θ₀)) {l : ℕ} {f : Fin l → Fin m}
    (hf : ∀ k : Fin m, ∃! c : Fin l, (strandPerm w).SameCycle (f c) k)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1)}
    (h0 : ∀ t, L 0 t = cyl (ellipseRadius m θ₀ t, ellipseHeight m θ₀ t) t)
    (hL : ∀ c t, L c.succ t =
      cyl (r (f c) (Function.minimalPeriod (strandPerm w) (f c) * t),
        liftHeight ((m : ℝ) - n + 1 / 2) ((m : ℝ) + 2) θ₀ r z (f c)
          (Function.minimalPeriod (strandPerm w) (f c) * t))
        (Function.minimalPeriod (strandPerm w) (f c) * t)) :
    ∃ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1),
      IsClosedBraid (axisWord w n) C ∧ L.IsotopicB C := by
  set π' : Equiv.Perm (Option (Fin m)) := Equiv.optionCongr (strandPerm w) with hπ'
  set g : Fin (l + 1) → Option (Fin m) := Fin.cases none fun c => some (f c) with hg
  have hpow : ∀ (q : ℕ) (k : Fin m), π'^[q] (some k) = some ((strandPerm w)^[q] k) := fun q k => by
    induction q generalizing k with
    | zero => rfl
    | succ q ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show π' (some k) = some (strandPerm w k) from rfl, ih]
  have hper : ∀ k, Function.minimalPeriod π' (some k) = Function.minimalPeriod (strandPerm w) k :=
    fun k => Function.minimalPeriod_eq_minimalPeriod_iff.2 fun q => by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, hpow]
  have hnone : ∀ b, π'.SameCycle none b ↔ b = none := fun b =>
    ⟨fun ⟨q, hq⟩ => hq ▸ Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by simp [hπ']) q,
      fun hb => hb ▸ Equiv.Perm.SameCycle.refl _ _⟩
  have hsome : ∀ i j : Fin m, π'.SameCycle (some i) (some j) ↔ (strandPerm w).SameCycle i j := by
    intro i j
    constructor
    · intro hij
      obtain ⟨q, -, -, hq⟩ := hij.exists_pow_eq π'
      rw [Equiv.Perm.coe_pow, hpow, Option.some.injEq] at hq
      exact ⟨q, by rw [zpow_natCast, Equiv.Perm.coe_pow, hq]⟩
    · intro hij
      obtain ⟨q, -, -, hq⟩ := hij.exists_pow_eq (strandPerm w)
      refine ⟨q, ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow, hpow, ← Equiv.Perm.coe_pow, hq]
  have hg' : ∀ b : Option (Fin m), ∃! c, π'.SameCycle (g c) b := by
    rintro (- | k)
    · refine ⟨0, Equiv.Perm.SameCycle.refl _ _, fun c hc => ?_⟩
      cases c using Fin.cases with
      | zero => rfl
      | succ c => exact absurd ((hnone _).1 hc.symm) (by simp [hg])
    · obtain ⟨c, hc, hu⟩ := hf k
      refine ⟨c.succ, (hsome _ _).2 hc, fun c' hc' => ?_⟩
      cases c' using Fin.cases with
      | zero => exact absurd ((hnone _).1 hc') (by simp)
      | succ c' => rw [hu c' ((hsome _ _).1 hc')]
  obtain ⟨C, hC, hiso⟩ := (readsOn_folded hm₀ h hread).exists_isClosedBraidFrom_isotopic
    (confHomotopic_folded (n := n) h) hg' (L := L) fun c t => by
      cases c using Fin.cases with
      | zero =>
        have h1 : Function.minimalPeriod π' none = 1 :=
          Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by simp [hπ', Function.IsFixedPt])
        simp only [hg, Fin.cases_zero, h0, withEllipseRadius, withEllipseHeight]
        rw [h1, Nat.cast_one, one_mul]
      | succ c =>
        simp only [hg, Fin.cases_succ, hL, withEllipseRadius, withEllipseHeight]
        rw [show Function.minimalPeriod (Equiv.optionCongr (strandPerm w)) (some (f c)) = _
          from hper (f c)]
  exact ⟨C, ⟨_, hC⟩, hiso⟩

end FloerLinks.GrigsbyNi

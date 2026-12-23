/-
Counterclockwise transverse polygons as closed braids.
-/
import Canon.Lemmas.Braid.HolonomyClosure
import Canon.Lemmas.Knot.Transverse.NearClass
import Canon.Lemmas.Knot.Transverse.SelfLinkingIsotopy

/-!
# Counterclockwise transverse polygons as closed braids

An injective transverse polygon all of whose edges run counterclockwise about the axis winds
around it, and a link transversely isotopic to the links near the polygon is a closure of the
holonomy of the polygon.

* `Knot.IsTransPath.exists_isWinding_segment`: the straight deformation into a nearby link winds.
* `Knot.IsTransPath.isWinding`: the polygon winds.
* `Knot.IsTransPath.isClosure_of_isHolonomyOf`: the closure.
-/

open scoped InnerProductSpace Manifold ContDiff

open PolyLink Set Braid

noncomputable section

namespace Knot.IsTransPath

variable {n : ℕ} {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- Near every point of a transverse polygon with counterclockwise edges the polygon advances at
a rate bounded below in the direction of the rotation about the axis. -/
theorem exists_monoRate_quarterTurn (h : IsTransPath B γ μ C q)
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < cross2 (q i a) (q i b)) :
    ∃ m₀, 0 < m₀ ∧ ∀ i x X, ‖X - q i x‖ ≤ m₀ / (4 * C) →
      MonoRate (q i) (quarterTurn X) (m₀ / 2) (x - m₀ / (4 * C ^ 2)) (x + m₀ / (4 * C ^ 2)) := by
  have hC := h.speed_pos
  have hμi : ∀ i, ∃ c, 0 < c ∧ ∀ a b, IsGap (B i) a b → True →
      c ≤ cross2 (q i a) (q i b) / (b - a) := fun i =>
    (h.breaks i).exists_pos_forall_le_gap (fun _ _ _ _ => trivial)
      (fun a b k => by
        rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k]
        congr 1
        ring)
      fun a b hg _ => div_pos (hpos i a b hg) (sub_pos.2 hg.2.2.1)
  choose m hm0 hm using hμi
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  refine ⟨m₀, hm₀, fun i x X hX => ?_⟩
  have := (h.pl i).monoRate_quarterTurn_add (h.breaks i) (e := 0) hm₀ hC (fun a b hg => ?_)
    (h.speed i) hX
  · simpa using this
  · have h1 := (hm₀le i).trans (hm i a b hg trivial)
    rw [le_div_iff₀ (sub_pos.2 hg.2.2.1)] at h1
    rw [add_zero, inner_quarterTurn]
    simp only [PiLp.sub_apply]
    simp only [cross2] at h1
    linarith

/-- A curve that has period `2π` up to a linear deformation keeps it. -/
theorem periodic_segment (h : IsTransPath B γ μ C q) (L : Link (𝓡 3) R3 n) (u : ℝ) (i : Fin n) :
    Function.Periodic (fun t => (1 - u) • q i t + u • L i t) (2 * Real.pi) := fun t => by
  simp only [h.periodic i t, L.periodic i t]

/-- **The straight deformation of a counterclockwise transverse polygon into a link near it winds
around the axis**, and the link is braided. -/
theorem exists_isWinding_segment (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < cross2 (q i a) (q i b)) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ L : Link (𝓡 3) R3 n, IsNear q ρ ε L →
      IsBraided L ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsWinding fun i t => (1 - u) • q i t + u • L i t := by
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨m₀, hm₀, hquarter⟩ := h.exists_monoRate_quarterTurn hpos
  have hd : (0 : ℝ) < μ / (4 * C ^ 2) := by positivity
  obtain ⟨c, hc0, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj)
    (show 0 < μ / (4 * C ^ 2) / 2 by positivity)
  set ρ := min (m₀ / (4 * C ^ 2) / 2) (μ / (4 * C ^ 2) / 4) with hρdef
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρm : ρ ≤ m₀ / (4 * C ^ 2) / 2 := min_le_left _ _
  have hρμ : ρ ≤ μ / (4 * C ^ 2) / 4 := min_le_right _ _
  refine ⟨ρ, hρ0, min (m₀ / (4 * C)) (c / 3), lt_min (by positivity) (by linarith),
    fun L hL => ⟨fun i t => ?_, fun u hu => ?_⟩⟩
  · rw [← inner_quarterTurn]
    exact hL.2 i t _ (m₀ / 2) (by positivity)
      ((hquarter i t _ ((hL.1 i t).trans (min_le_left _ _))).mono (by linarith) (by linarith))
  have hdiff : ∀ i, Differentiable ℝ (L i) := fun i => (L.contDiff i).differentiable (by simp)
  have hclose : ∀ i t, ‖(1 - u) • q i t + u • L i t - q i t‖ ≤ min (m₀ / (4 * C)) (c / 3) := by
    intro i t
    have e : (1 - u) • q i t + u • L i t - q i t = u • (L i t - q i t) := by module
    rw [e, norm_smul, Real.norm_of_nonneg hu.1]
    calc u * ‖L i t - q i t‖ ≤ 1 * ‖L i t - q i t‖ :=
          mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hL.1 i t
  -- a convex combination advances in every direction in which both curves advance
  have hadv : ∀ (i : Fin n) (w : R3) (m s t : ℝ), 0 < m → s < t →
      MonoRate (q i) w m (s - ρ) (t + ρ) →
      0 < ⟪((1 - u) • q i t + u • L i t) - ((1 - u) • q i s + u • L i s), w⟫_ℝ := by
    intro i w m s t hm hst hmono
    have hq : 0 < ⟪q i t - q i s, w⟫_ℝ :=
      (mul_pos hm (sub_pos.2 hst)).trans_le (hmono s t (by linarith) hst.le (by linarith))
    have hLw : 0 < ⟪L i t - L i s, w⟫_ℝ := by
      rw [inner_sub_left]
      linarith [inner_lt_inner_of_deriv_pos (hdiff i) hst fun τ hτ =>
        hL.2 i τ w m hm (hmono.mono (by linarith [hτ.1]) (by linarith [hτ.2]))]
    have e : ((1 - u) • q i t + u • L i t) - ((1 - u) • q i s + u • L i s) =
        (1 - u) • (q i t - q i s) + u • (L i t - L i s) := by module
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rw [← hu0]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hq.le) (mul_pos hu0 hLw)
  refine ⟨fun i => ?_, h.periodic_segment L u, fun i t => ⟨ρ, hρ0, fun s hts hs => ?_⟩,
    eq_of_farSep_of_close (hfar ()) (h.periodic_segment L u)
      (fun i t => lt_of_le_of_lt ((hclose i t).trans (min_le_right _ _)) (by linarith)) ?_⟩
  · exact ((h.continuous i).const_smul (1 - u)).add ((L.contDiff i).continuous.const_smul u)
  · -- chords turn counterclockwise
    set X : R3 := (1 - u) • q i t + u • L i t with hX
    have key := hadv i (quarterTurn X) (m₀ / 2) t s (by positivity) hts
      ((hquarter i t X ((hclose i t).trans (min_le_left _ _))).mono (by linarith) (by linarith))
    rw [inner_sub_left, inner_quarterTurn, inner_quarterTurn] at key
    simp only at key ⊢
    linarith [mul_comm (X 0) (X 1)]
  · -- nearby points are distinct
    intro i s t hst ht heq
    obtain ⟨w, m, hm, hmono⟩ := h.locDir i (s - ρ)
    have key := hadv i w m s t hm hst (hmono.mono le_rfl (by linarith))
    rw [← heq, sub_self, inner_zero_left] at key
    exact lt_irrefl _ key

/-- A counterclockwise injective transverse polygon winds around the axis. -/
theorem isWinding (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < cross2 (q i a) (q i b)) : IsWinding q := by
  obtain ⟨m₀, hm₀, hquarter⟩ := h.exists_monoRate_quarterTurn hpos
  have hC := h.speed_pos
  refine ⟨h.continuous, h.periodic, fun i t => ⟨m₀ / (4 * C ^ 2), by positivity,
    fun s hts hs => ?_⟩, hinj⟩
  have key : 0 < ⟪q i s - q i t, quarterTurn (q i t)⟫_ℝ :=
    (mul_pos (half_pos hm₀) (sub_pos.2 hts)).trans_le
      (hquarter i t (q i t) (by rw [sub_self, norm_zero]; positivity) t s
        (sub_le_self t (by positivity)) hts.le hs.le)
  rw [inner_sub_left, inner_quarterTurn, inner_quarterTurn] at key
  linarith [mul_comm (q i t 0) (q i t 1)]

/-- **A counterclockwise transverse polygon gives a closure of its holonomy.** -/
theorem isClosure_of_isHolonomyOf (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < cross2 (q i a) (q i b)) (hn : 0 < n)
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) {N : ℕ} {g : BraidGroup (N + 1)}
    (hg : IsHolonomyOf q g) : IsClosure g L := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, hiso⟩ := hL
  obtain ⟨ρ₂, hρ₂, ε₂, hε₂, hwind⟩ := h.exists_isWinding_segment hinj hpos
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun i => h.continuous i) h.periodic
    (show 0 < μ / (4 * C ^ 2) by positivity) hinj (fun i => h.locDir i)
    (lt_min hρ₁ hρ₂) (lt_min hε₁ hε₂)
  obtain ⟨hbr, hw⟩ := hwind M (hM.mono (min_le_right _ _) (min_le_right _ _))
  have hw1 : IsWinding fun i => M i := by simpa using hw 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨N', g', hg'⟩ := hw1.exists_isHolonomyOf
  have hcont : ∀ i, Continuous fun p : ℝ × ℝ => (1 - p.1) • q i p.2 + p.1 • M i p.2 := fun i =>
    ((continuous_const.sub continuous_fst).smul ((h.continuous i).comp continuous_snd)).add
      (continuous_fst.smul ((M.contDiff i).continuous.comp continuous_snd))
  have hME : MarkovEquiv ⟨N + 1, g⟩ ⟨N' + 1, g'⟩ :=
    IsHolonomyOf.markovEquiv_of_family (Γ := fun u i t => (1 - u) • q i t + u • M i t) hcont hw
      (by simpa using hg) (by simpa using hg')
  exact ((MarkovEquiv.isClosure_iff hME).2 (hbr.isClosure_of_isHolonomyOf hg')).of_equivalent
    (hiso M (hM.mono (min_le_left _ _) (min_le_left _ _))).equivalent.symm

end Knot.IsTransPath

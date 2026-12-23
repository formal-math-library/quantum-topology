/-
Margins about the crossings of rectilinear data.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Change

/-!
# Margins

Finitely many crossings, uniform continuity and the gaps between the lines of rectilinear data
give margins within which the jogs of one crossing disturb no other
(`Knot.SpineModel.IsRectilinear.exists_margin`, `Knot.SpineModel.IsRectilinear.exists_line_gap`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- A continuous periodic function is uniformly continuous, with an explicit modulus. -/
theorem eventually_uniform {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (hp : Periodic f (2 * π)) {η : ℝ} (hη : 0 < η) (K : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ, |x - y| ≤ K * ρ → ‖f x - f y‖ < η := by
  obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-π - 1) (π + 1)) hf.continuousOn)
    η hη
  filter_upwards [IsRectilinear.eventually_margin (lt_min hε one_pos) K] with ρ hρ x y hxy
  obtain ⟨n, hn⟩ := exists_translate x 0
  rw [sub_zero, abs_le] at hn
  have e : ∀ z : ℝ, f (z + n * (2 * π)) = f z := fun z => by simpa using hp.int_mul n z
  rw [← e x, ← e y, ← dist_eq_norm]
  have h1 := abs_le.1 ((hxy.trans hρ.le).trans (min_le_right _ _))
  refine hu _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
  rw [Real.dist_eq, add_sub_add_right_eq_sub]
  exact hxy.trans_lt (hρ.trans_le (min_le_left _ _))

/-- A continuous periodic function is bounded, and bounded below where it has no zero. -/
theorem exists_periodic_bounds {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (hp : Periodic f (2 * π)) :
    (∃ M, ∀ x, ‖f x‖ ≤ M) ∧ ((∀ x, f x ≠ 0) → ∃ m > 0, ∀ x, m ≤ ‖f x‖) := by
  have hrep : ∀ x, ∃ z ∈ Icc (-π) π, f z = f x := fun x => by
    obtain ⟨n, hn⟩ := exists_translate x 0
    rw [sub_zero, abs_le] at hn
    exact ⟨x + n * (2 * π), hn, by simpa using hp.int_mul n x⟩
  refine ⟨?_, fun h0 => ?_⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun x => (hrep x).elim fun z ⟨hz, he⟩ => he ▸ hM z hz⟩
  · obtain ⟨z, -, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith [Real.pi_pos] : -π ≤ π)) hf.norm.continuousOn
    exact ⟨‖f z‖, norm_pos_iff.2 (h0 z),
      fun x => (hrep x).elim fun y ⟨hy, he⟩ => he ▸ hmin hy⟩

/-- The margins about the crossings. -/
structure IsMargin (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) (S : Fin 2 → Site)
    (G ρ : ℝ) : Prop where
  separated : ∀ {k θ j φ}, IsCrossing g a d r k θ j φ → ∀ (s : Fin 2) (n : ℤ),
    ((S s).circle = k → θ + n * (2 * π) = (S s).time ∨ 4 * ρ < |θ + n * (2 * π) - (S s).time|) ∧
    ((S s).circle = j → φ + n * (2 * π) = (S s).time ∨ 4 * ρ < |φ + n * (2 * π) - (S s).time|)
  inside : ∀ {k θ j φ}, IsCrossing g a d r k θ j φ →
    (∃ i : ℤ, i % 2 = 1 ∧ ∀ x, |x - θ| ≤ 4 * ρ → x ∈ Ioo ((r k).τ i) ((r k).τ (i + 1))) ∧
    ∃ i : ℤ, i % 2 = 0 ∧ ∀ x, |x - φ| ≤ 4 * ρ → x ∈ Ioo ((r j).τ i) ((r j).τ (i + 1))
  height : ∀ {k θ j φ}, IsCrossing g a d r k θ j φ → ∀ x y, |x - θ| ≤ 4 * ρ → |y - φ| ≤ 4 * ρ →
    (d.c k θ 2 < d.c j φ 2 → d.c k x 2 + G < d.c j y 2) ∧
      (d.c j φ 2 < d.c k θ 2 → d.c j y 2 + G < d.c k x 2)
  mark_fst : ∀ k, k + 1 < 2 * g → ∀ n : ℤ, ∃ i : ℤ, i % 2 = 1 ∧
    ∀ x, |x - (π + n * (2 * π))| ≤ 4 * ρ → x ∈ Ioo ((r k).τ i) ((r k).τ (i + 1))
  mark_snd : ∀ k, k + 1 < 2 * g → ∀ n : ℤ, ∃ i : ℤ, i % 2 = 0 ∧
    ∀ x, |x - n * (2 * π)| ≤ 4 * ρ → x ∈ Ioo ((r (k + 1)).τ i) ((r (k + 1)).τ (i + 1))
  velocity : ∀ l < 2 * g, ∀ x y, |x - y| ≤ 4 * ρ →
    ‖deriv (d.c l) x - deriv (d.c l) y‖ ≤ ‖deriv (d.c l) y‖ / 4

namespace IsRectilinear

variable {d : SpineData} {r : ℕ → Rail}

/-- **Every small margin is a margin.** -/
theorem exists_margin (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ) (S : Fin 2 → Site) :
    ∃ G > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), IsMargin g a d r S G ρ := by
  classical
  set F := (h.finite_crossings).toFinset with hF
  have hmem : ∀ z, z ∈ F ↔ z.2 ∈ Ico 0 (2 * π) ∧ ∃ j φ, IsCrossing g a d r z.1 z.2 j φ :=
    fun z => (h.finite_crossings).mem_toFinset
  choose J Φ hcr using fun z : {z // z ∈ F} => ((hmem z.1).1 z.2).2
  -- every crossing is a translate of one of the list
  have hrep : ∀ {k θ j φ}, IsCrossing g a d r k θ j φ → ∃ (z : {z // z ∈ F}) (n n' : ℤ),
      z.1.1 = k ∧ J z = j ∧ θ = z.1.2 + n * (2 * π) ∧ φ = Φ z + n' * (2 * π) := by
    intro k θ j φ hc
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ + n * (2 * π) ∈ Ico 0 (2 * π) := by
      refine ⟨-⌊θ / (2 * π)⌋, ?_⟩
      have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (θ / (2 * π)))
      have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (θ / (2 * π)))
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hc' := h.shift hc n 0
    have hz : ((k, θ + n * (2 * π)) : ℕ × ℝ) ∈ F := (hmem _).2 ⟨hn, j, _, hc'⟩
    obtain ⟨hj, m, hm⟩ := h.crossing_unique_snd hc' (hcr ⟨_, hz⟩)
    refine ⟨⟨_, hz⟩, -n, m, rfl, hj.symm, by push_cast; ring, ?_⟩
    rw [Int.cast_zero, zero_mul, add_zero] at hm
    exact hm
  have hdisc : ∀ z, z ∈ F.attach → d.c z.1.1 z.1.2 2 ≠ d.c (J z) (Φ z) 2 :=
    fun z _ => h.height_ne (hcr z)
  obtain ⟨G, hG, hGle⟩ : ∃ G > 0, ∀ z ∈ F.attach, 4 * G ≤ |d.c z.1.1 z.1.2 2 - d.c (J z) (Φ z) 2| := by
    have hev : ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ z ∈ F.attach,
        4 * G < |d.c z.1.1 z.1.2 2 - d.c (J z) (Φ z) 2| :=
      (Finset.eventually_all _).2 fun z hz =>
        eventually_margin (abs_pos.2 (sub_ne_zero.2 (hdisc z hz))) 4
    obtain ⟨G, hle, hG⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨G, hG, fun z hz => (hle z hz).le⟩
  refine ⟨G, hG, ?_⟩
  -- room about one time
  have room : ∀ (l : ℕ) (i : ℤ) (x₀ : ℝ), x₀ ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, |x - x₀| ≤ 4 * ρ → x ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) := by
    intro l i x₀ hx₀
    filter_upwards [eventually_margin (sub_pos.2 hx₀.1) 4, eventually_margin (sub_pos.2 hx₀.2) 4]
      with ρ h1 h2 x hx
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hgapH : ∀ z : {z // z ∈ F}, ∃ i : ℤ, i % 2 = 1 ∧
      z.1.2 ∈ Ioo ((r z.1.1).τ i) ((r z.1.1).τ (i + 1)) := fun z => by
    obtain ⟨q, hq⟩ := (hcr z).hor
    exact ⟨2 * q + 1, by omega, by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring]⟩
  have hgapV : ∀ z : {z // z ∈ F}, ∃ i : ℤ, i % 2 = 0 ∧
      Φ z ∈ Ioo ((r (J z)).τ i) ((r (J z)).τ (i + 1)) := fun z => by
    obtain ⟨q, hq⟩ := h.exists_vert_interior (hcr z)
    exact ⟨2 * q, by omega, hq⟩
  choose iH hiH hzH using hgapH
  choose iV hiV hzV using hgapV
  have hsep : ∀ x t : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ n : ℤ, x + n * (2 * π) = t ∨ 4 * ρ < |x + n * (2 * π) - t| := fun x t => by
    obtain ⟨η, hη, hb⟩ := exists_translate_dist x t
    filter_upwards [eventually_margin hη 4] with ρ hρ n
    exact (hb n).imp id fun h' => hρ.trans_le h'
  have hmark : ∀ k ∈ Finset.range (2 * g), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), k + 1 < 2 * g →
      (∃ i : ℤ, i % 2 = 1 ∧ ∀ x, |x - π| ≤ 4 * ρ → x ∈ Ioo ((r k).τ i) ((r k).τ (i + 1))) ∧
      ∃ i : ℤ, i % 2 = 0 ∧
        ∀ x, |x - 0| ≤ 4 * ρ → x ∈ Ioo ((r (k + 1)).τ i) ((r (k + 1)).τ (i + 1)) := by
    intro k _
    by_cases hk : k + 1 < 2 * g
    swap
    · exact Eventually.of_forall fun _ h' => absurd h' hk
    obtain ⟨⟨q, hq⟩, q', hq'⟩ := h.marks hδ hk 0
    simp only [Int.cast_zero, zero_mul, add_zero] at hq hq'
    filter_upwards [room k (2 * q + 1) π (by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring]),
      room (k + 1) (2 * q') 0 hq'] with ρ h1 h2 _
    exact ⟨⟨2 * q + 1, by omega, h1⟩, 2 * q', by omega, h2⟩
  have hvel : ∀ l ∈ Finset.range (2 * g), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y, |x - y| ≤ 4 * ρ →
      ‖deriv (d.c l) x - deriv (d.c l) y‖ ≤ ‖deriv (d.c l) y‖ / 4 := by
    intro l hl
    have hp := periodic_deriv (h.data.periodic_c l)
    have hc := (h.data.smooth_c l).continuous_deriv (by simp)
    obtain ⟨m, hm, hmle⟩ := (exists_periodic_bounds hc hp).2
      ((h.rail l (Finset.mem_range.1 hl)).deriv_ne_zero)
    filter_upwards [eventually_uniform hc hp (show 0 < m / 4 by linarith) 4] with ρ hρ x y hxy
    exact (hρ x y hxy).le.trans (by linarith [hmle y])
  have huni : ∀ l, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y, |x - y| ≤ 4 * ρ →
      |d.c l x 2 - d.c l y 2| < G := fun l => by
    filter_upwards [eventually_uniform (f := fun x => d.c l x 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (h.data.smooth_c l).continuous)
      (fun x => by simp [h.data.periodic_c l x]) hG 4] with ρ hρ x y hxy
    simpa using hρ x y hxy
  filter_upwards [(Finset.eventually_all F.attach).2 fun z _ => room _ _ _ (hzH z),
    (Finset.eventually_all F.attach).2 fun z _ => room _ _ _ (hzV z),
    (Finset.eventually_all F.attach).2 fun z _ => eventually_all.2 fun s =>
      (hsep z.1.2 (S s).time).and (hsep (Φ z) (S s).time),
    (Finset.eventually_all F.attach).2 fun z _ => (huni z.1.1).and (huni (J z)),
    (Finset.eventually_all (Finset.range (2 * g))).2 hmark,
    (Finset.eventually_all (Finset.range (2 * g))).2 hvel] with ρ hH hV hS hZ hM hW
  refine
    { separated := fun {k θ j φ} hc s n => ?_
      inside := fun {k θ j φ} hc => ?_
      height := fun {k θ j φ} hc x y hx hy => ?_
      mark_fst := fun k hk n => ?_
      mark_snd := fun k hk n => ?_
      velocity := fun l hl => hW l (Finset.mem_range.2 hl) }
  · obtain ⟨z, m, m', -, -, rfl, rfl⟩ := hrep hc
    obtain ⟨e1, e2⟩ := hS z (Finset.mem_attach _ _) s
    constructor <;> intro _
    · have := e1 (m + n)
      rwa [Int.cast_add, add_mul, ← add_assoc] at this
    · have := e2 (m' + n)
      rwa [Int.cast_add, add_mul, ← add_assoc] at this
  · obtain ⟨z, m, m', rfl, rfl, rfl, rfl⟩ := hrep hc
    have r1 := (h.rail z.1.1 (hcr z).lt_fst)
    have r2 := (h.rail (J z) (hcr z).lt_snd)
    constructor
    · refine ⟨iH z + m * (2 * (r z.1.1).m), ?_, fun x hx => ?_⟩
      · rw [show iH z + m * (2 * ((r z.1.1).m : ℤ)) = iH z + m * (r z.1.1).m * 2 by ring,
          Int.add_mul_emod_self_right]
        exact hiH z
      · have := hH z (Finset.mem_attach _ _) (x - m * (2 * π))
          (by rwa [show x - m * (2 * π) - z.1.2 = x - (z.1.2 + m * (2 * π)) by ring])
        rw [r1.period_int, show iH z + m * (2 * ((r z.1.1).m : ℤ)) + 1 =
          iH z + 1 + m * (2 * (r z.1.1).m) by ring, r1.period_int]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · refine ⟨iV z + m' * (2 * (r (J z)).m), ?_, fun x hx => ?_⟩
      · rw [show iV z + m' * (2 * ((r (J z)).m : ℤ)) = iV z + m' * (r (J z)).m * 2 by ring,
          Int.add_mul_emod_self_right]
        exact hiV z
      · have := hV z (Finset.mem_attach _ _) (x - m' * (2 * π))
          (by rwa [show x - m' * (2 * π) - Φ z = x - (Φ z + m' * (2 * π)) by ring])
        rw [r2.period_int, show iV z + m' * (2 * ((r (J z)).m : ℤ)) + 1 =
          iV z + 1 + m' * (2 * (r (J z)).m) by ring, r2.period_int]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨z, m, m', rfl, rfl, rfl, rfl⟩ := hrep hc
    obtain ⟨u1, u2⟩ := hZ z (Finset.mem_attach _ _)
    have a1 := abs_lt.1 (u1 x (z.1.2 + m * (2 * π)) hx)
    have a2 := abs_lt.1 (u2 y (Φ z + m' * (2 * π)) hy)
    simp only [h.data.c_add_int] at a1 a2 ⊢
    have h4 := hGle z (Finset.mem_attach _ _)
    constructor <;> intro hlt
    · rw [abs_of_neg (sub_neg.2 hlt)] at h4
      linarith
    · rw [abs_of_pos (sub_pos.2 hlt)] at h4
      linarith
  · obtain ⟨i, hi, hx'⟩ := ((hM k (Finset.mem_range.2 (by omega))) hk).1
    have r1 := h.rail k (by omega)
    refine ⟨i + n * (2 * (r k).m), ?_, fun x hx => ?_⟩
    · rwa [show i + n * (2 * ((r k).m : ℤ)) = i + n * (r k).m * 2 by ring,
        Int.add_mul_emod_self_right]
    · have := hx' (x - n * (2 * π)) (by
        rwa [show x - n * (2 * π) - π = x - (π + n * (2 * π)) by ring])
      rw [r1.period_int, show i + n * (2 * ((r k).m : ℤ)) + 1 = i + 1 + n * (2 * (r k).m) by ring,
        r1.period_int]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨i, hi, hx'⟩ := ((hM k (Finset.mem_range.2 (by omega))) hk).2
    have r1 := h.rail (k + 1) hk
    refine ⟨i + n * (2 * (r (k + 1)).m), ?_, fun x hx => ?_⟩
    · rwa [show i + n * (2 * ((r (k + 1)).m : ℤ)) = i + n * (r (k + 1)).m * 2 by ring,
        Int.add_mul_emod_self_right]
    · have := hx' (x - n * (2 * π)) (by rwa [sub_zero])
      rw [r1.period_int, show i + n * (2 * ((r (k + 1)).m : ℤ)) + 1 =
        i + 1 + n * (2 * (r (k + 1)).m) by ring, r1.period_int]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The coordinate kept by a gap is one value, and different gaps have values apart. -/
theorem exists_line_gap (h : IsRectilinear g a δ d r) :
    ∃ γ > 0, ∀ k < 2 * g, ∀ l < 2 * g, ∀ (s : Fin 2) (i i' : ℤ), i % 2 = ((s : ℕ) : ℤ) →
      i' % 2 = ((s : ℕ) : ℤ) → ∀ x ∈ Icc ((r k).τ i) ((r k).τ (i + 1)),
      ∀ y ∈ Icc ((r l).τ i') ((r l).τ (i' + 1)),
      |d.c k x (fixAxis s) - d.c l y (fixAxis s)| < γ →
        k = l ∧ ∃ n : ℤ, i = i' + n * (2 * (r k).m) := by
  classical
  -- the finitely many values
  let V : Finset ℝ := (Finset.range (2 * g)).biUnion fun k => (Finset.range (r k).m).image
    (fun q : ℕ => (r k).X q) ∪ (Finset.range (r k).m).image (fun q : ℕ => (r k).Y q)
  obtain ⟨γ, hγ, hγle⟩ : ∃ γ > 0, ∀ z ∈ V ×ˢ V, z.1 ≠ z.2 → γ < |z.1 - z.2| := by
    have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ z ∈ V ×ˢ V, z.1 ≠ z.2 → 1 * γ < |z.1 - z.2| :=
      (Finset.eventually_all _).2 fun z _ => by
        by_cases hz : z.1 = z.2
        · exact Eventually.of_forall fun _ h' => absurd hz h'
        · filter_upwards [eventually_margin (abs_pos.2 (sub_ne_zero.2 hz)) 1] with γ hγ _ using hγ
    obtain ⟨γ, hle, hγ⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨γ, hγ, fun z hz hne => by simpa using hle z hz hne⟩
  refine ⟨γ, hγ, ?_⟩
  intro k hk l hl s i i' hi hi' x hx y hy hlt
  have hper : ∀ (f : ℤ → ℝ) (m : ℕ), (∀ q, f (q + m) = f q) → ∀ q, f q = f (q % m) := fun f m hf q => by
    have hp : Periodic f (m : ℤ) := hf
    conv_lhs => rw [← Int.emod_add_mul_ediv q m, mul_comm]
    exact hp.int_mul _ _
  have hval : ∀ k < 2 * g, ∀ q : ℤ, (r k).X q ∈ V ∧ (r k).Y q ∈ V := fun k hk q => by
    have hm : ((r k).m : ℤ) ≠ 0 := by exact_mod_cast (h.rail k hk).pos.ne'
    have hlt : q % (r k).m < (r k).m :=
      Int.emod_lt_of_pos q (by exact_mod_cast (h.rail k hk).pos)
    have hq : ((q % (r k).m).toNat : ℤ) = q % (r k).m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm)
    refine ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(q % (r k).m).toNat, Finset.mem_range.2 (by omega), ?_⟩)⟩,
      Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(q % (r k).m).toNat, Finset.mem_range.2 (by omega), ?_⟩)⟩⟩
    · rw [hq, ← hper (r k).X _ (h.rail k hk).periodic_X]
    · rw [hq, ← hper (r k).Y _ (h.rail k hk).periodic_Y]
  fin_cases s <;> simp [fixAxis] at hi hi' hlt ⊢
  · obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q := ⟨i / 2, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', i' = 2 * q' := ⟨i' / 2, by omega⟩
    rw [(h.rail k hk).vertical q x hx, (h.rail l hl).vertical q' y hy] at hlt
    have he : (r k).X q = (r l).X q' := by
      by_contra hne
      exact lt_asymm hlt (hγle (_, _) (Finset.mem_product.2 ⟨(hval k hk q).1, (hval l hl q').1⟩) hne)
    obtain ⟨rfl, n, hn⟩ := h.inj_X k hk l hl q q' he
    exact ⟨rfl, n, by linarith⟩
  · obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q + 1 := ⟨i / 2, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', i' = 2 * q' + 1 := ⟨i' / 2, by omega⟩
    rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring] at hx
    rw [show 2 * q' + 1 + 1 = 2 * q' + 2 by ring] at hy
    rw [(h.rail k hk).horizontal q x hx, (h.rail l hl).horizontal q' y hy] at hlt
    have he : (r k).Y q = (r l).Y q' := by
      by_contra hne
      exact lt_asymm hlt (hγle (_, _) (Finset.mem_product.2 ⟨(hval k hk q).2, (hval l hl q').2⟩) hne)
    obtain ⟨rfl, n, hn⟩ := h.inj_Y k hk l hl q q' he
    exact ⟨rfl, n, by linarith⟩

end IsRectilinear

end Knot.SpineModel

end

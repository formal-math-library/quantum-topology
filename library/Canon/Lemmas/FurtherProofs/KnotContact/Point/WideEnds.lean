/-
Short chords at the wide slices of a thin knot, and discs with two positive mixed ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Point.SaddleEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle

/-!
# Ends at wide slices

The short chords of a thin knot at a wide slice are saddles of the distance.  A disc of the quadric
with a chord from the centre to the knot and one back, both positive and at one narrow slice, stays
between the wide slices next to it.  So it has no end at these, and its other ends are chords of the
narrow slice.

## Main results

* `KnotContact.Thin.IsTame.eventually_saddle`: short chords at wide slices.
* `KnotContact.Thin.IsTame.eventually_sum_eq_zero`: discs with two positive mixed ends.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ}

/-- A thin knot crosses the half planes of its slices, under covectors that are not nearly
horizontal. -/
theorem IsSteep.eventually_crossesPlane (C D : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (x : Phase) (s a b : ℝ), K 0 s = x.1 → Real.sin (2 * m * (n * s)) = 0 →
      x.2 = cyl (a, b) (n * s) → a ^ 2 + b ^ 2 = 1 → 1 ≤ D * |b| →
      ∀ σ : ℤˣ, ∃ k, CrossesPlane K (cyl (1, 0) (n * s + σ * (Real.pi / 2))) x s k := by
  have hCD : 0 < 1 + 8 * |C| * (1 + D ^ 2) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hCD)] with ε hε ρ r z h K i₀ hK x s a b hs h0 hx hab hb
    σ
  have hε' := mul_lt_mul_of_pos_right hε.2 hCD
  rw [inv_mul_cancel₀ hCD.ne'] at hε'
  have hr := h.deriv_r i₀ _ h0
  have hz := h.deriv_z i₀ _ h0
  have hat : IsAt r z ε K s i₀ (n * s) := funext fun x => by rw [hK, sub_self, add_zero]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i₀.pos.ne'
  set R := 1 + ε * r i₀ (n * s) with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (mul_nonneg hε.1.le (h.pos _ _).le)
  set A := deriv (deriv (r i₀)) (n * s) with hA
  set B := deriv (deriv (z i₀)) (n * s) with hB
  have hsc := Real.sin_sq_add_cos_sq (n * s)
  have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have hcos : Real.cos (n * s + σ * (Real.pi / 2)) = -(σ * Real.sin (n * s)) ∧
      Real.sin (n * s + σ * (Real.pi / 2)) = σ * Real.cos (n * s) := by
    obtain rfl | rfl := Int.units_eq_one_or σ
    · simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    · simp [← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  refine ⟨((ε * A - R) * a + ε * B * b) / R ^ 2, hs, ?_, ⟨n * R * σ, ?_, ?_⟩, ?_⟩
  · rw [← hs, hK, point, cyl, cyl, inner_vec, hcos.1, hcos.2]
    ring
  · rw [hat.deriv, (hasDerivAt_point h.toIsConfLoop ε i₀ _).deriv, hr, hz, cyl, hcos.1, hcos.2]
    ext j
    fin_cases j <;> simp [← hR]
    · linear_combination -(n * R * Real.sin (n * s)) * hσ
    · linear_combination -(n * R * Real.cos (n * s)) * hσ
  · have hR0 : R ≠ 0 := by positivity
    rw [hat.deriv_deriv, deriv_deriv_point h.toIsConfLoop ε i₀ hr, hx, real_inner_smul_right, cyl,
      inner_vec, ← hR, ← hA, ← hB]
    field_simp
    linear_combination a * (ε * A - R) * hsc - (a * (ε * A - R) + ε * b * B) * hσ
  · have h1 : level x = R * a + ε * z i₀ (n * s) * b := by
      have h2 : ‖x.2‖ = 1 := by
        rw [hx, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_cyl_sq, hab, one_pow]
      rw [level, direction, h2, inv_one, one_smul, ← hs, hK, hx, point, cyl, cyl, inner_vec, ← hR]
      linear_combination R * a * hsc
    have h2 : 0 < R ^ 2 * b ^ 2 + ε * (R * a * (A * a + B * b - z i₀ (n * s) * b) +
        ε * z i₀ (n * s) * b * (A * a + B * b)) := by
      have hC : 0 ≤ C := (abs_nonneg _).trans (h.abs_le i₀ 0).1
      rw [abs_of_nonneg hC] at hε'
      have ha1 : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg b])
      have hb1 : |b| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg a])
      have hmul {u v c : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ 1) : |u * v| ≤ c := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
      have hP : |A * a + B * b| ≤ 2 * C := (abs_add_le _ _).trans (by
        linarith [hmul (h.abs_deriv_deriv_le i₀ (n * s)).1 ha1,
          hmul (h.abs_deriv_deriv_le i₀ (n * s)).2 hb1])
      have hQ : |z i₀ (n * s) * b| ≤ C := hmul (h.abs_le i₀ (n * s)).2 hb1
      have hCD0 : 0 ≤ ε * C * D ^ 2 := mul_nonneg (mul_nonneg hε.1.le hC) (sq_nonneg D)
      have hεC : ε * C ≤ 1 / 8 := by linarith [hε.1]
      have hR2 : R ≤ 2 := by
        linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.abs_le i₀ (n * s)).1) hε.1.le]
      have h3 : |R * a * (A * a + B * b - z i₀ (n * s) * b)| ≤ 2 * (3 * C) := by
        rw [abs_mul]
        exact mul_le_mul (hmul (by rwa [abs_of_nonneg (by linarith)]) ha1)
          ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) two_pos.le
      have h4 : |ε * z i₀ (n * s) * b * (A * a + B * b)| ≤ ε * C * (2 * C) := by
        rw [mul_assoc ε, abs_mul, abs_mul, abs_of_pos hε.1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hQ hε.1.le) hP (abs_nonneg _)
          (mul_nonneg hε.1.le hC)
      have h5 : 8 * (ε * C) < b ^ 2 := by
        have h6 : 1 ≤ D ^ 2 * b ^ 2 := by
          rw [← sq_abs b, ← mul_pow]
          exact one_le_pow₀ hb
        have h7 : D ^ 2 * (8 * (ε * C)) < D ^ 2 * b ^ 2 := by linarith [hε.1, mul_nonneg hε.1.le hC]
        exact lt_of_mul_lt_mul_left h7 (sq_nonneg D)
      have h6 := mul_le_mul_of_nonneg_right (one_le_pow₀ hR1 (n := 2)) (sq_nonneg b)
      have h7 := mul_le_mul_of_nonneg_left (add_le_add (neg_le_of_abs_le h3) (neg_le_of_abs_le h4))
        hε.1.le
      linarith [mul_le_mul_of_nonneg_right hεC (mul_nonneg hε.1.le hC), mul_nonneg hε.1.le hC]
    rw [h1]
    have h3 : 1 + (R * a + ε * z i₀ (n * s) * b) * (((ε * A - R) * a + ε * B * b) / R ^ 2) =
        (R ^ 2 * b ^ 2 + ε * (R * a * (A * a + B * b - z i₀ (n * s) * b) +
          ε * z i₀ (n * s) * b * (A * a + B * b))) / R ^ 2 := by
      field_simp
      linear_combination -R ^ 2 * hab
    rw [h3]
    positivity

/-- **Short chords at wide slices are saddles**, between points where the knot crosses the half
plane of the slice. -/
theorem IsTame.eventually_saddle (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (c : ReebChord K) (s t : ℝ), K 0 s = c.start.1 → K 0 t = c.finish.1 → c.length < 1 →
      0 < Real.cos (2 * m * (n * t)) → c.hessian.det < 0 ∧ ∀ σ : ℤˣ,
        (∃ k, CrossesPlane K (cyl (1, 0) (n * t + σ * (Real.pi / 2))) c.start s k) ∧
          ∃ k, CrossesPlane K (cyl (1, 0) (n * t + σ * (Real.pi / 2))) c.finish t k := by
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_exists_chords (n := n) hm C,
    IsSteep.eventually_crossesPlane (n := n) (m := m) C (1 + 2 * C ^ 2)]
    with ε (hε : 0 < ε) hch hcr ρ r z h K i₀ hK c s t hs ht hc hcos
  obtain ⟨-, -, e, he⟩ := hch h (IsKnot.sameCycle h.toIsConfLoop ⟨i₀, hK⟩) K ⟨i₀, hK⟩
  obtain ⟨x, rfl⟩ := e.surjective c
  obtain ⟨h1, h2, h3⟩ := he x
  have hp : (e x).length • (e x).start.2 = (e x).finish.1 - (e x).start.1 := by
    simp [ReebChord.finish, reebFlow]
  obtain ⟨-, -, hn, -⟩ := (e x).start_mem
  rw [h1, h2] at hp
  have hs' := (hK s).symm.trans (hs.trans h1)
  have ht' := (hK t).symm.trans (ht.trans h2)
  rcases x with ⟨k, ⟨⟨i, j⟩, hij⟩⟩ | ⟨k, i, j⟩
  · generalize e (.short k ⟨(i, j), hij⟩) = c at *
    obtain ⟨-, q, hq⟩ := eq_of_point_eq h.toIsConfLoop hε hs'
    obtain ⟨-, q', hq'⟩ := eq_of_point_eq h.toIsConfLoop hε ht'
    simp only [ChordName.finish, ChordName.start, point_sub_point] at hp
    set θ := k * (Real.pi / (2 * m)) with hθ
    have hslice {u : ℝ} {q : ℤ} (hu : n * u - θ = q * (2 * Real.pi)) :
        Real.sin (2 * m * (n * u)) = 0 ∧ Real.cos (2 * m * (n * u)) = (-1) ^ (k : ℕ) := by
      have h4 : 2 * m * (n * u) = 2 * m * θ + (2 * m * q : ℤ) * (2 * Real.pi) := by
        push_cast
        linear_combination 2 * m * hu
      rw [h4, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, hθ, angle_mul hm]
      exact ⟨Real.sin_nat_mul_pi _, Real.cos_nat_mul_pi _⟩
    have hev : Even (k : ℕ) := by
      by_contra h4
      rw [(hslice hq').2, (Nat.not_even_iff_odd.1 h4).neg_one_pow] at hcos
      norm_num at hcos
    refine ⟨?_, fun σ => ?_⟩
    · by_contra h4
      rw [ReebChord.degree, if_neg h4, ChordName.degree, if_pos hev] at h3
      split_ifs at h3
      omega
    -- the covector
    obtain ⟨a, b, hp', hab⟩ : ∃ a b, c.start.2 = cyl (a, b) θ ∧
        a * (z j θ - z i θ) = (r j θ - r i θ) * b := by
      refine ⟨c.length⁻¹ * (ε * (r j θ - r i θ)), c.length⁻¹ * (ε * (z j θ - z i θ)), ?_, by ring⟩
      rw [← inv_smul_smul₀ c.length_pos.ne' c.start.2, hp]
      ext l
      fin_cases l <;> simp [cyl] <;> ring
    have hab1 : a ^ 2 + b ^ 2 = 1 := by
      rw [← norm_cyl_sq (a, b) θ, ← hp', hn, one_pow]
    have hb : 1 ≤ (1 + 2 * C ^ 2) * |b| := by
      have h4 := h.le_height j i θ hij.symm (by rw [hθ, angle_mul hm, Real.sin_nat_mul_pi])
      have h5 : |r j θ - r i θ| ≤ 2 * C := (abs_sub _ _).trans (by
        linarith [(h.abs_le i θ).1, (h.abs_le j θ).1])
      have hC : 0 ≤ C := (abs_nonneg _).trans (h.abs_le i 0).1
      have h6 : |a| ≤ 2 * C ^ 2 * |b| := by
        have h7 := congrArg abs hab
        rw [abs_mul, abs_mul] at h7
        calc |a| ≤ |a| * (C * |z j θ - z i θ|) := le_mul_of_one_le_right (abs_nonneg a) h4
          _ = C * (|r j θ - r i θ| * |b|) := by rw [← h7]; ring
          _ ≤ C * (2 * C * |b|) := by gcongr
          _ = _ := by ring
      have h7 : 1 ≤ |a| + |b| := by
        rw [← sq_abs a, ← sq_abs b] at hab1
        nlinarith [abs_nonneg a, abs_nonneg b]
      linarith
    have hcyl (c : ℝ × ℝ) {u : ℝ} {q : ℤ} (hu : u - θ = q * (2 * Real.pi)) (v : ℝ) :
        cyl c (u + v) = cyl c (θ + v) := by
      rw [← cyl_add_int_mul_two_pi c (θ + v) q]
      congr 1
      linear_combination hu
    have key {x : Phase} {u : ℝ} {q : ℤ} (hu : n * u - θ = q * (2 * Real.pi)) (hx : K 0 u = x.1)
        (hx' : x.2 = cyl (a, b) θ) :
        ∃ k, CrossesPlane K (cyl (1, 0) (n * t + σ * (Real.pi / 2))) x u k := by
      have h4 := hcr h.toIsSteep K i₀ hK x u a b hx (hslice hu).1 (by
        simpa [hx'] using (hcyl (a, b) hu 0).symm) hab1 hb σ
      rwa [hcyl _ hu, ← hcyl _ hq'] at h4
    exact ⟨key hq hs hp', key hq' ht hp'⟩
  · simp only [ChordName.finish, ChordName.start, point_add_pi_sub_point] at hp
    have h4 := congrArg (‖·‖ ^ 2) hp
    simp only [norm_smul, hn, mul_one, norm_cyl_sq, Real.norm_of_nonneg (e _).length_pos.le] at h4
    have h5 := mul_pos hε (h.pos i (k * (Real.pi / (2 * m))))
    have h6 := mul_pos hε (h.pos j (k * (Real.pi / (2 * m)) + Real.pi))
    have h7 := (e (.long k i j)).length_pos
    nlinarith

open Compactness (stripCylinder)

/-- **Discs with two positive mixed ends at one narrow slice have all their other ends there.** -/
theorem IsTame.eventually_sum_eq_zero (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder (b i)) →
      c.IsToKnot →
      (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false ∧ (e i.castSucc).length < 1) →
      b (Fin.last l) = true → (e (Fin.last l)).IsFromKnot →
      ∀ (f : S.FramedChord) (g : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (g i).IsOver ((e i).cylinder (b i))) →
      S.HasClasses u x g f A → ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons f.left (fun i : Fin l => (g i.castSucc).right) →
      t = (fun j => (g j).left + turns (A j.castSucc)) →
      Real.cos (2 * m * (n * s 0 0)) < 0 → ∑ j, n * (t j 0 - s j 0) = 0 →
        ∀ i, ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) = 0 := by
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [self_mem_nhdsWithin, hB, IsSteep.eventually_ends (n := n) hm C one_pos,
    IsTame.eventually_saddle (n := n) hm C]
    with ε (hε : 0 < ε) hturn hends hsad ρ r z h hcrit K i₀ hK S Θ hΘ hΘ' l x u c e b hu hc hpure hb
      hlast f g A hf hg hA s t hs ht hcos hsum
  obtain ⟨w, lift, Λ, Ψ, hw, hang, hst, hw1, -, -, hhalf, -, σ, hroom⟩ := hturn h.toIsSteep hcrit K
    i₀ hK S Θ hΘ hΘ' l x u c e b hu hc (fun i => ⟨(hpure i).1, (hpure i).2.1⟩)
    (by rwa [if_pos hb]) f g A hf hg hA s t hs ht
  obtain ⟨σ', -, -, hI, -⟩ := hhalf hb fun i => (hpure i).2.2
  rw [hsum, mul_zero, zero_add] at hroom
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set η := Real.pi / (2 * m) with hη
  have hη0 : 0 < η := by positivity
  have hηπ : 2 * η ≤ Real.pi := by
    have h2 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hover (i : Fin l) : (g i.castSucc).IsOver (stripCylinder
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i).1), false)) := by
    have h2 := hg i.castSucc
    rwa [(hpure i).2.1] at h2
  -- the places of the arcs
  have hstart (j) : ∃ q : ℤ, n * s j 0 - ∑ i ∈ Finset.Iio j, n * (t i 0 - s i 0) =
      n * s 0 0 + q * (2 * Real.pi) := by
    obtain ⟨q, hq, hq'⟩ := start_sub_sum (a := fun j => n * s j 0) (b := fun j => n * t j 0)
      (P := fun _ => True) (fun i => by
        obtain ⟨k, ⟨a, ha⟩, ⟨-, ⟨b, hb⟩, -⟩ | ⟨h3, -⟩⟩ :=
          hends h.toIsSteep K 0 i₀ hK S Θ hΘ' _ _ (hover i)
        · refine ⟨2 * (a - b - n * A i.castSucc.castSucc 0), fun _ => even_two_mul _, ?_⟩
          simp only [hs, ht, Fin.cons_succ, Pi.add_apply, turns]
          push_cast
          linear_combination ha - hb
        · exact absurd (hpure i).2.2 (not_lt.2 (one_le_two.trans h3.1))) j
    obtain ⟨q, rfl⟩ := hq fun _ => trivial
    refine ⟨q, ?_⟩
    simp only [mul_sub]
    rw [hq']
    push_cast
    ring
  have hmem (v : Fin 3 → ℝ) (hv : Real.sin (2 * m * (n * v 0)) = 0) :
      n * v 0 ∈ AddSubgroup.zmultiples η := (sin_slice_eq_zero_iff hm).1 hv
  intro i
  by_contra hi
  -- the end at a wide slice
  obtain ⟨i, rfl⟩ : ∃ i' : Fin l, i = i'.castSucc := by
    induction i using Fin.lastCases with
    | last =>
      refine absurd ?_ hi
      rwa [← Fin.top_eq_last, Finset.Iic_top]
    | cast i => exact ⟨i, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, ∑ j ∈ Finset.Iic i.castSucc, n * (t j 0 - s j 0) = τ * η := by
    obtain ⟨N, hN⟩ := AddSubgroup.mem_zmultiples_iff.1 (sum_mem fun j (_ : j ∈ Finset.Iic
      i.castSucc) => sub_mem (hmem _ (hst j).2) (hmem _ (hst j).1))
    simp only [← mul_sub] at hN
    have h2 := hI 0 i.castSucc
    have h3 := hI i.succ (Fin.last l)
    rw [show Finset.Icc 0 i.castSucc = Finset.Iic i.castSucc by ext; simp, ← hN] at h2
    rw [show Finset.Icc i.succ (Fin.last l) = (Finset.Iic i.castSucc)ᶜ by
      ext j; simp [Fin.le_last, Fin.castSucc_lt_iff_succ_le], eq_neg_of_add_eq_zero_right
        ((Finset.sum_add_sum_compl _ _).trans hsum), ← hN] at h3
    rw [← hN, zsmul_eq_mul, mul_eq_zero, or_iff_left hη0.ne', Int.cast_eq_zero] at hi
    rw [zsmul_eq_mul] at h2 h3
    obtain ⟨h4, h5⟩ : -1 ≤ (N : ℝ) ∧ (N : ℝ) ≤ 1 := by
      constructor <;> refine le_of_mul_le_mul_right ?_ hη0 <;>
        obtain rfl | rfl := Int.units_eq_one_or σ' <;> push_cast at h2 h3 <;> linarith
    have h6 : -1 ≤ N := by exact_mod_cast h4
    have h7 : N ≤ 1 := by exact_mod_cast h5
    obtain ⟨τ, rfl⟩ : IsUnit N := Int.isUnit_iff.2 (by omega)
    exact ⟨τ, by rw [← hN, zsmul_eq_mul]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, n * t i.castSucc 0 = n * s 0 0 + τ * η + q * (2 * Real.pi) := by
    obtain ⟨q, hq⟩ := hstart i.castSucc
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)] at hτ
    exact ⟨q, by linear_combination hq + hτ⟩
  have hcos' : 0 < Real.cos (2 * m * (n * t i.castSucc 0)) := by
    have h2 : 2 * m * (n * t i.castSucc 0) =
        2 * m * (n * s 0 0) + τ * Real.pi + (2 * m * q : ℤ) * (2 * Real.pi) := by
      rw [hq, hη]
      push_cast
      field_simp
    rw [h2, Real.cos_add_int_mul_two_pi]
    obtain rfl | rfl := Int.units_eq_one_or τ
    · simpa [Real.cos_add_pi] using hcos
    · simpa [← sub_eq_add_neg, Real.cos_sub_pi] using hcos
  set φ := n * t i.castSucc 0 + τ * (Real.pi / 2) with hφ
  -- the component of the knot across the slice
  have hinner {θ v : ℝ} {q' : ℤ} (hθ : θ = n * s 0 0 + v + q' * (2 * Real.pi)) :
      ⟪cyl (1, 0) φ, point r z ε i₀ θ⟫ = -((1 + ε * r i₀ θ) * Real.sin (η - τ * v)) := by
    have h2 : Real.cos (θ - φ) = -Real.sin (η - τ * v) := by
      have h3 : θ - φ = v - τ * η - τ * (Real.pi / 2) + (q' - q : ℤ) * (2 * Real.pi) := by
        rw [hφ, hq, hθ]
        push_cast
        ring
      rw [h3, Real.cos_add_int_mul_two_pi]
      obtain rfl | rfl := Int.units_eq_one_or τ
      · simp [Real.cos_sub_pi_div_two, ← Real.sin_neg]
      · simpa [Real.cos_add_pi_div_two] using congrArg Real.sin (add_comm v η)
    rw [Real.cos_sub] at h2
    rw [point, cyl, cyl, inner_vec]
    linear_combination (1 + ε * r i₀ θ) * h2
  have hends₀ : torusPoint K S.normal (s i.succ 0) (s i.succ 1) =
      ((e i.castSucc).toReebChord (hpure i).1).start := by
    rw [hs, Fin.cons_succ]
    exact (torusPoint_ends (hover i)).1
  have hends₁ : torusPoint K S.normal (t i.castSucc 0) (t i.castSucc 1) =
      ((e i.castSucc).toReebChord (hpure i).1).finish := by
    rw [ht]
    exact ((hover i).torusPoint_eq _).2
  obtain ⟨hdet, hcr⟩ := hsad h K i₀ hK _ _ _ (congrArg Prod.fst hends₀) (congrArg Prod.fst hends₁)
    (hpure i).2.2 hcos'
  obtain ⟨⟨k₀, hk₀⟩, k₁, hk₁⟩ := hcr τ
  have hpos (θ : ℝ) : 0 < 1 + ε * r i₀ θ := add_pos one_pos (mul_pos hε (h.pos _ _))
  refine hdet.not_ge (hw.det_hessian_nonneg S.isSeifertNormal ?_ (fun y hy hyx => ?_) ?_ hends₀
    hends₁ hk₀ hk₁)
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_cyl_sq]
    norm_num
  · obtain ⟨j, hj⟩ := exists_mem_cutArc hw.strictMono hyx
    obtain ⟨j, rfl⟩ : ∃ j' : Fin (l + 1), j = j'.castSucc := by
      induction j using Fin.lastCases with
      | last =>
        have h2 := hj (Fin.last l)
        rw [if_pos (Fin.castSucc_lt_last _)] at h2
        exact absurd h2 hy.not_gt
      | cast j => exact ⟨j, rfl⟩
    obtain ⟨q', hq'⟩ := hstart j
    have h2 := mem_Icc_of_abs_sub_le hm (σ := σ) (neg_mem (AddSubgroup.mem_zmultiples η))
      (AddSubgroup.mem_zmultiples η) (c := n * s j 0 - ∑ i ∈ Finset.Iio j, n * (t i 0 - s i 0))
      (sub_mem (hmem _ (hst j).1) (sum_mem fun i _ => mul_sub (n : ℝ) _ _ ▸
        sub_mem (hmem _ (hst i).2) (hmem _ (hst i).1))) (hang.abs_sub_le (lift y)) (by
        convert hroom j y hj using 2
        ring)
    rw [hq'] at h2
    rw [hK, hinner (v := n * lift y 0 - (n * s 0 0 + q' * (2 * Real.pi))) (q' := q') (by ring)]
    refine neg_nonpos.2 (mul_nonneg (hpos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)) <;>
      obtain rfl | rfl := Int.units_eq_one_or σ <;> obtain rfl | rfl := Int.units_eq_one_or τ <;>
      push_cast at h2 ⊢ <;> linarith [h2.1, h2.2]
  · rw [hK, hinner (v := 0) (q' := 0) (by simp), mul_zero, sub_zero]
    exact neg_ne_zero.2 (mul_pos (hpos _) (Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith))).ne'

end KnotContact.Thin

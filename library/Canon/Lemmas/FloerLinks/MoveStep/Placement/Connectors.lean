/-
Connecting points of two concentric circles by polygons.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Connectors in an annulus

Points on a circle are joined to points in the same cyclic order on a smaller concentric circle
by polygons that cross every circle between once and do not meet one another.

## Main definitions and results

* `FloerLinks.MovePlacement.IsConnectors`: such polygons, with their angles as functions of
  the radius.
* `FloerLinks.MovePlacement.exists_connectors`: they exist.
* `FloerLinks.MovePlacement.IsConnectors.segment_inter`: they meet only in common vertices.
-/

noncomputable section

open Real Set FoamCat

namespace FloerLinks.MovePlacement

/-- The polygons `v i 0, …, v i K` run from the angle `φ i` on the circle of radius `R` in to the
angle `ψ i` on that of radius `r`, their vertices on the circles of radii `ρ s`, and `β i` is the
angle of the `i`-th as a function of the radius. -/
structure IsConnectors (c : ℝ × ℝ) (r R : ℝ) (n : ℕ) (φ ψ : ℕ → ℝ) (K : ℕ)
    (v : ℕ → ℕ → ℝ × ℝ) (ρ : ℕ → ℝ) (β : ℕ → ℝ → ℝ) : Prop where
  pos : 0 < K
  radius_zero : ρ 0 = R
  radius_last : ρ K = r
  radius_lt : ∀ s < K, ρ (s + 1) < ρ s
  start : ∀ i, v i 0 = polarPoint c R (φ i)
  finish : ∀ i, v i K = polarPoint c r (ψ i)
  norm_vertex : ∀ i s, s ≤ K → ‖planeVector c (v i s)‖ = ρ s
  continuous_angle : ∀ i, Continuous (β i)
  knots : ∀ σ, IsKnots n fun i => β i σ
  angle_outside : ∀ i ≤ n, ∀ σ, R ≤ σ → β i σ = φ i
  angle_inside : ∀ i ≤ n, ∀ σ, σ ≤ r → β i σ = ψ i
  mem_segment_iff : ∀ i ≤ n, ∀ s < K, ∀ x,
    x ∈ segment ℝ (v i (s + 1)) (v i s) ↔
      ∃ σ ∈ Icc (ρ (s + 1)) (ρ s), x = polarPoint c σ (β i σ)

/-- A point of the plane is determined by radius and angle. -/
theorem angle_eq_of_polarPoint_eq {c : ℝ × ℝ} {σ : ℝ} (hσ : 0 < σ) {a b : ℝ}
    (h : polarPoint c σ a = polarPoint c σ b) : ∃ k : ℤ, a = b + k * (2 * π) := by
  obtain ⟨k, hk⟩ := exists_arg_polarPoint c hσ a
  obtain ⟨l, hl⟩ := exists_arg_polarPoint c hσ b
  refine ⟨l - k, ?_⟩
  rw [h, hl] at hk
  push_cast
  linarith

/-- Cyclically ordered angles are different as directions. -/
theorem IsKnots.eq_of_eq_add_int {n : ℕ} {b : ℕ → ℝ} (hb : IsKnots n b) {i j : ℕ} (hi : i < n)
    (hj : j < n) {k : ℤ} (h : b i = b j + k * (2 * π)) : i = j ∧ k = 0 := by
  have hbound : ∀ p q, p < n → q < n → b p < b q + 2 * π := by
    intro p q hp hq
    calc b p < b (p + 1) := hb.2.1 p hp
      _ ≤ b n := hb.le hp le_rfl
      _ = b 0 + 2 * π := hb.2.2
      _ ≤ b q + 2 * π := by linarith [hb.le (Nat.zero_le q) hq.le]
  have h₁ := hbound i j hi hj
  have h₂ := hbound j i hj hi
  rw [h] at h₁ h₂
  have hk : k = 0 := by
    have hpi := two_pi_pos
    have h₃ : (k : ℝ) < 1 := by nlinarith
    have h₄ : (-1 : ℝ) < k := by nlinarith
    have h₃' : k < 1 := by exact_mod_cast h₃
    have h₄' : -1 < k := by exact_mod_cast h₄
    omega
  subst hk
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · linarith [hb.2.1 i hi, hb.le (show i + 1 ≤ j from hij) hj.le]
  · exact hij
  · linarith [hb.2.1 j hj, hb.le (show j + 1 ≤ i from hij) hi.le]

/-- Connectors exist between two families of angles in cyclic order. -/
theorem exists_connectors (c : ℝ × ℝ) {r R : ℝ} (hr : 0 < r) (hR : r < R) {n : ℕ} {φ ψ : ℕ → ℝ}
    (hφ : IsKnots n φ) (hψ : IsKnots n ψ) :
    ∃ K v ρ β, IsConnectors c r R n φ ψ K v ρ β := by
  classical
  -- the fineness of the subdivision
  set C : ℝ := ∑ i ∈ Finset.range (n + 1), |ψ i - φ i| with hC
  have hCi : ∀ i ≤ n, |ψ i - φ i| ≤ C := fun i hi =>
    Finset.single_le_sum (f := fun i => |ψ i - φ i|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  obtain ⟨g, hg, hgap⟩ : ∃ g : ℝ, 0 < g ∧
      ∀ i < n, g ≤ φ (i + 1) - φ i ∧ g ≤ ψ (i + 1) - ψ i := by
    have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 hφ.1⟩
    refine ⟨(Finset.range n).inf' hne fun i => min (φ (i + 1) - φ i) (ψ (i + 1) - ψ i),
      (Finset.lt_inf'_iff hne).2 fun i hi => lt_min
        (sub_pos.2 (hφ.2.1 i (Finset.mem_range.1 hi)))
        (sub_pos.2 (hψ.2.1 i (Finset.mem_range.1 hi))), fun i hi => ?_⟩
    exact le_min_iff.1 (Finset.inf'_le (s := Finset.range n)
      (f := fun i => min (φ (i + 1) - φ i) (ψ (i + 1) - ψ i)) (Finset.mem_range.2 hi))
  obtain ⟨K, hK⟩ := exists_nat_gt
    (max (max (2 * C / g) (2 * C / π)) (max (R * C ^ 2 / (2 * (R - r))) 0))
  simp only [max_lt_iff] at hK
  obtain ⟨⟨hK₁, hK₂⟩, hK₃, hK₀⟩ := hK
  have hKn : 0 < K := by exact_mod_cast hK₀
  rw [div_lt_iff₀ hg] at hK₁
  rw [div_lt_iff₀ pi_pos] at hK₂
  rw [div_lt_iff₀ (by linarith)] at hK₃
  set δ : ℕ → ℝ := fun i => (ψ i - φ i) / K with hδdef
  have hδ : ∀ i ≤ n, |δ i| ≤ C / K := fun i hi => by
    rw [hδdef, abs_div, abs_of_pos hK₀]
    exact div_le_div_of_nonneg_right (hCi i hi) hK₀.le
  have hδg : C / K < g / 2 := by rw [div_lt_div_iff₀ hK₀ two_pos]; linarith
  have hδπ : C / K < π / 2 := by rw [div_lt_div_iff₀ hK₀ two_pos]; linarith
  set θ : ℕ → ℕ → ℝ := fun i s => φ i + s * δ i with hθdef
  set d : ℝ := (R - r) / K with hddef
  have hd : 0 < d := div_pos (sub_pos.2 hR) hK₀
  set ρ : ℕ → ℝ := fun s => R - s * d with hρdef
  have hKd : (K : ℝ) * d = R - r := mul_div_cancel₀ _ hK₀.ne'
  have hρlast : ρ K = r := by show R - K * d = r; linarith
  have hθlast : ∀ i, θ i K = ψ i := fun i => by
    show φ i + K * ((ψ i - φ i) / K) = ψ i
    rw [mul_div_cancel₀ _ hK₀.ne']
    ring
  have hρsucc : ∀ s, ρ (s + 1) = ρ s - d := fun s => by simp [hρdef]; ring
  have hρanti : ∀ s t, s ≤ t → ρ t ≤ ρ s := fun s t h =>
    sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hd.le) _
  have hρlt : ∀ s t, s < t → ρ t < ρ s := fun s t h =>
    sub_lt_sub_left (mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hd) _
  have hρpos : ∀ s ≤ K, 0 < ρ s := fun s hs => by linarith [hρanti s K hs]
  set v : ℕ → ℕ → ℝ × ℝ := fun i s => polarPoint c (ρ s) (θ i s) with hvdef
  have hnorm : ∀ i s, s ≤ K → ‖planeVector c (v i s)‖ = ρ s := fun i s hs =>
    norm_planeVector_polarPoint c (hρpos s hs).le _
  have hθsucc : ∀ i s, θ i (s + 1) = θ i s + δ i := fun i s => by simp [hθdef]; ring
  -- each segment leaves its inner end away from the centre
  have hdot : ∀ i ≤ n, ∀ s < K, 0 ≤ dot2 (v i (s + 1) - c) (v i s - v i (s + 1)) := by
    intro i hi s hs
    have e : dot2 (v i (s + 1) - c) (v i s - v i (s + 1)) =
        ρ (s + 1) * (ρ s * cos (θ i s - θ i (s + 1)) - ρ (s + 1)) := by
      rw [cos_sub]
      simp only [hvdef, dot2, polarPoint, Prod.fst_sub, Prod.snd_sub]
      linear_combination -ρ (s + 1) ^ 2 * sin_sq_add_cos_sq (θ i (s + 1))
    rw [e]
    refine mul_nonneg (hρpos _ hs).le (sub_nonneg.2 ?_)
    rw [show θ i s - θ i (s + 1) = -δ i by rw [hθsucc]; ring, cos_neg, hρsucc]
    have h₁ := one_sub_sq_div_two_le_cos (x := δ i)
    have h₂ : δ i ^ 2 ≤ (C / K) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ i hi) 2
    have h₃ : R * ((C / K) ^ 2 / 2) ≤ d := by
      rw [hddef, div_pow, div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hK₀]
      nlinarith [hK₃, hK₀, sub_pos.2 hR]
    have h₄ : ρ s * (δ i ^ 2 / 2) ≤ R * ((C / K) ^ 2 / 2) := by
      refine mul_le_mul (by linarith [hρanti 0 s (Nat.zero_le s), show ρ 0 = R by simp [hρdef]])
        (by linarith) (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h₁ (hρpos s hs.le).le]
  have hne : ∀ i s, s < K → v i (s + 1) ≠ v i s := fun i s hs h => by
    have := congrArg (fun x => ‖planeVector c x‖) h
    rw [hnorm _ _ hs, hnorm _ _ hs.le] at this
    linarith [hρlt s (s + 1) (Nat.lt_succ_self s)]
  set A : ℕ → ℕ → ℝ → ℝ := fun i s => radialAngle c (v i (s + 1)) (v i s) (θ i (s + 1)) with hA
  have hlow : ∀ i ≤ n, ∀ s < K, ∀ σ, σ ≤ ρ (s + 1) → A i s σ = θ i (s + 1) :=
    fun i hi s hs σ hσ => radialAngle_of_le (hdot i hi s hs) (hne i s hs)
      (by rwa [hnorm _ _ hs])
  have hend : ∀ i ≤ n, ∀ s < K, A i s (ρ s) = θ i s := fun i hi s hs => by
    rw [← hnorm i s hs.le]
    refine radialAngle_end (hdot i hi s hs) (hne i s hs) (hρpos _ hs) (hρpos _ hs.le) rfl rfl ?_
    rw [show θ i s - θ i (s + 1) = -δ i by rw [hθsucc]; ring, abs_neg]
    exact (hδ i hi).trans_lt hδπ
  have hhigh : ∀ i ≤ n, ∀ s < K, ∀ σ, ρ s ≤ σ → A i s σ = θ i s := by
    intro i hi s hs σ hσ
    rw [← hend i hi s hs]
    show θ i (s + 1) + _ = θ i (s + 1) + _
    rw [radialParam_of_ge (hdot i hi s hs) (hne i s hs) (by rwa [hnorm _ _ hs.le]),
      radialParam_of_ge (hdot i hi s hs) (hne i s hs) (hnorm i s hs.le).le]
  set β : ℕ → ℝ → ℝ :=
    fun i σ => θ i K + ∑ s ∈ Finset.range K, (A i s σ - θ i (s + 1)) with hβdef
  have htel : ∀ i m, ∑ s ∈ Finset.range m, (θ i s - θ i (s + 1)) = θ i 0 - θ i m :=
    fun i m => Finset.sum_range_sub' (θ i) m
  have hmid : ∀ i ≤ n, ∀ t < K, ∀ σ ∈ Icc (ρ (t + 1)) (ρ t), β i σ = A i t σ := by
    intro i hi t ht σ hσ
    have hterm : ∀ s ∈ Finset.range K, A i s σ - θ i (s + 1) =
        (if s = t then A i t σ - θ i (t + 1) else 0) +
          if t < s then θ i s - θ i (s + 1) else 0 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rcases lt_trichotomy s t with h | rfl | h
      · rw [hlow i hi s hs σ (hσ.2.trans (hρanti _ _ h)), if_neg h.ne, if_neg h.asymm]
        ring
      · simp
      · rw [hhigh i hi s hs σ ((hρanti _ _ h).trans hσ.1), if_neg h.ne', if_pos h, zero_add]
    have hsplit : ∑ s ∈ Finset.range K, (if t < s then θ i s - θ i (s + 1) else 0) =
        θ i (t + 1) - θ i K := by
      rw [← Finset.sum_filter]
      have : (Finset.range K).filter (fun s => t < s) = Finset.Ico (t + 1) K := by
        ext x; simp; omega
      rw [this, Finset.sum_Ico_eq_sub _ ht, htel, htel]
      ring
    simp only [hβdef]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 ht), hsplit]
    ring
  have hout : ∀ i ≤ n, ∀ σ, R ≤ σ → β i σ = φ i := fun i hi σ hσ => by
    simp only [hβdef]
    rw [Finset.sum_congr rfl fun s hs => by
      rw [hhigh i hi s (Finset.mem_range.1 hs) σ
        ((hρanti 0 s (Nat.zero_le s)).trans (by simpa [hρdef] using hσ))], htel]
    simp [hθdef]
  have hins : ∀ i ≤ n, ∀ σ, σ ≤ r → β i σ = ψ i := fun i hi σ hσ => by
    simp only [hβdef]
    rw [Finset.sum_eq_zero fun s hs => by
      rw [hlow i hi s (Finset.mem_range.1 hs) σ
        (hσ.trans (hρlast.ge.trans (hρanti _ _ (Finset.mem_range.1 hs)))), sub_self],
      add_zero, hθlast]
  have hcont : ∀ i ≤ n, Continuous (β i) := fun i hi => continuous_const.add
    (continuous_finsetSum _ fun s hs => ((continuous_radialAngle (hdot i hi s
      (Finset.mem_range.1 hs)) (hne i s (Finset.mem_range.1 hs))
      (hρpos _ (Finset.mem_range.1 hs)) rfl)).sub continuous_const)
  -- the last polygon is the first one a turn later
  have hlast : ∀ σ, β n σ = β 0 σ + 2 * π := by
    have hθ : ∀ s, θ n s = θ 0 s + 2 * π := fun s => by
      simp only [hθdef, hδdef, hφ.2.2, hψ.2.2]
      ring
    have hv : ∀ s, v n s = v 0 s := fun s => by
      have := polarPoint_add_int c (ρ s) (θ 0 s) 1
      rw [Int.cast_one, one_mul] at this
      simp only [hvdef, hθ, this]
    intro σ
    simp only [hβdef, hA, radialAngle, hv, hθ]
    ring_nf
  have hgapθ : ∀ i < n, ∀ s ≤ K, g ≤ θ (i + 1) s - θ i s := by
    intro i hi s hs
    have hs1 : (s : ℝ) / K ≤ 1 := (div_le_one hK₀).2 (Nat.cast_le.2 hs)
    have hs0 : (0 : ℝ) ≤ s / K := by positivity
    have e : θ (i + 1) s - θ i s =
        (1 - s / K) * (φ (i + 1) - φ i) + s / K * (ψ (i + 1) - ψ i) := by
      simp only [hθdef, hδdef]; ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (hgap i hi).1 (sub_nonneg.2 hs1),
      mul_le_mul_of_nonneg_left (hgap i hi).2 hs0]
  have hknots : ∀ σ, IsKnots n fun i => β i σ := by
    refine fun σ => ⟨hφ.1, fun i hi => ?_, hlast σ⟩
    rcases le_or_gt R σ with hσ | hσ
    · simp only [hout i hi.le σ hσ, hout (i + 1) hi σ hσ]; exact hφ.2.1 i hi
    rcases le_or_gt σ r with hσ' | hσ'
    · simp only [hins i hi.le σ hσ', hins (i + 1) hi σ hσ']; exact hψ.2.1 i hi
    -- the interval of radii that contains `σ`
    obtain ⟨t, ht, hσt⟩ : ∃ t < K, σ ∈ Icc (ρ (t + 1)) (ρ t) := by
      have hex : ∃ t, ρ (t + 1) ≤ σ :=
        ⟨K - 1, by rw [Nat.sub_add_cancel hKn, hρlast]; exact hσ'.le⟩
      refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex ?_) (Nat.sub_lt hKn Nat.one_pos),
        Nat.find_spec hex, ?_⟩
      · rw [Nat.sub_add_cancel hKn, hρlast]; exact hσ'.le
      · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
        · rw [h]; simpa [hρdef] using hσ.le
        · have := Nat.find_min hex (Nat.sub_lt h Nat.one_pos)
          rw [Nat.sub_add_cancel h] at this
          exact (not_le.1 this).le
    simp only [hmid i hi.le t ht σ hσt, hmid (i + 1) hi t ht σ hσt]
    have hb : ∀ j ≤ n, |A j t σ - θ j (t + 1)| ≤ C / K := by
      intro j hj
      have := radialAngle_mem_uIcc (hdot j hj t ht) (hne j t ht) (hρpos _ ht) rfl σ
      rw [hnorm j t ht.le, show radialAngle c _ _ _ (ρ t) = _ from hend j hj t ht] at this
      refine (Set.abs_sub_left_of_mem_uIcc this).trans ?_
      rw [show θ j t - θ j (t + 1) = -δ j by rw [hθsucc]; ring, abs_neg]
      exact hδ j hj
    have h₁ := abs_le.1 (hb i hi.le)
    have h₂ := abs_le.1 (hb (i + 1) hi)
    linarith [hgapθ i hi (t + 1) ht]
  refine ⟨K, v, ρ, fun i => if i ≤ n then β i else fun _ => 0, hKn, by simp [hρdef], hρlast,
    fun s hs => hρlt s (s + 1) (Nat.lt_succ_self s), fun i => by simp [hvdef, hθdef, hρdef],
    fun i => by simp only [hvdef, hθlast, hρlast], hnorm, fun i => ?_, fun σ => ?_,
    fun i hi σ hσ => ?_, fun i hi σ hσ => ?_, fun i hi s hs x => ?_⟩
  · split_ifs with h
    exacts [hcont i h, continuous_const]
  · refine ⟨hφ.1, fun i hi => ?_, ?_⟩
    · simpa [hi.le, Nat.succ_le_of_lt hi] using (hknots σ).2.1 i hi
    · simpa using hlast σ
  · simpa [hi] using hout i hi σ hσ
  · simpa [hi] using hins i hi σ hσ
  · rw [mem_segment_iff_radialAngle (hdot i hi s hs) (hne i s hs) (hρpos _ hs) rfl,
      hnorm i (s + 1) hs, hnorm i s hs.le]
    simp only [if_pos hi]
    refine exists_congr fun σ => and_congr_right fun hσ => ?_
    rw [hmid i hi s hs σ hσ]

namespace IsConnectors

variable {c : ℝ × ℝ} {r R : ℝ} {n : ℕ} {φ ψ : ℕ → ℝ} {K : ℕ} {v : ℕ → ℕ → ℝ × ℝ} {ρ : ℕ → ℝ}
  {β : ℕ → ℝ → ℝ} (h : IsConnectors c r R n φ ψ K v ρ β)
include h

theorem radius_le {s t : ℕ} (hst : s ≤ t) (ht : t ≤ K) : ρ t ≤ ρ s := by
  induction t with
  | zero => rw [Nat.le_zero.1 hst]
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (h.radius_lt t ht).le.trans (ih (Nat.lt_succ_iff.1 hlt) (by omega))

theorem radius_bounds {s : ℕ} (hs : s ≤ K) : r ≤ ρ s ∧ ρ s ≤ R :=
  ⟨h.radius_last.symm.le.trans (h.radius_le hs le_rfl),
    (h.radius_le (Nat.zero_le s) hs).trans h.radius_zero.le⟩

/-- Segments of connectors meet only in common ends. -/
theorem segment_inter (hr : 0 < r) {i j : ℕ} (hi : i < n) (hj : j < n) {s t : ℕ} (hs : s < K)
    (ht : t < K) (hne : (i, s) ≠ (j, t)) :
    segment ℝ (v i (s + 1)) (v i s) ∩ segment ℝ (v j (t + 1)) (v j t) ⊆
      ({v i (s + 1), v i s} : Set (ℝ × ℝ)) ∩ {v j (t + 1), v j t} := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨σ, hσ, rfl⟩ := (h.mem_segment_iff i hi.le s hs x).1 hx
  obtain ⟨σ', hσ', e⟩ := (h.mem_segment_iff j hj.le t ht _).1 hx'
  have hpos : 0 < σ := hr.trans_le ((h.radius_bounds hs).1.trans hσ.1)
  have hpos' : 0 < σ' := hr.trans_le ((h.radius_bounds ht).1.trans hσ'.1)
  obtain rfl : σ = σ' := by
    have := congrArg (fun x => ‖planeVector c x‖) e
    simpa [norm_planeVector_polarPoint c hpos.le, norm_planeVector_polarPoint c hpos'.le] using this
  obtain ⟨k, hk⟩ := angle_eq_of_polarPoint_eq hpos e
  obtain ⟨rfl, -⟩ := (h.knots σ).eq_of_eq_add_int hi hj hk
  have hst : s ≠ t := fun e => hne (by rw [e])
  have hend : ∀ s t : ℕ, s < t → t < K → σ ∈ Icc (ρ (s + 1)) (ρ s) →
      σ ∈ Icc (ρ (t + 1)) (ρ t) → polarPoint c σ (β i σ) = v i (s + 1) ∧ t = s + 1 := by
    intro a b hab hb hσa hσb
    obtain hb' : b = a + 1 := by
      by_contra hne'
      have : ρ b < ρ (a + 1) := lt_of_le_of_lt (h.radius_le (show a + 1 + 1 ≤ b by omega) hb.le)
        (h.radius_lt (a + 1) (by omega))
      linarith [hσa.1, hσb.2]
    subst hb'
    refine ⟨?_, rfl⟩
    obtain ⟨τ, hτ, e'⟩ := (h.mem_segment_iff i hi.le a (by omega) (v i (a + 1))).1
      (left_mem_segment ℝ _ _)
    have hτ0 : 0 < τ := hr.trans_le ((h.radius_bounds (show a + 1 ≤ K by omega)).1.trans hτ.1)
    obtain rfl : σ = τ := by
      have := congrArg (fun x => ‖planeVector c x‖) e'
      simp [h.norm_vertex i (a + 1) (by omega), norm_planeVector_polarPoint c hτ0.le] at this
      linarith [hσa.1, hσb.2]
    exact e'.symm
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · obtain ⟨e', rfl⟩ := hend s t hlt ht hσ hσ'
    rw [e']
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · obtain ⟨e', rfl⟩ := hend t s hlt hs hσ' hσ
    rw [e']
    exact ⟨Or.inr rfl, Or.inl rfl⟩

end IsConnectors

end FloerLinks.MovePlacement

end

/-
The turns of discs of the quadric over a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricZeros

/-!
# Turns of discs over a thin knot

A disc of the quadric over a thin knot has a long chord at its positive end and short ones at the
others, or as many long chords at the others as at the positive end, that is one or none.  In the
first case it makes half a turn round the axis, and its covector makes half a turn.  In the second
one it makes no turn and stays between two slices.

## Main result

* `KnotContact.Thin.IsSteep.eventually_turns`: the turns of a disc.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- An angle without the half turns that it makes, counted where it is `α` or `-α`. -/
private def rest (α x : ℝ) : ℝ :=
  x - Real.pi * (⌊(x + α) / (2 * Real.pi)⌋ + ⌊(x - α) / (2 * Real.pi)⌋)

/-- One if the angle is at most `α`, up to full turns, zero otherwise. -/
private def near (α x : ℝ) : ℝ :=
  ⌊(x + α) / (2 * Real.pi)⌋ - ⌊(x - α) / (2 * Real.pi)⌋

private theorem rest_near (α x : ℝ) (l : ℤ) :
    rest α (x + 2 * Real.pi * l) = rest α x ∧ near α (x + 2 * Real.pi * l) = near α x := by
  have h1 : ∀ y : ℝ, ⌊(x + 2 * Real.pi * l + y) / (2 * Real.pi)⌋ = ⌊(x + y) / (2 * Real.pi)⌋ + l :=
    fun y => by
      rw [← Int.floor_add_intCast, div_add' _ _ _ Real.two_pi_pos.ne']
      congr 2
      ring
  have h2 := h1 α
  have h3 := h1 (-α)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h3
  constructor
  · rw [rest, rest, h2, h3]
    push_cast
    ring
  · rw [near, near, h2, h3]
    push_cast
    ring

private theorem rest_near_of_abs_lt {α ψ : ℝ} (hα : α ≤ Real.pi / 2) (hψ : |ψ| < α) :
    (rest α ψ = ψ + Real.pi ∧ near α ψ = 1) ∧
      rest α (Real.pi - ψ) = Real.pi - ψ ∧ near α (Real.pi - ψ) = 0 := by
  have h1 : ∀ {y : ℝ} {l : ℤ}, 2 * Real.pi * l ≤ y → y < 2 * Real.pi * (l + 1) →
      ⌊y / (2 * Real.pi)⌋ = l := fun {y l} h1 h2 => by
    rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    constructor <;> linarith
  have h2 := abs_lt.1 hψ
  have h3 := Real.pi_pos
  have h4 := h1 (y := ψ + α) (l := 0) (by push_cast; linarith) (by push_cast; linarith)
  have h5 := h1 (y := ψ - α) (l := -1) (by push_cast; linarith) (by push_cast; linarith)
  have h6 := h1 (y := Real.pi - ψ + α) (l := 0) (by push_cast; linarith) (by push_cast; linarith)
  have h7 := h1 (y := Real.pi - ψ - α) (l := 0) (by push_cast; linarith) (by push_cast; linarith)
  rw [rest, rest, near, near, h4, h5, h6, h7]
  norm_num

/-- A chord from an angle `φ` to an angle `χ` of its covector: they are equal, up to full turns, or
the chord is long, which is the condition `P`, and its covector nearly points to the axis. -/
private def IsJoined (P : Prop) (η χ φ : ℝ) : Prop :=
  ¬P ∧ (∃ l : ℤ, χ = φ + 2 * Real.pi * l) ∨ P ∧ ∃ ψ, |ψ| < η ∧
    (∃ l : ℤ, χ = ψ + 2 * Real.pi * l) ∧ ∃ l : ℤ, φ = Real.pi - ψ + 2 * Real.pi * l

open Classical in
private theorem IsJoined.rest_near {P : Prop} {α η χ φ : ℝ} (h : IsJoined P η χ φ)
    (hα : α ≤ Real.pi / 2) (hη : η ≤ α) : |rest α χ - rest α φ| ≤ 2 * η * (if P then 1 else 0) ∧
      near α χ - near α φ = if P then 1 else 0 := by
  obtain ⟨hP, l, rfl⟩ | ⟨hP, ψ, hψ, ⟨l, rfl⟩, l', rfl⟩ := h
  · rw [(Thin.rest_near α φ l).1, (Thin.rest_near α φ l).2, if_neg hP]
    simp
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := rest_near_of_abs_lt hα (hψ.trans_le hη)
    rw [(Thin.rest_near α ψ l).1, (Thin.rest_near α ψ l).2, (Thin.rest_near α _ l').1,
      (Thin.rest_near α _ l').2, h1, h2, h3, h4, if_pos hP]
    refine ⟨?_, by ring⟩
    rw [show ψ + Real.pi - (Real.pi - ψ) = 2 * ψ by ring, abs_mul, abs_two, mul_one]
    linarith

open Classical in
/-- The half turns of a boundary that joins chords. -/
private theorem half_turns {k : ℕ} {α η : ℝ} (hα : α ≤ Real.pi / 2) (hη : η ≤ α) (hη₀ : 0 ≤ η)
    {a b : Fin (k + 1) → ℝ} {P : Prop} {Q : Fin k → Prop}
    (hP : IsJoined P η (a 0) (b (Fin.last k)))
    (hQ : ∀ i : Fin k, IsJoined (Q i) η (b i.castSucc) (a i.succ)) {N N' : ℕ}
    (hN : ∑ i, (⌊(b i - α) / (2 * Real.pi)⌋ - ⌊(a i - α) / (2 * Real.pi)⌋) = N)
    (hN' : ∑ i, (⌊(b i + α) / (2 * Real.pi)⌋ - ⌊(a i + α) / (2 * Real.pi)⌋) = -N') :
    |∑ i, (b i - a i) - Real.pi * (N - N')| ≤ 4 * η ∧ (¬P ∨ (∃ i, Q i) → N + N' = 0) ∧
      (P → (∀ i, ¬Q i) → N + N' = 1) := by
  have tele (g : ℝ → ℝ) : ∑ j, (g (b j) - g (a j)) =
      ∑ i : Fin k, (g (b i.castSucc) - g (a i.succ)) - (g (a 0) - g (b (Fin.last k))) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => g (a j)),
      Finset.sum_sub_distrib]
    ring
  replace hP := hP.rest_near hα hη
  replace hQ := fun i => (hQ i).rest_near hα hη
  have hN1 : ∑ i, ((⌊(b i - α) / (2 * Real.pi)⌋ : ℝ) - ⌊(a i - α) / (2 * Real.pi)⌋) = N := by
    exact_mod_cast hN
  have hN1' : ∑ i, ((⌊(b i + α) / (2 * Real.pi)⌋ : ℝ) - ⌊(a i + α) / (2 * Real.pi)⌋) = -N' := by
    exact_mod_cast hN'
  set q : ℕ := ∑ i, if Q i then 1 else 0 with hq
  have h1 : (N : ℝ) + N' + q = if P then 1 else 0 := by
    have h1 := tele (near α)
    rw [Finset.sum_congr rfl fun i _ => (hQ i).2, hP.2] at h1
    have h2 : ∑ j, (near α (b j) - near α (a j)) = -N' - N := by
      rw [← hN1, ← hN1', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [near, near]
      ring
    rw [hq]
    push_cast
    linarith
  have h2 : ∑ i, (b i - a i) - Real.pi * (N - N') = ∑ i, (rest α (b i) - rest α (a i)) := by
    rw [← neg_neg (N' : ℝ), sub_neg_eq_add, ← hN1, ← hN1', ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rest, rest]
    ring
  have h3 : |∑ i, (rest α (b i) - rest α (a i))| ≤ 2 * η * q + 2 * η * (if P then 1 else 0) := by
    rw [tele, hq]
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hP.1)
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hQ i).1
  have h4 : (if P then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  refine ⟨?_, ?_, fun h5 h6 => ?_⟩
  · rw [h2]
    have h5 : (q : ℝ) ≤ 1 := by linarith [N.cast_nonneg (α := ℝ), N'.cast_nonneg (α := ℝ)]
    nlinarith
  · intro h5
    have h6 : (if P then (1 : ℝ) else 0) ≤ q := by
      rcases h5 with h5 | ⟨i, hi⟩
      · rw [if_neg h5]
        exact q.cast_nonneg
      · have h6 : 0 < q := hq ▸ Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨i, Finset.mem_univ i, by simp [hi]⟩
        exact h4.trans (by exact_mod_cast h6)
    have h7 : ((N + N' : ℕ) : ℝ) ≤ 0 := by
      push_cast
      linarith
    exact Nat.le_zero.1 (by exact_mod_cast h7)
  · have h7 : q = 0 := by simp [hq, h6]
    rw [h7, if_pos h5] at h1
    exact_mod_cast (by simpa using h1 : (N + N' : ℝ) = 1)

/-- Where the sine of the angle is not small, the imaginary part has the opposite sign. -/
theorem im_mul_sin_neg {x : ℂ} {φ g : ℝ} (h1 : |x.re - φ| ≤ 1 / 16)
    (h2 : |g + Real.sin φ| ≤ 1 / 16) (h3 : |x.im - Real.arsinh g| < Real.arsinh (3 / 8))
    (h : 1 / 2 ≤ |Real.sin x.re|) : x.im * Real.sin x.re < 0 := by
  have h4 := abs_le.1 ((Real.abs_sin_sub_sin_le x.re φ).trans h1)
  rw [abs_le] at h2
  rw [abs_lt] at h3
  rcases le_abs.1 h with h5 | h5
  · have h6 : Real.arsinh g ≤ Real.arsinh (-(3 / 8)) := Real.arsinh_le_arsinh.2 (by linarith)
    rw [Real.arsinh_neg] at h6
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · have h6 : Real.arsinh (3 / 8) ≤ Real.arsinh g := Real.arsinh_le_arsinh.2 (by linarith)
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **The turns of a disc of the quadric over a thin knot.**  The arc `j` of its boundary runs from
`s j` to `t j` in the coordinates of the torus; `Θ` is the angle of the covector.  If the disc joins
short chords, or long ones, it makes no turn and stays between two slices.  If it joins a long chord
to short ones, it makes half a turn round the axis and half a turn of the covector. -/
theorem IsSteep.eventually_turns (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ((c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        |∑ j, (Θ (t j) - Θ (s j))| < 1 ∧ ∑ j, n * (t j 0 - s j 0) = 0 ∧
        (∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
        ∀ y : ℂ, 0 < y.im → quadricPoint (u y) 2 ^ 2 ≠ 1) ∧
      (1 ≤ c.length → (∀ i, (e i).length < 1) → ∃ σ δ : ℤˣ,
        |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 ∧
        ∑ j, n * (t j 0 - s j 0) = σ * Real.pi ∧
        (∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
          Icc (-(Real.pi / (2 * m))) (Real.pi + Real.pi / (2 * m))) ∧
        ∀ y : ℂ, 0 < y.im → quadricPoint (u y) 2 ≠ -δ ∧
          quadricPoint (u y) 0 - σ * quadricPoint (u y) 1 * Complex.I ≠ 0) := by
  obtain ⟨B, hB⟩ := IsSteep.exists_boundary_angles hm C hk hk₀ h1
  have hlim (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ ε in 𝓝[>] 0, f ε < δ :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const (by rwa [h0]))
  have ha : 0 < Real.arsinh (3 / 8) := Real.arsinh_pos_iff.2 (by norm_num)
  filter_upwards [hB, IsSteep.eventually_ends hm C (show (0 : ℝ) < 1 / 9 by norm_num),
    self_mem_nhdsWithin, hlim (fun ε => B * ε) (by fun_prop) (by simp) ha,
    hlim (fun ε => B * ε ^ 2) (by fun_prop) (by simp) ha,
    hlim (fun ε => B * ε ^ 2) (by fun_prop) (by simp) (show (0 : ℝ) < 1 / 16 by norm_num),
    hlim (fun ε => 2 * C * ε) (by fun_prop) (by simp) (show (0 : ℝ) < 1 / 16 by norm_num)]
    with ε h2 h3 (hε : 0 < ε) h4 h5 h6 h7 ρ r z h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t
      hs ht
  have hC : 0 < C := (h.pos i₀ 0).trans_le ((le_abs_self _).trans (h.abs_le i₀ 0).1)
  obtain ⟨w, θ, φ, Ψ, Λ, a, b, hw, hwu, hZ, hUV, hre, him, hbd⟩ :=
    h2 h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t hs ht
  -- the heights of the path of which the third coordinate is the sine
  have hc (y : ℝ) (hy : ∀ i, y ≠ x i) (hy' : 1 / 2 ≤ |Real.sin (Λ y).re|) :
      (Λ y).im * Real.sin (Λ y).re < 0 := by
    have h8 := (hbd y hy).2
    have h9 : ((1 + ε * (r i₀ (θ y) + z i₀ (θ y) * Complex.I)) *
        Complex.exp (-φ y * Complex.I)).im =
          ε * z i₀ (θ y) * Real.cos (φ y) - (1 + ε * r i₀ (θ y)) * Real.sin (φ y) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [h9] at h8
    have h10 := ((Complex.abs_re_le_norm _).trans h8).trans h6.le
    have h11 := (Complex.abs_im_le_norm _).trans_lt (h8.trans_lt h5)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero] at h10
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add] at h11
    refine im_mul_sin_neg h10 ?_ h11 hy'
    have h12 := abs_sub (z i₀ (θ y) * Real.cos (φ y)) (r i₀ (θ y) * Real.sin (φ y))
    rw [abs_mul, abs_mul] at h12
    have h13 := mul_le_mul (h.abs_le i₀ (θ y)).1 (Real.abs_sin_le_one (φ y)) (abs_nonneg _) hC.le
    have h14 := mul_le_mul (h.abs_le i₀ (θ y)).2 (Real.abs_cos_le_one (φ y)) (abs_nonneg _) hC.le
    rw [show ε * z i₀ (θ y) * Real.cos (φ y) - (1 + ε * r i₀ (θ y)) * Real.sin (φ y) +
      Real.sin (φ y) = ε * (z i₀ (θ y) * Real.cos (φ y) - r i₀ (θ y) * Real.sin (φ y)) by ring,
      abs_mul, abs_of_pos hε]
    nlinarith
  have hend {y : ℂ} {φ : ℝ} (hy : y.re = φ)
      (hy1 : |y.im - Real.arsinh (-Real.sin φ)| ≤ B * ε) (hy2 : 1 / 2 ≤ |Real.sin y.re|) :
      y.im * Real.sin y.re < 0 :=
    im_mul_sin_neg (φ := φ) (by simp [hy]) (by simp) (hy1.trans_lt h4) hy2
  -- an angle that is no end
  obtain ⟨q, hq, hqT⟩ := (Ioo_infinite (show (1 / 2 : ℝ) < 1 by norm_num)).exists_notMem_finite
    ((finite_range fun j => |Real.sin (a j).re|).union (finite_range fun j => |Real.sin (b j).re|))
  have hα : Real.sin (Real.arcsin q) = q := Real.sin_arcsin (by linarith [hq.1]) hq.2.le
  have hα₀ : 0 < Real.arcsin q := Real.arcsin_pos.2 (by linarith [hq.1])
  have hne {v : Fin (k + 1) → ℂ} (hv : range (fun j => |Real.sin (v j).re|) ⊆
      range (fun j => |Real.sin (a j).re|) ∪ range fun j => |Real.sin (b j).re|) (j) :
      |Real.sin (v j).re| ≠ Real.sin (Real.arcsin q) := fun h8 =>
    hqT (hv ⟨j, h8.trans hα⟩)
  obtain ⟨N, N', M, M', hN, hN', hM, hT, hZ1, hZ1', hu0, hv0⟩ := hZ.exists_zeros
    ⟨hα₀, Real.arcsin_le_pi_div_two q⟩ (fun y hy hy' => hc y hy (by linarith [hq.1]))
    (fun j => ⟨hne subset_union_left j, fun h8 => hend (hre j).1 (him j).1 (by linarith [hq.1])⟩)
    (hne subset_union_right) hUV fun y hy => by
      have h8 := hw y hy
      rw [Fin.sum_univ_three] at h8
      linear_combination h8 - w y 1 ^ 2 * Complex.I_sq
  -- the half turns of the covector
  obtain ⟨P, hP, hP'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  have hjoin (c' : Chord (conormalCone K)) (l l' : Fin 3 → ℤ) : IsJoined (1 ≤ c'.length) (1 / 8)
      (Θ ((F c').left + turns l)) (Θ ((F c').right + turns l')) := by
    obtain ⟨a, ha⟩ := hP' (l 0, l 1)
    obtain ⟨b, hb⟩ := hP' (l' 0, l' 1)
    rw [hP, hP, ha, hb]
    obtain ⟨-, -, ⟨h8, -, q, hq⟩ | ⟨h8, -, ψ, hψ, ⟨q, hq⟩, q', hq'⟩⟩ :=
      h3 h K p i₀ hK S Θ hΘ' c' (F c') (hF c')
    · exact .inl ⟨not_le.2 h8, q + a - b, by push_cast; linarith⟩
    · exact .inr ⟨one_le_two.trans h8.1, ψ, hψ.trans_lt (by norm_num),
        ⟨q + a, by push_cast; linarith⟩, q' + b, by push_cast; linarith⟩
  have h0 (v : Fin 3 → ℝ) : v + turns 0 = v := by
    ext i
    simp [turns]
  simp only [hre] at hN hN'
  obtain ⟨h8, h9, h10⟩ := half_turns (η := 1 / 8) (P := 1 ≤ c.length)
    (Q := fun i => 1 ≤ (e i).length) (Real.arcsin_le_pi_div_two q)
    (by linarith [hq.1, Real.sin_le hα₀.le, hα]) (by norm_num)
    (a := fun j => Θ (s j)) (b := fun j => Θ (t j))
    (by simpa [hs, ht, h0] using hjoin c 0 (A (Fin.last k)))
    (fun i => by simpa [hs, ht, h0] using hjoin (e i) (A i.castSucc) 0) hN hN'
  simp only [← mul_sub] at hT
  refine ⟨fun h11 => ?_, fun h11 h12 => ?_⟩
  · obtain ⟨rfl, rfl⟩ : N = 0 ∧ N' = 0 := by simpa using h9 (h11.imp not_le.2 id)
    obtain ⟨rfl, rfl⟩ : M = 0 ∧ M' = 0 := by simpa using hM
    obtain ⟨N₁, hN₁, -, hP⟩ := hUV.exists_sum_eq hm (hv0 rfl)
    simp only [← mul_sub] at hN₁ hP
    have h12 : Real.pi * N₁ = 0 := by rw [← hN₁, hT]; simp
    refine ⟨?_, by simpa using hT, fun i => ?_, fun y hy => ?_⟩
    · refine lt_of_le_of_lt ?_ (show (4 * (1 / 8) : ℝ) < 1 by norm_num)
      simpa using h8
    · rw [abs_le]
      simpa [h12] using hP i
    · rw [← hwu y hy, Ne, sq_eq_one_iff, not_or]
      exact ⟨hZ1 rfl y hy.le, hZ1' rfl y hy.le⟩
  · have h13 := h10 h11 fun i => not_le.2 (h12 i)
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℤˣ, ((δ : ℤ) : ℝ) = N - N' ∧
        ∀ y ∈ upperHalf, w y 2 ≠ -((δ : ℤ) : ℂ) := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : N = 1 ∧ N' = 0 ∨ N = 0 ∧ N' = 1 := by omega
      · exact ⟨1, by simp, by simpa using hZ1' rfl⟩
      · exact ⟨-1, by simp, by simpa using hZ1 rfl⟩
    obtain ⟨σ, hσ, hσ₁, hσ₂⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) = M - M' ∧
        (∀ i, (σ : ℤ) * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
          Icc (-(Real.pi / (2 * m))) (Real.pi + Real.pi / (2 * m))) ∧
        ∀ y ∈ upperHalf, w y 0 - (σ : ℤ) * w y 1 * Complex.I ≠ 0 := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : M = 1 ∧ M' = 0 ∨ M = 0 ∧ M' = 1 := by omega
      · obtain ⟨N₁, hN₁, -, hP⟩ := hUV.exists_sum_eq hm (hv0 rfl)
        simp only [← mul_sub] at hN₁ hP
        have h14 : Real.pi * N₁ = Real.pi := by rw [← hN₁, hT]; simp
        exact ⟨1, by simp, by simpa [h14] using hP, by simpa using hv0 rfl⟩
      · obtain ⟨N₁, hN₁, -, hP⟩ := hUV.exists_sum_eq_neg hm (hu0 rfl)
        simp only [← mul_sub] at hN₁ hP
        have h14 : Real.pi * N₁ = Real.pi := by rw [← neg_inj, ← hN₁, hT]; simp
        refine ⟨-1, by simp, fun i => ?_, by simpa using hu0 rfl⟩
        have h15 := hP i
        rw [h14] at h15
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
        exact ⟨by linarith [h15.2], by linarith [h15.1]⟩
    refine ⟨σ, δ, lt_of_le_of_lt ?_ (show (4 * (1 / 8) : ℝ) < 1 by norm_num), ?_, hσ₁,
      fun y hy => ?_⟩
    · rw [hδ, mul_comm]
      exact h8
    · rw [hσ, mul_comm]
      exact hT
    · rw [← hwu y hy]
      exact ⟨hδ' y hy.le, hσ₂ y hy.le⟩

/-- The same for strands without given bounds. -/
theorem IsSliced.eventually_turns (hm : 0 < m) (h : IsSliced m ρ r z) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ((c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        |∑ j, (Θ (t j) - Θ (s j))| < 1 ∧ ∑ j, n * (t j 0 - s j 0) = 0 ∧
        (∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
        ∀ y : ℂ, 0 < y.im → quadricPoint (u y) 2 ^ 2 ≠ 1) ∧
      (1 ≤ c.length → (∀ i, (e i).length < 1) → ∃ σ δ : ℤˣ,
        |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 ∧
        ∑ j, n * (t j 0 - s j 0) = σ * Real.pi ∧
        (∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ∈
          Icc (-(Real.pi / (2 * m))) (Real.pi + Real.pi / (2 * m))) ∧
        ∀ y : ℂ, 0 < y.im → quadricPoint (u y) 2 ≠ -δ ∧
          quadricPoint (u y) 0 - σ * quadricPoint (u y) 1 * Complex.I ≠ 0) := by
  obtain ⟨C, -, h⟩ := h.exists_isTame hm
  exact (IsSteep.eventually_turns hm C hk hk₀ h1).mono fun ε h' => h' h.toIsSteep

end KnotContact.Thin

end

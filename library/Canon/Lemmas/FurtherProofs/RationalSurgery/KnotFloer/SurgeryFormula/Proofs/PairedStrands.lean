/-
Pairs of curves of one slope whose strands alternate, and the band that holds both as graphs.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.AngleBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalBand

/-!
# The band of a pair of curves

Two families of strands of one slope are paired if the segments between strands of one index lie
in the order of the indices with a margin, and beside the band both ends are near the longitude.
A segment wider by less than half the margin then meets no other one, so the segments are the
fibres of a band on the surface: over an angle `x` the height `u` is at the middle of the two
angles plus a multiple of the arctangent of a translate of `u`, which puts the first curve at the
height zero and the second at a small height.  The width varies along the curves, so nothing is
asked of their distance.

## Main definitions

* `KnotFloer.SurgeryFormula.IsPairedStrands`: the strands.
* `KnotFloer.SurgeryFormula.pairAngle`, `pairHeight`: the angle and the height of the second curve.
* `KnotFloer.SurgeryFormula.IsPairBand`: the band.

## Main results

* `KnotFloer.SurgeryFormula.exists_isPairedStrands`: strands that alternate are paired.
* `KnotFloer.SurgeryFormula.IsPairedStrands.exists_isPairBand`: the band exists.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- *Paired strands*: the segments between `A j` and `A' j` are in the order of `j` with the
margin `g`, and the left ends of both are nearer than `η - g` to one lift of `s₀`. -/
structure IsPairedStrands (q : ℕ) (N : ℤ) (s₀ η g : ℝ) (A' A : ℤ → ℝ → ℝ) : Prop where
  upper : IsAngleStrands q N A'
  lower : IsAngleStrands q N A
  margin_pos : 0 < g
  below : ∀ θ i j, i < j → max (A i θ) (A' i θ) + g ≤ min (A j θ) (A' j θ)
  outside : ∀ j, ∃ k : ℤ, |A j (-1) - k * (2 * π) - s₀| + g ≤ η ∧
    |A' j (-1) - k * (2 * π) - s₀| + g ≤ η

variable {q : ℕ} {N : ℤ} {A' A : ℤ → ℝ → ℝ} {s₀ η g : ℝ}

/-- Constant ends: a strand takes its values on `[-1, 1]`. -/
theorem IsAngleStrands.apply_clamp (h : IsAngleStrands q N A) (j : ℤ) (θ : ℝ) :
    A j θ = A j (max (-1) (min 1 θ)) := by
  rcases le_total θ (-1) with h1 | h1
  · rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1, h.left j θ (h1.trans (by norm_num))]
  rcases le_total θ 1 with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1]
  · rw [min_eq_left h2, max_eq_right (by norm_num), h.right j θ (le_trans (by norm_num) h2),
      h.right j 1 (by norm_num)]

/-- **Alternating strands are paired** with some margin. -/
theorem exists_isPairedStrands (hA' : IsAngleStrands q N A') (hA : IsAngleStrands q N A)
    (hlt : ∀ θ i, max (A i θ) (A' i θ) < min (A (i + 1) θ) (A' (i + 1) θ))
    (hout : ∀ j, ∃ k : ℤ, |A j (-1) - k * (2 * π) - s₀| < η ∧
      |A' j (-1) - k * (2 * π) - s₀| < η) :
    ∃ g, IsPairedStrands q N s₀ η g A' A := by
  set f : ℤ → ℝ → ℝ := fun i θ =>
    min (A (i + 1) θ) (A' (i + 1) θ) - max (A i θ) (A' i θ) with hf
  have hfc : ∀ i, Continuous (f i) := fun i =>
    (((hA.contDiff _).continuous.min (hA'.contDiff _).continuous)).sub
      ((hA.contDiff _).continuous.max (hA'.contDiff _).continuous)
  have hbound : ∀ r : ℕ, ∃ g : ℝ, 0 < g ∧ (∀ θ ∈ Icc (-1 : ℝ) 1, g ≤ f r θ) ∧
      ∃ k : ℤ, |A r (-1) - k * (2 * π) - s₀| + g ≤ η ∧
        |A' r (-1) - k * (2 * π) - s₀| + g ≤ η := fun r => by
    obtain ⟨x, -, hmin⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 (by norm_num)) (hfc r).continuousOn
    obtain ⟨k, hk, hk'⟩ := hout r
    refine ⟨min (f r x) (η - max |A r (-1) - k * (2 * π) - s₀| |A' r (-1) - k * (2 * π) - s₀|),
      lt_min (sub_pos.2 (hlt x r)) (sub_pos.2 (max_lt hk hk')),
      fun θ hθ => (min_le_left _ _).trans (hmin hθ), k, ?_, ?_⟩
    · linarith [min_le_right (f r x) (η - max |A r (-1) - k * (2 * π) - s₀|
        |A' r (-1) - k * (2 * π) - s₀|), le_max_left |A r (-1) - k * (2 * π) - s₀|
        |A' r (-1) - k * (2 * π) - s₀|]
    · linarith [min_le_right (f r x) (η - max |A r (-1) - k * (2 * π) - s₀|
        |A' r (-1) - k * (2 * π) - s₀|), le_max_right |A r (-1) - k * (2 * π) - s₀|
        |A' r (-1) - k * (2 * π) - s₀|]
  choose gr hgr hgf hgo using hbound
  obtain ⟨r₀, hr₀, hmin⟩ := (Finset.range q).exists_min_image gr
    (Finset.nonempty_range_iff.2 hA.pos.ne')
  have hres : ∀ i : ℤ, ∃ r : ℕ, ∃ m : ℤ, r ∈ Finset.range q ∧ i = r + m * q := fun i => by
    have hq : (0 : ℤ) < q := by exact_mod_cast hA.pos
    refine ⟨(i % q).toNat, i / q, Finset.mem_range.2 ?_, ?_⟩
    · have := Int.emod_lt_of_pos i hq
      have := Int.emod_nonneg i hq.ne'
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg i hq.ne')]
      linarith [Int.emod_add_mul_ediv i q]
  have hstep : ∀ θ i, max (A i θ) (A' i θ) + gr r₀ ≤ min (A (i + 1) θ) (A' (i + 1) θ) := by
    intro θ i
    obtain ⟨r, m, hr, rfl⟩ := hres i
    set θ' := max (-1 : ℝ) (min 1 θ)
    have h1 := hgf r θ' ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h2 := hmin r hr
    simp only [hf] at h1
    rw [show (r : ℤ) + m * q + 1 = r + 1 + m * q by ring, hA.add_mul, hA'.add_mul, hA.add_mul,
      hA'.add_mul, min_add_add_right, max_add_add_right, hA.apply_clamp r θ, hA'.apply_clamp r θ,
      hA.apply_clamp (r + 1) θ, hA'.apply_clamp (r + 1) θ]
    linarith
  refine ⟨gr r₀, hA', hA, hgr r₀, fun θ i j hij => (hstep θ i).trans (min_le_min ?_ ?_),
    fun j => ?_⟩
  · exact (hA.strictMono θ).monotone (by omega)
  · exact (hA'.strictMono θ).monotone (by omega)
  · obtain ⟨r, m, hr, rfl⟩ := hres j
    obtain ⟨k, hk, hk'⟩ := hgo r
    have h2 := hmin r hr
    refine ⟨k + m, ?_, ?_⟩
    · rw [hA.add_mul, show A r (-1) + m * (2 * π) - ((k + m : ℤ) : ℝ) * (2 * π) - s₀ =
        A r (-1) - k * (2 * π) - s₀ by push_cast; ring]
      linarith
    · rw [hA'.add_mul, show A' r (-1) + m * (2 * π) - ((k + m : ℤ) : ℝ) * (2 * π) - s₀ =
        A' r (-1) - k * (2 * π) - s₀ by push_cast; ring]
      linarith

namespace IsPairedStrands

variable (P : IsPairedStrands q N s₀ η g A' A) {a₀ δ₀ μ : ℝ}

include P

/-- **Widened segments are disjoint**: one angle on two of them means one place of the curves. -/
theorem eq_of_mem (hμ : 2 * μ < g) {x c : ℝ} {k l : ℤ}
    (hc : c ∈ Icc (min (stackedLevel N a₀ δ₀ A x) (stackedLevel N a₀ δ₀ A' x) - μ)
      (max (stackedLevel N a₀ δ₀ A x) (stackedLevel N a₀ δ₀ A' x) + μ))
    (hc' : c + l * (2 * π) ∈ Icc
      (min (stackedLevel N a₀ δ₀ A (x + k * (2 * π))) (stackedLevel N a₀ δ₀ A' (x + k * (2 * π)))
        - μ)
      (max (stackedLevel N a₀ δ₀ A (x + k * (2 * π))) (stackedLevel N a₀ δ₀ A' (x + k * (2 * π)))
        + μ)) :
    ∃ m : ℤ, k = m * q ∧ l = m * N := by
  set i := windowIndex a₀ x with hi
  set θ := -(x - a₀ - i * (2 * π)) / δ₀ with hθ
  have e : ∀ B : ℤ → ℝ → ℝ, stackedLevel N a₀ δ₀ B (x + k * (2 * π)) = B (N * (i + k)) θ :=
    fun B => by
      rw [stackedLevel, windowIndex_add_int_mul]
      push_cast
      congr 1
      rw [hθ]
      congr 1
      ring
  simp only [e] at hc'
  set j := N * (i + k) - l * q with hj
  rw [show N * (i + k) = j + l * q by rw [hj]; ring, P.lower.add_mul, P.upper.add_mul,
    min_add_add_right, max_add_add_right] at hc'
  have hij : N * i = j := by
    rcases lt_trichotomy (N * i) j with h | h | h
    · have := P.below θ _ _ h
      simp only [stackedLevel, ← hi, ← hθ] at hc
      linarith [hc.2, hc'.1]
    · exact h
    · have := P.below θ _ _ h
      simp only [stackedLevel, ← hi, ← hθ] at hc
      linarith [hc.1, hc'.2]
  have hNk : N * k = l * q := by linarith [hij, hj]
  obtain ⟨m, hm⟩ : (q : ℤ) ∣ k := P.lower.coprime.dvd_of_dvd_mul_left ⟨l, by rw [hNk]; ring⟩
  refine ⟨m, by rw [hm]; ring, ?_⟩
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast P.lower.pos.ne'
  refine mul_right_cancel₀ hq ?_
  rw [← hNk, hm]
  ring

/-- Off the windows a widened segment is near the longitude. -/
theorem near_of_outside (hδ : 0 < δ₀) (hμ : μ < g) {x c : ℝ}
    (hx : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |x - a₀ - i * (2 * π)|)
    (hc : c ∈ Icc (min (stackedLevel N a₀ δ₀ A x) (stackedLevel N a₀ δ₀ A' x) - μ)
      (max (stackedLevel N a₀ δ₀ A x) (stackedLevel N a₀ δ₀ A' x) + μ)) :
    ∃ k : ℤ, |c - k * (2 * π) - s₀| < η := by
  obtain ⟨j, hj, hj'⟩ : ∃ j, stackedLevel N a₀ δ₀ A x = A j (-1) ∧
      stackedLevel N a₀ δ₀ A' x = A' j (-1) := by
    rcases le_abs'.1 (hx (windowIndex a₀ x)) with hy | hy
    · exact ⟨_, P.lower.right _ _ ((le_div_iff₀ hδ).2 (by linarith)),
        P.upper.right _ _ ((le_div_iff₀ hδ).2 (by linarith))⟩
    · exact ⟨_, P.lower.left _ _ ((div_le_iff₀ hδ).2 (by linarith)),
        P.upper.left _ _ ((div_le_iff₀ hδ).2 (by linarith))⟩
  obtain ⟨k, hk, hk'⟩ := P.outside j
  rw [hj, hj'] at hc
  have h1 := abs_le.1 (show |A j (-1) - k * (2 * π) - s₀| ≤ η - g by linarith)
  have h2 := abs_le.1 (show |A' j (-1) - k * (2 * π) - s₀| ≤ η - g by linarith)
  refine ⟨k, abs_lt.2 ⟨?_, ?_⟩⟩
  · have : k * (2 * π) + s₀ - (η - g) ≤ min (A j (-1)) (A' j (-1)) :=
      le_min (by linarith [h1.1]) (by linarith [h2.1])
    linarith [hc.1]
  · have : max (A j (-1)) (A' j (-1)) ≤ k * (2 * π) + s₀ + (η - g) :=
      max_le (by linarith [h1.2]) (by linarith [h2.2])
    linarith [hc.2]

end IsPairedStrands

/-! ### The angle of a height -/

/-- The scale of the fibre over a point where the curves differ by `D`. -/
def pairWidth (μ D : ℝ) : ℝ :=
  2 / π * √(D ^ 2 / 4 + μ ^ 2)

/-- The translate that puts the first curve at height zero. -/
def pairTilt (μ D : ℝ) : ℝ :=
  Real.tan (D / (2 * pairWidth μ D))

/-- The angle at the height `u` over the parameter `y`. -/
def pairAngle (q : ℕ) (Λ' Λ : ℝ → ℝ) (μ R : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Λ (q * p.1) + Λ' (q * p.1)) / 2 + pairWidth μ (Λ' (q * p.1) - Λ (q * p.1)) *
    Real.arctan (R * p.2 - pairTilt μ (Λ' (q * p.1) - Λ (q * p.1)))

/-- The height of the second curve. -/
def pairHeight (q : ℕ) (Λ' Λ : ℝ → ℝ) (μ R : ℝ) (y : ℝ) : ℝ :=
  2 * pairTilt μ (Λ' (q * y) - Λ (q * y)) / R

variable {μ R : ℝ} {Λ' Λ : ℝ → ℝ}

/-- The scale is positive. -/
theorem pairWidth_pos (hμ : 0 < μ) (D : ℝ) : 0 < pairWidth μ D :=
  mul_pos (div_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (by positivity))

/-- The argument of the tilt is inside the range of the arctangent. -/
theorem abs_tilt_arg_lt (hμ : 0 < μ) (D : ℝ) : |D / (2 * pairWidth μ D)| < π / 2 := by
  have hs : |D| / 2 < √(D ^ 2 / 4 + μ ^ 2) :=
    (Real.lt_sqrt (by positivity)).2 (by rw [div_pow, sq_abs]; nlinarith)
  rw [abs_div, abs_of_pos (mul_pos two_pos (pairWidth_pos hμ D)),
    div_lt_iff₀ (mul_pos two_pos (pairWidth_pos hμ D))]
  have e : π / 2 * (2 * pairWidth μ D) = 2 * √(D ^ 2 / 4 + μ ^ 2) := by
    rw [pairWidth]
    field_simp
  rw [e]
  linarith

/-- The arctangent undoes the tilt. -/
theorem arctan_pairTilt (hμ : 0 < μ) (D : ℝ) :
    Real.arctan (pairTilt μ D) = D / (2 * pairWidth μ D) :=
  Real.arctan_tan (abs_lt.1 (abs_tilt_arg_lt hμ D)).1 (abs_lt.1 (abs_tilt_arg_lt hμ D)).2

/-- The height zero is on the first curve. -/
theorem pairAngle_zero (hμ : 0 < μ) (y : ℝ) : pairAngle q Λ' Λ μ R (y, 0) = Λ (q * y) := by
  have := (pairWidth_pos hμ (Λ' (q * y) - Λ (q * y))).ne'
  rw [pairAngle, mul_zero, zero_sub, Real.arctan_neg, arctan_pairTilt hμ]
  field_simp
  ring

/-- The height of the second curve is on it. -/
theorem pairAngle_height (hμ : 0 < μ) (hR : R ≠ 0) (y : ℝ) :
    pairAngle q Λ' Λ μ R (y, pairHeight q Λ' Λ μ R y) = Λ' (q * y) := by
  have := (pairWidth_pos hμ (Λ' (q * y) - Λ (q * y))).ne'
  simp only [pairAngle, pairHeight, mul_div_cancel₀ _ hR]
  rw [two_mul, add_sub_cancel_right, arctan_pairTilt hμ]
  field_simp
  ring

/-- Higher is larger. -/
theorem strictMono_pairAngle (hμ : 0 < μ) (hR : 0 < R) (y : ℝ) :
    StrictMono fun u => pairAngle q Λ' Λ μ R (y, u) := fun u v huv => by
  simp only [pairAngle]
  have := pairWidth_pos hμ (Λ' (q * y) - Λ (q * y))
  gcongr

/-- All heights lie in the widened segment. -/
theorem pairAngle_mem (hμ : 0 < μ) (p : ℝ × ℝ) :
    pairAngle q Λ' Λ μ R p ∈ Icc (min (Λ (q * p.1)) (Λ' (q * p.1)) - μ)
      (max (Λ (q * p.1)) (Λ' (q * p.1)) + μ) := by
  set a := Λ (q * p.1)
  set b := Λ' (q * p.1)
  set s := √((b - a) ^ 2 / 4 + μ ^ 2) with hs
  have hsle : s ≤ |b - a| / 2 + μ := by
    rw [hs, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs (b - a), abs_nonneg (b - a)]
  have hw : pairWidth μ (b - a) * (π / 2) = s := by
    rw [pairWidth, ← hs]
    field_simp
  have hh : |pairWidth μ (b - a) * Real.arctan (R * p.2 - pairTilt μ (b - a))| ≤ s := by
    rw [abs_mul, abs_of_pos (pairWidth_pos hμ _), ← hw]
    refine mul_le_mul_of_nonneg_left ?_ (pairWidth_pos hμ _).le
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have e1 : min a b = (a + b) / 2 - |b - a| / 2 := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
  have e2 : max a b = (a + b) / 2 + |b - a| / 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring
  change (a + b) / 2 + _ ∈ _
  rw [mem_Icc, e1, e2]
  constructor <;> linarith

/-- The scale is smooth. -/
theorem contDiff_pairWidth (hμ : 0 < μ) : ContDiff ℝ ∞ (pairWidth μ) :=
  contDiff_const.mul ((((contDiff_id.pow 2).div_const 4).add contDiff_const).sqrt fun D => by
    simp only [id_eq]
    positivity)

/-- The tilt is smooth. -/
theorem contDiff_pairTilt (hμ : 0 < μ) : ContDiff ℝ ∞ (pairTilt μ) :=
  contDiff_iff_contDiffAt.2 fun D => by
    refine (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)).ne').comp D
      (contDiff_id.div (contDiff_const.mul (contDiff_pairWidth hμ))
        fun D => (mul_pos two_pos (pairWidth_pos hμ D)).ne').contDiffAt
    exact abs_tilt_arg_lt hμ D

/-- The angle is smooth. -/
theorem contDiff_pairAngle (hμ : 0 < μ) (h' : ContDiff ℝ ∞ Λ') (h : ContDiff ℝ ∞ Λ) :
    ContDiff ℝ ∞ (pairAngle q Λ' Λ μ R) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (q : ℝ) * p.1 := contDiff_const.mul contDiff_fst
  have hD := (h'.comp hx).sub (h.comp hx)
  exact (((h.comp hx).add (h'.comp hx)).div_const 2).add (((contDiff_pairWidth hμ).comp hD).mul
    (Real.contDiff_arctan.comp
      ((contDiff_const.mul contDiff_snd).sub ((contDiff_pairTilt hμ).comp hD))))

/-- The height of the second curve is smooth. -/
theorem contDiff_pairHeight (hμ : 0 < μ) (h' : ContDiff ℝ ∞ Λ') (h : ContDiff ℝ ∞ Λ) :
    ContDiff ℝ ∞ (pairHeight q Λ' Λ μ R) := by
  have hx : ContDiff ℝ ∞ fun y : ℝ => (q : ℝ) * y := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul ((contDiff_pairTilt hμ).comp
    ((h'.comp hx).sub (h.comp hx)))).div_const R

/-- The change of the angle with the height. -/
theorem hasDerivAt_pairAngle (p : ℝ × ℝ) :
    HasDerivAt (fun u => pairAngle q Λ' Λ μ R (p.1, u))
      (pairWidth μ (Λ' (q * p.1) - Λ (q * p.1)) *
        ((1 / (1 + (R * p.2 - pairTilt μ (Λ' (q * p.1) - Λ (q * p.1))) ^ 2)) * R)) p.2 :=
  show HasDerivAt (fun u => (Λ (q * p.1) + Λ' (q * p.1)) / 2 +
      pairWidth μ (Λ' (q * p.1) - Λ (q * p.1)) *
        Real.arctan (R * u - pairTilt μ (Λ' (q * p.1) - Λ (q * p.1)))) _ _ from
  ((((((hasDerivAt_id' p.2).const_mul R).congr_deriv (mul_one R)).sub_const _).arctan).const_mul
    _).const_add _

/-- *The band of a pair*: the angle at the height `u` is `pairAngle`, and the second curve stays in
the middle half. -/
structure IsPairBand {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (ι : S → Y) (q : ℕ) (Λ' Λ : ℝ → ℝ) (μ R : ℝ) (G : ℝ × ℝ → S) : Prop where
  width_pos : 0 < μ
  scale_pos : 0 < R
  isBand : IsBand G
  apply_eq : ∀ p : ℝ × ℝ, ι (G p) = torusPoint T ((q : ℝ) * p.1) (pairAngle q Λ' Λ μ R p)
  abs_height_lt : ∀ y, |pairHeight q Λ' Λ μ R y| < 1 / 2

/-- The difference of the curves has the period of a turn of the parameter. -/
theorem periodic_pairHeight (h' : IsSlopeLevel q N Λ') (h : IsSlopeLevel q N Λ) :
    Periodic (pairHeight q Λ' Λ μ R) (2 * π) := fun y => by
  simp only [pairHeight, mul_add, h.add_period, h'.add_period, add_sub_add_right_eq_sub]

section Existence

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

omit [T2Space X] in
/-- **The band of paired strands exists.** -/
theorem IsPairedStrands.exists_isPairBand (P : IsPairedStrands q N F.s₀ η g A' A)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ) (hgap : IsSlotGap T φ F σ η) :
    ∃ μ R G, 2 * μ < g ∧ IsPairBand T (level C ∘ Φ) q (stackedLevel N a₀ δ₀ A')
      (stackedLevel N a₀ δ₀ A) μ R G := by
  have hS' := P.upper.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  have hS := P.lower.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  set Λ' := stackedLevel N a₀ δ₀ A'
  set Λ := stackedLevel N a₀ δ₀ A
  set μ := g / 4 with hμd
  have hg := P.margin_pos
  have hμ : 0 < μ := by positivity
  obtain ⟨B, hB⟩ := ((periodic_pairHeight (μ := μ) (R := 1) hS' hS).compact_of_continuous
    Real.two_pi_pos.ne' (contDiff_pairHeight hμ hS'.contDiff hS.contDiff).continuous)
      |>.isBounded.exists_norm_le
  set R := 2 * |B| + 1 with hRd
  have hR : 0 < R := by positivity
  have hper : ∀ y u, pairAngle q Λ' Λ μ R (y + 2 * π, u) =
      pairAngle q Λ' Λ μ R (y, u) + N * (2 * π) := fun y u => by
    simp only [pairAngle, mul_add, hS.add_period, hS'.add_period, add_sub_add_right_eq_sub]
    ring
  have hoff : ∀ p : ℝ × ℝ, torusPoint T ((q : ℝ) * p.1) (pairAngle q Λ' Λ μ R p) ∉
      ⋃ i, φ i '' closedFeet := fun p => by
    set x := (q : ℝ) * p.1
    by_cases hx : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |x - a₀ - i * (2 * π)|
    · obtain ⟨k, hk⟩ := P.near_of_outside W.pos (by linarith : μ < g) hx (pairAngle_mem hμ p)
      rw [show torusPoint T x (pairAngle q Λ' Λ μ R p) =
        torusPoint T x (pairAngle q Λ' Λ μ R p - k * (2 * π)) from
          torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩]
      exact hgap.parallel x _ hk
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [torusPoint, show x = x - i * (2 * π) + i * (2 * π) by ring, T.apply_add_int_mul]
      refine W.band_notMem_feet _ _ ?_
      rw [show x - i * (2 * π) - a₀ = x - a₀ - i * (2 * π) by ring]
      nlinarith [W.pos]
  obtain ⟨G, hG, hlev⟩ := exists_angleBand (N := N) (A := pairAngle q Λ' Λ μ R) h hφ (Φ := Φ)
    (contDiff_pairAngle hμ hS'.contDiff hS.contDiff) P.lower.pos hper hoff
    (fun p _ => ⟨_, (mul_pos (pairWidth_pos hμ _) (mul_pos (one_div_pos.2 (by positivity)) hR)).ne',
      hasDerivAt_pairAngle p⟩)
    fun p p' hp hp' k l hk hl => by
      have h1 := pairAngle_mem (R := R) (Λ' := Λ') (Λ := Λ) (q := q) hμ p
      have h2 := pairAngle_mem (R := R) (Λ' := Λ') (Λ := Λ) (q := q) hμ p'
      rw [hk, hl] at h2
      obtain ⟨m, hm, hl'⟩ := P.eq_of_mem (by linarith) h1 h2
      refine ⟨?_, ⟨m, by rw [hm, mul_comm]⟩⟩
      have hq : (q : ℝ) ≠ 0 := by exact_mod_cast P.lower.pos.ne'
      obtain ⟨y, u'⟩ := p'
      obtain rfl : y = p.1 + m * (2 * π) := mul_left_cancel₀ hq (by
        simp only at hk
        rw [hk, hm]
        push_cast
        ring)
      have e : Periodic (fun s => pairAngle q Λ' Λ μ R (s, u') - N * s) (2 * π) := fun s => by
        simp only [hper]
        ring
      have e' := e.int_mul m p.1
      refine (strictMono_pairAngle (q := q) (Λ' := Λ') (Λ := Λ) hμ hR p.1).injective ?_
      rw [hl'] at hl
      push_cast at hl
      simp only at hl ⊢
      linarith
  refine ⟨μ, R, G, by linarith, hμ, hR, hG, hlev, fun y => ?_⟩
  have := hB _ (mem_range_self y)
  simp only [pairHeight, div_one, Real.norm_eq_abs] at this
  rw [pairHeight, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
  linarith [le_abs_self B]

end Existence

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

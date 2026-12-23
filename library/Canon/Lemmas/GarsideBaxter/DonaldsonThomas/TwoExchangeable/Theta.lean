import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FirstDegree
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TwoExchangeable.Diagram

/-!
# Theta functions of two exchangeable indices joined by one arrow

With the exchangeable indices `e`, `f` and `B f e = 1` every cluster diagram has, at the general
points of its three walls, the function `1 + X`. So at a general end point at which both
coordinates are positive the theta function of an exponent of heights `(-1, ≥ 0)` has two terms,
and that of one of heights `(0, -1)` has three.

## Main statements

* `GarsideBaxter.TwoExchangeable.bendCoeff_eq`: the coefficients of the bends.
* `GarsideBaxter.TwoExchangeable.multiplierTheta_of_neg_left`: the theta function with two terms.
* `GarsideBaxter.TwoExchangeable.multiplierTheta_of_neg_right`: the theta function with three terms.
-/

open Matrix Finset

noncomputable section

namespace GarsideBaxter.TwoExchangeable

open Cluster ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {e f : ex}
variable (h : IsArrow B e f) {𝔇 : ScatteringDiagram B ℚ} (h𝔇 : 𝔇.IsClusterDiagram fun _ => 1)

/-- The general point `x` of the hyperplane of `n` lies on one of the three walls. -/
def OnWall (e f : ex) (n : ex →₀ ℕ) (x : ι → ℝ) : Prop :=
  n = Finsupp.single e 1 ∨ n = Finsupp.single f 1 ∨ n = rayNormal e f ∧ 0 ≤ x e

omit [Fintype ι] [DecidableEq ι] in
/-- The three normals differ. -/
theorem normals_ne (hne : e ≠ f) : Finsupp.single e 1 ≠ Finsupp.single f 1 ∧
    Finsupp.single e 1 ≠ rayNormal e f ∧ Finsupp.single f 1 ≠ rayNormal e f := by
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · simpa [hne] using DFunLike.congr_fun hh e
  · simpa [rayNormal, hne.symm] using DFunLike.congr_fun hh f
  · simpa [rayNormal, hne] using DFunLike.congr_fun hh e

open scoped Classical in
include h in
/-- The wall functions of the three walls at a general point. -/
theorem coeff_wallFunctionAt_diagram {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) (i : ℕ) :
    PowerSeries.coeff i (((diagram h).rescale fun _ => 1).wallFunctionAt n x) =
      PowerSeries.coeff i (if OnWall e f n x then 1 + PowerSeries.X else (1 : PowerSeries ℚ)) := by
  rw [((diagram h).rescale fun _ => 1).coeff_wallFunctionAt hn hx
    (N := i * n.degree + 2) (by omega), wallProductAt]
  have hmem : ∀ V, V ∈ ((diagram h).rescale fun _ => 1).wallsAt (i * n.degree + 2) x ↔
      (V = lineWall h e ∨ V = lineWall h f ∨ V = rayWall h) ∧ x ∈ V.support := by
    intro V
    rw [mem_wallsAt, show ((diagram h).rescale fun _ => 1).walls = (diagram h).walls from by
      change Wall.rescale (fun _ => 1) '' (diagram h).walls = _
      simp [rescale_const_one]]
    refine ⟨fun hV => ⟨hV.1, hV.2.1⟩, fun hV => ⟨hV.1, hV.2, ?_⟩⟩
    rcases hV.1 with rfl | rfl | rfl
    · exact nontrivialAt_lineWall h e (by omega)
    · exact nontrivialAt_lineWall h f (by omega)
    · exact nontrivialAt_rayWall h (by omega)
  have hnorm : ∀ V : Wall B ℚ, x ∈ V.support → V.normal = n := fun V hV =>
    hx.normal_eq hn V.normal_primitive (V.intPairing_eq_zero hV)
  obtain ⟨n1, n2, n3⟩ := normals_ne h.ne
  have hline : ∀ {j : ex}, n = Finsupp.single j 1 → x ∈ (lineWall h j).support := fun {j} hj => by
    rw [mem_lineWall_support, ← intPairing_wallNormal_single j x, ← hj]
    exact hx.1
  have hnl : ∀ j : ex, (lineWall h j).normal = Finsupp.single j 1 := fun _ => rfl
  have hnr : (rayWall h).normal = rayNormal e f := rfl
  by_cases hon : OnWall e f n x
  · rw [if_pos hon]
    obtain ⟨W, hW, hWs, hWser⟩ : ∃ W : Wall B ℚ,
        (W = lineWall h e ∨ W = lineWall h f ∨ W = rayWall h) ∧ x ∈ W.support ∧
          W.series = 1 + PowerSeries.X := by
      rcases hon with hn' | hn' | ⟨hn', hge⟩
      · exact ⟨_, .inl rfl, hline hn', rfl⟩
      · exact ⟨_, .inr (.inl rfl), hline hn', rfl⟩
      · refine ⟨_, .inr (.inr rfl), (mem_rayWall_support h).2 ⟨?_, hge⟩, rfl⟩
        rw [← intPairing_rayNormal, ← hn']
        exact hx.1
    rw [show ((diagram h).rescale fun _ => 1).wallsAt (i * n.degree + 2) x = {W} from ?_,
      Finset.prod_singleton, hWser]
    ext V
    rw [hmem, Finset.mem_singleton]
    refine ⟨fun ⟨hV, hVs⟩ => ?_, fun hV => hV ▸ ⟨hW, hWs⟩⟩
    have he := (hnorm V hVs).trans (hnorm W hWs).symm
    rcases hV with rfl | rfl | rfl <;> rcases hW with rfl | rfl | rfl <;>
      simp only [hnl, hnr] at he <;>
      first | rfl | exact absurd he (by assumption) | exact absurd he.symm (by assumption)
  · rw [if_neg hon]
    rw [show ((diagram h).rescale fun _ => 1).wallsAt (i * n.degree + 2) x = ∅ from ?_,
      Finset.prod_empty]
    refine Finset.eq_empty_iff_forall_notMem.2 fun V hV => hon ?_
    obtain ⟨hV, hVs⟩ := (hmem V).1 hV
    have he := hnorm V hVs
    rcases hV with rfl | rfl | rfl
    · exact .inl he.symm
    · exact .inr (.inl he.symm)
    · exact .inr (.inr ⟨he.symm, ((mem_rayWall_support h).1 hVs).2⟩)

open scoped Classical in
include h h𝔇 in
/-- **The bends of every cluster diagram**: binomial coefficients on the three walls, none off
them. -/
theorem bendCoeff_eq {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) (m : ι → ℤ) {j : ℕ} (hj : 0 < j) :
    (𝔇.rescale fun _ => 1).bendCoeff 1 x n m j =
      if OnWall e f n x then ((wallHeight n m).natAbs.choose j : ℚ) else 0 := by
  set E : PowerSeries ℚ := if OnWall e f n x then 1 + PowerSeries.X else 1 with hE
  have key : ∀ i ≤ j, PowerSeries.coeff i ((𝔇.rescale fun _ => 1).wallProductAt
      (j * n.degree) x) = PowerSeries.coeff i E := fun i hi => by
    rw [← (𝔇.rescale fun _ => 1).coeff_wallFunctionAt hn hx (Nat.mul_le_mul_right _ hi),
      h𝔇.coeff_rescale_eq (isClusterDiagram_diagram h) hn hx i,
      coeff_wallFunctionAt_diagram h hn hx i]
  have tr : PowerSeries.trunc (j + 1) ((𝔇.rescale fun _ => 1).wallProductAt (j * n.degree) x) =
      PowerSeries.trunc (j + 1) E := by
    ext i
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hi
    exacts [key i (Nat.lt_succ_iff.1 hi), rfl]
  rw [bendCoeff_eq_wallProductAt, one_zpow, Units.val_one, one_mul, wallFactor_one_eq_pow,
    ← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self _), ← PowerSeries.trunc_trunc_pow,
    tr, PowerSeries.trunc_trunc_pow, PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self _)]
  split_ifs at hE with hon
  · rw [if_pos hon, hE,
      show (1 : PowerSeries ℚ) + PowerSeries.X = ((1 + Polynomial.X : Polynomial ℚ) : PowerSeries ℚ)
        by simp, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  · rw [if_neg hon, hE, one_pow, PowerSeries.coeff_one, if_neg hj.ne']

omit [DecidableEq ι] in
/-- A line reaches its bend point generally. -/
theorem isGenericOn_bendPoint {y : ι → ℝ} {r : ι → ℤ} (hy : IsArrivalPoint y r) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) (hr : wallHeight n r ≠ 0) :
    IsGenericOn (wallNormal n) (bendPoint y r n) := by
  obtain ⟨c, hc⟩ := hy.exists_isGenericOn_add_smul
    (-intPairing (wallNormal n) y / (wallHeight n r : ℝ))
  refine hc.of_intPairing_eq_zero (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) ?_
  change intPairing _ (bendPoint y r n) = 0
  have hne : (wallHeight n r : ℝ) ≠ 0 := by exact_mod_cast hr
  rw [bendPoint, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
    dotProduct_comm]
  change intPairing (wallNormal n) y +
    -intPairing (wallNormal n) y / (wallHeight n r : ℝ) * (wallHeight n r : ℝ) = 0
  field_simp
  ring

/-- The exponent before a bend reaches its bend point. -/
theorem isArrivalPoint_bendPoint (hB : ∀ i j : ex, B i j = -B j i) {p : ι → ℤ} {ν : ex →₀ ℕ}
    {y : ι → ℝ} (hy : IsArrivalPoint y (p + wallExponent B ν)) {q : (ex →₀ ℕ) × ℕ}
    (hq : q ∈ bendDegrees ν) (hr : wallHeight q.1 (p + wallExponent B ν) ≠ 0) :
    IsArrivalPoint (bendPoint y (p + wallExponent B ν) q.1)
      (p + wallExponent B (ν - q.2 • q.1)) := by
  obtain ⟨-, hn, hle⟩ := mem_bendDegrees.1 hq
  have hsplit : wallHeight q.1 (p + wallExponent B ν) =
      wallHeight q.1 (p + wallExponent B (ν - q.2 • q.1)) := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [wallExponent_add, ← add_assoc, wallHeight_add_nsmul hB]
  refine hy.add_smul (c := wallNormal q.1) ?_ ?_
  · exact (isGenericOn_bendPoint hy hn hr).1
  · rw [dotProduct_comm]
    change wallHeight q.1 (p + wallExponent B (ν - q.2 • q.1)) ≠ 0
    rwa [← hsplit]

include h h𝔇 in
/-- **A term of the sum over broken lines vanishes** unless the last bend is at one of the three
walls, at a positive time. -/
theorem lineSum_eq_sum (p : ι → ℤ) {y : ι → ℝ} {ν : ex →₀ ℕ}
    (hy : IsArrivalPoint y (p + wallExponent B ν)) (S : Finset ((ex →₀ ℕ) × ℕ))
    (hS : S ⊆ bendDegrees ν)
    (hout : ∀ q ∈ bendDegrees ν, q ∉ S →
      wallHeight q.1 (p + wallExponent B ν) ≠ 0 →
      0 < -intPairing (wallNormal q.1) y / (wallHeight q.1 (p + wallExponent B ν) : ℝ) →
      IsGenericOn (wallNormal q.1) (bendPoint y (p + wallExponent B ν) q.1) →
      OnWall e f q.1 (bendPoint y (p + wallExponent B ν) q.1) →
      (𝔇.rescale fun _ => 1).lineSum 1 p (bendPoint y (p + wallExponent B ν) q.1)
        (ν - q.2 • q.1) = 0) :
    (𝔇.rescale fun _ => 1).lineSum 1 p y ν = (if ν = 0 then 1 else 0) + ∑ q ∈ S,
      if wallHeight q.1 (p + wallExponent B ν) ≠ 0 ∧
          0 < -intPairing (wallNormal q.1) y / (wallHeight q.1 (p + wallExponent B ν) : ℝ)
      then (𝔇.rescale fun _ => 1).lineSum 1 p (bendPoint y (p + wallExponent B ν) q.1)
          (ν - q.2 • q.1) *
        (𝔇.rescale fun _ => 1).bendCoeff 1 (bendPoint y (p + wallExponent B ν) q.1) q.1
          (p + wallExponent B (ν - q.2 • q.1)) q.2
      else 0 := by
  classical
  rw [lineSum, Finset.sum_attach (bendDegrees ν) fun q =>
    if wallHeight q.1 (p + wallExponent B ν) ≠ 0 ∧
        0 < -intPairing (wallNormal q.1) y / (wallHeight q.1 (p + wallExponent B ν) : ℝ)
    then (𝔇.rescale fun _ => 1).lineSum 1 p (bendPoint y (p + wallExponent B ν) q.1)
        (ν - q.2 • q.1) *
      (𝔇.rescale fun _ => 1).bendCoeff 1 (bendPoint y (p + wallExponent B ν) q.1) q.1
        (p + wallExponent B (ν - q.2 • q.1)) q.2
    else 0]
  congr 1
  refine (Finset.sum_subset hS fun q hq hqS => ?_).symm
  split_ifs with hc
  · obtain ⟨hj, hn, -⟩ := mem_bendDegrees.1 hq
    have hgen := isGenericOn_bendPoint hy hn hc.1
    rw [bendCoeff_eq h h𝔇 hn hgen _ hj]
    split_ifs with hon
    · rw [hout q hq hqS hc.1 hc.2 hgen hon, zero_mul]
    · rw [mul_zero]
  · rfl

omit [Fintype ι] [DecidableEq ι] in
include h in
/-- A general point of one wall lies on no other: both coordinates do not vanish. -/
theorem not_both_zero [Fintype ι] {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) : ¬ (x e = 0 ∧ x f = 0) := by
  rintro ⟨he, hf⟩
  have h1 := hx.normal_eq hn (gcd_single_one e) (by rw [intPairing_wallNormal_single, he])
  have h2 := hx.normal_eq hn (gcd_single_one f) (by rw [intPairing_wallNormal_single, hf])
  exact (normals_ne h.ne).1 (h1.trans h2.symm)

omit [DecidableEq ι] in
/-- A coordinate of a bend point. -/
theorem bendPoint_apply (y : ι → ℝ) (r : ι → ℤ) (n : ex →₀ ℕ) (i : ι) :
    bendPoint y r n i =
      y i + -intPairing (wallNormal n) y / (wallHeight n r : ℝ) * (r i : ℝ) :=
  rfl

omit [DecidableEq ι] in
/-- Where the coordinate of `f` is positive and grows backwards along the line, only the wall of
`e` can be met. -/
theorem eq_single_of_pos {y : ι → ℝ} (hye : 0 < y f) {r : ι → ℤ} (hrf : 0 ≤ r f)
    {n : ex →₀ ℕ} (hr : wallHeight n r ≠ 0)
    (ht : 0 < -intPairing (wallNormal n) y / (wallHeight n r : ℝ))
    (hx : IsGenericOn (wallNormal n) (bendPoint y r n))
    (hon : OnWall e f n (bendPoint y r n)) :
    n = Finsupp.single e 1 ∧ r e ≠ 0 ∧ 0 < -y e / (r e : ℝ) ∧
      bendPoint y r n e = 0 ∧ 0 < bendPoint y r n f := by
  have hxf : 0 < bendPoint y r n f := by
    rw [bendPoint_apply]
    have : (0 : ℝ) ≤ (r f : ℝ) := by exact_mod_cast hrf
    nlinarith
  rcases hon with rfl | rfl | ⟨rfl, hge⟩
  · refine ⟨rfl, by rwa [wallHeight_single] at hr,
      by rwa [intPairing_wallNormal_single, wallHeight_single] at ht, ?_, hxf⟩
    simpa [intPairing_wallNormal_single] using hx.1
  · have h0 := hx.1
    rw [intPairing_wallNormal_single] at h0
    linarith
  · have h0 := hx.1
    rw [intPairing_rayNormal] at h0
    linarith

include h h𝔇 in
/-- With both coordinates of the exponent and the end point pointing away from the walls there
is only the straight line. -/
theorem lineSum_of_nonpos {p : ι → ℤ} {y : ι → ℝ} {μ : ex →₀ ℕ}
    (hy : IsArrivalPoint y (p + wallExponent B μ)) (hye : y e ≤ 0) (hyf : 0 < y f)
    (hre : (p + wallExponent B μ) e ≤ 0) (hrf : 0 ≤ (p + wallExponent B μ) f) :
    (𝔇.rescale fun _ => 1).lineSum 1 p y μ = if μ = 0 then 1 else 0 := by
  classical
  rw [lineSum_eq_sum h h𝔇 p hy ∅ (Finset.empty_subset _) fun q hq _ hr ht hgen hon => ?_]
  · simp
  obtain ⟨-, hne, hpos, -, -⟩ := eq_single_of_pos hyf hrf hr ht hgen hon
  have hneg : (((p + wallExponent B μ) e : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hre
  exact absurd hpos (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) hneg))

omit [Fintype ι] in
include h in
/-- A bend along `e` below a degree. -/
theorem mem_bendDegrees_single {ν : ex →₀ ℕ} {j : ℕ} :
    ((Finsupp.single e 1 : ex →₀ ℕ), j) ∈ bendDegrees ν ↔ 0 < j ∧ j ≤ ν e := by
  rw [mem_bendDegrees]
  refine ⟨fun ⟨hj, _, hle⟩ => ⟨hj, by simpa using hle e⟩,
    fun ⟨hj, hle⟩ => ⟨hj, gcd_single_one e, fun i => ?_⟩⟩
  rcases h.cover i with rfl | rfl
  · simpa using hle
  · simp [h.ne]

include h h𝔇 in
/-- **The sums over broken lines for heights `-1` and at least `0`.** -/
theorem lineSum_neg_left {p : ι → ℤ} (hpe : p e = -1) (hpf : 0 ≤ p f) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQe : 0 < Q e) (hQf : 0 < Q f) (ν : ex →₀ ℕ) :
    (𝔇.rescale fun _ => 1).lineSum 1 p Q ν =
      if ν = 0 ∨ ν = Finsupp.single e 1 then 1 else 0 := by
  classical
  obtain ⟨hwe, hwf⟩ := h.wallExponent_apply ν
  set r := p + wallExponent B ν with hr
  have hre : r e < 0 := by rw [hr, Pi.add_apply, hwe, hpe]; omega
  have hrf : 0 ≤ r f := by rw [hr, Pi.add_apply, hwf]; omega
  have hy := hQ.isArrivalPoint r
  -- the line before a bend at the wall of `e` is straight
  have hinner : ∀ q ∈ bendDegrees ν, q.1 = Finsupp.single e 1 → ν - q.2 • q.1 ≠ 0 →
      wallHeight q.1 r ≠ 0 → IsGenericOn (wallNormal q.1) (bendPoint Q r q.1) →
      0 < bendPoint Q r q.1 f →
      (𝔇.rescale fun _ => 1).lineSum 1 p (bendPoint Q r q.1) (ν - q.2 • q.1) = 0 := by
    intro q hq hqe hne hr0 hgen hxf
    obtain ⟨h1, h2⟩ := h.wallExponent_apply (ν - q.2 • q.1)
    rw [lineSum_of_nonpos h h𝔇 (isArrivalPoint_bendPoint h.skew hy hq hr0) ?_ hxf ?_ ?_,
      if_neg hne]
    · have h0 := hgen.1
      rw [hqe, intPairing_wallNormal_single] at h0
      rw [hqe, h0]
    · rw [Pi.add_apply, h1, hpe]
      omega
    · rw [Pi.add_apply, h2]
      omega
  by_cases hν : ν = Finsupp.single e 1
  · have hmem : ((Finsupp.single e 1 : ex →₀ ℕ), 1) ∈ bendDegrees ν :=
      (mem_bendDegrees_single h).2 ⟨one_pos, by simp [hν]⟩
    rw [if_pos (.inr hν), lineSum_eq_sum h h𝔇 p hy {(Finsupp.single e 1, 1)}
      (Finset.singleton_subset_iff.2 hmem) fun q hq hqS hr0 ht hgen hon => ?_]
    · rw [if_neg (by rw [hν]; simp), zero_add, Finset.sum_singleton, if_pos]
      · have hr0 : wallHeight (Finsupp.single e 1 : ex →₀ ℕ) r ≠ 0 := by
          rw [wallHeight_single]
          exact hre.ne
        have hgen := isGenericOn_bendPoint hy (gcd_single_one e) hr0
        rw [bendCoeff_eq h h𝔇 (gcd_single_one e) hgen _ one_pos, if_pos (show OnWall e f _ _ from
          .inl rfl), show ν - 1 • Finsupp.single e 1 = 0 by rw [hν, one_smul, tsub_self],
          FirstDegree.lineSum_zero, wallExponent_zero, add_zero, wallHeight_single, hpe]
        simp
      · rw [wallHeight_single, intPairing_wallNormal_single]
        exact ⟨hre.ne, div_pos_of_neg_of_neg (by linarith) (by exact_mod_cast hre)⟩
    · obtain ⟨hqe, -, -, -, hxf⟩ := eq_single_of_pos hQf hrf hr0 ht hgen hon
      refine hinner q hq hqe (fun h0 => hqS (Finset.mem_singleton.2 (Prod.ext hqe ?_))) hr0 hgen hxf
      have h1 := DFunLike.congr_fun h0 e
      simp [hqe, hν] at h1
      have h2 := (mem_bendDegrees.1 hq).1
      have h3 : q.2 ≤ 1 := by simpa [hqe, hν] using (mem_bendDegrees.1 hq).2.2 e
      change q.2 = 1
      omega
  rw [lineSum_eq_sum h h𝔇 p hy ((bendDegrees ν).filter fun q =>
    q.1 = Finsupp.single e 1 ∧ ν = q.2 • Finsupp.single e 1) (Finset.filter_subset _ _)
    fun q hq hqS hr0 ht hgen hon => ?_]
  · rw [Finset.sum_eq_zero fun q hq => ?_, add_zero]
    · simp [hν]
    obtain ⟨hq, hqe, hνq⟩ := Finset.mem_filter.1 hq
    split_ifs with hc
    · have hj := (mem_bendDegrees.1 hq).1
      rw [bendCoeff_eq h h𝔇 (hqe ▸ gcd_single_one e)
        (isGenericOn_bendPoint hy (hqe ▸ gcd_single_one e) hc.1) _ hj]
      have hj2 : q.2 ≠ 1 := fun h1 => hν (by rw [hνq, h1, one_smul])
      have h1 := (h.wallExponent_apply (ν - q.2 • q.1)).1
      have h2 : (ν - q.2 • q.1) f = 0 := by simp [hqe, hνq]
      rw [show wallHeight q.1 (p + wallExponent B (ν - q.2 • q.1)) = -1 by
        rw [hqe] at h1 h2 ⊢
        rw [wallHeight_single, Pi.add_apply, h1, h2, hpe]; rfl]
      split_ifs
      · rw [show (-1 : ℤ).natAbs = 1 from rfl,
          Nat.choose_eq_zero_of_lt (by omega : 1 < q.2), Nat.cast_zero, mul_zero]
      · rw [mul_zero]
    · rfl
  · obtain ⟨hqe, -, -, -, hxf⟩ := eq_single_of_pos hQf hrf hr0 ht hgen hon
    refine hinner q hq hqe (fun h0 => hqS (Finset.mem_filter.2 ⟨hq, hqe, ?_⟩)) hr0 hgen hxf
    rw [← hqe]
    exact le_antisymm (tsub_eq_zero_iff_le.1 h0) (mem_bendDegrees.1 hq).2.2

include h h𝔇 in
/-- **The lines below the wall of `f`.** For heights `(0, -1)` and degrees without `e`, the line
bends once, at the wall of `f`, exactly when the coordinate of `f` at the end is positive. -/
theorem lineSum_single_right {p : ι → ℤ} (hpf : p f = -1) (c : ℕ) {y : ι → ℝ}
    (hy : IsArrivalPoint y (p + wallExponent B (Finsupp.single f c))) :
    (𝔇.rescale fun _ => 1).lineSum 1 p y (Finsupp.single f c) =
      if c = 0 then 1 else if c = 1 ∧ 0 < y f then 1 else 0 := by
  classical
  induction c using Nat.strong_induction_on generalizing y with
  | _ c ih =>
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [if_pos rfl, Finsupp.single_zero, FirstDegree.lineSum_zero]
  set r := p + wallExponent B (Finsupp.single f c) with hr
  have hheight : ∀ d : ℕ, (p + wallExponent B (Finsupp.single f d)) f = -1 := fun d => by
    rw [Pi.add_apply, (h.wallExponent_apply _).2, hpf]
    simp [h.ne]
  have hsub : ∀ j, (Finsupp.single f c : ex →₀ ℕ) - j • Finsupp.single f 1 =
      Finsupp.single f (c - j) := fun j =>
    h.ext (by simp [h.ne]) (by simp)
  have hne0 : (Finsupp.single f c : ex →₀ ℕ) ≠ 0 := by simp; omega
  have hr0 : wallHeight (Finsupp.single f 1 : ex →₀ ℕ) r ≠ 0 := by
    rw [wallHeight_single, hr, hheight]
    decide
  have hgen := isGenericOn_bendPoint hy (gcd_single_one f) hr0
  have hxf : bendPoint y r (Finsupp.single f 1 : ex →₀ ℕ) f = 0 := by
    simpa [intPairing_wallNormal_single] using hgen.1
  have honly : ∀ q ∈ bendDegrees (Finsupp.single f c : ex →₀ ℕ), q.1 = Finsupp.single f 1 := by
    intro q hq
    obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hq
    have he0 : q.1 e = 0 := by
      have := hle e
      simp [h.ne] at this
      omega
    have hf1 : q.1 f = 1 := Nat.dvd_one.1 (hn ▸ Finset.dvd_gcd fun i _ => by
      rcases h.cover i with rfl | rfl <;> simp [he0])
    exact h.ext (by simp [he0, h.ne]) (by simp [hf1])
  have hmem : ((Finsupp.single f 1 : ex →₀ ℕ), c) ∈ bendDegrees (Finsupp.single f c) :=
    mem_bendDegrees.2 ⟨hc, gcd_single_one f, by simp⟩
  rw [lineSum_eq_sum h h𝔇 p hy {(Finsupp.single f 1, c)} (Finset.singleton_subset_iff.2 hmem)
    fun q hq hqS hq0 ht hqgen hon => ?_]
  · rw [if_neg hne0, zero_add, Finset.sum_singleton, if_neg hc.ne']
    simp only [hsub, tsub_self, Finsupp.single_zero, FirstDegree.lineSum_zero, wallExponent_zero,
      add_zero, one_mul]
    rw [bendCoeff_eq h h𝔇 (gcd_single_one f) hgen _ hc,
      if_pos (show OnWall e f _ _ from .inr (.inl rfl))]
    simp only [wallHeight_single, intPairing_wallNormal_single, hheight, hpf]
    by_cases hyf : 0 < y f
    · by_cases hc1 : c = 1
      · simp [hc1, hyf]
      · rw [if_neg (c := c = 1 ∧ 0 < y f) (by simp [hc1]), if_pos ⟨by decide, by simpa using hyf⟩,
          show (-1 : ℤ).natAbs = 1 from rfl, Nat.choose_eq_zero_of_lt (by omega : 1 < c),
          Nat.cast_zero]
    · simp [hyf]
  · obtain ⟨hj, -, hle⟩ := mem_bendDegrees.1 hq
    have hqf := honly q hq
    have hjc : q.2 ≤ c := by simpa [hqf] using hle f
    have hlt : q.2 < c := lt_of_le_of_ne hjc fun heq =>
      hqS (Finset.mem_singleton.2 (Prod.ext hqf heq))
    have harr := isArrivalPoint_bendPoint h.skew hy hq hq0
    rw [hqf, hsub] at harr ⊢
    rw [ih (c - q.2) (by omega) harr, if_neg (by omega), if_neg]
    rintro ⟨-, h'⟩
    exact h'.ne' hxf

include h h𝔇 in
/-- **The sums over broken lines for heights `0` and `-1`.** -/
theorem lineSum_neg_right {p : ι → ℤ} (hpe : p e = 0) (hpf : p f = -1) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQe : 0 < Q e) (hQf : 0 < Q f) (ν : ex →₀ ℕ) :
    (𝔇.rescale fun _ => 1).lineSum 1 p Q ν =
      if ν = 0 ∨ ν = Finsupp.single f 1 ∨ ν = rayNormal e f then 1 else 0 := by
  classical
  obtain ⟨hwe, hwf⟩ := h.wallExponent_apply ν
  set r := p + wallExponent B ν with hr
  have hy := hQ.isArrivalPoint r
  obtain ⟨n1, -, n3⟩ := normals_ne h.ne
  rcases Nat.eq_zero_or_pos (ν e) with he0 | he0
  · obtain ⟨c, rfl⟩ : ∃ c, ν = Finsupp.single f c :=
      ⟨ν f, h.ext (by simp [he0, h.ne]) (by simp)⟩
    have hray : (Finsupp.single f c : ex →₀ ℕ) ≠ rayNormal e f := fun h' => by
      simpa [rayNormal, h.ne] using DFunLike.congr_fun h' e
    have h1 : (Finsupp.single f c : ex →₀ ℕ) = Finsupp.single f 1 ↔ c = 1 :=
      (Finsupp.single_injective f).eq_iff
    rw [lineSum_single_right h h𝔇 hpf c hy]
    by_cases h0 : c = 0 <;> simp [h0, h1, hray, hQf]
  have hrf : 0 ≤ r f := by rw [hr, Pi.add_apply, hwf, hpf]; omega
  have hfsub : ∀ j : ℕ, (ν - j • Finsupp.single e 1 : ex →₀ ℕ) f = ν f := fun j => by simp [h.ne.symm]
  -- before a bend at the wall of `e`, only the line with one bend at the wall of `f`
  have hinner : ∀ q ∈ bendDegrees ν, q.1 = Finsupp.single e 1 → wallHeight q.1 r ≠ 0 →
      IsGenericOn (wallNormal q.1) (bendPoint Q r q.1) → 0 < bendPoint Q r q.1 f →
      (𝔇.rescale fun _ => 1).lineSum 1 p (bendPoint Q r q.1) (ν - q.2 • q.1) =
        if q.2 = ν e ∧ ν f = 1 then 1 else 0 := by
    intro q hq hqe hr0 hgen hxf
    have harr := isArrivalPoint_bendPoint h.skew hy hq hr0
    have hxe : bendPoint Q r q.1 e = 0 := by
      have h0 := hgen.1
      rw [hqe, intPairing_wallNormal_single] at h0
      rw [hqe, h0]
    have hje : q.2 ≤ ν e := by simpa [hqe] using (mem_bendDegrees.1 hq).2.2 e
    have hff : (ν - q.2 • q.1) f = ν f := by rw [hqe, hfsub]
    have hfe : (ν - q.2 • q.1) e = ν e - q.2 := by simp [hqe]
    by_cases hj : q.2 = ν e
    · have hsub : ν - q.2 • q.1 = Finsupp.single f (ν f) :=
        h.ext (by rw [hfe, hj]; simp [h.ne]) (by rw [hff]; simp)
      rw [hsub] at harr ⊢
      rw [lineSum_single_right h h𝔇 hpf _ harr]
      have hre : ν f ≠ 0 := fun h0 => hr0 (by
        rw [hqe, wallHeight_single, hr, Pi.add_apply, hwe, hpe, h0]
        simp)
      rw [hr] at hxf
      simp [hre, hj, hxf]
    · obtain ⟨h1, h2⟩ := h.wallExponent_apply (ν - q.2 • q.1)
      rw [lineSum_of_nonpos h h𝔇 harr hxe.le hxf, if_neg, if_neg (fun h' => hj h'.1)]
      · intro h0
        have := DFunLike.congr_fun h0 e
        rw [hfe] at this
        simp at this
        omega
      · rw [Pi.add_apply, h1, hff, hpe]
        omega
      · rw [Pi.add_apply, h2, hfe, hpf]
        omega
  have hνf : ν ≠ Finsupp.single f 1 := fun h' => by simp [h', h.ne] at he0
  have hν0 : ν ≠ 0 := fun h' => by simp [h'] at he0
  have hmem : ((Finsupp.single e 1 : ex →₀ ℕ), ν e) ∈ bendDegrees ν :=
    (mem_bendDegrees_single h).2 ⟨he0, le_rfl⟩
  rw [lineSum_eq_sum h h𝔇 p hy {(Finsupp.single e 1, ν e)} (Finset.singleton_subset_iff.2 hmem)
    fun q hq hqS hr0 ht hgen hon => ?_]
  · rw [if_neg hν0, zero_add, Finset.sum_singleton]
    simp only [hν0, hνf, false_or]
    by_cases hf1 : ν f = 1
    · have hre : r e = -1 := by rw [hr, Pi.add_apply, hwe, hpe, hf1]; rfl
      have hr0 : wallHeight (Finsupp.single e 1 : ex →₀ ℕ) r ≠ 0 := by
        rw [wallHeight_single, hre]
        decide
      have ht : 0 < -intPairing (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) Q /
          (wallHeight (Finsupp.single e 1 : ex →₀ ℕ) r : ℝ) := by
        rw [intPairing_wallNormal_single, wallHeight_single, hre]
        simpa using hQe
      have hgen := isGenericOn_bendPoint hy (gcd_single_one e) hr0
      obtain ⟨-, -, -, -, hxf⟩ := eq_single_of_pos hQf hrf hr0 ht hgen (.inl rfl)
      have hh : wallHeight (Finsupp.single e 1 : ex →₀ ℕ)
          (p + wallExponent B (ν - ν e • Finsupp.single e 1)) = -1 := by
        rw [wallHeight_single, Pi.add_apply, (h.wallExponent_apply _).1, hfsub, hpe, hf1]
        rfl
      rw [if_pos ⟨hr0, ht⟩, hinner _ hmem rfl hr0 hgen hxf, if_pos ⟨rfl, hf1⟩,
        bendCoeff_eq h h𝔇 (gcd_single_one e) hgen _ he0,
        if_pos (show OnWall e f _ _ from .inl rfl), hh]
      have hiff : ν = rayNormal e f ↔ ν e = 1 :=
        ⟨fun h' => by simp [h', rayNormal, h.ne], fun h' =>
          h.ext (by simp [h', rayNormal, h.ne]) (by simp [hf1, rayNormal, h.ne.symm])⟩
      by_cases he1 : ν e = 1
      · simp [hiff.2 he1, rayNormal, h.ne]
      · simp [hiff, he1, Nat.choose_eq_zero_of_lt (show 1 < ν e by omega)]
    · rw [if_neg (c := ν = rayNormal e f) fun h' => hf1 (by simp [h', rayNormal, h.ne.symm])]
      split_ifs with hc
      · have hgen := isGenericOn_bendPoint hy (gcd_single_one e) hc.1
        obtain ⟨-, -, -, -, hxf⟩ := eq_single_of_pos hQf hrf hc.1 hc.2 hgen (.inl rfl)
        rw [hinner _ hmem rfl hc.1 hgen hxf, if_neg fun h' => hf1 h'.2, zero_mul]
      · rfl
  · obtain ⟨hqe, -, -, -, hxf⟩ := eq_single_of_pos hQf hrf hr0 ht hgen hon
    rw [hinner q hq hqe hr0 hgen hxf, if_neg]
    exact fun h' => hqS (Finset.mem_singleton.2 (Prod.ext hqe h'.1))

omit [DecidableEq ι] [Fintype ι] in
include h in
/-- Exponents of degrees determine the degrees. -/
theorem wallExponent_injective : Function.Injective (wallExponent B) := fun _ _ hμ =>
  Finsupp.ext fun j => Int.ofNat.inj (congrFun (h.injective hμ) j)

omit [Fintype ι] [DecidableEq ι] in
/-- The exponent of a unit degree is a column. -/
theorem wallExponent_single (i : ex) :
    wallExponent B (Finsupp.single i 1) = fun j => B j i := by
  funext j
  classical
  simp [wallExponent, mulVec, dotProduct, Finsupp.single_apply]

include h h𝔇 in
/-- **The theta function with two terms**: heights `-1` at `e` and at least `0` at `f`. -/
theorem multiplierTheta_of_neg_left {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQe : 0 < Q e)
    (hQf : 0 < Q f) {p : ι → ℤ} (hpe : p e = -1) (hpf : 0 ≤ p f) (a : ι → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a =
      if a = p ∨ a = p + (fun i => B i e) then 1 else 0 := by
  classical
  have hinj := wallExponent_injective h
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hpe
  rw [multiplierTheta_eq_quantumTheta_rescale OneExchangeable.hasMultipliers_const_one
    (OneExchangeable.isMultiplierExponent_const_one p), ← wallExponent_single e]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = p + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [quantumTheta_eq_lineSum hinj hQ hp0, lineSum_neg_left h h𝔇 hpe hpf hQ hQe hQf]
    refine if_congr (or_congr ?_ ?_) rfl rfl
    · rw [add_eq_left, ← wallExponent_zero (B := B), hinj.eq_iff]
    · rw [add_right_inj, hinj.eq_iff]
  · push Not at ha
    rw [quantumTheta_eq_zero hp0 ha, if_neg]
    rintro (rfl | rfl)
    exacts [ha 0 (by rw [wallExponent_zero, add_zero]), ha _ rfl]

include h h𝔇 in
/-- **The theta function with three terms**: heights `0` at `e` and `-1` at `f`. -/
theorem multiplierTheta_of_neg_right {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQe : 0 < Q e)
    (hQf : 0 < Q f) {p : ι → ℤ} (hpe : p e = 0) (hpf : p f = -1) (a : ι → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a =
      if a = p ∨ a = p + (fun i => B i f) ∨ a = p + (fun i => B i e + B i f) then 1 else 0 := by
  classical
  have hinj := wallExponent_injective h
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hpf
  have hray : wallExponent B (rayNormal e f) = fun i => B i e + B i f := by
    rw [rayNormal, wallExponent_add, wallExponent_single, wallExponent_single]
    rfl
  rw [multiplierTheta_eq_quantumTheta_rescale OneExchangeable.hasMultipliers_const_one
    (OneExchangeable.isMultiplierExponent_const_one p), ← wallExponent_single f, ← hray]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = p + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [quantumTheta_eq_lineSum hinj hQ hp0, lineSum_neg_right h h𝔇 hpe hpf hQ hQe hQf]
    refine if_congr (or_congr ?_ (or_congr ?_ ?_)) rfl rfl
    · rw [add_eq_left, ← wallExponent_zero (B := B), hinj.eq_iff]
    · rw [add_right_inj, hinj.eq_iff]
    · rw [add_right_inj, hinj.eq_iff]
  · push Not at ha
    rw [quantumTheta_eq_zero hp0 ha, if_neg]
    rintro (rfl | rfl | rfl)
    exacts [ha 0 (by rw [wallExponent_zero, add_zero]), ha _ rfl, ha _ rfl]

end GarsideBaxter.TwoExchangeable

end

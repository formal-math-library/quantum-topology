import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Disconnected
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FirstDegree

/-!
# Theta functions without arrows between exchangeable indices

When the exchangeable block of the matrix is zero a broken line bends at most once on each
initial hyperplane, in the order of the times at which the straight line meets them.  So in the
positive chamber the theta function of `p` is the monomial times the product over the exchangeable
indices `e` with `p e < 0` of the binomials of the walls to the power `-p e`.

## Main results

* `GarsideBaxter.Disconnected.lineSum_eq_prod`: the sums over broken lines at all arrival points.
* `GarsideBaxter.Disconnected.multiplierTheta_add_wallExponent`: the coefficients of the theta
  functions in the positive chamber.
-/

open Matrix Finset

namespace GarsideBaxter.Disconnected

open Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {𝔇 : ScatteringDiagram B ℚ}

/-- On the hyperplane of an index a cluster diagram has the function `1 + X`, and `1` on every
other hyperplane. -/
theorem coeff_wallFunctionAt (h0 : ∀ i j : ex, B i j = 0) (hinj : Function.Injective B.mulVec)
    (h : 𝔇.IsClusterDiagram fun _ => 1) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) (j : ℕ) :
    PowerSeries.coeff j ((𝔇.rescale fun _ => 1).wallFunctionAt n y) =
      if n.degree = 1 then PowerSeries.coeff j ((1 : PowerSeries ℚ) + PowerSeries.X)
      else if j = 0 then 1 else 0 := by
  classical
  split_ifs with hdeg hj
  · obtain ⟨e, rfl⟩ := Finsupp.range_single_one.ge hdeg
    rw [(h.isClusterFamily h.skew).series_single e hy, OneExchangeable.multiplierLcm_const_one,
      show (((1 : ℕ+) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      ratPower_natCast (show PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) = 1 by
        simp), pow_one]
  all_goals
    obtain ⟨𝔇', hw, h'⟩ := exists_isClusterDiagram_initial (B := B) h0 hinj
    rw [h.coeff_rescale_eq h' hn hy j,
      (𝔇'.rescale fun _ => 1).coeff_wallFunctionAt hn hy (N := j * n.degree) le_rfl]
    have hset : (𝔇'.rescale fun _ => 1).wallsAt (j * n.degree) y = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun V hV => hdeg ?_
      obtain ⟨⟨W, hW, rfl⟩, hs, -⟩ := ScatteringDiagram.mem_wallsAt.1 hV
      obtain ⟨e, hWn, hWs, -⟩ := hw W hW
      rw [Wall.rescale_support, hWs] at hs
      rw [← hy.normal_eq hn (gcd_single_one e) hs]
      simp
    rw [ScatteringDiagram.wallProductAt, hset, Finset.prod_empty, PowerSeries.coeff_one]
  · rw [if_pos hj]
  · rw [if_neg hj]

/-- The bend on the hyperplane of `e` takes the binomial coefficient of the height, and there is
no bend elsewhere. -/
theorem bendCoeff_eq (h0 : ∀ i j : ex, B i j = 0) (hinj : Function.Injective B.mulVec)
    (h : 𝔇.IsClusterDiagram fun _ => 1) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) (m : ι → ℤ) {j : ℕ} (hj : 0 < j) :
    (𝔇.rescale fun _ => 1).bendCoeff 1 x n m j =
      if n.degree = 1 then ((wallHeight n m).natAbs.choose j : ℚ) else 0 := by
  classical
  rw [ScatteringDiagram.bendCoeff_eq_wallProductAt, one_zpow, Units.val_one, one_mul,
    wallFactor_one_eq_pow]
  have key : ∀ i ≤ j, PowerSeries.coeff i
      ((𝔇.rescale fun _ => 1).wallProductAt (j * n.degree) x) =
      PowerSeries.coeff i (if n.degree = 1 then (1 : PowerSeries ℚ) + PowerSeries.X else 1) := by
    intro i hi
    rw [← (𝔇.rescale fun _ => 1).coeff_wallFunctionAt hn hx (Nat.mul_le_mul_right _ hi),
      coeff_wallFunctionAt h0 hinj h hn hx]
    split_ifs with h1 h2 <;> simp_all [PowerSeries.coeff_one]
  have tr : PowerSeries.trunc (j + 1) ((𝔇.rescale fun _ => 1).wallProductAt (j * n.degree) x) =
      PowerSeries.trunc (j + 1)
        (if n.degree = 1 then (1 : PowerSeries ℚ) + PowerSeries.X else 1) := by
    ext i
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hi <;> simp_all
  rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self _), ← PowerSeries.trunc_trunc_pow,
    tr, PowerSeries.trunc_trunc_pow, PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self _)]
  split_ifs
  · rw [show (1 : PowerSeries ℚ) + PowerSeries.X =
      ((1 + Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) by simp, ← Polynomial.coe_pow,
      Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  · simp [PowerSeries.coeff_one, hj.ne']

/-- The time at which a line through `y` with the exchangeable coordinates of `p` meets the
hyperplane of `e`, looking backwards. -/
noncomputable def meetTime (p : ι → ℤ) (y : ι → ℝ) (e : ex) : ℝ :=
  -y e / (p e : ℝ)

/-- Two hyperplanes are never met at the same time on a line through an arrival point. -/
theorem meetTime_injOn {p r : ι → ℤ} (hr : ∀ e : ex, r e = p e) {y : ι → ℝ}
    (hy : IsArrivalPoint y r) {a b : ex} (ha : p a ≠ 0) (hb : p b ≠ 0)
    (hab : meetTime p y a = meetTime p y b) : a = b := by
  classical
  by_contra hne
  obtain ⟨n, hn, hnr⟩ := hy
  set c : ι → ℤ := Pi.single (a : ι) (p b) + Pi.single (b : ι) (-p a) with hc
  have hcy : intPairing c y = 0 := by
    have : y a * (p b : ℝ) = y b * (p a : ℝ) := by
      simp only [meetTime] at hab
      field_simp at hab
      linarith
    have hcast : (Int.cast ∘ c : ι → ℝ) =
        Pi.single (a : ι) (p b : ℝ) + Pi.single (b : ι) (-(p a : ℝ)) := by
      funext i
      simp [hc, Pi.single_apply]
    rw [intPairing, hcast, add_dotProduct, single_dotProduct, single_dotProduct]
    linarith
  have hcr : c ⬝ᵥ r = 0 := by
    rw [hc, add_dotProduct, single_dotProduct, single_dotProduct, hr, hr]
    ring
  obtain ⟨u, v, hu, huv⟩ := hn.2 c hcy
  have hca : c (a : ι) ≠ 0 := by
    rw [hc, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne fun h => hne (Subtype.ext h), add_zero]
    exact hb
  rcases hnr with rfl | hnr
  · rw [smul_zero] at huv
    exact hca ((mul_eq_zero.1 (congrFun huv a)).resolve_left hu)
  have h2 := congrArg (fun f => f ⬝ᵥ r) huv
  simp only [smul_dotProduct, hcr, smul_eq_mul, mul_zero] at h2
  have hv : v = 0 := (mul_eq_zero.1 h2.symm).resolve_right hnr
  rw [hv, zero_smul] at huv
  exact hca ((mul_eq_zero.1 (congrFun huv a)).resolve_left hu)

/-- The coefficient at the steps `k` of the factor of `e`: lines bend there if they have met the
hyperplane. -/
noncomputable def factor (p : ι → ℤ) (y : ι → ℝ) (e : ex) (k : ℕ) : ℚ :=
  if k = 0 then 1 else if 0 < meetTime p y e then ((p e).natAbs.choose k : ℚ) else 0

/-- **The sums over broken lines.** Without arrows between exchangeable indices they are the
products over the hyperplanes. -/
theorem lineSum_eq_prod (h0 : ∀ i j : ex, B i j = 0) (hinj : Function.Injective B.mulVec)
    (h : 𝔇.IsClusterDiagram fun _ => 1) (p : ι → ℤ) (ν : ex →₀ ℕ) :
    ∀ y : ι → ℝ, IsArrivalPoint y (p + wallExponent B ν) →
      (𝔇.rescale fun _ => 1).lineSum 1 p y ν = ∏ e, factor p y e (ν e) := by
  classical
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
  subst hN
  intro y hy
  have hr : ∀ μ : ex →₀ ℕ, ∀ e : ex, (p + wallExponent B μ) e = p e := fun μ e => by
    rw [Pi.add_apply, wallExponent_apply_eq_zero h0, add_zero]
  set r := p + wallExponent B ν with hrdef
  by_cases hν : ν = 0
  · subst hν
    rw [FirstDegree.lineSum_zero]
    exact (Finset.prod_eq_one fun e _ => by simp [factor]).symm
  have hpt : ∀ (e : ex) (i : ι), p e ≠ 0 → ScatteringDiagram.bendPoint y r
      (Finsupp.single e 1) i = y i + meetTime p y e * r i := fun e i _ => by
    simp only [ScatteringDiagram.bendPoint, intPairing_wallNormal_single, wallHeight_single,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, meetTime, hrdef, hr ν e]
  -- the times seen from the bend point
  have hshift : ∀ e i : ex, p e ≠ 0 → p i ≠ 0 →
      meetTime p (ScatteringDiagram.bendPoint y r (Finsupp.single e 1)) i =
        meetTime p y i - meetTime p y e := fun e i he hi => by
    rw [meetTime, hpt e i he, hrdef, hr ν i, meetTime, meetTime]
    field_simp
    ring
  -- the term of the last bend on the hyperplane of `e`, all steps there at once
  let T : ex → ℚ := fun e =>
    if p e ≠ 0 ∧ 0 < meetTime p y e then
      (∏ i ∈ Finset.univ.erase e,
        factor p (ScatteringDiagram.bendPoint y r (Finsupp.single e 1)) i (ν i)) *
      ((p e).natAbs.choose (ν e) : ℚ)
    else 0
  have hsum : (𝔇.rescale fun _ => 1).lineSum 1 p y ν = ∑ e ∈ ν.support, T e := by
    rw [ScatteringDiagram.lineSum, if_neg hν, zero_add]
    let G : (ex →₀ ℕ) × ℕ → ℚ := fun q =>
      if wallHeight q.1 r ≠ 0 ∧ 0 < -intPairing (wallNormal q.1) y / (wallHeight q.1 r : ℝ) then
        (𝔇.rescale fun _ => 1).lineSum 1 p (ScatteringDiagram.bendPoint y r q.1)
            (ν - q.2 • q.1) *
          (𝔇.rescale fun _ => 1).bendCoeff 1 (ScatteringDiagram.bendPoint y r q.1) q.1
            (p + wallExponent B (ν - q.2 • q.1)) q.2
      else 0
    have hG : ∀ q ∈ bendDegrees ν, G q = if hq : ∃ e, q = (Finsupp.single e 1, ν e) then
        T hq.choose else 0 := by
      intro q hq
      obtain ⟨hq2, hn, hle⟩ := mem_bendDegrees.1 hq
      simp only [G]
      by_cases hcond : wallHeight q.1 r ≠ 0 ∧
          0 < -intPairing (wallNormal q.1) y / (wallHeight q.1 r : ℝ)
      swap
      · rw [if_neg hcond]
        split_ifs with hex
        · rw [show T hex.choose = 0 from if_neg ?_]
          rw [hex.choose_spec] at hcond
          simp only [wallHeight_single, intPairing_wallNormal_single, hrdef, hr ν] at hcond
          exact hcond
        · rfl
      rw [if_pos hcond]
      set x := ScatteringDiagram.bendPoint y r q.1 with hxdef
      have hzero : intPairing (wallNormal q.1) x = 0 := by
        have hne : (wallHeight q.1 r : ℝ) ≠ 0 := by exact_mod_cast hcond.1
        rw [hxdef, ScatteringDiagram.bendPoint, intPairing_add_right, intPairing_smul_right,
          intPairing_intCast, dotProduct_comm, ← wallHeight, div_mul_cancel₀ _ hne]
        ring
      have hheight : wallHeight q.1 (p + wallExponent B (ν - q.2 • q.1)) = wallHeight q.1 r := by
        rw [← wallHeight_add_nsmul h.skew q.1 _ q.2, wallExponent_nsmul, add_assoc,
          ← wallExponent_nsmul, ← wallExponent_add, tsub_add_cancel_of_le hle]
      have harr : IsArrivalPoint x (p + wallExponent B (ν - q.2 • q.1)) := by
        rw [hxdef, ScatteringDiagram.bendPoint]
        refine hy.add_smul (by rw [← hxdef] at *; exact hzero) ?_
        rw [dotProduct_comm, ← wallHeight, hheight]
        exact hcond.1
      have hgen : IsGenericOn (wallNormal q.1) x := by
        obtain ⟨n, hn'⟩ := hy.exists_isGenericOn_add_smul
          (-intPairing (wallNormal q.1) y / (wallHeight q.1 r : ℝ))
        exact hn'.of_intPairing_eq_zero (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hzero
      rw [bendCoeff_eq h0 hinj h hn hgen _ hq2]
      by_cases hdeg : q.1.degree = 1
      swap
      · rw [if_neg hdeg, mul_zero, dif_neg]
        rintro ⟨e, rfl⟩
        simp at hdeg
      obtain ⟨e, he⟩ := Finsupp.range_single_one.ge hdeg
      replace he := he.symm
      rw [if_pos hdeg, ih _ (degree_sub_lt_of_mem_bendDegrees hq) _ rfl x harr]
      rw [he, wallHeight_single, intPairing_wallNormal_single] at hcond
      simp only [hrdef, hr ν e] at hcond
      have hxe : x e = 0 := by simpa [he, intPairing_wallNormal_single] using hzero
      have hle' : q.2 ≤ ν e := by simpa [he] using hle e
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
      rcases lt_or_eq_of_le hle' with hlt | heq
      · rw [dif_neg, factor, if_neg, if_neg, zero_mul, zero_mul]
        · simp [meetTime, hxe]
        · simp [he]
          omega
        · rintro ⟨e', he'⟩
          have h1 : e' = e := by
            have := congrArg Prod.fst he'
            rw [he] at this
            exact (Finsupp.single_left_injective one_ne_zero this).symm
          have h2 := congrArg Prod.snd he'
          rw [h1] at h2
          omega
      have hex : ∃ e', q = (Finsupp.single e' 1, ν e') := ⟨e, Prod.ext he heq⟩
      rw [dif_pos hex]
      have hce : hex.choose = e := by
        have := (congrArg Prod.fst hex.choose_spec).symm
        rw [he] at this
        exact Finsupp.single_left_injective one_ne_zero this
      rw [hce, show T e = _ from if_pos hcond, factor, if_pos (by simp [he, heq]), one_mul, heq, he,
        wallHeight_single, hr]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
      rw [hxdef, he]
      congr 1
      simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    refine Eq.trans (Eq.trans (Finset.sum_attach (bendDegrees ν) G) (Finset.sum_congr rfl hG)) ?_
    symm
    refine Finset.sum_of_injOn (fun e => (Finsupp.single e 1, ν e))
      (fun a _ b _ hab => Finsupp.single_left_injective one_ne_zero (congrArg Prod.fst hab))
      (fun e he => ?_) (fun q _ hq => ?_) (fun e _ => ?_)
    · rw [Finset.mem_coe, Finsupp.mem_support_iff] at he
      exact mem_bendDegrees.2 ⟨Nat.pos_of_ne_zero he, gcd_single_one e, fun i => by
        rcases eq_or_ne i e with rfl | hi
        · simp
        · simp [hi]⟩
    · rw [dif_neg]
      rintro ⟨e, rfl⟩
      have hqd := mem_bendDegrees.1 ‹_›
      exact hq ⟨e, by simpa [Nat.pos_iff_ne_zero] using hqd.1, rfl⟩
    · rw [dif_pos ⟨e, rfl⟩]
      congr 1
      have hsp : ∃ e' : ex, ((Finsupp.single e 1 : ex →₀ ℕ), ν e) = (Finsupp.single e' 1, ν e') :=
        ⟨e, rfl⟩
      exact Finsupp.single_left_injective one_ne_zero (congrArg Prod.fst hsp.choose_spec)
  rw [hsum]
  by_cases hall : ∀ e ∈ ν.support, p e ≠ 0 ∧ 0 < meetTime p y e
  swap
  · push Not at hall
    obtain ⟨b, hb, hbad⟩ := hall
    have hfb : factor p y b (ν b) = 0 := by
      rw [factor, if_neg (Finsupp.mem_support_iff.1 hb)]
      split_ifs with ht
      · rw [show p b = 0 from by_contra fun hp => absurd ht (not_lt.2 (hbad hp))]
        simp [Finsupp.mem_support_iff.1 hb, Nat.choose_eq_zero_of_lt, Nat.pos_iff_ne_zero]
      · rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ b) hfb]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [T]
    split_ifs with hc
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2
        ⟨by rintro rfl; exact absurd hc.2 (not_lt.2 (hbad hc.1)), Finset.mem_univ b⟩) ?_,
        zero_mul]
      rw [factor, if_neg (Finsupp.mem_support_iff.1 hb)]
      by_cases hp : p b = 0
      · simp [hp, Nat.choose_eq_zero_of_lt, Nat.pos_iff_ne_zero, Finsupp.mem_support_iff.1 hb]
      · rw [hshift e b hc.1 hp, if_neg (by linarith [hbad hp])]
    · rfl
  obtain ⟨e, he, hmin⟩ := ν.support.exists_min_image (meetTime p y)
    (Finsupp.support_nonempty_iff.2 hν)
  obtain ⟨hpe, hte⟩ := hall e he
  rw [Finset.sum_eq_single e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  · rw [show T e = _ from if_pos ⟨hpe, hte⟩, factor,
      if_neg (Finsupp.mem_support_iff.1 he), if_pos hte, mul_comm]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
    by_cases hi0 : ν i = 0
    · simp [factor, hi0]
    have hi' := Finsupp.mem_support_iff.2 hi0
    obtain ⟨hpi, hti⟩ := hall i hi'
    have hlt : meetTime p y e < meetTime p y i := lt_of_le_of_ne (hmin i hi') fun heq =>
      Finset.ne_of_mem_erase hi (meetTime_injOn (hr ν) hy hpi hpe heq.symm)
    simp only [factor, if_neg hi0, hshift e i hpe hpi, sub_pos, hlt, hti, if_true]
  · intro b hb hbe
    obtain ⟨hpb, htb⟩ := hall b hb
    rw [show T b = _ from if_pos ⟨hpb, htb⟩,
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hbe.symm, Finset.mem_univ e⟩) ?_, zero_mul]
    rw [factor, if_neg (Finsupp.mem_support_iff.1 he), hshift b e hpb hpe,
      if_neg (by linarith [hmin b hb])]
  · exact fun hne => absurd he hne

/-- **The theta functions in the positive chamber.** The coefficient in the degree `ν` is the
product of the binomial coefficients of the negative parts of the heights. -/
theorem multiplierTheta_add_wallExponent (h0 : ∀ i j : ex, B i j = 0)
    (hinj : Function.Injective B.mulVec) (h : 𝔇.IsClusterDiagram fun _ => 1) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hpos : ∀ i ∈ ex, 0 < Q i) (p : ι → ℤ) (ν : ex →₀ ℕ) :
    𝔇.multiplierTheta (fun _ => 1) Q p (p + wallExponent B ν) =
      ∏ e : ex, ((-p e).toNat.choose (ν e) : ℚ) := by
  classical
  have hinj' : Function.Injective (wallExponent B) := fun μ μ' hμ =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (hinj hμ) j)
  by_cases hp0 : p = 0
  · subst hp0
    rw [ScatteringDiagram.multiplierTheta, if_pos rfl]
    by_cases hν : ν = 0
    · simp [hν, wallExponent_zero]
    · obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.2 hν
      rw [zero_add, if_neg fun hz => hν (hinj' (hz.trans (wallExponent_zero (B := B)).symm))]
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by
        simp [Nat.choose_eq_zero_of_lt, Nat.pos_iff_ne_zero, Finsupp.mem_support_iff.1 he])).symm
  rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale
      OneExchangeable.hasMultipliers_const_one
      (OneExchangeable.isMultiplierExponent_const_one p),
    ScatteringDiagram.quantumTheta_eq_lineSum hinj' hQ hp0,
    lineSum_eq_prod h0 hinj h p ν Q (hQ.isArrivalPoint _)]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hQe := hpos e e.2
  unfold factor meetTime
  by_cases hk : ν e = 0
  · simp [hk]
  rw [if_neg hk]
  by_cases hp : p e < 0
  · rw [if_pos (div_pos_of_neg_of_neg (by linarith) (by exact_mod_cast hp))]
    congr 2
    omega
  · rw [if_neg (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by exact_mod_cast not_lt.1 hp))), Int.toNat_of_nonpos (by omega : -p e ≤ 0)]
    simp [Nat.choose_eq_zero_of_lt, Nat.pos_iff_ne_zero, hk]

end GarsideBaxter.Disconnected

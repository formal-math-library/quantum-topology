/-
The crossings of a closed curve with the rays.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.SideLinking
import Canon.Lemmas.GoldmanTuraev.Geometry.SlitPlane
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.SuccPred.Archimedean

/-!
# Crossings of a closed curve with the rays

A closed plane curve that avoids the feet and is nowhere vertical on the rays crosses them at
finitely many parameters in a period.  In their order these give the word of the curve, whose gaps
are the pieces between consecutive crossings.

## Main definitions and results

* `GoldmanTuraev.RayCurve`: the curves.
* `GoldmanTuraev.RayCurve.Crossings`: their crossings in order, with the letters.
* `GoldmanTuraev.RayCurve.forall_mem_slit_or_exists_crossings`: there are none, or they can be put
  in order.
* `GoldmanTuraev.RayCurve.Crossings.hol_eq`: the class of a part of the curve between two gaps.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ}

/-- A closed plane curve of period `2π` away from the feet, immersed and nowhere vertical on the
rays. -/
structure RayCurve (R : Rays n) where
  /-- The curve. -/
  pos : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Its velocity. -/
  vel : ℝ → EuclideanSpace ℝ (Fin 2)
  hasDerivAt : ∀ t, HasDerivAt pos (vel t) t
  continuous_vel : Continuous vel
  periodic : Function.Periodic pos (2 * π)
  mem_space : ∀ t, pos t ∈ R.space
  vel_ne_zero : ∀ t, vel t ≠ 0
  vel_fst_ne_zero : ∀ t, pos t ∉ R.slit → vel t 0 ≠ 0

namespace RayCurve

variable {R : Rays n} (X : RayCurve R)

theorem continuous_pos : Continuous X.pos :=
  continuous_iff_continuousAt.2 fun t => (X.hasDerivAt t).continuousAt

/-- The curve in the plane without the feet. -/
def path : C(ℝ, R.space) := ⟨fun t => ⟨X.pos t, X.mem_space t⟩, X.continuous_pos.subtype_mk _⟩

theorem periodic_vel : Function.Periodic X.vel (2 * π) := fun t => by
  have h := (HasDerivAt.scomp t (X.hasDerivAt (t + 2 * π))
    ((hasDerivAt_id t).add_const (2 * π))).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (X.periodic u).symm)
  simpa using h.unique (X.hasDerivAt t)

theorem isClosed_notMem_slit : IsClosed {t | X.pos t ∉ R.slit} := by
  have h : {t | X.pos t ∉ R.slit} =
      ⋃ i, {t | X.pos t 0 = R.foot i 0} ∩ {t | R.foot i 1 ≤ X.pos t 1} := by
    ext t
    simp [Rays.slit]
  rw [h]
  have hc := X.continuous_pos
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const (by fun_prop))

/-- A parameter on a ray is a crossing in the direction of the velocity, and an isolated one. -/
theorem exists_crossesAt {t : ℝ} (ht : X.pos t ∉ R.slit) :
    ∃ l : Gap.Letter n, R.CrossesAt X.pos t l ∧ 0 < (if l.2 then 1 else -1) * X.vel t 0 ∧
      ∀ᶠ τ in 𝓝[≠] t, X.pos τ ∈ R.slit := by
  obtain ⟨k, hk0, hk1⟩ : ∃ k, X.pos t 0 = R.foot k 0 ∧ R.foot k 1 ≤ X.pos t 1 := by
    simpa [Rays.slit] using ht
  have hk1' : R.foot k 1 < X.pos t 1 := hk1.lt_of_ne fun h => X.mem_space t ⟨k, by
    ext i
    fin_cases i
    exacts [hk0.symm, h]⟩
  have hne := X.vel_fst_ne_zero t ht
  have hd : HasDerivAt (fun τ => X.pos τ 0) (X.vel t 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (X.hasDerivAt t)
  refine ⟨(k, decide (0 < X.vel t 0)), ⟨hk0, hk1', ?_⟩, ?_, ?_⟩
  · have hs := hasDerivAt_iff_tendsto_slope.1 hd
    rcases hne.lt_or_gt with h | h
    · filter_upwards [hs.eventually_lt_const h, self_mem_nhdsWithin] with τ hτ hne'
      rw [slope_def_field, hk0] at hτ
      simp only [decide_eq_true_eq, if_neg h.not_gt]
      rcases lt_or_gt_of_ne (show τ ≠ t from hne') with h' | h'
      · rw [div_lt_iff_of_neg (sub_neg.2 h'), zero_mul] at hτ
        nlinarith
      · rw [div_lt_iff₀ (sub_pos.2 h'), zero_mul] at hτ
        nlinarith
    · filter_upwards [hs.eventually_const_lt h, self_mem_nhdsWithin] with τ hτ hne'
      rw [slope_def_field, hk0] at hτ
      simp only [decide_eq_true_eq, if_pos h]
      rcases lt_or_gt_of_ne (show τ ≠ t from hne') with h' | h'
      · rw [lt_div_iff_of_neg (sub_neg.2 h'), zero_mul] at hτ
        nlinarith
      · rw [lt_div_iff₀ (sub_pos.2 h'), zero_mul] at hτ
        nlinarith
  · rcases hne.lt_or_gt with h | h
    · simp only [decide_eq_true_eq, if_neg h.not_gt]; linarith
    · simp only [decide_eq_true_eq, if_pos h]; linarith
  · have h1 : ∀ᶠ τ in 𝓝[≠] t, X.pos τ 0 ≠ R.foot k 0 :=
      hd.eventually_ne hne
    have h2 : ∀ᶠ τ in 𝓝 t, |X.pos τ 0 - R.foot k 0| < R.gap :=
      (hd.continuousAt.sub continuousAt_const).abs.eventually_lt continuousAt_const
        (by simpa [hk0] using R.gap_pos)
    filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds] with τ hτ hτ' i hi
    exact absurd (R.eq_of_abs_sub_lt_gap (hi ▸ hτ') ▸ hi) hτ

theorem finite_notMem_slit_inter_Icc (a b : ℝ) :
    ({t | X.pos t ∉ R.slit} ∩ Icc a b).Finite := by
  refine (isCompact_Icc.inter_left X.isClosed_notMem_slit).finite (isDiscrete_iff_nhdsNE.2 ?_)
  intro t ht
  obtain ⟨-, -, -, h⟩ := X.exists_crossesAt ht.1
  rw [inf_principal_eq_bot]
  filter_upwards [h] with τ hτ hmem using hmem.1 hτ

/-- The crossings of a closed curve with the rays in their order: `k` in a period, with their
letters. -/
structure Crossings (k : ℕ) where
  /-- The parameters of the crossings. -/
  time : ℤ → ℝ
  /-- Their letters. -/
  letter : ℤ → Gap.Letter n
  pos_length : 0 < k
  strictMono : StrictMono time
  time_add : ∀ i, time (i + k) = time i + 2 * π
  letter_add : ∀ i, letter (i + k) = letter i
  crossesAt : ∀ i, R.CrossesAt X.pos (time i) (letter i)
  vel_sign : ∀ i, 0 < (if (letter i).2 then 1 else -1) * X.vel (time i) 0
  mem_slit : ∀ t, t ∉ range time → X.pos t ∈ R.slit

namespace Crossings

variable {X} {k : ℕ} (c : X.Crossings k)

/-- The word of the crossings in a period. -/
def word : List (Gap.Letter n) := List.ofFn fun j : Fin k => c.letter j

/-- The height of a crossing. -/
def height (i : ℤ) : ℝ := X.pos (c.time i) 1

/-- The end at which the gap before the crossing `i` starts. -/
def startEnd (i : ℤ) : ℤ × ℝ := (Gap.exit (c.letter (i - 1)), c.height (i - 1))

/-- The end at which the gap before the crossing `i` stops. -/
def lastEnd (i : ℤ) : ℤ × ℝ := (Gap.entry (c.letter i), c.height i)

theorem time_sub_one_lt (i : ℤ) : c.time (i - 1) < c.time i := c.strictMono (by omega)

theorem mem_slit_of_mem_gap {i : ℤ} {t : ℝ} (ht : t ∈ Ioo (c.time (i - 1)) (c.time i)) :
    X.pos t ∈ R.slit := c.mem_slit t fun ⟨j, hj⟩ => by
  have h1 := c.strictMono.lt_iff_lt.1 (ht.1.trans_eq hj.symm)
  have h2 := c.strictMono.lt_iff_lt.1 (hj.trans_lt ht.2)
  omega

theorem notMem_slit (i : ℤ) : X.pos (c.time i) ∉ R.slit := fun h =>
  (h (c.letter i).1 (c.crossesAt i).1).not_gt (c.crossesAt i).2.1

theorem time_add_mul (i m : ℤ) : c.time (i + m * k) = c.time i + m * (2 * π) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + ((m : ℤ) + 1) * k = i + (m : ℤ) * k + k by ring, c.time_add, ih]
    push_cast; ring
  | pred m ih =>
    have h := c.time_add (i + (-(m : ℤ) - 1) * k)
    rw [show i + (-(m : ℤ) - 1) * k + k = i + -(m : ℤ) * k by ring, ih] at h
    push_cast at h ⊢
    linarith

theorem letter_emod (i : ℤ) : c.letter (i % k) = c.letter i := by
  have h : Function.Periodic c.letter (k : ℤ) := c.letter_add
  rw [Int.emod_def, mul_comm]
  exact h.sub_int_mul_eq _

theorem height_add (i : ℤ) : c.height (i + k) = c.height i := by
  rw [height, height, c.time_add, X.periodic]

theorem height_emod (i : ℤ) : c.height (i % k) = c.height i := by
  have h : Function.Periodic c.height (k : ℤ) := c.height_add
  rw [Int.emod_def, mul_comm]
  exact h.sub_int_mul_eq _

theorem word_getElem (j : ℕ) (h : j < c.word.length) : c.word[j] = c.letter j := by
  simp [word]

theorem startEnd_word (P : Fin c.word.length) :
    GoldmanTuraev.startEnd c.word (fun j => c.height (j : ℕ)) P = c.startEnd (P : ℕ) := by
  have hk : c.word.length = k := by simp [word]
  have hk1 := c.pos_length
  have e : (((P.val + (c.word.length - 1)) % c.word.length : ℕ) : ℤ) =
      ((P.val : ℤ) - 1) % (k : ℤ) := by
    simp only [hk]
    rw [Int.natCast_mod, Nat.cast_add, Nat.cast_sub hk1, Nat.cast_one,
      show (P.val : ℤ) + ((k : ℤ) - 1) = (P.val : ℤ) - 1 + k by ring, Int.add_emod_right]
  simp only [GoldmanTuraev.startEnd, Gap.gapStart, startEnd, c.word_getElem]
  rw [e, c.letter_emod, c.height_emod]

theorem lastEnd_word (P : Fin c.word.length) :
    GoldmanTuraev.lastEnd c.word (fun j => c.height (j : ℕ)) P = c.lastEnd (P : ℕ) := by
  simp [GoldmanTuraev.lastEnd, Gap.gapEnd, lastEnd, word]

/-- The class of the part of the curve from a parameter of one gap to one of a later gap is that
of the letters between them. -/
theorem hol_eq {i : ℤ} {m : ℕ} {s s' : ℝ} (hs : s ∈ Ioo (c.time (i - 1)) (c.time i))
    (hs' : s' ∈ Ioo (c.time (i + m - 1)) (c.time (i + m))) (hle : s ≤ s') :
    R.hol X.path s s' =
      R.toPi (FreeGroup.mk ((List.range m).map fun j : ℕ => c.letter (i + (j : ℤ)))) := by
  classical
  let lab : ℝ → Gap.Letter n := fun t => c.letter (Function.invFun c.time t)
  have hlet : ∀ j, lab (c.time j) = c.letter j := fun j =>
    congrArg c.letter (Function.leftInverse_invFun c.strictMono.injective j)
  have h := R.hol_eq_toPi X.path lab ((List.range m).map fun j : ℕ => c.time (i + (j : ℤ)))
    s s' hle
    (List.pairwise_map.2 ((List.pairwise_lt_range).imp fun hab => c.strictMono (by omega)))
    (fun t ht => ?_) fun τ hτ hnot => ?_
  · rw [h, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => hlet _
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    have hj' := List.mem_range.1 hj
    refine ⟨⟨hs.2.trans_le (c.strictMono.monotone (by omega)), lt_of_le_of_lt
      (c.strictMono.monotone (by omega)) hs'.1⟩, ?_⟩
    rw [hlet]
    exact c.crossesAt _
  · refine c.mem_slit τ fun ⟨j, hj⟩ => hnot (List.mem_map.2 ⟨(j - i).toNat, ?_, ?_⟩)
    · have h1 := c.strictMono.lt_iff_lt.1 ((hs.1.trans_le hτ.1).trans_eq hj.symm)
      have h2 := c.strictMono.lt_iff_lt.1 (hj.trans_lt (hτ.2.trans_lt hs'.2))
      exact List.mem_range.2 (by omega)
    · have h1 := c.strictMono.lt_iff_lt.1 ((hs.1.trans_le hτ.1).trans_eq hj.symm)
      rw [show i + ((j - i).toNat : ℕ) = j by omega]
      exact hj

end Crossings

/-- **The crossings in order.**  A closed curve misses the rays or its crossings can be put in
order. -/
theorem forall_mem_slit_or_exists_crossings :
    (∀ t, X.pos t ∈ R.slit) ∨ ∃ k, Nonempty (X.Crossings k) := by
  classical
  by_cases hall : ∀ t, X.pos t ∈ R.slit
  · exact Or.inl hall
  push Not at hall
  obtain ⟨t₀, ht₀⟩ := hall
  refine Or.inr ?_
  have hfin : ({t | X.pos t ∉ R.slit} ∩ Ico 0 (2 * π)).Finite :=
    (X.finite_notMem_slit_inter_Icc 0 (2 * π)).subset
      (inter_subset_inter_right _ Ico_subset_Icc_self)
  let T := hfin.toFinset
  have hT : ∀ τ ∈ T, X.pos τ ∉ R.slit ∧ τ ∈ Ico 0 (2 * π) := fun τ hτ => hfin.mem_toFinset.1 hτ
  have hpi := Real.two_pi_pos
  have hred : ∀ t, X.pos t ∉ R.slit → toIcoMod hpi 0 t ∈ T := fun t ht => by
    refine hfin.mem_toFinset.2 ⟨?_, by simpa using toIcoMod_mem_Ico hpi 0 t⟩
    show X.pos _ ∉ R.slit
    rwa [toIcoMod, X.periodic.sub_zsmul_eq]
  have hk : 0 < T.card := Finset.card_pos.2 ⟨_, hred t₀ ht₀⟩
  set k := T.card with hkdef
  let e := T.orderEmbOfFin hkdef.symm
  let idx : ℤ → Fin k := fun i => ⟨(i % k).toNat, by
    have := Int.emod_lt_of_pos i (by exact_mod_cast hk : (0 : ℤ) < k)
    have := Int.emod_nonneg i (by omega : (k : ℤ) ≠ 0)
    omega⟩
  let time : ℤ → ℝ := fun i => e (idx i) + (i / (k : ℤ) : ℤ) * (2 * π)
  have hmem : ∀ j, e j ∈ T := fun j => T.orderEmbOfFin_mem _ j
  have hcr : ∀ i, X.pos (time i) ∉ R.slit := fun i => by
    rw [show X.pos (time i) = X.pos (e (idx i)) from X.periodic.int_mul _ _]
    exact (hT _ (hmem _)).1
  choose letter hletter using fun t : {t // X.pos t ∉ R.slit} => X.exists_crossesAt t.2
  have hidx : ∀ i, idx (i + k) = idx i := fun i => Fin.ext (by simp [idx])
  have hvel : ∀ (i : ℤ) (t : ℝ), X.vel (t + (i : ℝ) * (2 * π)) = X.vel t := fun i t =>
    X.periodic_vel.int_mul i t
  refine ⟨k, ⟨{
    time := time
    letter := fun i => letter ⟨e (idx i), (hT _ (hmem _)).1⟩
    pos_length := hk
    strictMono := strictMono_int_of_lt_succ fun i => ?_
    time_add := fun i => ?_
    letter_add := fun i => by simp only [hidx]
    crossesAt := fun i => ?_
    vel_sign := fun i => ?_
    mem_slit := fun t ht => ?_ }⟩⟩
  · have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
    have h1 := Int.emod_lt_of_pos i hk0
    have h2 := Int.emod_nonneg i hk0.ne'
    have h3 := Int.mul_ediv_add_emod i k
    by_cases hlast : i % k + 1 < k
    · obtain ⟨hd, hm⟩ : (i + 1) / (k : ℤ) = i / k ∧ (i + 1) % (k : ℤ) = i % k + 1 :=
        (Int.ediv_emod_unique hk0).2 ⟨by linarith, by omega, hlast⟩
      simp only [time, hd, add_lt_add_iff_right]
      exact e.strictMono (Fin.lt_def.2 (by simp only [idx, hm]; omega))
    · obtain ⟨hd, hm⟩ : (i + 1) / (k : ℤ) = i / k + 1 ∧ (i + 1) % (k : ℤ) = 0 :=
        (Int.ediv_emod_unique hk0).2 ⟨by rw [mul_add]; omega, le_rfl, hk0⟩
      have a := (hT _ (hmem (idx i))).2.2
      have b := (hT _ (hmem (idx (i + 1)))).2.1
      simp only [time, hd]
      push_cast
      linarith
  · simp only [time, hidx, Int.add_ediv_of_dvd_right (dvd_refl (k : ℤ)),
      Int.ediv_self (by omega : (k : ℤ) ≠ 0)]
    push_cast
    ring
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := hletter ⟨e (idx i), (hT _ (hmem _)).1⟩
    have hp := X.periodic.int_mul (i / (k : ℤ))
    refine ⟨(congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (hp _)).trans h1,
      h2.trans_eq (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) (hp _)).symm, ?_⟩
    have ht : Tendsto (fun τ => τ - ((i / (k : ℤ) : ℤ) : ℝ) * (2 * π)) (𝓝[≠] (time i))
        (𝓝[≠] (e (idx i))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds, ?_⟩
      · exact ((continuous_id.sub continuous_const).tendsto' _ _ (by simp [time]))
      · filter_upwards [self_mem_nhdsWithin] with τ hτ h
        exact hτ (show τ = time i by simp only [mem_singleton_iff] at h; simp only [time]; linarith)
    filter_upwards [ht.eventually h3] with τ hτ
    have hper : X.pos (τ - ((i / (k : ℤ) : ℤ) : ℝ) * (2 * π)) = X.pos τ := by
      rw [← hp, sub_add_cancel]
    rw [hper] at hτ
    convert hτ using 3
    simp only [time]
    ring
  · obtain ⟨-, h, -⟩ := hletter ⟨e (idx i), (hT _ (hmem _)).1⟩
    simpa only [time, hvel] using h
  · by_contra hns
    obtain ⟨j, hj⟩ : toIcoMod hpi 0 t ∈ range e := by
      rw [Finset.range_orderEmbOfFin]; exact hred t hns
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
    refine ht ⟨(j : ℤ) + toIcoDiv hpi 0 t * k, ?_⟩
    obtain ⟨hd, hm⟩ : ((j : ℤ) + toIcoDiv hpi 0 t * k) / (k : ℤ) = toIcoDiv hpi 0 t ∧
        ((j : ℤ) + toIcoDiv hpi 0 t * k) % (k : ℤ) = j :=
      (Int.ediv_emod_unique hk0).2 ⟨by ring, by omega, by exact_mod_cast j.2⟩
    have hj' : idx ((j : ℤ) + toIcoDiv hpi 0 t * k) = j := Fin.ext (by simp [idx, hm])
    simp only [time, hj', hd, hj, toIcoMod, zsmul_eq_mul]
    ring

end RayCurve

end GoldmanTuraev

end

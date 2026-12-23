/-
The ends of the integers, and lines with a flow on which the integers act.
-/
import Canon.FurtherNotions.AnosovFlow.GromovBoundary
import Canon.Published.Geometry.QuasiIsometricEmbedding
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Dynamics.Flow
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The ends of the integers

The integers have two points at infinity, one above and one below.  They act by translations on
lines, on which the points flow up or down to one of the two ends.  Such lines have the properties
that a flow space of the integers asks for.

## Main results

* `FurtherNotions.IntegerLines.bijective_intEnd`: the integers have two ends.
* `FurtherNotions.IntegerLines.isQuotientMap_lineEnds`: the ends of the lines.
* `FurtherNotions.IntegerLines.exists_dist_le_of_nonneg`: a line goes along the rays to its first end.
-/

open FockGoncharov Topology Published.Geometry

namespace FurtherNotions.IntegerLines

/-! ### The ends of the integers -/

/-- The generator of the integers. -/
abbrev gen : Multiplicative ℤ := .ofAdd 1

/-- The generating set of the integers. -/
abbrev gens : Set (Multiplicative ℤ) := {gen}

theorem closure_gens : Subgroup.closure gens = ⊤ := by
  refine eq_top_iff.2 fun n _ => ?_
  rw [Subgroup.mem_closure_singleton]
  exact ⟨n.toAdd, by rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- The word length of an integer is its absolute value. -/
theorem wordLength_int (n : Multiplicative ℤ) : wordLength gens n = n.toAdd.natAbs := by
  have h : n.toAdd.natAbs ∈ {k | ∃ l : List (Multiplicative ℤ), l.length = k ∧
      (∀ x ∈ l, x ∈ gens ∨ x⁻¹ ∈ gens) ∧ l.prod = n} := by
    refine ⟨List.replicate n.toAdd.natAbs (.ofAdd n.toAdd.sign), List.length_replicate,
      fun x hx => ?_, ?_⟩
    · obtain ⟨h0, rfl⟩ := List.mem_replicate.1 hx
      rcases lt_or_gt_of_ne (Int.natAbs_ne_zero.1 h0) with h | h
      · exact Or.inr (by rw [Int.sign_eq_neg_one_of_neg h]; rfl)
      · exact Or.inl (by rw [Int.sign_eq_one_of_pos h]; rfl)
    · rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]
      rfl
  refine le_antisymm (Nat.sInf_le h) ?_
  obtain ⟨l, hl, hmem, rfl⟩ := Nat.sInf_mem ⟨_, h⟩
  refine le_of_le_of_eq ?_ hl
  clear hl h
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)
    have h2 : x.toAdd = 1 ∨ -x.toAdd = 1 := hmem x List.mem_cons_self
    rw [List.prod_cons, toAdd_mul, List.length_cons]
    omega

/-- A commutative group does not move its points at infinity. -/
theorem smul_eq_self {A : Type*} [CommGroup A] {S : Set A} (a : A) (x : GromovBoundary S) :
    a • x = x := by
  induction x using Quot.ind with
  | mk r =>
    refine Quot.sound ⟨wordLength S a⁻¹, fun n => (congrArg (wordLength S) ?_).le⟩
    change (a * r.1 n)⁻¹ * r.1 n = a⁻¹
    rw [mul_inv_rev, mul_comm (r.1 n)⁻¹, inv_mul_cancel_right]

/-- The ray of the integers that goes up, or down. -/
def intRay (b : Bool) : GeodesicRay gens :=
  ⟨fun n => .ofAdd (if b then (n : ℤ) else -n), fun i j => by
    rw [wordLength_int, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd]
    cases b <;> simp⟩

/-- The end of the integers above, or below. -/
def intEnd (b : Bool) : GromovBoundary gens :=
  Quot.mk _ (intRay b)

/-- The members of a ray of the integers. -/
def value (r : GeodesicRay gens) (n : ℕ) : ℤ :=
  (r.1 n).toAdd

/-- A ray of the integers goes up or down. -/
theorem value_eq (r : GeodesicRay gens) (n : ℕ) :
    value r n = value r 0 + if value r 0 < value r 1 then (n : ℤ) else -n := by
  have hr : ∀ i j, (-value r i + value r (i + j)).natAbs = j := fun i j =>
    (wordLength_int _).symm.trans (r.2 i j)
  have h0 := hr 0 1
  rw [Nat.zero_add] at h0
  induction n with
  | zero => simp
  | succ n ih =>
    obtain rfl | hn := n.eq_zero_or_pos
    · rw [Nat.zero_add]
      split_ifs <;> push_cast <;> omega
    · have h1 := hr n 1
      have h2 := hr 0 (n + 1)
      rw [Nat.zero_add] at h2
      split_ifs at ih ⊢ <;> push_cast <;> omega

/-- A ray of the integers ends above or below. -/
theorem mk_eq_intEnd (r : GeodesicRay gens) :
    (Quot.mk _ r : GromovBoundary _) = intEnd (decide (value r 0 < value r 1)) := by
  refine Quot.sound ⟨(value r 0).natAbs, fun n => ?_⟩
  have h := value_eq r n
  refine (wordLength_int _).trans_le ?_
  change (-value r n + if decide (value r 0 < value r 1) = true then (n : ℤ) else -n).natAbs ≤ _
  simp only [decide_eq_true_eq]
  split_ifs at h ⊢ <;> omega

/-- The integers have the two ends above and below, and no more. -/
theorem bijective_intEnd : Function.Bijective intEnd := by
  let f : GromovBoundary gens → Bool := Quot.lift (fun r => decide (value r 0 < value r 1))
    fun r r' ⟨C, hC⟩ => by
      have h1 := value_eq r ((value r' 0 - value r 0).natAbs + C + 1)
      have h2 := value_eq r' ((value r' 0 - value r 0).natAbs + C + 1)
      have h3 : (-value r _ + value r' _).natAbs ≤ C := (wordLength_int _).symm.trans_le
        (hC ((value r' 0 - value r 0).natAbs + C + 1))
      rw [decide_eq_decide]
      split_ifs at h1 h2 <;> first | tauto | omega
  refine ⟨Function.LeftInverse.injective (g := f) fun b => ?_, fun x => ?_⟩
  · cases b <;> simp [f, intEnd, intRay, value]
  · induction x using Quot.ind with
    | mk r => exact ⟨_, (mk_eq_intEnd r).symm⟩

/-- The boundary of the integers is discrete. -/
theorem discreteTopology_gromovBoundary : DiscreteTopology (GromovBoundary gens) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  refine discreteTopology_iff_forall_isOpen.2 fun U => isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  have hc : ∀ n, Continuous fun r : GeodesicRay gens => r.1 n :=
    fun n => (continuous_apply n).comp continuous_induced_dom
  have h : Quot.mk _ ⁻¹' U = (fun r : GeodesicRay gens =>
      (r.1 0, r.1 1)) ⁻¹' {p | intEnd (decide (p.1.toAdd < p.2.toAdd)) ∈ U} :=
    Set.ext fun r => iff_of_eq (congrArg (· ∈ U) (mk_eq_intEnd r))
  exact h ▸ (isOpen_discrete _).preimage ((hc 0).prodMk (hc 1))

/-! ### Lines with a flow -/

/-- An orbit that is followed by its own points at the times `0, x, 2x, …` goes in the direction of
`x`. -/
theorem pos_of_dist_le {X : Type*} [MetricSpace X] {φ : Flow ℝ X} {u : X}
    (hφ : IsQuasiIsometricEmbedding fun t => φ t u) {x D : ℝ}
    (h : ∀ t, 0 ≤ t → ∃ n : ℕ, dist (φ t u) (φ (n * x) u) ≤ D) : 0 < x := by
  by_contra! h0
  obtain ⟨L, C, hL⟩ := hφ
  have hL0 : 0 < L := one_pos.trans_le hL.one_le
  have ht : 0 < L * (C + |D|) + 1 := by have := hL.nonneg; positivity
  obtain ⟨n, hn⟩ := h _ ht.le
  have h2 := (hL.le_dist _ (n * x)).trans hn
  have h3 : L * (C + |D|) + 1 ≤ dist (L * (C + |D|) + 1) (n * x) :=
    (le_sub_self_iff _ |>.2 (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg h0)).trans
      (le_abs_self _)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self D)) hL0.le
  rw [mul_sub, mul_inv_cancel_left₀ hL0.ne'] at h4
  linarith

/-- If the action of the integers commutes with a flow and the generator moves a point along its
orbit, then so do the powers of the generator. -/
theorem intRay_smul {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative ℤ) X] {φ : Flow ℝ X}
    (hφ : ∀ t (g : Multiplicative ℤ) u, φ t (g • u) = g • φ t u) {u : X} {s : ℝ}
    (h : gen • u = φ s u) (b : Bool) (n : ℕ) :
    (intRay b).1 n • u = φ (n * if b then s else -s) u := by
  have h' : gen⁻¹ • u = φ (-s) u := by
    rw [inv_smul_eq_iff, ← hφ, h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  have hr : ∀ (g : Multiplicative ℤ) x, g • u = φ x u → g ^ n • u = φ (n * x) u := fun g x h => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, h, ← hφ, ih, ← φ.map_add]
      congr 1
      push_cast
      ring
  cases b
  · exact (congrArg (· • u) (by simp [intRay, gen, ← ofAdd_nsmul])).trans (hr gen⁻¹ (-s) h')
  · exact (congrArg (· • u) (by simp [intRay, gen, ← ofAdd_nsmul])).trans (hr gen s h)

/-- The integers of absolute value one are the two signs. -/
theorem sign_eq (e : Metric.sphere (0 : ℤ) 1) : (e : ℤ) = 1 ∨ (e : ℤ) = -1 := by
  have := e.2
  rw [mem_sphere_zero_iff_norm, Int.norm_eq_abs] at this
  exact_mod_cast (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 (by exact_mod_cast this)

/-- The change of the sign. -/
def changeSign : Metric.sphere (0 : ℤ) 1 ≃ᵢ Metric.sphere (0 : ℤ) 1 :=
  ⟨.neg _, fun e e' => edist_neg_neg (e : ℤ) e'⟩

/-- The lines with the indices `K`. -/
def Lines (K : Type) : Type := K × ℝ

variable {K : Type} [MetricSpace K]

instance : MetricSpace (Lines K) := inferInstanceAs (MetricSpace (K × ℝ))

instance [ProperSpace K] : ProperSpace (Lines K) := inferInstanceAs (ProperSpace (K × ℝ))

instance : MulAction (Multiplicative ℤ) (Lines K) where
  smul n p := (p.1, n.toAdd + p.2)
  one_smul p := Prod.ext rfl (by change ((0 : ℤ) : ℝ) + p.2 = p.2; simp)
  mul_smul m n p := Prod.ext rfl (by
    change (((m * n).toAdd : ℤ) : ℝ) + p.2 = m.toAdd + (n.toAdd + p.2)
    rw [toAdd_mul, Int.cast_add, add_assoc])

theorem dist_eq (p q : Lines K) (h : p.1 = q.1) : dist p q = |p.2 - q.2| := by
  change max (dist p.1 q.1) (dist p.2 q.2) = _
  rw [h, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]

instance : IsIsometricSMul (Multiplicative ℤ) (Lines K) :=
  ⟨fun n => Isometry.of_dist_eq fun p q => by
    change max (dist p.1 q.1) (dist (n.toAdd + p.2 : ℝ) (n.toAdd + q.2)) =
      max (dist p.1 q.1) (dist p.2 q.2)
    rw [dist_add_left]⟩

instance : ProperlyDiscontinuousSMul (Multiplicative ℤ) (Lines K) :=
  ⟨fun {L M} hL hM => by
    obtain ⟨R, hR⟩ :=
      ((hL.union hM).image (continuous_snd (X := K) (Y := ℝ))).isBounded.subset_closedBall 0
    have h : ∀ p ∈ L ∪ M, |p.2| ≤ R := fun p hp => by simpa using hR ⟨p, hp, rfl⟩
    refine ((Set.finite_Icc (-⌈2 * R⌉) ⌈2 * R⌉).preimage
      (Multiplicative.toAdd.injective.injOn)).subset fun n hn => ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hn
    have h1 := abs_le.1 (h _ (Or.inl hp))
    have h2 : |(n.toAdd : ℝ) + p.2| ≤ R := h _ (Or.inr hq)
    have h3 := abs_le.1 h2
    have h4 := Int.le_ceil (2 * R)
    constructor
    · have : (-⌈2 * R⌉ : ℝ) ≤ n.toAdd := by linarith [h1.2, h3.1]
      exact_mod_cast this
    · have : (n.toAdd : ℝ) ≤ ⌈2 * R⌉ := by linarith [h1.1, h3.2]
      exact_mod_cast this⟩

instance [CompactSpace K] :
    CompactSpace (MulAction.orbitRel.Quotient (Multiplicative ℤ) (Lines K)) := by
  have hK : IsCompact (Set.univ ×ˢ Set.Icc 0 1 : Set (K × ℝ)) := isCompact_univ.prod isCompact_Icc
  have hq : Continuous (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Lines K))) :=
    continuous_quotient_mk'
  refine ⟨(hK.image hq).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  induction x using Quotient.ind with
  | _ p =>
    refine ⟨Multiplicative.ofAdd (-⌊p.2⌋) • p, ⟨trivial, ?_⟩, Quotient.sound ⟨_, rfl⟩⟩
    change (((-⌊p.2⌋ : ℤ) : ℝ) + p.2) ∈ Set.Icc 0 1
    have h1 := Int.floor_le p.2
    have h2 := Int.lt_floor_add_one p.2
    push_cast
    constructor <;> linarith

theorem abs_add_abs_le_max (a b c d : ℝ) :
    |a - c| + |b - d| ≤ max (|a - b| + |c - d|) (|a - d| + |b - c|) := by
  have h1 := abs_le.1 (le_refl |a - b|)
  have h2 := abs_le.1 (le_refl |c - d|)
  have h3 := abs_le.1 (le_refl |a - d|)
  have h4 := abs_le.1 (le_refl |b - c|)
  rw [le_max_iff]
  rcases abs_cases (a - c) with h5 | h5 <;> rcases abs_cases (b - d) with h6 | h6
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Finitely many lines are a hyperbolic space. -/
theorem exists_fourPoint [CompactSpace K] : ∃ δ, ∀ w x y z : Lines K,
    dist w y + dist x z ≤ max (dist w x + dist y z) (dist w z + dist x y) + δ := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := K)).isBounded
  have h1 : ∀ p q : Lines K, dist p q ≤ |p.2 - q.2| + |D| := fun p q =>
    max_le ((hD trivial trivial).trans ((le_abs_self D).trans (by simp))) (by
      rw [Real.dist_eq]
      simp)
  have h2 : ∀ p q : Lines K, |p.2 - q.2| ≤ dist p q := fun p q => le_max_right _ _
  refine ⟨2 * |D|, fun w x y z => ?_⟩
  have h3 := (abs_add_abs_le_max w.2 x.2 y.2 z.2).trans
    (max_le_max (add_le_add (h2 w x) (h2 y z)) (add_le_add (h2 w z) (h2 x y)))
  linarith [h1 w y, h1 x z]

/-- An integer moves the points of the lines by its absolute value. -/
theorem dist_smul_eq (p : Lines K) (n : Multiplicative ℤ) : dist p (n • p) = wordLength gens n := by
  rw [dist_eq p (n • p) rfl, wordLength_int, Nat.cast_natAbs, Int.cast_abs]
  change |p.2 - (n.toAdd + p.2)| = _
  rw [sub_add_cancel_right, abs_neg]

/-- The flow that goes up on the lines where the sign `ε` is `1` and down where it is `-1`. -/
def lineFlow (ε : K → ℤ) (hε : Continuous ε) : Flow ℝ (Lines K) where
  toFun t p := (p.1, p.2 + ε p.1 * t)
  cont' := by
    have h : Continuous fun q : ℝ × K × ℝ => (q.2.1, q.2.2 + (ε q.2.1 : ℝ) * q.1) := by fun_prop
    exact h
  map_add' s t p := Prod.ext rfl (by change p.2 + _ * (s + t) = p.2 + _ * t + _ * s; ring)
  map_zero' p := Prod.ext rfl (by change p.2 + _ * 0 = p.2; ring)

variable {ε : K → ℤ} {hε : Continuous ε}

/-- A permutation of the lines by an isometry of the indices. -/
def lineMap (σ : K ≃ᵢ K) : Lines K ≃ᵢ Lines K :=
  ⟨(σ.toEquiv.prodCongr (.refl ℝ) : K × ℝ ≃ K × ℝ),
    σ.isometry.prodMap (isometry_id (α := ℝ))⟩

/-- A permutation that exchanges lines with opposite flows reverses the flow. -/
theorem lineMap_lineFlow {σ : K ≃ᵢ K} (h : ∀ k, ε (σ k) = -ε k) (t : ℝ) (p : Lines K) :
    lineMap σ (lineFlow ε hε t p) = lineFlow ε hε (-t) (lineMap σ p) := Prod.ext rfl (by
  change p.2 + ε p.1 * t = p.2 + ε (σ p.1) * -t
  rw [h]
  push_cast
  ring)

/-- Two lines with opposite flows are two orbits. -/
theorem fst_eq_fst_iff (p q : Lines (Metric.sphere (0 : ℤ) 1)) :
    p.1 = q.1 ↔ ∃ t, lineFlow (↑) continuous_subtype_val t p = q := by
  refine ⟨fun h => ⟨(p.1 : ℤ) * (q.2 - p.2), Prod.ext h ?_⟩, fun ⟨t, ht⟩ => ht ▸ rfl⟩
  change p.2 + (p.1 : ℤ) * ((p.1 : ℤ) * (q.2 - p.2)) = q.2
  rcases sign_eq p.1 with h | h <;> rw [h] <;> push_cast <;> ring

/-- A line flows with unit speed. -/
theorem dist_lineFlow (h : ∀ k, ε k = 1 ∨ ε k = -1) (p : Lines K) (s t : ℝ) :
    dist (lineFlow ε hε s p) (lineFlow ε hε t p) = |s - t| := by
  rw [dist_eq (lineFlow ε hε s p) (lineFlow ε hε t p) rfl]
  change |p.2 + ε p.1 * s - (p.2 + ε p.1 * t)| = _
  rcases h p.1 with hp | hp <;> rw [hp] <;> push_cast
  · congr 1; ring
  · rw [← abs_neg]; congr 1; ring

theorem isQuasiIsometricEmbedding_lineFlow (h : ∀ k, ε k = 1 ∨ ε k = -1) (p : Lines K) :
    IsQuasiIsometricEmbedding fun t => lineFlow ε hε t p :=
  ⟨1, 0, le_rfl, le_rfl, fun s t => by simp [dist_lineFlow h, Real.dist_eq],
    fun s t => by simp [dist_lineFlow h, Real.dist_eq]⟩

/-- The two ends of a line, the first above where the sign `ε` is `1`. -/
noncomputable def lineEnds (ε : K → ℤ) (p : Lines K) :
    {x : GromovBoundary gens × GromovBoundary gens // x.1 ≠ x.2} :=
  ⟨(intEnd (decide (ε p.1 = 1)), intEnd (!decide (ε p.1 = 1))), fun h => by
    simpa using bijective_intEnd.injective h⟩

omit [MetricSpace K] in
theorem lineEnds_eq_iff (h : ∀ k, ε k = 1 ∨ ε k = -1) (p q : Lines K) :
    lineEnds ε p = lineEnds ε q ↔ ε p.1 = ε q.1 := by
  refine ⟨fun hpq => ?_, fun h => by rw [lineEnds, lineEnds]; simp only [h]⟩
  have h1 := bijective_intEnd.injective (congrArg (fun x => x.1.1) hpq)
  rw [decide_eq_decide] at h1
  have h2 := h p.1
  have h3 := h q.1
  omega

theorem isQuotientMap_lineEnds (hε : Continuous ε) (h1 : ∃ k, ε k = 1) (h2 : ∃ k, ε k = -1) :
    IsQuotientMap (lineEnds ε) := by
  have := discreteTopology_gromovBoundary
  have hc : Continuous (lineEnds ε) := by
    have hf : Continuous fun n : ℤ => lineEnds (fun k : ℤ => k) (n, 0) :=
      continuous_of_discreteTopology
    exact hf.comp (hε.comp (continuous_fst (X := K) (Y := ℝ)))
  refine ⟨isCoinducing_iff.2 fun s => ⟨fun _ => isOpen_discrete s, fun h => h.preimage hc⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨x, rfl⟩ := bijective_intEnd.surjective a
  obtain ⟨y, rfl⟩ := bijective_intEnd.surjective b
  obtain rfl : y = !x := Bool.eq_not_iff.2 fun h => hab (congrArg intEnd h.symm)
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  cases x
  · exact ⟨(l, 0), Subtype.ext (Prod.ext (by simp [lineEnds, hl]) (by simp [lineEnds, hl]))⟩
  · exact ⟨(k, 0), Subtype.ext (Prod.ext (by simp [lineEnds, hk]) (by simp [lineEnds, hk]))⟩

/-- A ray of the integers comes near to all numbers on the side of its end. -/
theorem exists_abs_sub_le {e : ℤ} (he : e = 1 ∨ e = -1) {r : GeodesicRay gens}
    (hr : Quot.mk _ r = intEnd (decide (e = 1))) {x : ℝ} (hx : 0 ≤ e * x) :
    ∃ n, |x - (r.1 n).toAdd| ≤ |(value r 0 : ℝ)| + 1 := by
  rw [mk_eq_intEnd] at hr
  have h1 := bijective_intEnd.injective hr
  rw [decide_eq_decide] at h1
  refine ⟨⌊e * x⌋₊, ?_⟩
  have h2 : value r ⌊e * x⌋₊ = value r 0 + e * ⌊e * x⌋₊ := by
    rw [value_eq]
    simp only [h1]
    rcases he with he | he <;> simp [he]
  have h3 : ((r.1 ⌊e * x⌋₊).toAdd : ℝ) = value r 0 + e * ⌊e * x⌋₊ := by exact_mod_cast h2
  have h4 := Nat.floor_le hx
  have h5 := (Nat.lt_floor_add_one (e * x)).le
  have h6 := abs_le.1 (le_refl |(value r 0 : ℝ)|)
  rw [h3, abs_le]
  rcases he with rfl | rfl <;> push_cast at * <;> constructor <;> linarith [h6.1, h6.2]

/-- A line goes along the rays to its first end. -/
theorem exists_dist_le_of_nonneg (h : ∀ k, ε k = 1 ∨ ε k = -1) (p : Lines K)
    (r : GeodesicRay gens) (hr : Quot.mk _ r = (lineEnds ε p).1.1) :
    ∃ D, ∀ t, 0 ≤ t → ∃ n, dist (lineFlow ε hε t p) (r.1 n • p) ≤ D := by
  refine ⟨_, fun t ht => (exists_abs_sub_le (h p.1) hr (x := ε p.1 * t) ?_).imp fun n hn =>
    (dist_eq (lineFlow ε hε t p) (r.1 n • p) rfl).trans_le (le_of_eq_of_le ?_ hn)⟩
  · rcases h p.1 with hp | hp <;> simpa [hp] using ht
  · change |p.2 + ε p.1 * t - ((r.1 n).toAdd + p.2)| = _
    congr 1
    ring

/-- A line comes along the rays to its second end. -/
theorem exists_dist_le_of_nonpos (h : ∀ k, ε k = 1 ∨ ε k = -1) (p : Lines K)
    (r : GeodesicRay gens) (hr : Quot.mk _ r = (lineEnds ε p).1.2) :
    ∃ D, ∀ t, t ≤ 0 → ∃ n, dist (lineFlow ε hε t p) (r.1 n • p) ≤ D := by
  have h' : ∀ k, -ε k = 1 ∨ -ε k = -1 := fun k => by have := h k; omega
  obtain ⟨D, hD⟩ := exists_dist_le_of_nonneg (ε := fun k => -ε k) (hε := hε.neg) h' p r
    (hr.trans (congrArg intEnd (by rcases h p.1 with hp | hp <;> simp [hp])))
  refine ⟨D, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := hD (-t) (neg_nonneg.2 ht)
  have e : lineFlow ε hε t p = lineFlow (fun k => -ε k) hε.neg (-t) p := Prod.ext rfl (by
    change p.2 + ε p.1 * t = p.2 + ((-ε p.1 : ℤ) : ℝ) * -t
    push_cast
    ring)
  exact ⟨n, e ▸ hn⟩

end FurtherNotions.IntegerLines

import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Three strands on either side of a triangle move

Three chords of the ball over the horizontal diameter, a slanted diameter and a vertical chord,
at three heights.  The vertical one is either straight or bent to the other side of the centre;
the two pictures are the two sides of a triangle move whose disc is the whole unit disc.
-/

open Set Topology OneCobordism

namespace KhovanovRozansky.TriangleModel

open FlatStrip

/-- The strand `k` in the plane, with the parameter `w` from `-1` to `1`; `b` bends the third
strand. -/
noncomputable def planePoint (b : Bool) (k : Fin 3) (w : ℝ) : ℝ × ℝ :=
  ![(w, 0), (3 * w / 5, 4 * w / 5),
    (5 / 13 - (if b then 10 / 13 else 0) * (1 - w ^ 2), 12 * w / 13)] k

/-- The six ends: `(k, true)` is the plus point, where the strand `k` ends. -/
noncomputable def ends : Fin 3 × Bool ↪ ℝ × ℝ where
  toFun i := planePoint false i.1 (if i.2 then 1 else -1)
  inj' := by
    rintro ⟨k, a⟩ ⟨k', a'⟩ h
    fin_cases k <;> fin_cases k' <;> cases a <;> cases a' <;>
      first | rfl | (norm_num [planePoint, Prod.ext_iff] at h)

/-- The orientations of the six ends. -/
def signs : Fin 3 × Bool → ℤˣ := fun i => if i.2 then 1 else -1

/-- The orientations of the six ends are balanced. -/
theorem signs_balanced : IsBalanced signs := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The strand that starts at a tail. -/
def strand (t : Tail (OrientedZeroManifold.std 0) (zeroManifold signs signs_balanced)) : Fin 3 :=
  t.elim (fun x => isEmptyElim x.1) fun y => y.1.1

/-- A tail is the minus point of its strand. -/
theorem eq_of_strand {t : Tail (OrientedZeroManifold.std 0) (zeroManifold signs signs_balanced)} :
    t = .inr ⟨(strand t, false), by simp [zeroManifold, signs]⟩ := by
  rcases t with x | ⟨⟨k, a⟩, ha⟩
  · exact isEmptyElim x.1
  · cases a
    · rfl
    · exact absurd ha (by simp [zeroManifold, signs])

/-- Three arcs, each to the other end of its strand. -/
def strandsObj : OneManifold (Fin 3 × Bool) signs signs_balanced where
  arc :=
    { toFun := fun t => .inr ⟨(strand t, true), by simp [zeroManifold, signs]⟩
      invFun := fun h => h.elim (fun x => isEmptyElim x.1) fun y =>
        .inr ⟨(y.1.1, false), by simp [zeroManifold, signs]⟩
      left_inv := fun t => by exact (eq_of_strand (t := t)).symm
      right_inv := by
        rintro (x | ⟨⟨k, a⟩, ha⟩)
        · exact isEmptyElim x.1
        · cases a
          · exact absurd ha (by simp [zeroManifold, signs])
          · rfl }
  circles := 0

/-- The parameter in `[-1, 1]` of the point `u` of an arc. -/
noncomputable def param (u : ℝ) : ℝ := 2 * u - 1

/-- The strand `k` in space, at the height `h k`. -/
noncomputable def spacePoint (b : Bool) (h : Fin 3 → ℝ) (k : Fin 3) (w : ℝ) : (ℝ × ℝ) × ℝ :=
  (planePoint b k w, h k * (1 - ((planePoint b k w).1 ^ 2 + (planePoint b k w).2 ^ 2)) / 4)

/-- A strand is continuously differentiable. -/
theorem contDiff_strand (b : Bool) (h : Fin 3 → ℝ) (k : Fin 3) :
    ContDiff ℝ 1 fun u => spacePoint b h k (param u) := by
  fin_cases k <;> simp only [spacePoint, planePoint, param, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- A strand has a velocity that never vanishes. -/
theorem deriv_strand_ne (b : Bool) (h : Fin 3 → ℝ) (k : Fin 3) (u : ℝ) :
    deriv (fun u => spacePoint b h k (param u)) u ≠ 0 := by
  intro h0
  have hp : HasDerivAt param 2 u :=
    (((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const 1).congr_deriv (mul_one _)
  have hd := ((contDiff_strand b h k).differentiable one_ne_zero u).hasDerivAt
  rw [h0] at hd
  fin_cases k
  · have e := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u hd
    rw [map_zero] at e
    exact absurd (hp.unique (show HasDerivAt param 0 u from e)) (by norm_num)
  · have e := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u hd
    rw [map_zero] at e
    exact absurd (((hp.const_mul (3 : ℝ)).div_const 5).unique
      (show HasDerivAt (fun u => 3 * param u / 5) 0 u from e)) (by norm_num)
  · have e := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u hd
    rw [map_zero] at e
    exact absurd (((hp.const_mul (12 : ℝ)).div_const 13).unique
      (show HasDerivAt (fun u => 12 * param u / 13) 0 u from e)) (by norm_num)

/-- A strand lies in the open disc except at its ends. -/
theorem sq_planePoint_lt (b : Bool) (k : Fin 3) {w : ℝ} (hw : w ^ 2 < 1) :
    (planePoint b k w).1 ^ 2 + (planePoint b k w).2 ^ 2 < 1 := by
  have hs : 0 < 1 - w ^ 2 := sub_pos.2 hw
  fin_cases k <;> cases b <;> simp [planePoint] <;>
    first
    | (rw [abs_lt]; constructor <;> nlinarith)
    | nlinarith [mul_pos hs hs, mul_nonneg hs.le (sq_nonneg w)]

/-- The parameter at which the bent or straight third strand meets the slanted one. -/
noncomputable def root (b : Bool) : ℝ := if b then (9 - Real.sqrt 281) / 20 else 5 / 9

/-- Bounds for that parameter. -/
theorem root_bounds : -1 / 2 < root true ∧ root true < -1 / 4 ∧
    10 * root true ^ 2 - 9 * root true - 5 = 0 := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 281 by norm_num)
  have h2 := Real.sqrt_nonneg (281 : ℝ)
  simp only [root, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The parameter on the strand `k` of its crossing with the strand `l`. -/
noncomputable def crossParam (b : Bool) (k l : Fin 3) : ℝ :=
  ![![0, 0, 5 / 13 - if b then 10 / 13 else 0], ![0, 0, 15 * root b / 13], ![0, root b, 0]] k l

/-- The crossings lie strictly inside the disc. -/
theorem sq_crossParam_lt (b : Bool) (k l : Fin 3) : crossParam b k l ^ 2 < 1 := by
  obtain ⟨h1, h2, -⟩ := root_bounds
  fin_cases k <;> fin_cases l <;> cases b <;> simp [crossParam] <;>
    first | (norm_num [root]; done) | (rw [abs_lt]; constructor <;> linarith)

/-- Two strands lie over one another exactly at their crossing. -/
theorem planePoint_eq_iff (b : Bool) {k l : Fin 3} (hkl : k ≠ l) {w v : ℝ} (hw : w ^ 2 ≤ 1)
    (hv : v ^ 2 ≤ 1) :
    planePoint b k w = planePoint b l v ↔ w = crossParam b k l ∧ v = crossParam b l k := by
  obtain ⟨h1, h2, h3⟩ := root_bounds
  have key : ∀ w v : ℝ, v ^ 2 ≤ 1 →
      (planePoint b 1 w = planePoint b 2 v ↔ w = 15 * root b / 13 ∧ v = root b) := by
    intro w v hv
    cases b
    · simp [planePoint, Prod.ext_iff, root]
      constructor <;> rintro ⟨e1, e2⟩ <;> constructor <;> linarith
    · simp [planePoint, Prod.ext_iff]
      constructor
      · rintro ⟨e1, e2⟩
        have hq : (v - root true) * (10 * (v + root true) - 9) = 0 := by nlinarith
        rcases mul_eq_zero.1 hq with e | e
        · constructor <;> linarith
        · nlinarith
      · rintro ⟨rfl, rfl⟩
        constructor <;> linarith
  fin_cases k <;> fin_cases l
  all_goals first | exact absurd rfl hkl | skip
  · simp [planePoint, crossParam, Prod.ext_iff]
    constructor <;> rintro ⟨e1, e2⟩ <;> constructor <;> linarith
  · simp [planePoint, crossParam, Prod.ext_iff]
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨?_, by linarith⟩
      rw [show v = 0 by linarith] at e1
      simpa using e1
    · rintro ⟨rfl, rfl⟩
      simp
  · simp [planePoint, crossParam, Prod.ext_iff]
    constructor <;> rintro ⟨e1, e2⟩ <;> constructor <;> linarith
  · simpa [crossParam] using key w v hv
  · simp [planePoint, crossParam, Prod.ext_iff]
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨by linarith, ?_⟩
      rw [show w = 0 by linarith] at e1
      simpa using e1.symm
    · rintro ⟨rfl, rfl⟩
      simp
  · have := key v w hw
    rw [eq_comm, and_comm]
    simpa [crossParam] using this

/-- A strand does not cross itself. -/
theorem planePoint_injective (b : Bool) (k : Fin 3) : Function.Injective (planePoint b k) := by
  intro w v h
  fin_cases k <;> simp [planePoint, Prod.ext_iff] at h
  all_goals linarith

/-- The two ends of a strand do not depend on the bend. -/
theorem planePoint_end (b : Bool) (k : Fin 3) {w : ℝ} (hw : w ^ 2 = 1) :
    planePoint b k w = planePoint false k w := by
  fin_cases k <;> simp [planePoint, hw]

/-- Heights for the three strands: distinct and between `0` and `2`. -/
def IsHeights (h : Fin 3 → ℝ) : Prop := Function.Injective h ∧ ∀ k, 0 ≤ h k ∧ h k ≤ 2

/-- The parameter of a point of an arc lies in `[-1, 1]`. -/
theorem sq_param_le (u : unitInterval) : param u ^ 2 ≤ 1 := by
  simp only [param]
  nlinarith [u.2.1, u.2.2]

/-- The three strands as a tangle. -/
noncomputable def strands (b : Bool) (h : Fin 3 → ℝ) (hh : IsHeights h) :
    BallTangle ends signs signs_balanced where
  onCircle i := by
    rcases i with ⟨k, a⟩
    fin_cases k <;> cases a <;> norm_num [ends, planePoint]
  N := strandsObj
  emb := arcMap strandsObj (fun t u => spacePoint b h (strand t) (param u)) 0
  isEmbedding := isEmbedding_arcMap strandsObj rfl _ _
    (fun t => (contDiff_strand b h (strand t)).continuous.comp continuous_subtype_val) (by
      intro t t' u u' e
      have e1 : planePoint b (strand t) (param u) = planePoint b (strand t') (param u') :=
        congrArg Prod.fst e
      by_cases ht : strand t = strand t'
      · rw [ht] at e1
        refine ⟨?_, Subtype.ext (by
          have := planePoint_injective _ _ e1
          simp only [param] at this
          linarith)⟩
        rw [eq_of_strand (t := t), eq_of_strand (t := t')]
        simp only [ht]
      · exfalso
        obtain ⟨hw, -⟩ := (planePoint_eq_iff b ht (sq_param_le u) (sq_param_le u')).1 e1
        have e2 : h (strand t) * (1 - ((planePoint b (strand t) (param u)).1 ^ 2 +
            (planePoint b (strand t) (param u)).2 ^ 2)) / 4 =
            h (strand t') * (1 - ((planePoint b (strand t') (param u')).1 ^ 2 +
            (planePoint b (strand t') (param u')).2 ^ 2)) / 4 := congrArg Prod.snd e
        have hlt := sq_planePoint_lt b (strand t) (w := param u)
          (hw ▸ sq_crossParam_lt b (strand t) (strand t'))
        rw [← e1] at e2
        exact ht (hh.1 (mul_right_cancel₀ (sub_pos.2 hlt).ne' (by linarith))))
  boundary i := by
    rcases i with ⟨k, a⟩
    cases a
    · refine (congrArg _ (boundary_inr_of_not_isPlus strandsObj
        (y := ((k, false) : Fin 3 × Bool)) (by simp [zeroManifold, signs]))).trans ?_
      rw [arcMap_inl]
      refine Prod.ext ((planePoint_end b _ (by norm_num [param])).trans ?_) ?_
      swap
      · show h _ * (1 - ((planePoint b _ _).1 ^ 2 + (planePoint b _ _).2 ^ 2)) / 4 = 0
        rw [planePoint_end b _ (by norm_num [param])]
        fin_cases k <;> norm_num [planePoint, param, strand, strandsObj]
      show planePoint false k (param 0) = planePoint false k (-1)
      norm_num [param]
    · refine (congrArg _ (boundary_inr_of_isPlus strandsObj
        (y := ((k, true) : Fin 3 × Bool)) (by simp [zeroManifold, signs]))).trans ?_
      rw [arcMap_inl]
      refine Prod.ext ((planePoint_end b _ (by norm_num [param])).trans ?_) ?_
      swap
      · show h _ * (1 - ((planePoint b _ _).1 ^ 2 + (planePoint b _ _).2 ^ 2)) / 4 = 0
        rw [planePoint_end b _ (by norm_num [param])]
        fin_cases k <;> norm_num [planePoint, param, strand, strandsObj]
      show planePoint false k (param 1) = planePoint false k 1
      norm_num [param]
  interior x hx := by
    obtain ⟨t, u, rfl, h0, h1⟩ := exists_of_notMem_range_boundary strandsObj rfl hx
    rw [arcMap_inl]
    have hw : param u ^ 2 < 1 := by simp only [param]; nlinarith
    have hlt := sq_planePoint_lt b (strand t) hw
    obtain ⟨hk0, hk2⟩ := hh.2 (strand t)
    simp only [spacePoint]
    generalize hr : (planePoint b (strand t) (param u)).1 ^ 2 +
      (planePoint b (strand t) (param u)).2 ^ 2 = r at hlt ⊢
    have hr0 : 0 ≤ r := hr ▸ by positivity
    have hsq : h (strand t) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (1 - r)),
      mul_pos (sub_pos.2 hlt) (show (0 : ℝ) < 1 + r by linarith)]
  regular := ⟨fun t => ⟨fun u => spacePoint b h (strand t) (param u), contDiff_strand b h _,
    deriv_strand_ne b h _, fun _ => rfl⟩, fun j => j.elim0⟩

/-- The closed unit disc of the plane. -/
def unitDisc : Set (ℝ × ℝ) := Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹' Metric.closedBall 0 1

/-- The points of the closed unit disc, and those of its rim. -/
theorem mem_unitDisc (x : ℝ × ℝ) : (x ∈ unitDisc ↔ x.1 ^ 2 + x.2 ^ 2 ≤ 1) ∧
    (x ∈ frontier unitDisc ↔ x.1 ^ 2 + x.2 ^ 2 = 1) := by
  have hn : ‖(⟨x.1, x.2⟩ : ℂ)‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  rw [unitDisc, ← Homeomorph.preimage_frontier, frontier_closedBall _ one_ne_zero, mem_preimage,
    mem_preimage, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  show (‖(⟨x.1, x.2⟩ : ℂ)‖ ≤ 1 ↔ _) ∧ (‖(⟨x.1, x.2⟩ : ℂ)‖ = 1 ↔ _)
  rw [← hn]
  exact ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm,
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm⟩

/-- The straight strands have a crossing at the centre, and the bent ones too. -/
theorem exists_doublePoint (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) :
    ∃ y y' : strandsObj.space, y ≠ y' ∧ ((strands b h hh).emb y).1 = (0, 0) ∧
      ((strands b h hh).emb y').1 = (0, 0) := by
  refine ⟨.inl ⟨.inr ⟨(0, false), by simp [zeroManifold, signs]⟩, ⟨1 / 2, by norm_num⟩⟩,
    .inl ⟨.inr ⟨(1, false), by simp [zeroManifold, signs]⟩, ⟨1 / 2, by norm_num⟩⟩,
    fun e => zero_ne_one (congrArg (fun y : strandsObj.space =>
      Sum.elim (fun z => strand z.1) (fun _ => (0 : Fin 3)) y) e), ?_, ?_⟩
  · show planePoint b 0 (param (1 / 2)) = (0, 0)
    norm_num [planePoint, param]
  · show planePoint b 1 (param (1 / 2)) = (0, 0)
    norm_num [planePoint, param]

/-- The point with parameter `u` of the strand `k`. -/
def arcPoint (k : Fin 3) (u : unitInterval) : strandsObj.space :=
  .inl ⟨.inr ⟨(k, false), by simp [zeroManifold, signs]⟩, u⟩

/-- Three disjoint arcs that together are all three strands, and that meet the rim of the disc
only at their ends, are the three strands in some order, each run through from end to end. -/
theorem exists_labelling (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h)
    (γ : Fin 3 → unitInterval → strandsObj.space) (hemb : ∀ k, IsEmbedding (γ k))
    (hdisj : Pairwise fun k l => Disjoint (range (γ k)) (range (γ l)))
    (hrim' : ∀ k, ∀ u ∈ ({0, 1} : Set unitInterval), ((strands b h hh).emb (γ k u)).1.1 ^ 2 +
      ((strands b h hh).emb (γ k u)).1.2 ^ 2 = 1) :
    ∃ (σ : Fin 3 ≃ Fin 3) (g : Fin 3 → unitInterval → unitInterval),
      ∀ k, Continuous (g k) ∧ Function.Bijective (g k) ∧
        (g k 0 = 0 ∨ g k 0 = 1) ∧ ∀ u, γ k u = arcPoint (σ k) (g k u) := by
  let S : strandsObj.space → Fin 3 := Sum.elim (fun y => strand y.1) fun _ => 0
  let G : strandsObj.space → unitInterval := Sum.elim (fun y => y.2) fun _ => 0
  have hS : Continuous S := Continuous.sumElim
    (continuous_sigma fun t => (continuous_const : Continuous fun _ : unitInterval => strand t))
    continuous_const
  have hG : Continuous G :=
    Continuous.sumElim (continuous_sigma fun _ => continuous_id) continuous_const
  have hform : ∀ y, y = arcPoint (S y) (G y) := by
    rintro (⟨t, u⟩ | ⟨j, -⟩)
    · conv_lhs => rw [eq_of_strand (t := t)]
      rfl
    · exact j.elim0
  have hend : ∀ k u, (u = 0 ∨ u = 1) → G (γ k u) = 0 ∨ G (γ k u) = 1 := by
    intro k u hu
    by_contra hne
    have h1 := hrim' k u (by simpa using hu)
    rw [hform (γ k u)] at h1
    have hw : param (G (γ k u)) ^ 2 < 1 := by
      obtain ⟨h0, h1'⟩ := not_or.1 hne
      have a0 : (0 : ℝ) < G (γ k u) :=
        lt_of_le_of_ne (G (γ k u)).2.1 fun e => h0 (Subtype.ext e.symm)
      have a1 : (G (γ k u) : ℝ) < 1 :=
        lt_of_le_of_ne (G (γ k u)).2.2 fun e => h1' (Subtype.ext e)
      simp only [param]
      nlinarith
    exact (sq_planePoint_lt b (S (γ k u)) hw).ne h1
  have hconst : ∀ k u, S (γ k u) = S (γ k 0) := fun k u =>
    isPreconnected_univ.constant (hS.comp (hemb k).continuous).continuousOn (mem_univ u)
      (mem_univ 0)
  have hinj : ∀ k, Function.Injective fun u => G (γ k u) := fun k u v e => by
    refine (hemb k).injective ?_
    rw [hform (γ k u), hform (γ k v), hconst k u, hconst k v,
      show G (γ k u) = G (γ k v) from e]
  have hsurj : ∀ k, Function.Surjective fun u => G (γ k u) := by
    intro k z
    have hne : G (γ k 0) ≠ G (γ k 1) := fun e => zero_ne_one (hinj k e)
    have hc : Continuous fun u => G (γ k u) := hG.comp (hemb k).continuous
    rcases hend k 0 (Or.inl rfl) with e0 | e0 <;> rcases hend k 1 (Or.inr rfl) with e1 | e1
    · exact absurd (e0.trans e1.symm) hne
    · obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : unitInterval))
        (mem_univ 1) hc.continuousOn (show z ∈ Icc (G (γ k 0)) (G (γ k 1)) by
          rw [e0, e1]; exact ⟨z.2.1, z.2.2⟩)
      exact ⟨u, hu⟩
    · obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 : unitInterval))
        (mem_univ 0) hc.continuousOn (show z ∈ Icc (G (γ k 1)) (G (γ k 0)) by
          rw [e0, e1]; exact ⟨z.2.1, z.2.2⟩)
      exact ⟨u, hu⟩
    · exact absurd (e0.trans e1.symm) hne
  have hσ : Function.Injective fun k => S (γ k 0) := by
    intro k l e
    by_contra hkl
    obtain ⟨u, hu⟩ := hsurj k (G (γ l 0))
    refine Set.disjoint_left.1 (hdisj hkl) ⟨u, rfl⟩ ⟨0, ?_⟩
    rw [hform (γ k u), hform (γ l 0), hconst k u, show S (γ k 0) = S (γ l 0) from e,
      show G (γ k u) = G (γ l 0) from hu]
  refine ⟨Equiv.ofBijective _ ⟨hσ, Finite.injective_iff_surjective.1 hσ⟩, fun k u => G (γ k u),
    fun k => ⟨hG.comp (hemb k).continuous, ⟨hinj k, hsurj k⟩, hend k 0 (Or.inl rfl), fun u => ?_⟩⟩
  show γ k u = arcPoint (S (γ k 0)) (G (γ k u))
  rw [← hconst k u]
  exact hform _

/-- Equal points lie on the same strand. -/
theorem eq_of_arcPoint_eq {k l : Fin 3} {u v : unitInterval} (e : arcPoint k u = arcPoint l v) :
    k = l := by
  have e' := congrArg (fun x : strandsObj.space =>
    Sum.elim (fun y => strand y.1) (fun _ => (0 : Fin 3)) x) e
  exact e'

/-- The strands are disjoint arcs that lie over the rim of the unit disc exactly at their ends. -/
theorem hasArcs_strands (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) :
    (∀ k, IsEmbedding (arcPoint k)) ∧
      Pairwise (fun k l => Disjoint (range (arcPoint k)) (range (arcPoint l))) ∧
      (⋃ k, range (arcPoint k)) = {y | ((strands b h hh).emb y).1 ∈ unitDisc} ∧
      ∀ k u, ((strands b h hh).emb (arcPoint k u)).1 ∈ frontier unitDisc ↔ u = 0 ∨ u = 1 := by
  have hle : ∀ k, ∀ u : unitInterval,
      (planePoint b k (param u)).1 ^ 2 + (planePoint b k (param u)).2 ^ 2 ≤ 1 ∧
        ((planePoint b k (param u)).1 ^ 2 + (planePoint b k (param u)).2 ^ 2 = 1 ↔
          u = 0 ∨ u = 1) := by
    intro k u
    rcases (sq_param_le u).lt_or_eq with hw | hw
    · have hlt := sq_planePoint_lt b k hw
      refine ⟨hlt.le, iff_of_false hlt.ne ?_⟩
      rintro (rfl | rfl) <;> norm_num [param] at hw
    · have hu : (u : ℝ) * ((u : ℝ) - 1) = 0 := by
        simp only [param] at hw
        linarith
      rw [planePoint_end b k hw]
      have h1 : (planePoint false k (param u)).1 ^ 2 +
          (planePoint false k (param u)).2 ^ 2 = 1 := by
        fin_cases k <;> simp [planePoint] <;> first | exact sq_eq_one_iff.1 hw | nlinarith
      refine ⟨h1.le, iff_of_true h1 ?_⟩
      rcases mul_eq_zero.1 hu with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext (sub_eq_zero.1 e))
  refine ⟨fun k => IsEmbedding.inl.comp IsEmbedding.sigmaMk, fun k l hkl => ?_, ?_, fun k u => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, e⟩
    exact hkl (eq_of_arcPoint_eq e).symm
  · ext y
    refine ⟨fun hy => ?_, fun _ => mem_iUnion.2 ?_⟩
    · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hy
      exact (mem_unitDisc _).1.2 (hle k u).1
    · rcases y with ⟨t, u⟩ | ⟨j, -⟩
      · exact ⟨strand t, u, by conv_rhs => rw [eq_of_strand (t := t)]
                               rfl⟩
      · exact j.elim0
  · rw [(mem_unitDisc _).2]
    exact (hle k u).2

/-- A parameter in the unit interval of the crossing of two strands. -/
theorem exists_param_eq (b : Bool) (k l : Fin 3) :
    ∃ u : unitInterval, param u = crossParam b k l := by
  have hs := sq_crossParam_lt b k l
  refine ⟨⟨(crossParam b k l + 1) / 2, by nlinarith, by nlinarith⟩, ?_⟩
  simp only [param]
  ring

/-- No strand crosses itself. -/
theorem injective_fst_strands (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) (k : Fin 3) :
    Function.Injective fun u => ((strands b h hh).emb (arcPoint k u)).1 := fun u v e => by
  have e' : param u = param v := planePoint_injective b k e
  simp only [param] at e'
  exact Subtype.ext (by linarith)

/-- Two strands lie over one another exactly at one pair of parameters. -/
theorem fst_strands_eq_iff (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) {k l : Fin 3}
    (hkl : k ≠ l) (u v : unitInterval) :
    ((strands b h hh).emb (arcPoint k u)).1 = ((strands b h hh).emb (arcPoint l v)).1 ↔
      param u = crossParam b k l ∧ param v = crossParam b l k :=
  planePoint_eq_iff b hkl (sq_param_le u) (sq_param_le v)

/-- Two strands cross once. -/
theorem existsUnique_crossing (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) {k l : Fin 3}
    (hkl : k ≠ l) :
    ∃! x, x ∈ range (fun u => ((strands b h hh).emb (arcPoint k u)).1) ∧
      x ∈ range (fun u => ((strands b h hh).emb (arcPoint l u)).1) := by
  obtain ⟨u, hu⟩ := exists_param_eq b k l
  obtain ⟨v, hv⟩ := exists_param_eq b l k
  refine ⟨_, ⟨⟨u, rfl⟩, v, ((fst_strands_eq_iff b hh hkl u v).2 ⟨hu, hv⟩).symm⟩, ?_⟩
  rintro x ⟨⟨u', rfl⟩, v', e⟩
  show planePoint b k (param u') = planePoint b k (param u)
  rw [((fst_strands_eq_iff b hh hkl u' v').1 e.symm).1, hu]

/-- The strands have exactly three double points. -/
theorem ncard_doublePoints_strands (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) :
    ({x | ∃ y y', y ≠ y' ∧ ((strands b h hh).emb y).1 = x ∧ ((strands b h hh).emb y').1 = x} ∩
      unitDisc).ncard = 3 := by
  obtain ⟨h1, h2, -⟩ := root_bounds
  refine ncard_eq_three.2 ⟨planePoint b 0 (crossParam b 0 1), planePoint b 0 (crossParam b 0 2),
    planePoint b 1 (crossParam b 1 2), ?_, ?_, ?_, ?_⟩
  · intro e
    have e1 : crossParam b 0 1 = crossParam b 0 2 := congrArg Prod.fst e
    cases b <;> simp [crossParam, Matrix.cons_val] at e1 <;> norm_num at e1
  · cases b <;> simp [planePoint, crossParam, root] at h1 h2 ⊢ <;> intro e <;> linarith
  · cases b <;> simp [planePoint, crossParam, root] at h1 h2 ⊢ <;> intro e <;> linarith
  · have hform : ∀ y : strandsObj.space, ∃ k u, y = arcPoint k u := by
      rintro (⟨t, u⟩ | ⟨j, -⟩)
      · exact ⟨strand t, u, by conv_lhs => rw [eq_of_strand (t := t)]
                               rfl⟩
      · exact j.elim0
    ext x
    constructor
    · rintro ⟨⟨y, y', hne, hy, hy'⟩, -⟩
      obtain ⟨k, u, rfl⟩ := hform y
      obtain ⟨l, v, rfl⟩ := hform y'
      have hkl : k ≠ l := by
        rintro rfl
        exact hne (congrArg (arcPoint k) (injective_fst_strands b hh k (hy.trans hy'.symm)))
      obtain ⟨eu, ev⟩ := (fst_strands_eq_iff b hh hkl u v).1 (hy.trans hy'.symm)
      have hx : x = planePoint b k (crossParam b k l) := by
        rw [← eu]
        exact hy.symm
      have hx' : x = planePoint b l (crossParam b l k) := by
        rw [← ev]
        exact hy'.symm
      clear hy hy' hne eu ev u v
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hkl
        | exact Or.inl hx | exact Or.inr (Or.inl hx) | exact Or.inr (Or.inr hx)
        | exact Or.inl hx' | exact Or.inr (Or.inl hx') | exact Or.inr (Or.inr hx')
    · intro hx
      have mem : ∀ k l, k ≠ l → planePoint b k (crossParam b k l) ∈
          {x | ∃ y y', y ≠ y' ∧ ((strands b h hh).emb y).1 = x ∧
            ((strands b h hh).emb y').1 = x} ∩ unitDisc := by
        intro k l hkl
        obtain ⟨u, hu⟩ := exists_param_eq b k l
        obtain ⟨v, hv⟩ := exists_param_eq b l k
        rw [← hu]
        exact ⟨⟨arcPoint k u, arcPoint l v, fun e => hkl (eq_of_arcPoint_eq e), rfl,
          ((fst_strands_eq_iff b hh hkl u v).2 ⟨hu, hv⟩).symm⟩,
          (hasArcs_strands b hh).2.2.1.le (mem_iUnion.2 ⟨k, u, rfl⟩)⟩
      rcases hx with rfl | rfl | rfl
      exacts [mem 0 1 (by decide), mem 0 2 (by decide), mem 1 2 (by decide)]

/-- At its crossing with another strand the strand with the greater height is the upper one. -/
theorem snd_strands_lt_iff (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) {k l : Fin 3}
    (hkl : k ≠ l) {u v : unitInterval}
    (e : ((strands b h hh).emb (arcPoint k u)).1 = ((strands b h hh).emb (arcPoint l v)).1) :
    ((strands b h hh).emb (arcPoint l v)).2 < ((strands b h hh).emb (arcPoint k u)).2 ↔
      h l < h k := by
  obtain ⟨eu, -⟩ := (fst_strands_eq_iff b hh hkl u v).1 e
  have hlt := sq_planePoint_lt b k (w := param u) (eu ▸ sq_crossParam_lt b k l)
  have e' : planePoint b k (param u) = planePoint b l (param v) := e
  show h l * (1 - ((planePoint b l (param v)).1 ^ 2 + (planePoint b l (param v)).2 ^ 2)) / 4 <
    h k * (1 - ((planePoint b k (param u)).1 ^ 2 + (planePoint b k (param u)).2 ^ 2)) / 4 ↔ _
  rw [← e', div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)]
  exact mul_lt_mul_iff_left₀ (sub_pos.2 hlt)

/-- Bending the third strand keeps the ends of the strands. -/
theorem emb_strands_end {h h' : Fin 3 → ℝ} (hh : IsHeights h) (hh' : IsHeights h') (k : Fin 3)
    {u : unitInterval} (hu : u = 0 ∨ u = 1) :
    (strands false h hh).emb (arcPoint k u) = (strands true h' hh').emb (arcPoint k u) := by
  have hw : param u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num [param]
  have h1 : (planePoint false k (param u)).1 ^ 2 + (planePoint false k (param u)).2 ^ 2 = 1 :=
    (mem_unitDisc _).2.1 (((hasArcs_strands false hh).2.2.2 k u).2 hu)
  refine Prod.ext (planePoint_end true k hw).symm ?_
  show h k * (1 - ((planePoint false k (param u)).1 ^ 2 + (planePoint false k (param u)).2 ^ 2))
    / 4 = h' k * (1 - ((planePoint true k (param u)).1 ^ 2 +
      (planePoint true k (param u)).2 ^ 2)) / 4
  rw [planePoint_end true k hw, h1]
  ring

/-- Bending the third strand turns round the order in which a strand meets the other two. -/
theorem order_strands {h h' : Fin 3 → ℝ} (hh : IsHeights h) (hh' : IsHeights h') {k l m : Fin 3}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) {u v u' v' : unitInterval}
    (hu : ((strands false h hh).emb (arcPoint k u)).1 ∈
      range fun x => ((strands false h hh).emb (arcPoint l x)).1)
    (hv : ((strands false h hh).emb (arcPoint k v)).1 ∈
      range fun x => ((strands false h hh).emb (arcPoint m x)).1)
    (hu' : ((strands true h' hh').emb (arcPoint k u')).1 ∈
      range fun x => ((strands true h' hh').emb (arcPoint l x)).1)
    (hv' : ((strands true h' hh').emb (arcPoint k v')).1 ∈
      range fun x => ((strands true h' hh').emb (arcPoint m x)).1) :
    u < v ↔ v' < u' := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨c, hc⟩ := hv
  obtain ⟨a', ha'⟩ := hu'
  obtain ⟨c', hc'⟩ := hv'
  have e1 := ((fst_strands_eq_iff false hh hkl u a).1 ha.symm).1
  have e2 := ((fst_strands_eq_iff false hh hkm v c).1 hc.symm).1
  have e3 := ((fst_strands_eq_iff true hh' hkl u' a').1 ha'.symm).1
  have e4 := ((fst_strands_eq_iff true hh' hkm v' c').1 hc'.symm).1
  have key : ∀ x y : unitInterval, x < y ↔ param x < param y := fun x y => by
    show (x : ℝ) < y ↔ _
    simp only [param]
    constructor <;> intro e <;> linarith
  rw [key, key, e1, e2, e3, e4]
  obtain ⟨h1, h2, -⟩ := root_bounds
  simp only [root, ↓reduceIte] at h1 h2
  clear ha hc ha' hc' e1 e2 e3 e4
  fin_cases k <;> fin_cases l <;> fin_cases m <;> first
    | exact absurd rfl hkl | exact absurd rfl hkm | exact absurd rfl hlm
    | (simp [crossParam, root] at h1 h2 ⊢
       first | linarith | (constructor <;> intro <;> linarith))

/-- Arcs over the unit disc with the same ends, of the straight and of the bent strands, are the
same strands. -/
theorem exists_labelling_pair {h h' : Fin 3 → ℝ} (hh : IsHeights h) (hh' : IsHeights h')
    {γ γ' : Fin 3 → unitInterval → strandsObj.space} (hemb : ∀ k, IsEmbedding (γ k))
    (hdisj : Pairwise fun k l => Disjoint (range (γ k)) (range (γ l)))
    (hrim : ∀ k u, ((strands false h hh).emb (γ k u)).1 ∈ frontier unitDisc ↔ u = 0 ∨ u = 1)
    (hemb' : ∀ k, IsEmbedding (γ' k))
    (hdisj' : Pairwise fun k l => Disjoint (range (γ' k)) (range (γ' l)))
    (hrim' : ∀ k u, ((strands true h' hh').emb (γ' k u)).1 ∈ frontier unitDisc ↔ u = 0 ∨ u = 1)
    (hends : ∀ k, (strands false h hh).emb (γ k 0) = (strands true h' hh').emb (γ' k 0)) :
    ∃ (σ : Fin 3 ≃ Fin 3) (g g' : Fin 3 → unitInterval → unitInterval),
      (∀ k, Function.Surjective (g k) ∧ ∀ u, γ k u = arcPoint (σ k) (g k u)) ∧
        ∀ k, Function.Surjective (g' k) ∧ ∀ u, γ' k u = arcPoint (σ k) (g' k u) := by
  obtain ⟨σ, g, hg⟩ := exists_labelling false hh γ hemb hdisj
    fun k u hu => (mem_unitDisc _).2.1 ((hrim k u).2 hu)
  obtain ⟨σ', g', hg'⟩ := exists_labelling true hh' γ' hemb' hdisj'
    fun k u hu => (mem_unitDisc _).2.1 ((hrim' k u).2 hu)
  have hσ : σ = σ' := by
    refine Equiv.ext fun k => ?_
    have e := congrArg Prod.fst (hends k)
    rw [(hg k).2.2.2 0, (hg' k).2.2.2 0] at e
    have key : ∀ (k : Fin 3) (u : unitInterval), (u = 0 ∨ u = 1) → ∀ b,
        planePoint b k (param u) = ends (k, decide ((u : ℝ) = 1)) := by
      intro k u hu b
      rw [planePoint_end b k (by rcases hu with rfl | rfl <;> norm_num [param])]
      show planePoint false k (param u) =
        planePoint false k (if decide ((u : ℝ) = 1) then 1 else -1)
      rcases hu with rfl | rfl <;> norm_num [param]
    have e' : planePoint false (σ k) (param (g k 0)) =
      planePoint true (σ' k) (param (g' k 0)) := e
    rw [key _ _ (hg k).2.2.1, key _ _ (hg' k).2.2.1] at e'
    exact congrArg Prod.fst (ends.injective e')
  exact ⟨σ, g, g', fun k => ⟨(hg k).2.1.2, (hg k).2.2.2⟩,
    fun k => ⟨(hg' k).2.1.2, hσ ▸ (hg' k).2.2.2⟩⟩

/-- If of two strands one passes over the other, it has the greater height. -/
theorem lt_of_over (b : Bool) {h : Fin 3 → ℝ} (hh : IsHeights h) {σ : Fin 3 ≃ Fin 3}
    {γ : Fin 3 → unitInterval → strandsObj.space} {g : Fin 3 → unitInterval → unitInterval}
    (hg : ∀ k, Function.Surjective (g k) ∧ ∀ u, γ k u = arcPoint (σ k) (g k u)) {k l : Fin 3}
    (hkl : k ≠ l)
    (hov : ∀ u v, ((strands b h hh).emb (γ k u)).1 = ((strands b h hh).emb (γ l v)).1 →
      ((strands b h hh).emb (γ l v)).2 < ((strands b h hh).emb (γ k u)).2) :
    h (σ l) < h (σ k) := by
  obtain ⟨w, hw⟩ := exists_param_eq b (σ k) (σ l)
  obtain ⟨z, hz⟩ := exists_param_eq b (σ l) (σ k)
  obtain ⟨u, rfl⟩ := (hg k).1 w
  obtain ⟨v, rfl⟩ := (hg l).1 z
  have e := (fst_strands_eq_iff b hh (σ.injective.ne hkl) (g k u) (g l v)).2 ⟨hw, hz⟩
  have := hov u v (by rw [(hg k).2, (hg l).2]; exact e)
  rw [(hg k).2, (hg l).2] at this
  exact (snd_strands_lt_iff b hh (σ.injective.ne hkl) e).1 this

end KhovanovRozansky.TriangleModel

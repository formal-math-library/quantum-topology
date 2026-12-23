/-
The plane without finitely many points, cut along the upward rays at them.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The slit plane

The plane without finitely many points of distinct abscissas, cut along the upward rays at these
points, is simply connected.  So a path between two points off the rays gives an element of the
fundamental group at a point below all of them, which is read off from the crossings with the rays:
each gives the loop crossing that ray, and these loops generate the group.

## Main definitions and results

* `GoldmanTuraev.Rays`: the points, called feet, and a base point below them.
* `GoldmanTuraev.Rays.hol`: the element of a piece of a curve, closed up below the rays.
* `GoldmanTuraev.Rays.toPi`: the homomorphism of the free group, a letter going to the loop
  crossing its ray.
* `GoldmanTuraev.Rays.hol_eq_toPi`: a piece of a curve has the word of its crossings.
* `GoldmanTuraev.Rays.toPi_surjective`: these loops generate.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace GoldmanTuraev

/-- Points of the plane of increasing abscissas, and a base point below them. -/
structure Rays (n : ℕ) where
  /-- The feet of the rays. -/
  foot : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- The base point. -/
  base : EuclideanSpace ℝ (Fin 2)
  strictMono : StrictMono fun i => foot i 0
  below : ∀ i, base 1 < foot i 1

namespace Rays

variable {n : ℕ} (R : Rays n)

/-- The plane without the feet. -/
def space : Set (EuclideanSpace ℝ (Fin 2)) := (range R.foot)ᶜ

/-- The plane without the upward rays at the feet. -/
def slit : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∀ i, p 0 = R.foot i 0 → p 1 < R.foot i 1}

theorem slit_subset_space : R.slit ⊆ R.space := by
  rintro p hp ⟨i, rfl⟩
  exact lt_irrefl _ (hp i rfl)

theorem base_mem_slit : R.base ∈ R.slit := fun i _ => R.below i

/-- The base point in the plane without the feet. -/
def basePoint : R.space := ⟨R.base, R.slit_subset_space R.base_mem_slit⟩

/-- The fundamental group at the base point, the left loop being run first. -/
abbrev Pi : Type := (FundamentalGroup R.space R.basePoint)ᵐᵒᵖ

/-- The cut plane is contractible: push it below the feet. -/
instance : ContractibleSpace R.slit := by
  let down : C(R.slit, R.slit) := ⟨fun p => ⟨!₂[p.1 0, min (p.1 1) (R.base 1)],
    fun i _ => lt_of_le_of_lt (by simp) (R.below i)⟩, by fun_prop⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨R.base, R.base_mem_slit⟩, ?_⟩
  refine ContinuousMap.Homotopic.trans (g := down) ⟨?_⟩ ⟨?_⟩
  · refine
    { toFun := fun p => ⟨!₂[p.2.1 0, (1 - (p.1 : ℝ)) * p.2.1 1 +
        (p.1 : ℝ) * min (p.2.1 1) (R.base 1)], fun i hi => ?_⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (by ext j; fin_cases j <;> simp)
      map_one_left := fun p => Subtype.ext (by simp [down]) }
    have h1 : p.2.1 1 < R.foot i 1 := p.2.2 i (by simpa using hi)
    have h2 := min_le_left (p.2.1 1) (R.base 1)
    have h3 := p.1.2.1
    simp
    nlinarith
  · refine
    { toFun := fun p => ⟨!₂[(1 - (p.1 : ℝ)) * p.2.1 0 + (p.1 : ℝ) * R.base 0,
        (1 - (p.1 : ℝ)) * min (p.2.1 1) (R.base 1) + (p.1 : ℝ) * R.base 1], fun i _ => ?_⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (by simp [down])
      map_one_left := fun p => Subtype.ext (by ext j; fin_cases j <;> simp) }
    have h1 := min_le_right (p.2.1 1) (R.base 1)
    have h2 := p.1.2.2
    have h3 := R.below i
    simp
    nlinarith

open scoped Classical in
/-- A path to a point from the base point, off the rays if the point is. -/
def tail (p : R.space) : Path.Homotopic.Quotient R.basePoint p :=
  if h : p.1 ∈ R.slit then
    .mk ((PathConnectedSpace.somePath (⟨R.base, R.base_mem_slit⟩ : R.slit) ⟨p.1, h⟩).map
      (f := Set.inclusion R.slit_subset_space) (continuous_inclusion R.slit_subset_space))
  else
    have : PathConnectedSpace R.space := isPathConnected_iff_pathConnectedSpace.1
      ((finite_range R.foot).countable.isPathConnected_compl_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num))
    .mk (PathConnectedSpace.somePath R.basePoint p)

/-- The element of a path, closed up by the paths to its ends. -/
def holOf {p q : R.space} (c : Path.Homotopic.Quotient p q) : R.Pi :=
  .op (FundamentalGroup.fromPath (((R.tail p).trans c).trans (R.tail q).symm))

theorem holOf_trans {p q r : R.space} (c : Path.Homotopic.Quotient p q)
    (d : Path.Homotopic.Quotient q r) : R.holOf (c.trans d) = R.holOf c * R.holOf d := by
  rw [holOf, holOf, holOf, ← MulOpposite.op_mul]
  congr 1
  show _ = Path.Homotopic.Quotient.trans _ _
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (R.tail q).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem holOf_cast {p q p' q' : R.space} (c : Path.Homotopic.Quotient p q) (hp : p' = p)
    (hq : q' = q) : R.holOf (c.cast hp hq) = R.holOf c := by
  subst hp hq
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- In a simply connected part of the plane without the feet, paths with the same ends have the
same element. -/
theorem holOf_eq_of_range_subset {W : Set (EuclideanSpace ℝ (Fin 2))} [SimplyConnectedSpace W]
    (hW : W ⊆ R.space) {p q : R.space} (c d : Path p q) (hc : ∀ t, (c t).1 ∈ W)
    (hd : ∀ t, (d t).1 ∈ W) :
    R.holOf (.mk c) = R.holOf (.mk d) := by
  have hp : p.1 ∈ W := by simpa using hc 0
  have hq : q.1 ∈ W := by simpa using hc 1
  let lift : ∀ e : Path p q, (∀ t, (e t).1 ∈ W) → Path (⟨p.1, hp⟩ : W) ⟨q.1, hq⟩ := fun e he =>
    { toFun := fun t => ⟨(e t).1, he t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have h := (SimplyConnectedSpace.paths_homotopic (lift c hc) (lift d hd)).map
    (⟨fun x => ⟨x.1, hW x.2⟩, by fun_prop⟩ : C(W, R.space))
  exact congrArg R.holOf (Quotient.sound h)

/-- The path to the base point is trivial. -/
theorem tail_basePoint : R.tail R.basePoint = Path.Homotopic.Quotient.refl R.basePoint := by
  rw [tail, dif_pos (show R.basePoint.1 ∈ R.slit from R.base_mem_slit)]
  exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic _
    (Path.refl (⟨R.base, R.base_mem_slit⟩ : R.slit))).map
      ⟨Set.inclusion R.slit_subset_space, continuous_inclusion _⟩)

/-- Off the rays every path has trivial element. -/
theorem holOf_eq_one {p q : R.space} (c : Path p q) (hc : ∀ t, (c t).1 ∈ R.slit) :
    R.holOf (.mk c) = 1 := by
  have hp : p.1 ∈ R.slit := by simpa using hc 0
  have hq : q.1 ∈ R.slit := by simpa using hc 1
  rw [holOf, tail, dif_pos hp, tail, dif_pos hq]
  refine (MulOpposite.op_eq_one_iff _).2 ?_
  let b : R.slit := ⟨R.base, R.base_mem_slit⟩
  let c' : Path (⟨p.1, hp⟩ : R.slit) ⟨q.1, hq⟩ :=
    { toFun := fun t => ⟨(c t).1, hc t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let j : C(R.slit, R.space) := ⟨Set.inclusion R.slit_subset_space, continuous_inclusion _⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    (((PathConnectedSpace.somePath b ⟨p.1, hp⟩).trans c').trans
      (PathConnectedSpace.somePath b ⟨q.1, hq⟩).symm) (Path.refl b)).map j
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h
  exact Quotient.sound h

/-- The piece of a curve between two parameters. -/
def piece (f : C(ℝ, R.space)) (a b : ℝ) : Path.Homotopic.Quotient (f a) (f b) :=
  .mk ((Path.segment a b).map f.continuous)

/-- The element of a piece of a curve. -/
def hol (f : C(ℝ, R.space)) (a b : ℝ) : R.Pi := R.holOf (R.piece f a b)

theorem hol_trans (f : C(ℝ, R.space)) (a b c : ℝ) : R.hol f a b * R.hol f b c = R.hol f a c := by
  rw [hol, hol, ← holOf_trans]
  refine congrArg R.holOf ?_
  rw [piece, piece, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map f)

theorem hol_self (f : C(ℝ, R.space)) (a : ℝ) : R.hol f a a = 1 :=
  mul_eq_left.1 (R.hol_trans f a a a)

theorem hol_eq_one (f : C(ℝ, R.space)) {a b : ℝ} (h : ∀ t ∈ uIcc a b, (f t).1 ∈ R.slit) :
    R.hol f a b = 1 :=
  R.holOf_eq_one _ fun t => h _ (by rw [← segment_eq_uIcc, ← Path.range_segment]; exact ⟨t, rfl⟩)

open scoped Classical in
/-- The element of a straight segment avoiding the feet. -/
def segHol (A B : EuclideanSpace ℝ (Fin 2)) : R.Pi :=
  if h : segment ℝ A B ⊆ R.space then
    R.holOf (p := ⟨A, h (left_mem_segment ℝ A B)⟩) (q := ⟨B, h (right_mem_segment ℝ A B)⟩)
      (.mk
        { toFun := fun t => ⟨Path.segment A B t, h ((Path.range_segment _ _).subset ⟨t, rfl⟩)⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) })
  else 1

variable {W : Set (EuclideanSpace ℝ (Fin 2))}

/-- In a convex part the element of a path is that of the segment between its ends. -/
theorem holOf_eq_segHol (hW : Convex ℝ W) (hWs : W ⊆ R.space) {p q : R.space} (c : Path p q)
    (hc : ∀ t, (c t).1 ∈ W) : R.holOf (.mk c) = R.segHol p.1 q.1 := by
  have hp : p.1 ∈ W := by simpa using hc 0
  have hsub : segment ℝ p.1 q.1 ⊆ W := hW.segment_subset hp (by simpa using hc 1)
  have : ContractibleSpace W := hW.contractibleSpace ⟨_, hp⟩
  rw [segHol, dif_pos (hsub.trans hWs)]
  exact R.holOf_eq_of_range_subset hWs _ _ hc fun t =>
    hsub ((Path.range_segment _ _).subset ⟨t, rfl⟩)

theorem segHol_trans (hW : Convex ℝ W) (hWs : W ⊆ R.space) {A B C : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ W) (hB : B ∈ W) (hC : C ∈ W) : R.segHol A B * R.segHol B C = R.segHol A C := by
  let path : ∀ {X Y}, ∀ hX : X ∈ W, ∀ hY : Y ∈ W,
      Path (⟨X, hWs hX⟩ : R.space) ⟨Y, hWs hY⟩ := fun {X Y} hX hY =>
    { toFun := fun t => ⟨Path.segment X Y t,
        hWs (hW.segment_subset hX hY ((Path.range_segment _ _).subset ⟨t, rfl⟩))⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hmem : ∀ {X Y}, ∀ hX : X ∈ W, ∀ hY : Y ∈ W, ∀ t, (path hX hY t).1 ∈ W :=
    fun {X Y} hX hY t => hW.segment_subset hX hY ((Path.range_segment _ _).subset ⟨t, rfl⟩)
  rw [← R.holOf_eq_segHol hW hWs _ (hmem hA hB), ← R.holOf_eq_segHol hW hWs _ (hmem hB hC),
    ← R.holOf_eq_segHol hW hWs ((path hA hB).trans (path hB hC)) (fun t => by
      simp only [Path.trans_apply]
      split_ifs
      exacts [hmem hA hB _, hmem hB hC _]),
    Path.Homotopic.Quotient.mk_trans, holOf_trans]

theorem segHol_eq_one {A B : EuclideanSpace ℝ (Fin 2)} (h : segment ℝ A B ⊆ R.slit) :
    R.segHol A B = 1 := by
  rw [segHol, dif_pos (h.trans R.slit_subset_space)]
  exact R.holOf_eq_one _ fun t => h ((Path.range_segment _ _).subset ⟨t, rfl⟩)

theorem hol_eq_segHol (hW : Convex ℝ W) (hWs : W ⊆ R.space) (f : C(ℝ, R.space)) {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, (f t).1 ∈ W) : R.hol f a b = R.segHol (f a).1 (f b).1 :=
  R.holOf_eq_segHol hW hWs _ fun t =>
    h _ (by rw [← segment_eq_uIcc, ← Path.range_segment]; exact ⟨t, rfl⟩)

theorem exists_pos_lt_dist : ∃ δ > 0, ∀ i j, i ≠ j → δ ≤ |R.foot i 0 - R.foot j 0| := by
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ ≤ |R.foot i 0 - R.foot j 0| :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      (eventually_le_nhds (abs_pos.2 (sub_ne_zero.2
        (R.strictMono.injective.ne hij)))).filter_mono nhdsWithin_le_nhds
  exact ((eventually_nhdsWithin_of_forall fun δ (h : δ ∈ Ioi (0 : ℝ)) => h).and hs).exists

/-- The abscissas of two feet differ by at least this much. -/
def gap : ℝ := R.exists_pos_lt_dist.choose

theorem gap_pos : 0 < R.gap := R.exists_pos_lt_dist.choose_spec.1

/-- The strip around the ray at a foot, above the foot. -/
def strip (k : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | R.foot k 1 < p 1} ∩ {p | p 0 ∈ Ioo (R.foot k 0 - R.gap) (R.foot k 0 + R.gap)}

theorem eq_of_abs_sub_lt_gap {k i : Fin n} (h : |R.foot i 0 - R.foot k 0| < R.gap) : i = k :=
  by_contra fun hik => (R.exists_pos_lt_dist.choose_spec.2 i k hik).not_gt h

theorem convex_strip (k : Fin n) : Convex ℝ (R.strip k) :=
  (convex_halfSpace_gt (EuclideanSpace.projₗ 1).isLinear _).inter
    ((convex_Ioo _ _).linear_preimage (EuclideanSpace.projₗ 0))

theorem strip_subset_space (k : Fin n) : R.strip k ⊆ R.space := by
  rintro p ⟨h1, h2⟩ ⟨i, rfl⟩
  simp only [mem_ofPred_eq, mem_Ioo] at h1 h2
  obtain rfl := R.eq_of_abs_sub_lt_gap (i := i) (k := k)
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  exact lt_irrefl _ h1

/-- The point one above a foot, moved horizontally by `x`. -/
def aboveFoot (k : Fin n) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R.foot k 0 + x, R.foot k 1 + 1]

theorem aboveFoot_mem_strip (k : Fin n) {x : ℝ} (hx : |x| < R.gap) :
    R.aboveFoot k x ∈ R.strip k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  refine ⟨by simp [aboveFoot], ?_⟩
  simp [aboveFoot]
  constructor <;> linarith

/-- The loop that crosses the ray at a foot from left to right. -/
def gen (k : Fin n) : R.Pi :=
  R.segHol (R.aboveFoot k (-(R.gap / 2))) (R.aboveFoot k (R.gap / 2))

/-- The homomorphism of the free group on the rays. -/
def toPi : FreeGroup (Fin n) →* R.Pi := FreeGroup.lift R.gen

theorem mem_slit_of_mem_strip {k : Fin n} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ R.strip k)
    (h : p 0 ≠ R.foot k 0) : p ∈ R.slit := fun i hi =>
  absurd (R.eq_of_abs_sub_lt_gap (i := i) (k := k) (by
    rw [← hi]; exact abs_sub_lt_iff.2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩) ▸ hi) h

/-- In a strip a segment from the left half to the right half gives the loop of its ray. -/
theorem segHol_strip {k : Fin n} {A B : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ R.strip k)
    (hB : B ∈ R.strip k) (hA0 : A 0 < R.foot k 0) (hB0 : R.foot k 0 < B 0) :
    R.segHol A B = R.gen k := by
  have hg := R.gap_pos
  have hP := R.aboveFoot_mem_strip k (x := -(R.gap / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
  have hQ := R.aboveFoot_mem_strip k (x := R.gap / 2) (by rw [abs_of_pos] <;> linarith)
  have hw := R.convex_strip k
  have hs := R.strip_subset_space k
  have h1 : R.segHol A (R.aboveFoot k (-(R.gap / 2))) = 1 := R.segHol_eq_one fun p hp =>
    R.mem_slit_of_mem_strip (hw.segment_subset hA hP hp) (ne_of_lt (by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
      obtain rfl : v = 1 - u := by linarith
      simp [aboveFoot]
      rcases hu.eq_or_lt' with rfl | hu'
      · linarith
      · nlinarith [mul_lt_mul_of_pos_left hA0 hu']))
  have h2 : R.segHol (R.aboveFoot k (R.gap / 2)) B = 1 := R.segHol_eq_one fun p hp =>
    R.mem_slit_of_mem_strip (hw.segment_subset hQ hB hp) (ne_of_gt (by
      obtain ⟨v, u, hv, hu, huv, rfl⟩ := hp
      obtain rfl : v = 1 - u := by linarith
      simp [aboveFoot]
      rcases hu.eq_or_lt' with rfl | hu'
      · linarith
      · nlinarith [mul_lt_mul_of_pos_left hB0 hu']))
  rw [gen, ← R.segHol_trans hw hs hA hP hB, h1, one_mul, ← R.segHol_trans hw hs hP hQ hB, h2,
    mul_one]

/-- A curve crosses the ray of a letter at a parameter, in its direction. -/
def CrossesAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (l : Gap.Letter n) : Prop :=
  f t 0 = R.foot l.1 0 ∧ R.foot l.1 1 < f t 1 ∧
    ∀ᶠ τ in 𝓝[≠] t, 0 < (if l.2 then 1 else -1) * (τ - t) * (f τ 0 - R.foot l.1 0)

/-- One crossing gives its letter. -/
theorem hol_eq_of_crossesAt (f : C(ℝ, R.space)) {s t e : ℝ} {l : Gap.Letter n}
    (hst : s < t) (hte : t < e) (hl : R.CrossesAt (fun τ => (f τ).1) t l)
    (hf : ∀ τ ∈ Icc s e, τ ≠ t → (f τ).1 ∈ R.slit) :
    R.hol f s e = R.toPi (FreeGroup.mk [l]) := by
  have hc : Continuous fun τ => (f τ).1 := by fun_prop
  have hopen : IsOpen (R.strip l.1) :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hmem : (f t).1 ∈ R.strip l.1 := ⟨hl.2.1, by
    have := R.gap_pos
    simp only [mem_ofPred_eq, mem_Ioo, hl.1]
    constructor <;> linarith⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (((hc.continuousAt.eventually (hopen.mem_nhds hmem)).and
      (eventually_nhdsWithin_iff.1 hl.2.2)).and
      ((Ioo_mem_nhds hst hte : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo s e)))
  set u := t - η / 2 with hudef
  set v := t + η / 2 with hvdef
  have huv : ∀ τ ∈ uIcc u v, dist τ t < η := fun τ hτ => by
    rw [uIcc_of_le (by linarith)] at hτ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨⟨huW, huS⟩, hue⟩ := hball (huv u left_mem_uIcc)
  obtain ⟨⟨hvW, hvS⟩, hve⟩ := hball (huv v right_mem_uIcc)
  rw [← R.hol_trans f s u e, R.hol_eq_one f (fun τ hτ => hf τ ?_ ?_), one_mul,
    ← R.hol_trans f u v e, R.hol_eq_one f (a := v) (fun τ hτ => hf τ ?_ ?_), mul_one,
    R.hol_eq_segHol (R.convex_strip l.1) (R.strip_subset_space l.1) f
      fun τ hτ => (hball (huv τ hτ)).1.1]
  rotate_left
  · rw [uIcc_of_le hve.2.le] at hτ; exact ⟨by linarith [hτ.1], hτ.2⟩
  · rw [uIcc_of_le hve.2.le] at hτ; exact ne_of_gt (by linarith [hτ.1])
  · rw [uIcc_of_le hue.1.le] at hτ; exact ⟨hτ.1, by linarith [hτ.2]⟩
  · rw [uIcc_of_le hue.1.le] at hτ; exact ne_of_lt (by linarith [hτ.2])
  have hu := huS (show u ≠ t by linarith [show u = t - η / 2 from rfl])
  have hv := hvS (show v ≠ t by linarith [show v = t + η / 2 from rfl])
  obtain ⟨k, b⟩ := l
  have e1 : u - t = -(η / 2) := by ring
  have e2 : v - t = η / 2 := by ring
  simp only [e1, e2] at hu hv
  cases b
  · simp only [Bool.false_eq_true, if_false] at hu hv
    have huB : R.foot k 0 < (f u).1 0 := by nlinarith
    have hvA : (f v).1 0 < R.foot k 0 := by nlinarith
    have h := R.segHol_strip hvW huW hvA huB
    rw [show R.toPi (FreeGroup.mk [(k, false)]) = (R.gen k)⁻¹ by
      simp [toPi, FreeGroup.lift_mk], ← h, eq_inv_iff_mul_eq_one,
      R.segHol_trans (R.convex_strip k) (R.strip_subset_space k) huW hvW huW]
    exact R.segHol_eq_one (by
      rw [segment_same, singleton_subset_iff]
      exact R.mem_slit_of_mem_strip huW huB.ne')
  · simp only [if_true] at hu hv
    rw [R.segHol_strip huW hvW (by nlinarith) (by nlinarith)]
    simp [toPi, FreeGroup.lift_mk]

/-- **Reading a word.**  A piece of a curve whose crossings are the listed ones, in their order,
has the element of their word. -/
theorem hol_eq_toPi (f : C(ℝ, R.space)) (letter : ℝ → Gap.Letter n) :
    ∀ (L : List ℝ) (s e : ℝ), s ≤ e → L.Pairwise (· < ·) →
      (∀ t ∈ L, t ∈ Ioo s e ∧ R.CrossesAt (fun τ => (f τ).1) t (letter t)) →
      (∀ τ ∈ Icc s e, τ ∉ L → (f τ).1 ∈ R.slit) →
      R.hol f s e = R.toPi (FreeGroup.mk (L.map letter))
  | [], s, e, hse, _, _, hf => by
    rw [R.hol_eq_one f fun τ hτ => hf τ (uIcc_of_le hse ▸ hτ) (by simp)]
    exact (map_one R.toPi).symm
  | t :: L, s, e, _, hL, hcr, hf => by
    obtain ⟨htL, hL'⟩ := List.pairwise_cons.1 hL
    obtain ⟨⟨hst, hte⟩, hct⟩ := hcr t (List.mem_cons_self ..)
    obtain ⟨m, htm, hme, hmL⟩ : ∃ m, t < m ∧ m < e ∧ ∀ t' ∈ L, m < t' := by
      have hgt : ∀ᶠ m in 𝓝[>] t, t < m := self_mem_nhdsWithin
      obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩⟩ := ((hgt.and
        ((eventually_lt_nhds hte).filter_mono nhdsWithin_le_nhds)).and
        ((eventually_all_finite L.toFinset.finite_toSet).2 fun t' ht' =>
          (eventually_lt_nhds (htL t' (List.mem_toFinset.1 ht'))).filter_mono
            nhdsWithin_le_nhds)).exists
      exact ⟨m, h1, h2, fun t' ht' => h3 t' (List.mem_toFinset.2 ht')⟩
    rw [← R.hol_trans f s m e, R.hol_eq_of_crossesAt f hst htm hct fun τ hτ hne => hf τ
        ⟨hτ.1, hτ.2.trans hme.le⟩ fun h => ?_,
      hol_eq_toPi f letter L m e hme.le hL'
        (fun t' ht' => ⟨⟨hmL t' ht', (hcr t' (List.mem_cons_of_mem _ ht')).1.2⟩,
          (hcr t' (List.mem_cons_of_mem _ ht')).2⟩)
        fun τ hτ h => hf τ ⟨by linarith [hτ.1], hτ.2⟩ fun h' =>
          (List.mem_cons.1 h').elim (fun e' => by linarith [hτ.1]) h,
      ← map_mul, FreeGroup.mul_mk]
    · rfl
    · exact (List.mem_cons.1 h).elim hne fun h' => (hmL τ h').not_ge hτ.2

theorem exists_mem_slit_dist_lt (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ R.slit, dist q p < ε := by
  obtain ⟨x, hx, hxR⟩ := (Ioo_infinite (show p 0 < p 0 + ε by linarith)).exists_notMem_finite
    (finite_range fun i => R.foot i 0)
  refine ⟨p + (x - p 0) • EuclideanSpace.single 0 1, fun i hi => ?_, ?_⟩
  · exact absurd ⟨i, by simpa using hi.symm⟩ hxR
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
      mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])]
    linarith [hx.2]

/-- A short segment between points off the rays gives a loop in the image of the free group. -/
theorem segHol_mem_range {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 2 * ρ < R.gap)
    (hball : Metric.ball c ρ ⊆ R.space) {A B : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∈ Metric.ball c ρ) (hB : B ∈ Metric.ball c ρ) (hA' : A ∈ R.slit) (hB' : B ∈ R.slit) :
    R.segHol A B ∈ R.toPi.range := by
  by_cases hs : segment ℝ A B ⊆ R.slit
  · exact R.segHol_eq_one hs ▸ one_mem _
  obtain ⟨p, hp, hpslit⟩ := not_subset.1 hs
  obtain ⟨k, hk0, hk1⟩ : ∃ k, p 0 = R.foot k 0 ∧ R.foot k 1 ≤ p 1 := by
    simpa [slit] using hpslit
  have hsub := (convex_ball c ρ).segment_subset hA hB
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, AffineMap.lineMap A B τ = p := by
    rwa [segment_eq_image_lineMap] at hp
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap A B
  have hg : Continuous g := AffineMap.lineMap_continuous
  have hgmem : ∀ t, (g (projIcc (0 : ℝ) 1 zero_le_one t)) ∈ Metric.ball c ρ := fun t =>
    hsub (by rw [segment_eq_image_lineMap]; exact ⟨_, (projIcc _ _ _ t).2, rfl⟩)
  let f : C(ℝ, R.space) := ⟨fun t => ⟨g (projIcc (0 : ℝ) 1 zero_le_one t), hball (hgmem t)⟩,
    by fun_prop⟩
  have hft : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 = g t := fun t ht => by
    simp [f, projIcc_of_mem _ ht]
  have e0 : (f 0).1 = A := by simp [f, g]
  have e1 : (f 1).1 = B := by simp [f, g]
  have hk1' : R.foot k 1 < g τ 1 := by
    refine hk1.lt_of_ne fun h => hball (hsub hp) ⟨k, ?_⟩
    ext i
    fin_cases i
    · exact hk0.symm
    · exact h
  have hco : ∀ i, ∀ t, g t i = (1 - t) * A i + t * B i := fun i t => by
    simp [g, AffineMap.lineMap_apply_module]
  have hτ0 : τ ≠ 0 := fun h => by
    subst h
    simp [g] at hk0 hk1'
    exact absurd (hA' k hk0) (asymm hk1')
  have hτ1 : τ ≠ 1 := fun h => by
    subst h
    simp [g] at hk0 hk1'
    exact absurd (hB' k hk0) (asymm hk1')
  have hne : A 0 ≠ B 0 := by
    intro h
    have hk := hk0
    rw [show (AffineMap.lineMap A B τ : EuclideanSpace ℝ (Fin 2)) 0 = g τ 0 from rfl, hco] at hk
    have hA0 : A 0 = R.foot k 0 := by rw [h] at hk ⊢; linarith
    have h1 := hA' k hA0
    have h2 := hB' k (h ▸ hA0)
    rw [hco] at hk1'
    nlinarith [hτ.1, hτ.2]
  have hne1 : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → (f t).1 ∈ R.slit := by
    intro t ht htτ i hi
    rw [hft t ht] at hi
    have hd : ∀ q ∈ Metric.ball c ρ, |q 0 - c 0| < ρ := fun q hq => by
      have := PiLp.norm_apply_le (q - c) 0
      rw [Metric.mem_ball, dist_eq_norm] at hq
      simpa using lt_of_le_of_lt this hq
    have hgt : g t ∈ Metric.ball c ρ := by rw [← hft t ht]; exact hgmem t
    have h1 := abs_lt.1 (hd _ hgt)
    have h2 := abs_lt.1 (hd _ (hsub hp))
    obtain rfl := R.eq_of_abs_sub_lt_gap (i := i) (k := k) (abs_sub_lt_iff.2
      ⟨by linarith, by linarith⟩)
    rw [hco] at hi
    have hk : g τ 0 = R.foot i 0 := hk0
    rw [hco] at hk
    have hz : (t - τ) * (B 0 - A 0) = 0 := by linear_combination hi - hk
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (sub_eq_zero.1 h) htτ
    · exact absurd (sub_eq_zero.1 h).symm hne
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1.lt_of_ne hτ0.symm, hτ.2.lt_of_ne hτ1⟩
  have h := R.hol_eq_of_crossesAt f (l := (k, decide (A 0 < B 0))) hτ'.1 hτ'.2 ⟨?_, ?_, ?_⟩ hne1
  · rw [R.hol_eq_segHol (convex_ball c ρ) hball f fun t _ => hgmem t, e0, e1] at h
    exact ⟨_, h.symm⟩
  · exact (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) (hft τ hτ)).trans hk0
  · exact hk1'.trans_eq (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) (hft τ hτ)).symm
  · filter_upwards [self_mem_nhdsWithin,
      (Ioo_mem_nhds hτ'.1 hτ'.2 : Ioo (0 : ℝ) 1 ∈ 𝓝 τ) |> mem_nhdsWithin_of_mem_nhds] with t htτ ht
    simp only [hft t (Ioo_subset_Icc_self ht), hco]
    have hk : g τ 0 = R.foot k 0 := hk0
    rw [hco] at hk
    rw [show (1 - t) * A 0 + t * B 0 - R.foot k 0 = (t - τ) * (B 0 - A 0) by
      linear_combination hk]
    have h2 : 0 < (t - τ) ^ 2 := by
      have : t - τ ≠ 0 := sub_ne_zero.2 htτ
      positivity
    rcases lt_or_gt_of_ne hne with h' | h'
    · rw [if_pos (by simpa using h')]; nlinarith
    · rw [if_neg (by simpa using h'.le)]; nlinarith

/-- **The loops crossing the rays generate.** -/
theorem toPi_surjective : Function.Surjective R.toPi := by
  intro g
  obtain ⟨L, hL⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
  let f : C(ℝ, R.space) := ⟨L.extend, L.continuous_extend⟩
  have hg : R.hol f 0 1 = g := by
    have e : R.piece f 0 1 =
        (Path.Homotopic.Quotient.mk L).cast L.extend_zero L.extend_one := by
      rw [piece, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      ext t
      simp [f, Path.segment_apply, AffineMap.lineMap_apply_module, L.extend_apply t.2]
    rw [hol, e, R.holOf_cast _ _ L.extend_one, holOf, R.tail_basePoint, hL]
    refine MulOpposite.unop_injective ?_
    show (_ : Path.Homotopic.Quotient _ _) = _
    simp [Path.Homotopic.Quotient.refl_trans]
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  rw [← hg]
  obtain ⟨ρ, hρ, hρg, hρs⟩ : ∃ ρ > 0, 2 * ρ < R.gap ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, Metric.ball (f τ).1 ρ ⊆ R.space := by
    obtain ⟨ρ, hρ, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (continuous_subtype_val.comp f.continuous)).exists_thickening_subset_open
      (finite_range R.foot).isClosed.isOpen_compl (by rintro _ ⟨τ, -, rfl⟩; exact (f τ).2)
    refine ⟨min ρ (R.gap / 3), by have := R.gap_pos; positivity, ?_, fun τ hτ q hq =>
      hsub (Metric.mem_thickening_iff.2 ⟨_, ⟨τ, hτ, rfl⟩, ?_⟩)⟩
    · have := R.gap_pos
      linarith [min_le_right ρ (R.gap / 3)]
    · exact lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_left _ _)
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (continuous_subtype_val.comp f.continuous).continuousOn) (ρ / 4) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have htI : ∀ j ≤ m, (j : ℝ) / m ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hm0).2 (Nat.cast_le.2 hj)⟩
  have h01 : (f 0).1 ∈ R.slit := by
    rw [show f 0 = R.basePoint from L.extend_zero]; exact R.base_mem_slit
  have h11 : (f 1).1 ∈ R.slit := by
    rw [show f 1 = R.basePoint from L.extend_one]; exact R.base_mem_slit
  have key : ∀ j ≤ m, ∀ Q ∈ R.slit, dist Q (f (j / m)).1 < ρ / 2 →
      R.hol f 0 (j / m) * R.segHol (f (j / m)).1 Q ∈ R.toPi.range := by
    intro j
    induction j with
    | zero =>
      intro _ Q hQ hd
      rw [Nat.cast_zero, zero_div] at hd ⊢
      rw [R.hol_self, one_mul]
      exact R.segHol_mem_range hρg (hρs 0 ⟨le_rfl, zero_le_one⟩) (Metric.mem_ball_self hρ)
        (Metric.mem_ball.2 (by linarith)) h01 hQ
    | succ j ih =>
      intro hj Q hQ hd
      have hjI := htI j (by omega)
      have hj1I := htI (j + 1) hj
      have hd' : dist (f ((j + 1 : ℕ) / m)).1 (f (j / m)).1 < ρ / 4 := by
        refine hη' _ hj1I _ hjI ?_
        rw [Real.dist_eq, Nat.cast_succ, add_div, add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [div_lt_iff₀ hm0]
        rw [div_lt_iff₀ hη] at hm
        linarith
      obtain ⟨P, hP, hPd⟩ := R.exists_mem_slit_dist_lt (f (j / m)).1 (half_pos hρ)
      have hW := convex_ball (f (j / m)).1 ρ
      have hP' : P ∈ Metric.ball (f (j / m)).1 ρ := Metric.mem_ball.2 (by linarith)
      have hQ' : Q ∈ Metric.ball (f (j / m)).1 ρ :=
        Metric.mem_ball.2 (by linarith [dist_triangle Q (f ((j + 1 : ℕ) / m)).1 (f (j / m)).1])
      have hs := hρs _ hjI
      have hc : ∀ τ ∈ uIcc ((j : ℝ) / m) ((j + 1 : ℕ) / m),
          (f τ).1 ∈ Metric.ball (f (j / m)).1 ρ := fun τ hτ => by
        rw [uIcc_of_le (by gcongr; simp)] at hτ
        refine Metric.mem_ball.2 (lt_trans (hη' τ ⟨hjI.1.trans hτ.1, hτ.2.trans hj1I.2⟩ _ hjI ?_)
          (by linarith))
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
        rw [Nat.cast_succ, add_div] at hτ
        have : 1 / (m : ℝ) < η := by
          rw [div_lt_iff₀ hm0]
          rw [div_lt_iff₀ hη] at hm
          linarith
        linarith [hτ.2]
      have hh : R.hol f 0 ((j + 1 : ℕ) / m) * R.segHol (f ((j + 1 : ℕ) / m)).1 Q =
          R.hol f 0 (j / m) * R.segHol (f (j / m)).1 P * R.segHol P Q := by
        rw [← R.hol_trans f 0 (j / m), R.hol_eq_segHol hW hs f hc, mul_assoc, mul_assoc,
          R.segHol_trans hW hs (Metric.mem_ball_self hρ) (hc _ right_mem_uIcc) hQ',
          R.segHol_trans hW hs (Metric.mem_ball_self hρ) hP' hQ']
      rw [hh]
      exact mul_mem (ih (by omega) P hP hPd) (R.segHol_mem_range hρg hs hP' hQ' hP hQ)
  have hend := key m le_rfl (f 1).1 h11
  rw [div_self hm0.ne'] at hend
  have h := hend (by simpa using half_pos hρ)
  rwa [R.segHol_eq_one (by simpa using h11), mul_one] at h

end Rays

end GoldmanTuraev

end

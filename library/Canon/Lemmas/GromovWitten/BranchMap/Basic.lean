/-
The branch divisor of a function on a stable curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Mathlib.Algebra.Polynomial.Roots

/-!
# The branch divisor

Let `f` be a function on the normalisation of a stable curve with poles at the marks with `u i ≠ 0`,
holomorphic elsewhere and equal at the branches of each node.  For a mark with `u i = 0` a
polynomial `Q i` is given, a function on a sphere glued to the curve at this mark.  The branch
divisor is the multiset of the critical values of `f` and of the functions `f (x i) + Q i`, in which
a node counts twice and a component of genus `h` on which `f` is constant counts `2 h - 2` times.
In the form used here no point counts negatively: on a component where `f` is not constant every
special point without a pole counts once, and a component where it is constant, with `k` special
points, counts `2 h - 2 + k` times.

## Main definitions

* `GromovWitten.ramification`: the number of critical points at a point.
* `GromovWitten.HasMarkPoles`: functions with poles at marks.
* `GromovWitten.branchDivisor`: the branch divisor.

## Main results

* `GromovWitten.finsum_ramification`: the formula of Riemann and Hurwitz on a component.
* `GromovWitten.HasMarkPoles.card_branchDivisor`: the degree of the branch divisor.
-/

open Set Filter Topology
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The number of critical points of a function that lie together at one point: the order of its
increment less one, zero at a pole and where the function is constant. -/
def ramification (f : X → ℂ) (x : X) : ℕ :=
  ((RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1).toNat

variable {f : X → ℂ} {P : Finset X}

/-- A function constant near one point is constant on its component. -/
theorem apply_eq_of_order_eq_top (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x y : X}
    (h : RiemannSurface.order (fun z => f z - f x) x = ⊤) (hy : y ∈ connectedComponent x) :
    y ∉ P ∧ f y = f x ∧ RiemannSurface.order (fun z => f z - f y) y = ⊤ := by
  have hmer : RiemannSurface.MeromorphicOn (fun z => f z - f x) univ := fun z _ =>
    (meromorphicOn_of_finset hhol hneg z trivial).sub (MeromorphicAt.const _ _)
  have htop := order_eq_top_of_mem_connectedComponent hmer h hy
  have hyP : y ∉ P := fun hP => by
    have h1 : RiemannSurface.order (fun z => f z - f x) y = RiemannSurface.order f y := by
      show meromorphicOrderAt ((f ∘ (chartAt ℂ y).symm) + fun _ => -f x) _ = _
      exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
        (lt_of_lt_of_le (hneg y hP) analyticAt_const.meromorphicOrderAt_nonneg)
    have h2 := hneg y hP
    rw [← h1, htop] at h2
    exact absurd h2 (by simp)
  have hfy : f y = f x := by
    have ha := analyticAt_chart (f := f) (mem_chart_source ℂ y) <| eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hyP) fun z hz => hhol z hz
    have h0 := meromorphicOrderAt_eq_top_iff.1 htop
    have h1 : Tendsto (fun w => (f ∘ (chartAt ℂ y).symm) w - f x) (𝓝[≠] (chartAt ℂ y y))
        (𝓝 ((f ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) - f x)) :=
      ((ha.continuousAt.tendsto.sub_const _).mono_left nhdsWithin_le_nhds)
    have h2 := tendsto_nhds_unique (h1.congr' h0) tendsto_const_nhds
    simpa [sub_eq_zero] using h2
  exact ⟨hyP, hfy, by rwa [hfy]⟩

/-- The increment at a point without a pole has positive order. -/
theorem one_le_order_sub (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) {x : X} (hx : x ∉ P) :
    1 ≤ RiemannSurface.order (fun y => f y - f x) x := by
  have ha := analyticAt_chart (f := f) (mem_chart_source ℂ x) <| eventually_of_mem
    (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hhol y hy
  rw [order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha]
  have h1 : analyticOrderAt (fun w => (f ∘ (chartAt ℂ x).symm) w -
      (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (chartAt ℂ x x) ≠ 0 :=
    analyticOrderAt_ne_zero.2 ⟨ha.sub analyticAt_const, sub_self _⟩
  generalize analyticOrderAt (fun w => (f ∘ (chartAt ℂ x).symm) w -
    (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (chartAt ℂ x x) = k at h1 ⊢
  cases k with
  | top => simp
  | coe k =>
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => h1 (by simp [h])
    simp only [ENat.map_natCast]
    exact_mod_cast hk

/-- The order of the increment in terms of the ramification. -/
theorem order_sub_untop₀_sub_one (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    {x : X} (hx : x ∉ P) (hne : RiemannSurface.order (fun y => f y - f x) x ≠ ⊤) :
    (RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1 = ramification f x := by
  have h := one_le_order_sub hhol hx
  rw [ramification]
  generalize RiemannSurface.order (fun y => f y - f x) x = k at h hne ⊢
  cases k with
  | top => exact absurd rfl hne
  | coe k =>
    have hk : 1 ≤ k := by exact_mod_cast h
    rw [WithTop.untop₀_coe, Int.toNat_of_nonneg (by omega)]

/-- There is no ramification at a pole. -/
theorem ramification_eq_zero {x : X} (h : RiemannSurface.order f x < 0) :
    ramification f x = 0 := by
  rw [ramification, order_sub_apply_of_neg h]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
  rw [← hm] at h ⊢
  have : m < 0 := by exact_mod_cast h
  simp
  omega

/-- A function that is not constant near one point of a component is so near none. -/
theorem order_sub_ne_top_of_mem (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x₀ x : X}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) (hx : x ∈ connectedComponent x₀) :
    RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun h' =>
  h (apply_eq_of_order_eq_top hhol hneg h'
    (by rw [← connectedComponent_eq hx]; exact mem_connectedComponent)).2.2

variable [CompactSpace X]

/-- On a component where the function is not constant the points where the order of the increment
is not one are finitely many. -/
theorem finite_order_sub_ne_one (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x₀ : X}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) :
    {x ∈ connectedComponent x₀ | RiemannSurface.order (fun y => f y - f x) x ≠ 1}.Finite := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let U : TopologicalSpace.Opens X := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have hUc : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  set Q : Finset U := P.subtype (· ∈ U) with hQ
  have hQmem : ∀ y : U, y ∈ Q ↔ (y : X) ∈ P := fun y => by simp [hQ]
  have hord : ∀ y : U, RiemannSurface.order (fun z : U => f z - f y) y =
      RiemannSurface.order (fun z => f z - f y) (y : X) := fun y =>
    order_comp_val U (fun z => f z - f y) y
  have hfin := finite_setOf_order_sub_ne_one (f := f ∘ ((↑) : U → X)) (P := Q)
    (fun y hy => (hhol y ((hQmem y).not.1 hy)).comp y
      ((contMDiff_subtype_val (n := (1 : WithTop ℕ∞))).mdifferentiableAt (by simp)))
    (fun p hp => by rw [order_comp_val]; exact hneg p ((hQmem p).1 hp))
    fun y => (hord y).trans_ne (order_sub_ne_top_of_mem hhol hneg h y.2)
  refine (hfin.image ((↑) : U → X)).subset fun x hx => ⟨⟨x, hx.1⟩, ?_, rfl⟩
  exact (hord ⟨x, hx.1⟩).trans_ne hx.2

/-- The ramified points on a component are finitely many. -/
theorem finite_ramification (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x₀ : X}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) :
    {x ∈ connectedComponent x₀ | ramification f x ≠ 0}.Finite :=
  (finite_order_sub_ne_one hhol hneg h).subset fun x hx => ⟨hx.1, fun h1 => hx.2 <| by
    simp [ramification, h1]⟩

open scoped Classical in
/-- **The formula of Riemann and Hurwitz** on a component, for any pole orders. -/
theorem finsum_ramification (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {x₀ : X}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) :
    ∑ᶠ x ∈ connectedComponent x₀, (ramification f x : ℤ) =
      2 * (Surface.genus (connectedComponent x₀) : ℤ) - 2 +
        ∑ p ∈ P with p ∈ connectedComponent x₀, (1 - (RiemannSurface.order f p).untop₀) := by
  have hne := fun x hx => order_sub_ne_top_of_mem hhol hneg h (x := x) hx
  rw [← finsum_mem_order_sub_one hhol hneg x₀ hne]
  set K := connectedComponent x₀
  have hfin := finite_order_sub_ne_one hhol hneg h
  set T := hfin.toFinset ∪ P.filter (· ∈ K) with hT
  have hTK : ∀ x ∈ T, x ∈ K := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (hfin.mem_toFinset.1 hx).1
    · exact (Finset.mem_filter.1 hx).2
  have hterm : ∀ x ∈ K, (ramification f x : ℤ) =
      ((RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1) +
        if x ∈ P then 1 - (RiemannSurface.order f x).untop₀ else 0 := fun x hx => by
    by_cases hP : x ∈ P
    · rw [ramification_eq_zero (hneg x hP), order_sub_apply_of_neg (hneg x hP), if_pos hP]
      simp
    · rw [if_neg hP, add_zero, order_sub_untop₀_sub_one hhol hP (hne x hx)]
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_,
    finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_,
    Finset.sum_congr rfl fun x hx => hterm x (hTK x hx), Finset.sum_add_distrib]
  · congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.2, hTK x hx.1⟩, fun hx =>
      ⟨Finset.mem_union_right _ (Finset.mem_filter.2 hx), hx.1⟩⟩
  · ext x
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
    refine ⟨fun hx => ⟨Finset.mem_union_left _ (hfin.mem_toFinset.2 ⟨hx.1, fun h1 => hx.2 ?_⟩),
      hx.2⟩, fun hx => ⟨hTK x hx.1, hx.2⟩⟩
    simp [h1]
  · ext x
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
    refine ⟨fun hx => ⟨Finset.mem_union_left _ (hfin.mem_toFinset.2 ⟨hx.1, fun h1 => hx.2 ?_⟩),
      hx.2⟩, fun hx => ⟨hTK x hx.1, hx.2⟩⟩
    simp [ramification, h1]

end Surface

variable {g n : ℕ}

/-- A function on the normalisation of a stable curve with poles of order `μ i` at the marks with
`u i ≠ 0`, holomorphic elsewhere and equal at the branches of each node. -/
structure HasMarkPoles (C : StableNodalCurve g n) (μ : Fin n → ℕ) (u : Fin n → ℂ)
    (f : C.carrier → ℂ) : Prop where
  pos : ∀ i, 0 < μ i
  mdifferentiableAt : ∀ x, (∀ i, u i ≠ 0 → C.mark i ≠ x) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  order_mark : ∀ i, u i ≠ 0 → RiemannSurface.order f (C.mark i) = ((-(μ i : ℤ) : ℤ) : WithTop ℤ)
  node_eq : ∀ k, f (C.node k).1 = f (C.node k).2

/-- The special points at which there is no pole: the branches and the marks with `u i = 0`. -/
def finiteSpecial (C : StableNodalCurve g n) (u : Fin n → ℂ) : Set C.carrier :=
  C.branchSet ∪ C.mark '' {i | u i = 0}

open scoped Classical in
/-- The coefficient of the value at a point in the branch divisor, on a component where the function
is not constant. -/
def branchWeight (C : StableNodalCurve g n) (u : Fin n → ℂ) (f : C.carrier → ℂ) (x : C.carrier) :
    ℕ :=
  ramification f x + if x ∈ finiteSpecial C u then 1 else 0

open scoped Classical in
/-- The part of the branch divisor that comes from the component of a point. -/
def componentBranch (C : StableNodalCurve g n) (u : Fin n → ℂ) (f : C.carrier → ℂ)
    (x : C.carrier) : Multiset ℂ :=
  if RiemannSurface.order (fun y => f y - f x) x = ⊤ then
    .replicate (2 * Surface.genus (connectedComponent x) +
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard - 2) (f x)
  else ∑ᶠ y ∈ connectedComponent x, .replicate (branchWeight C u f y) (f y)

/-- A point of a component. -/
def componentPoint {X : Type*} [TopologicalSpace X] (K : ConnectedComponents X) : X :=
  Function.surjInv ConnectedComponents.surjective_coe K

/-- The **branch divisor** of a function `f` on a stable curve, with polynomials `Q i` for the marks
with `u i = 0`. -/
def branchDivisor (C : StableNodalCurve g n) (Q : Fin n → Polynomial ℂ) (u : Fin n → ℂ)
    (f : C.carrier → ℂ) : Multiset ℂ :=
  ∑ᶠ K : ConnectedComponents C.carrier, componentBranch C u f (componentPoint K) +
    ∑ i with u i = 0, (f (C.mark i) ::ₘ
      (Q i).derivative.roots.map fun w => f (C.mark i) + (Q i).eval w)

namespace HasMarkPoles

variable {C : StableNodalCurve g n} {μ : Fin n → ℕ} {u : Fin n → ℂ} {f : C.carrier → ℂ}
  (hf : HasMarkPoles C μ u f)
include hf

omit hf in
open scoped Classical in
/-- The poles. -/
def poles (C : StableNodalCurve g n) (u : Fin n → ℂ) : Finset C.carrier :=
  Finset.univ.filter (u · ≠ 0) |>.image C.mark

omit hf in
/-- The poles are the marks with `u i ≠ 0`. -/
theorem mem_poles {x : C.carrier} : x ∈ poles C u ↔ ∃ i, u i ≠ 0 ∧ C.mark i = x := by
  simp [poles]

/-- Off the poles the function is holomorphic. -/
theorem mdifferentiableAt_of_notMem :
    ∀ x ∉ poles C u, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hx =>
  hf.mdifferentiableAt x fun i hi h => hx (mem_poles.2 ⟨i, hi, h⟩)

/-- At the poles its order is negative. -/
theorem order_neg : ∀ p ∈ poles C u, RiemannSurface.order f p < 0 := fun p hp => by
  obtain ⟨i, hi, rfl⟩ := mem_poles.1 hp
  rw [hf.order_mark i hi]
  have := hf.pos i
  exact_mod_cast (by omega : -(μ i : ℤ) < 0)

omit hf in
/-- The finite special points and the poles are the special points. -/
theorem finiteSpecial_union_poles :
    finiteSpecial C u ∪ poles C u = range C.mark ∪ C.branchSet := by
  ext x
  simp only [finiteSpecial, mem_union, Finset.mem_coe, mem_poles, mem_image, mem_ofPred_eq,
    mem_range]
  constructor
  · rintro ((h | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩)
    exacts [Or.inr h, Or.inl ⟨i, rfl⟩, Or.inl ⟨i, rfl⟩]
  · rintro (⟨i, rfl⟩ | h)
    · by_cases hi : u i = 0
      exacts [Or.inl (Or.inr ⟨i, hi, rfl⟩), Or.inr ⟨i, hi, rfl⟩]
    · exact Or.inl (Or.inl h)

omit hf in
/-- A finite special point is no pole. -/
theorem disjoint_finiteSpecial_poles : Disjoint (finiteSpecial C u) (poles C u : Set _) := by
  refine disjoint_left.2 fun x hx hp => ?_
  obtain ⟨i, hi, rfl⟩ := mem_poles.1 (Finset.mem_coe.1 hp)
  rcases hx with hx | ⟨j, hj, hji⟩
  · exact mark_notMem_branchSet C i hx
  · exact hi (C.injective_mark hji ▸ hj)

omit hf in
/-- The finite special points are finitely many. -/
theorem finite_finiteSpecial : (finiteSpecial C u).Finite :=
  (finite_branchSet C).union ((toFinite _).image _)

/-- On a component where the function is not constant only finitely many points have a weight. -/
theorem finite_branchWeight {x₀ : C.carrier}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) :
    {y ∈ connectedComponent x₀ | branchWeight C u f y ≠ 0}.Finite := by
  have := C.compactSpace
  refine ((finite_ramification hf.mdifferentiableAt_of_notMem hf.order_neg h).union
    (finite_finiteSpecial (C := C) (u := u))).subset fun y hy => ?_
  by_cases hs : y ∈ finiteSpecial C u
  · exact Or.inr hs
  · exact Or.inl ⟨hy.1, by simpa [branchWeight, hs] using hy.2⟩

open scoped Classical in
/-- The degree of the part of the branch divisor that comes from a component. -/
theorem card_componentBranch (x₀ : C.carrier) :
    (Multiset.card (componentBranch C u f x₀) : ℤ) + 2 =
      2 * Surface.genus (connectedComponent x₀) +
        ((range C.mark ∪ C.branchSet) ∩ connectedComponent x₀).ncard +
          ∑ i with u i ≠ 0 ∧ C.mark i ∈ connectedComponent x₀, (μ i : ℤ) := by
  have := C.compactSpace
  have hst := three_le_genus_add_ncard C x₀
  by_cases h : RiemannSurface.order (fun y => f y - f x₀) x₀ = ⊤
  · rw [componentBranch, if_pos h, Multiset.card_replicate, Finset.sum_eq_zero]
    · omega
    · intro i hi
      obtain ⟨hi, hiK⟩ := (Finset.mem_filter.1 hi).2
      exact absurd (mem_poles.2 ⟨i, hi, rfl⟩)
        (apply_eq_of_order_eq_top hf.mdifferentiableAt_of_notMem hf.order_neg h hiK).1
  · set K := connectedComponent x₀
    set S := finiteSpecial C u
    have hfin := hf.finite_branchWeight h
    set T := hfin.toFinset
    have hT : ∀ y, y ∈ T ↔ y ∈ K ∧ branchWeight C u f y ≠ 0 := fun y => hfin.mem_toFinset
    have hTS : ((T.filter (· ∈ S) : Finset C.carrier) : Set C.carrier) = S ∩ K := by
      ext y
      simp only [Finset.coe_filter, hT, mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun hy => ⟨hy.2, hy.1.1⟩, fun hy => ⟨⟨hy.2, by simp [branchWeight, S, hy.1]⟩, hy.1⟩⟩
    -- the points of the component
    have hcard : (Multiset.card (componentBranch C u f x₀) : ℤ) =
        ∑ᶠ x ∈ K, (ramification f x : ℤ) + (S ∩ K).ncard := by
      rw [componentBranch, if_neg h, finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_,
        finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_, Multiset.card_sum, Nat.cast_sum,
        Finset.sum_congr rfl fun y _ => by rw [Multiset.card_replicate, branchWeight, Nat.cast_add],
        Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, Finset.sum_boole, ← hTS,
        ncard_coe_finset]
      · rfl
      · ext y
        simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hT, branchWeight]
        exact ⟨fun hy => ⟨⟨hy.1, fun h0 => hy.2 (by simp [(add_eq_zero.1 h0).1])⟩, hy.2⟩,
          fun hy => ⟨hy.1.1, hy.2⟩⟩
      · ext y
        simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hT]
        exact ⟨fun hy => ⟨⟨hy.1, fun h0 => hy.2 (by simp [h0])⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
    -- the poles
    have hinj : Set.InjOn C.mark ((Finset.univ.filter (u · ≠ 0) : Finset (Fin n)) : Set (Fin n)) :=
      C.injective_mark.injOn
    have hpoles : ∀ F : C.carrier → ℤ, ∑ p ∈ poles C u with p ∈ K, F p =
        ∑ i with u i ≠ 0 ∧ C.mark i ∈ K, F (C.mark i) := fun F => by
      rw [poles, Finset.filter_image, Finset.sum_image C.injective_mark.injOn, Finset.filter_filter]
    have hspecial : (((range C.mark ∪ C.branchSet) ∩ K).ncard : ℤ) =
        (S ∩ K).ncard + ∑ i with u i ≠ 0 ∧ C.mark i ∈ K, (1 : ℤ) := by
      rw [← finiteSpecial_union_poles (u := u), union_inter_distrib_right, ncard_union_eq
        (disjoint_finiteSpecial_poles.mono inter_subset_left inter_subset_left)
        (finite_finiteSpecial.inter_of_left _) ((Finset.finite_toSet _).inter_of_left _),
        Nat.cast_add, ← hpoles fun _ => 1, Finset.sum_const, nsmul_one, ← ncard_coe_finset]
      congr 3
      ext y
      simp
    rw [hcard, finsum_ramification hf.mdifferentiableAt_of_notMem hf.order_neg h, hspecial,
      hpoles fun p => 1 - (RiemannSurface.order f p).untop₀, Finset.sum_congr rfl fun i hi => by
        rw [hf.order_mark i (Finset.mem_filter.1 hi).2.1, WithTop.untop₀_coe, sub_neg_eq_add],
      Finset.sum_add_distrib]
    ring

omit hf in
/-- The component of its chosen point. -/
theorem mk_componentPoint (K : ConnectedComponents C.carrier) :
    ConnectedComponents.mk (componentPoint K) = K :=
  Function.surjInv_eq ConnectedComponents.surjective_coe K

/-- **The degree of the branch divisor** is `2 g - 2 + n + ∑ i, μ i`. -/
theorem card_branchDivisor {Q : Fin n → Polynomial ℂ} (hQ : ∀ i, u i = 0 → (Q i).natDegree = μ i) :
    Multiset.card (branchDivisor C Q u f) + 2 = 2 * g + n + ∑ i, μ i := by
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  -- the marks with `u i = 0`
  have h0 : Multiset.card (∑ i with u i = 0, (f (C.mark i) ::ₘ
      (Q i).derivative.roots.map fun w => f (C.mark i) + (Q i).eval w)) =
      ∑ i with u i = 0, μ i := by
    rw [Multiset.card_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd : (Q i).natDegree = μ i := hQ i (Finset.mem_filter.1 hi).2
    have hpos := hf.pos i
    rw [Multiset.card_cons, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree,
      Polynomial.natDegree_derivative, hd]
    omega
  have hcomp : ∀ K : ConnectedComponents C.carrier,
      (Multiset.card (componentBranch C u f (componentPoint K)) : ℤ) =
        2 * Surface.genus ↥{x | ConnectedComponents.mk x = K} - 2 +
        ((range C.mark ∪ C.branchSet) ∩ {x | ConnectedComponents.mk x = K}).ncard +
          ∑ i with u i ≠ 0 ∧ ConnectedComponents.mk (C.mark i) = K, (μ i : ℤ) := fun K => by
    have hset : connectedComponent (componentPoint K) = {x | ConnectedComponents.mk x = K} := by
      ext x
      rw [← ConnectedComponents.coe_eq_coe', mk_componentPoint]
      rfl
    have h := hf.card_componentBranch (componentPoint K)
    rw [genus_eq_of_homeomorph (Homeomorph.setCongr hset)] at h
    simp only [hset, mem_ofPred_eq] at h
    linarith
  -- the special points
  have hS : (range C.mark ∪ C.branchSet).Finite := (finite_range _).union (finite_branchSet _)
  have hScard : (range C.mark ∪ C.branchSet).ncard = n + 2 * C.nodes := by
    have hd : Disjoint (range C.mark) C.branchSet := disjoint_left.2 <| by
      rintro _ ⟨i, rfl⟩
      exact mark_notMem_branchSet C i
    rw [ncard_union_eq hd (finite_range _) (finite_branchSet _), ← range_branch_eq C,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective C.injective_mark,
      Nat.card_range_of_injective C.injective_branch, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    simp [mul_comm]
  have hsum : ∑ K : ConnectedComponents C.carrier,
      ((range C.mark ∪ C.branchSet) ∩ {x | ConnectedComponents.mk x = K}).ncard =
        n + 2 * C.nodes := by
    rw [← hScard, ncard_eq_toFinset_card _ hS, Finset.card_eq_sum_card_fiberwise
      (f := fun x : C.carrier => ConnectedComponents.mk x) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← ncard_coe_finset]
    congr 1
    ext x
    simp
  have hg : ∑ K : ConnectedComponents C.carrier, Surface.genus ↥{x | ConnectedComponents.mk x = K} +
      C.nodes + 1 = g + Fintype.card (ConnectedComponents C.carrier) := by
    have h := C.genus_eq
    rwa [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h
  have hsplit : ∑ i with u i = 0, μ i + ∑ i with u i ≠ 0, μ i = ∑ i, μ i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hfib : ∑ K : ConnectedComponents C.carrier,
      ∑ i with u i ≠ 0 ∧ ConnectedComponents.mk (C.mark i) = K, (μ i : ℤ) =
        ∑ i with u i ≠ 0, (μ i : ℤ) := by
    simp_rw [← Finset.filter_filter]
    exact Finset.sum_fiberwise _ _ _
  have hz : (Multiset.card (branchDivisor C Q u f) : ℤ) + 2 = 2 * g + n + ∑ i, (μ i : ℤ) := by
    rw [branchDivisor, Multiset.card_add, h0, finsum_eq_sum_of_fintype, Multiset.card_sum,
      Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl fun K _ => hcomp K,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hfib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_sum, ← Nat.cast_sum, hsum]
    have hg' := congrArg (fun m : ℕ => (m : ℤ)) hg
    have hs' := congrArg (fun m : ℕ => (m : ℤ)) hsplit
    push_cast at hg' hs' ⊢
    simp only [nsmul_eq_mul]
    linarith
  exact_mod_cast hz

end HasMarkPoles

end GromovWitten

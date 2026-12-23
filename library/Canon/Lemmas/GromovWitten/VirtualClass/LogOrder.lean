/-
The degree of the logarithmic derivative of a map to the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMultiplicity
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count

/-!
# The degree of `d log f`

Let `f` be a holomorphic map of a compact Riemann surface to the sphere.  On the components where it
is not constant the orders of `d log f` add up to the sum of `2 g - 2`.  These orders are local,
they are `-1` at the zeros and poles of `f`, and `1 / f` has the same.

## Main definitions

* `GromovWitten.negEuler`: the sum of `2 g - 2` over the components.
* `GromovWitten.logOrder`: the order of `d log f` at a point.
* `GromovWitten.constPart`: the components on which a map is constant.

## Main results

* `GromovWitten.negEuler_eq_finsum_add`: the degree of `d log f`.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.FixedMaps
open Topology
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

universe u

section Euler

/-- The sum of `2 g - 2` over the components of a closed surface, the negative of its Euler
characteristic. -/
def negEuler (X : Type*) [TopologicalSpace X] : ℤ :=
  ∑ᶠ K : ConnectedComponents X, (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2)

/-- The sum in terms of the genera and the number of components. -/
theorem negEuler_eq_sub (X : Type*) [TopologicalSpace X] [Finite (ConnectedComponents X)] :
    negEuler X = 2 * ((∑ᶠ K : ConnectedComponents X,
      Surface.genus {x // ConnectedComponents.mk x = K} : ℕ) : ℤ) -
        2 * Nat.card (ConnectedComponents X) := by
  have := Fintype.ofFinite (ConnectedComponents X)
  rw [negEuler, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Nat.cast_sum, Nat.card_eq_fintype_card]
  simp [mul_comm]

/-- The negative Euler characteristics of two parts add up. -/
theorem negEuler_eq_add {A B : Type u} {Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [Finite (ConnectedComponents A)] [Finite (ConnectedComponents B)]
    [Finite (ConnectedComponents Y)] {i : A → Y} {j : B → Y}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hd : ∀ a b, i a ≠ j b)
    (hu : ∀ y, y ∈ range i ∨ y ∈ range j) : negEuler Y = negEuler A + negEuler B := by
  let X : Bool → Type u := fun b => match b with
    | true => A
    | false => B
  let _ : ∀ v, TopologicalSpace (X v) := fun v => match v with
    | true => inferInstanceAs (TopologicalSpace A)
    | false => inferInstanceAs (TopologicalSpace B)
  have : ∀ v, Finite (ConnectedComponents (X v)) := fun v => match v with
    | true => inferInstanceAs (Finite (ConnectedComponents A))
    | false => inferInstanceAs (Finite (ConnectedComponents B))
  let f : ∀ v, X v → Y := fun v => match v with
    | true => i
    | false => j
  have hf : ∀ v, IsOpenEmbedding (f v) := fun v => match v with
    | true => hi
    | false => hj
  have hb : Bijective fun p : Σ v, X v => f p.1 p.2 := by
    constructor
    · rintro ⟨a | a, x⟩ ⟨b | b, y⟩ h
      · exact congrArg (Sigma.mk false) (hj.injective h)
      · exact absurd h.symm (hd y x)
      · exact absurd h (hd x y)
      · exact congrArg (Sigma.mk true) (hi.injective h)
    · intro y
      rcases hu y with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨⟨true, x⟩, hx⟩
      · exact ⟨⟨false, x⟩, hx⟩
  obtain ⟨h1, h2⟩ := sum_genus_and_card_of_partition hf hb
  rw [Fintype.sum_bool] at h1 h2
  rw [negEuler_eq_sub, negEuler_eq_sub A, negEuler_eq_sub B, h1, h2]
  push_cast
  ring


end Euler

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {f : X → OnePoint ℂ} {x : X}

/-- The order of the differential of `log f` at a point, for a map `f` to the sphere. -/
def logOrder (f : X → OnePoint ℂ) (x : X) : ℤ :=
  (RiemannSurface.order (fun y => coordinate (f y) - coordinate (f x)) x).untop₀ - 1 -
    (RiemannSurface.order (fun y => coordinate (f y)) x).untop₀

/-- The order depends on the map near the point only. -/
theorem logOrder_congr {f' : X → OnePoint ℂ} (h : f =ᶠ[𝓝 x] f') : logOrder f x = logOrder f' x := by
  have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hc
  have h1 := (hc.eventually h).filter_mono (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))
  have h2 : ∀ a, RiemannSurface.order (fun y => coordinate (f y) - a) x =
      RiemannSurface.order (fun y => coordinate (f' y) - a) x := fun a =>
    meromorphicOrderAt_congr (h1.mono fun w hw => by simp only [comp_apply] at hw ⊢; rw [hw])
  have h3 := h2 0
  simp only [sub_zero] at h3
  rw [logOrder, logOrder, h2, h3, h.eq_of_nhds]

/-- The differential of `log f` has simple poles at the zeros and the poles of `f`. -/
theorem logOrder_eq_neg_one (h : coordinate (f x) = 0) : logOrder f x = -1 := by
  simp [logOrder, h]

/-- The coordinate of the inverse of a point. -/
theorem coordinate_sphereInv (q : OnePoint ℂ) : coordinate (sphereInv q) = (coordinate q)⁻¹ := by
  induction q using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [sphereInv_coe_of_ne hz, coordinate_coe, coordinate_coe]

/-- The order does not change under a local biholomorphism. -/
theorem logOrder_comp [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {j : Y → X} {y : Y}
    (hj : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j y) (f : X → OnePoint ℂ) :
    logOrder (f ∘ j) y = logOrder f (j y) := by
  rw [logOrder, logOrder, ← order_comp_isLocalDiffeomorphAt hj,
    ← order_comp_isLocalDiffeomorphAt hj]
  rfl

/-- The orders of `d log f` and of `d log (1 / f)` are the same. -/
theorem logOrder_sphereInv (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    logOrder (fun y => sphereInv (f y)) x = logOrder f x := by
  by_cases h0 : coordinate (f x) = 0
  · rw [logOrder_eq_neg_one h0, logOrder_eq_neg_one (by rw [coordinate_sphereInv, h0, inv_zero])]
  · have hx : f x ≠ (∞ : OnePoint ℂ) := fun h => h0 (by rw [h, coordinate_infty])
    have ha : AnalyticAt ℂ ((fun y => coordinate (f y)) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      analyticAt_chart (mem_chart_source ℂ x) <| eventually_of_mem
        ((hf x).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx)) fun y hy =>
          mdifferentiableAt_coordinate (hf y) hy
    have h1 : ((fun y => coordinate (f y)) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
        coordinate (f x) := by
      rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    simp only [logOrder, coordinate_sphereInv]
    set c := coordinate (f x)
    set G := (fun y => coordinate (f y)) ∘ (chartAt ℂ x).symm with hG
    have hG0 : meromorphicOrderAt G (chartAt ℂ x x) = 0 := by
      rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 (h1.trans_ne h0)]
      rfl
    have h2 : RiemannSurface.order (fun y => (coordinate (f y))⁻¹) x = 0 := by
      change meromorphicOrderAt G⁻¹ _ = 0
      rw [meromorphicOrderAt_inv, hG0, neg_zero]
    have h3 : RiemannSurface.order (fun y => (coordinate (f y))⁻¹ - c⁻¹) x =
        RiemannSurface.order (fun y => coordinate (f y) - c) x := by
      change meromorphicOrderAt (fun z => (G z)⁻¹ - c⁻¹) _ = meromorphicOrderAt (fun z => G z - c) _
      have h4 : (fun z => (G z)⁻¹ - c⁻¹) =ᶠ[𝓝[≠] (chartAt ℂ x x)]
          (fun z => G z - c) * fun z => -(c⁻¹ * (G z)⁻¹) := by
        filter_upwards [nhdsWithin_le_nhds (ha.continuousAt.eventually_ne (h1.trans_ne h0))]
          with z hz
        simp only [Pi.mul_apply]
        field_simp
        ring
      have h5 : AnalyticAt ℂ (fun z => -(c⁻¹ * (G z)⁻¹)) (chartAt ℂ x x) :=
        (analyticAt_const.mul (ha.inv (h1.trans_ne h0))).neg
      have h6 : AnalyticAt ℂ (fun z => G z - c) (chartAt ℂ x x) := ha.sub analyticAt_const
      rw [meromorphicOrderAt_congr h4, meromorphicOrderAt_mul h6.meromorphicAt h5.meromorphicAt,
        h5.meromorphicOrderAt_eq, h5.analyticOrderAt_eq_zero.2 (by simp [h1, h0])]
      simp
    rw [h2, h3, show RiemannSurface.order (fun y => coordinate (f y)) x = 0 from hG0]

/-- There are no zeros or poles of `d log (u ^ m)` off the origin. -/
theorem logOrder_pow {m : ℕ} (hm : m ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    logOrder (fun v : ℂ => ((v ^ m : ℂ) : OnePoint ℂ)) u = 0 := by
  have h1 : RiemannSurface.order (fun v : ℂ => v ^ m - u ^ m) u = ((1 : ℤ) : WithTop ℤ) :=
    order_sub_eq_one_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v : ℂ => v ^ m) (Eventually.of_forall fun v => contDiffAt_id.pow _)
      (by simp [hm, hu]))
  have ha : AnalyticAt ℂ (fun v : ℂ => v ^ m) u := by fun_prop
  have h2 : RiemannSurface.order (fun v : ℂ => v ^ m) u = 0 := by
    rw [order_eq_of_plane, ha.meromorphicOrderAt_eq,
      ha.analyticOrderAt_eq_zero.2 (pow_ne_zero m hu)]
    rfl
  simp only [logOrder, coordinate_coe]
  rw [h1, h2]
  simp

variable [CompactSpace X]

/-- **The degree of `d log f`**, for a map that is constant on no component. -/
theorem finsum_logOrder (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hne : ∀ x, ¬∀ y ∈ connectedComponent x, f y = f x) :
    (support (logOrder f)).Finite ∧ ∑ᶠ x, logOrder f x = ∑ᶠ K : ConnectedComponents X,
      (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2) := by
  set F : X → ℂ := fun y => coordinate (f y) with hF
  have hm : RiemannSurface.MeromorphicOn F univ := fun y _ => (order_coordinate hf y).1
  have hne' : ∀ a x, RiemannSurface.order (fun y => F y - a) x ≠ ⊤ := fun a x h =>
    hne x (eq_of_order_sub_eq_top hf h)
  have hne0 : ∀ x, RiemannSurface.order F x ≠ ⊤ := fun x => by simpa using hne' 0 x
  have hfin0 := finite_setOf_order_ne_zero hm hne0
  have hneg : ∀ x, f x = (∞ : OnePoint ℂ) → RiemannSurface.order F x < 0 := fun x hx =>
    (order_coordinate hf x).2 hx (hne0 x)
  have hfin : (f ⁻¹' {(∞ : OnePoint ℂ)}).Finite := hfin0.subset fun x hx => (hneg x hx).ne
  have hhol : ∀ x ∉ hfin.toFinset, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := fun x hx =>
    mdifferentiableAt_coordinate (hf x) fun h => hx (hfin.mem_toFinset.2 h)
  have hneg' : ∀ p ∈ hfin.toFinset, RiemannSurface.order F p < 0 := fun p hp =>
    hneg p (hfin.mem_toFinset.1 hp)
  have hfin1 := finite_setOf_order_sub_ne_one hhol hneg' fun x => hne' _ x
  have hsum := sum_ramification_eq hhol hneg' (Q := hfin1.toFinset) (fun x _ => hne' _ x)
    fun x hx => by simpa using hx
  have h1 : support (StableMappingClass.Moduli.ramification F) ⊆ hfin1.toFinset := fun x hx => by
    rw [Finite.coe_toFinset]
    exact fun h => hx (by simp [StableMappingClass.Moduli.ramification, h])
  have h2 : (support fun x => (RiemannSurface.order F x).untop₀) ⊆ hfin0.toFinset := fun x hx => by
    rw [Finite.coe_toFinset]
    exact fun h => hx (by simp [h])
  refine ⟨((hfin1.toFinset.finite_toSet.subset h1).union
    (hfin0.toFinset.finite_toSet.subset h2)).subset (support_sub _ _), ?_⟩
  rw [← hsum, ← finsum_eq_sum_of_support_subset _ h1,
    ← sub_zero (∑ᶠ x, StableMappingClass.Moduli.ramification F x), ← finsum_order_eq_zero hm hne0]
  exact finsum_sub_distrib (hfin1.toFinset.finite_toSet.subset h1)
    (hfin0.toFinset.finite_toSet.subset h2)

/-- The union of the components on which a map is constant. -/
def constPart (f : X → OnePoint ℂ) : Set X :=
  {x | ∀ y ∈ connectedComponent x, f y = f x}

omit [RiemannSurface X] [CompactSpace X] in
/-- These components are an open and closed part. -/
theorem isClopen_constPart (f : X → OnePoint ℂ) : IsClopen (constPart f) := by
  have h := (isClopen_setOf_not_const f).compl
  rwa [show {x | ¬∀ y ∈ connectedComponent x, f y = f x}ᶜ = constPart f from
    ext fun x => not_not] at h

omit [RiemannSurface X] in
/-- A map is constant on finitely many components. -/
theorem finite_connectedComponents_constPart (f : X → OnePoint ℂ) :
    Finite (ConnectedComponents (constPart f)) :=
  have h := isClopen_constPart f
  let V : TopologicalSpace.Opens X := ⟨constPart f, h.isOpen⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  finite_connectedComponents V

omit [CompactSpace X] in
/-- A holomorphic map is constant on the components where it is locally constant. -/
theorem mem_constPart_iff (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    x ∈ constPart f ↔ ∀ᶠ y in 𝓝 x, f y = f x := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  refine ⟨fun h => ?_, fun h y hy => apply_eq_of_eventuallyEq hf
    (mdifferentiable_const (c := f x)) h hy⟩
  filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy using h y hy

/-- The degree of `d log f` and the components on which `f` is constant. -/
theorem negEuler_eq_finsum_add (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    {x ∈ (constPart f)ᶜ | logOrder f x ≠ 0}.Finite ∧
      negEuler X = ∑ᶠ x ∈ (constPart f)ᶜ, logOrder f x + negEuler (constPart f) := by
  have hcl := isClopen_constPart f
  let U : TopologicalSpace.Opens X := ⟨(constPart f)ᶜ, hcl.compl.isOpen⟩
  let V : TopologicalSpace.Opens X := ⟨constPart f, hcl.isOpen⟩
  have hUc : CompactSpace U := isCompact_iff_compactSpace.1 hcl.compl.isClosed.isCompact
  have hVc : CompactSpace V := isCompact_iff_compactSpace.1 hcl.isClosed.isCompact
  have hUe : IsOpenEmbedding ((↑) : U → X) := U.isOpen.isOpenEmbedding_subtypeVal
  have := finite_connectedComponents X
  have := finite_connectedComponents U
  have : Finite (ConnectedComponents (constPart f)) := finite_connectedComponents V
  have hlog : ∀ x : U, logOrder (fun y : U => f y) x = logOrder f x := fun x =>
    logOrder_comp (Manifold.isLocalDiffeomorph_subtype_val U x) f
  have hUd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : U → X) :=
    (contMDiff_subtype_val (n := (1 : WithTop ℕ∞))).mdifferentiable (by simp)
  obtain ⟨h1, h2⟩ := finsum_logOrder (f := fun y : U => f y) (hf.comp hUd)
    fun x h => x.2 fun y hy => by
      rw [← image_connectedComponent_eq hUe (by
        rw [Subtype.range_coe]
        exact hcl.compl.isClosed)] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact h y hy
  simp only [hlog] at h2
  refine ⟨(h1.image ((↑) : U → X)).subset fun x hx => ⟨⟨x, hx.1⟩, ?_, rfl⟩, ?_⟩
  · exact (hlog ⟨x, hx.1⟩).trans_ne hx.2
  · have h3 := finsum_set_coe_eq_finsum_mem (f := logOrder f) (constPart f)ᶜ
    rw [← h3, negEuler_eq_add hUe (V.isOpen.isOpenEmbedding_subtypeVal)
      (fun a b h => a.2 (h ▸ b.2)) fun y => ?_]
    · exact congrArg (· + _) h2.symm
    · by_cases hy : y ∈ constPart f
      · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩

end GromovWitten

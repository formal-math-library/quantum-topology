/-
Flat structures given by local gauges and principal bundles with discrete structure group.
-/
import Canon.Lemmas.Links2.LocalGauges.Parallel
import Canon.FiniteGauge.PrincipalBundle

/-!
# Flat structures and principal bundles with discrete structure group

Let `P` be a principal `G`-bundle over `X` for the discrete group `G`, with a point `S x` chosen in
the fibre over every `x`.  Local gauges `g` belong to `P` and `S` when the points `S x · (g x)⁻¹`
form continuous local sections of `P`.

* `Published2.LocalGauges.exists_bundle`: all local gauges belong to a bundle with chosen points.
* `Published2.LocalGauges.exists_of_bundle`: every bundle with chosen points has local gauges.
* `Published2.LocalGauges.isFlatSection_pullback_iff_continuous`: flat sections are continuous
  sections of the bundle.
-/

open Filter Topology MulOpposite FiniteGauge

universe u v w

namespace Published2.LocalGauges

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The right action of the group on the covering space of a local cocycle. -/
@[reducible] def mulActionTotal (φ : X → X → G) : MulAction Gᵐᵒᵖ (IsLocalCocycle.Total φ) where
  smul h e := ⟨e.point, h.unop⁻¹ * e.value⟩
  one_smul e := by
    change (⟨e.point, 1⁻¹ * e.value⟩ : IsLocalCocycle.Total φ) = e
    simp
  mul_smul h h' e := by
    change (⟨e.point, (h'.unop * h.unop)⁻¹ * e.value⟩ : IsLocalCocycle.Total φ) =
      ⟨e.point, h.unop⁻¹ * (h'.unop⁻¹ * e.value)⟩
    rw [mul_inv_rev, mul_assoc]

/-- The flat bundle of a flat structure given by local gauges: the covering space of its
cocycle. -/
noncomputable def bundle (A : LocalGauges ι X G) : PrincipalBundleB G X where
  TotalSpace := IsLocalCocycle.Total A.cocycle
  mulAction := mulActionTotal A.cocycle
  proj := IsLocalCocycle.Total.point
  isQuotientCoveringMap := by
    let := mulActionTotal A.cocycle
    refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
      ⟨A.isLocalCocycle.isCoveringMap, fun x => ⟨⟨x, 1⟩, rfl⟩,
        ⟨fun h => IsLocalCocycle.continuous_mul_left h.unop⁻¹⟩, ⟨fun h h' e he => ?_⟩, ?_⟩
    · have he' : h.unop⁻¹ * e.value = h'.unop⁻¹ * e.value := congrArg IsLocalCocycle.Total.value he
      exact unop_injective (inv_injective (mul_right_cancel he'))
    · rintro ⟨x, g⟩ ⟨y, g'⟩
      constructor
      · rintro rfl
        exact ⟨op (g' * g⁻¹), by
          change (⟨x, (g' * g⁻¹)⁻¹ * g'⟩ : IsLocalCocycle.Total A.cocycle) = ⟨x, g⟩
          simp⟩
      · rintro ⟨h, he⟩
        exact (congrArg IsLocalCocycle.Total.point he).symm

/-- A map to the covering space of a local cocycle is continuous when it is continuous below and
its second component changes by the cocycle. -/
theorem continuous_total_mk {φ : X → X → G} {T : Type*} [TopologicalSpace T] {f : T → X}
    (hf : Continuous f) {v : T → G}
    (hv : ∀ t, ∀ᶠ t' in 𝓝 t, v t' = v t * φ (f t) (f t')) :
    Continuous fun t => (⟨f t, v t⟩ : IsLocalCocycle.Total φ) := by
  refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 fun t ht => ?_
  filter_upwards [hf.continuousAt.eventually (hO _ ht), hv t] with t' h1 h2
  change (⟨f t', v t'⟩ : IsLocalCocycle.Total φ) ∈ O
  rw [h2]
  exact h1

/-- Every flat structure given by local gauges `g` belongs to a principal bundle with discrete
structure group and a point `S x` chosen in every fibre: the points `S x · (g x)⁻¹` form continuous
local sections. -/
theorem exists_bundle (A : LocalGauges ι X G) :
    ∃ (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x}), ∀ i,
      Continuous fun x : A.baseSet i => op (A.gauge i x)⁻¹ • (S x : P.TotalSpace) := by
  refine ⟨A.bundle, fun x => ⟨⟨x, 1⟩, rfl⟩, fun i => ?_⟩
  have h : Continuous fun x : A.baseSet i =>
      (⟨x, ((A.gauge i x)⁻¹)⁻¹ * 1⟩ : IsLocalCocycle.Total A.cocycle) :=
    continuous_total_mk continuous_subtype_val fun x =>
      (continuous_subtype_val.continuousAt.eventually (A.eventually_cocycle_eq x.2)).mono
        fun y ⟨_, hy⟩ => by rw [hy]; simp
  exact h

/-- Two continuous maps to the total space of a bundle that lie over the same map to the base
differ by a locally constant function to the group. -/
theorem isLocallyConstant_of_continuous (P : PrincipalBundleB G X) {T : Type*}
    [TopologicalSpace T] {σ σ' : T → P.TotalSpace} (hσ : Continuous σ) (hσ' : Continuous σ')
    {c : T → G} (hc : ∀ t, σ' t = op (c t) • σ t) : IsLocallyConstant c := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  have hP := P.isQuotientCoveringMap
  have := hP.toContinuousConstSMul
  have := hP.isCancelSMul
  obtain ⟨U, hU, htU, hinj⟩ := hP.isCoveringMap.isLocalHomeomorph.isLocallyInjective (σ' t)
  have h1 : Continuous fun s => op (c t) • σ s := hσ.const_smul _
  have h2 : op (c t) • σ t ∈ U := by rwa [← hc t]
  filter_upwards [hσ'.continuousAt.eventually (hU.mem_nhds htU),
    h1.continuousAt.eventually (hU.mem_nhds h2)] with s hs hs'
  have h3 : σ' s = op (c t) • σ s := hinj hs hs' (by rw [hc, hP.map_smul, hP.map_smul])
  rw [hc] at h3
  exact op_injective (IsCancelSMul.right_cancel _ _ _ h3)

/-- Every principal bundle with discrete structure group and a point `S x` chosen in every fibre
has local gauges `g`, for which the points `S x · (g x)⁻¹` form continuous local sections. -/
theorem exists_of_bundle (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∃ A : LocalGauges X X G, ∀ i,
      Continuous fun x : A.baseSet i => op (A.gauge i x)⁻¹ • (S x : P.TotalSpace) := by
  have hP := P.isQuotientCoveringMap
  choose φ hφ hφP using fun x => hP.isCoveringMap.isLocalHomeomorph (S x : P.TotalSpace)
  have hmem : ∀ i, ∀ x ∈ (φ i).target, P.proj ((φ i).symm x) = x := fun i x hx => by
    rw [hφP i]
    exact (φ i).right_inv hx
  let g : ∀ i, (φ i).target → G := fun i x =>
    unop (hP.fiberEquivGroup ⟨(φ i).symm x, hmem i x x.2⟩ (S x))
  have hg : ∀ i x, op (g i x)⁻¹ • (S x : P.TotalSpace) = (φ i).symm x := fun i x => by
    have h := hP.fiberEquivGroup_smul_self ⟨(φ i).symm x, hmem i x x.2⟩ (e' := S x)
    rw [op_inv, inv_smul_eq_iff]
    exact h.symm
  have hc : ∀ i, Continuous fun x : (φ i).target => op (g i x)⁻¹ • (S x : P.TotalSpace) :=
    fun i => by
      simp only [hg]
      exact continuousOn_iff_continuous_domRestrict.1 (φ i).continuousOn_symm
  refine ⟨⟨fun i => (φ i).target, fun i => (φ i).open_target, fun x => ⟨x, ?_⟩, g,
    fun i j => ?_⟩, hc⟩
  · have h := (φ x).map_source (hφ x)
    rw [← hφP x, (S x).2] at h
    exact h
  · refine isLocallyConstant_of_continuous P
      ((hc i).comp (f := fun x : ↥((φ i).target ∩ (φ j).target) => ⟨x, x.2.1⟩) (by fun_prop))
      ((hc j).comp (f := fun x : ↥((φ i).target ∩ (φ j).target) => ⟨x, x.2.2⟩) (by fun_prop))
      fun x => ?_
    simp only [Function.comp_apply, ← mul_smul, ← op_mul]
    simp

variable {A : LocalGauges ι X G} {P : PrincipalBundleB G X} {S : ∀ x, P.proj ⁻¹' {x}}

/-- If local gauges belong to a bundle with a point `S x` chosen in every fibre, a function `s` is
a flat section of the pullback along `f` when `S (f t) · (s t)⁻¹` is a continuous lift of `f`. -/
theorem isFlatSection_pullback_iff_continuous {T : Type*} [TopologicalSpace T] (f : C(T, X))
    (s : T → G)
    (hA : ∀ i, Continuous fun x : A.baseSet i => op (A.gauge i x)⁻¹ • (S x : P.TotalSpace)) :
    (A.pullback f).IsFlatSection s ↔
      Continuous fun t => op (s t)⁻¹ • (S (f t) : P.TotalSpace) := by
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  have h1 : ∀ i, Continuous fun r : f ⁻¹' A.baseSet i =>
      op (A.gauge i ⟨f r, r.2⟩)⁻¹ • (S (f r) : P.TotalSpace) := fun i => by
    have h := (hA i).comp (f := fun r : f ⁻¹' A.baseSet i => ⟨f r, r.2⟩) (by fun_prop)
    exact h
  constructor
  · refine fun hs => continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨i, hi⟩ := A.exists_mem_baseSet (f t)
    have hopen : IsOpen (f ⁻¹' A.baseSet i) := (A.isOpen_baseSet i).preimage f.continuous
    refine (hopen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨t, hi⟩)).1
      (((h1 i).const_smul (op (s t * (A.gauge i ⟨f t, hi⟩)⁻¹)⁻¹)).continuousAt.congr ?_)
    refine ((IsLocallyConstant.iff_eventually_eq _).1 (hs i) ⟨t, hi⟩).mono fun r hr => ?_
    change s r * (A.gauge i ⟨f r, r.2⟩)⁻¹ = s t * (A.gauge i ⟨f t, hi⟩)⁻¹ at hr
    change op (s t * (A.gauge i ⟨f t, hi⟩)⁻¹)⁻¹ • op (A.gauge i ⟨f r, r.2⟩)⁻¹ •
      (S (f r) : P.TotalSpace) = op (s r)⁻¹ • (S (f r) : P.TotalSpace)
    rw [← hr, ← mul_smul, ← op_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]
  · refine fun hs i => isLocallyConstant_of_continuous P
      (hs.comp (f := fun r : f ⁻¹' A.baseSet i => (r : T)) continuous_subtype_val) (h1 i)
      fun r => ?_
    simp only [Function.comp_apply, ← mul_smul, ← op_mul]
    change op (A.gauge i ⟨f r, r.2⟩)⁻¹ • _ = op ((s r)⁻¹ * (s r * (A.gauge i ⟨f r, r.2⟩)⁻¹)) • _
    rw [inv_mul_cancel_left]

end Published2.LocalGauges

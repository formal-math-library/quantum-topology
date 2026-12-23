/-
Framed manifolds placed over a given map to Euclidean space.
-/
import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.TangleGeneral.SmoothGraph

/-!
# Placing a framed manifold over a map to Euclidean space

A framed manifold lies in some `ℝ^r × ℝ^n`.  Its last `n` coordinates are a matter of its place
only: for every smooth map `φ` from a framed manifold to `ℝ^n` the graph of `φ` is a copy of the
manifold whose last `n` coordinates are `φ`.

## Main definitions and results

* `FurtherNotions.IsSmoothMap`: smooth maps from a piece to a vector space.
* `FurtherNotions.exists_copy`: the copy of a framed manifold over a smooth map to `ℝ^n`.
-/

open Topology Set Filter HigherBord FactorizationHomology
open scoped ContDiff unitInterval

noncomputable section

namespace FurtherNotions

variable {n : ℕ}

/-- A map from a piece to `ℝ^n` is *smooth* if its composites with smooth maps from open subsets of
`ℝ^n` to the piece are smooth. -/
def IsSmoothMap (P : Piece n) (φ : P.pts → Fin n → ℝ) : Prop :=
  ∀ (r : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (g : U → P.pts),
    IsOpen U → ContDiffOn ℝ ∞ f U → (∀ y, P.incl (g y) = toInf r n (f y)) →
      ∃ f' : (Fin n → ℝ) → Fin n → ℝ, ContDiffOn ℝ ∞ f' U ∧ ∀ y : U, φ (g y) = f' y

namespace Placement

/-- The first `r` coordinates and the last `n` of a point of `ℝ^∞ × ℝ^n`. -/
def cut (r n : ℕ) (y : Inf n) : (Fin r → ℝ) × (Fin n → ℝ) := (fun i => y.1 i, y.2)

/-- The first `r` coordinates and the last `n` depend continuously on the point. -/
theorem continuous_cut (r n : ℕ) : Continuous (cut r n) := by
  unfold cut
  fun_prop

/-- Of a point with `s` coordinates in front, the first `r` are these, cut off or filled up with
zeros. -/
theorem cut_toInf {r s : ℕ} (p : (Fin s → ℝ) × (Fin n → ℝ)) :
    cut r n (toInf s n p) = padCLM s r n p :=
  Prod.ext (funext fun i => by
    by_cases h : (i : ℕ) < s <;> simp [cut, toInf, extendZero, padCLM, h]) rfl

/-- A point with `r` coordinates in front is determined by its first `r` coordinates and the last
`n`. -/
theorem cut_toInf_self {r : ℕ} (p : (Fin r → ℝ) × (Fin n → ℝ)) : cut r n (toInf r n p) = p :=
  Prod.ext (funext fun i => by simp [cut, toInf, extendZero]) rfl

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {N : ℕ}

/-- A map on a subset of a vector space is *smooth* if near each point of the subset it is the
restriction of a smooth map of the whole space. -/
def IsSmoothOn (S : Set E) (φ : E → Fin n → ℝ) : Prop :=
  ∀ x ∈ S, ∃ Φ : E → Fin n → ℝ, ContDiff ℝ ∞ Φ ∧ φ =ᶠ[𝓝[S] x] Φ

/-- A map on a submanifold is smooth if its composites with smooth maps to the submanifold are. -/
theorem isSmoothOn_of_forall [FiniteDimensional ℝ E] (hS : IsSubmanifold n S) {φ : E → Fin n → ℝ}
    (hφ : ∀ (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → E), IsOpen U → ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, f y ∈ S) → ContDiffOn ℝ ∞ (fun y => φ (f y)) U) : IsSmoothOn S φ := by
  intro x hx
  obtain ⟨c, F, hc, hF⟩ := hS x hx
  let K : Submodule ℝ E := LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)
  have hK : Module.finrank ℝ K = Module.finrank ℝ (Fin n → ℝ) := by
    have h := (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hF.2.1, finrank_top] at h
    simp only [Module.finrank_fin_fun] at h ⊢
    change c + Module.finrank ℝ K = _ at h
    omega
  obtain ⟨q, hq⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let κ : K ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq _ _ hK
  let p : E →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (κ.toLinearMap ∘ₗ q)
  have hp : Function.Bijective ((fderiv ℝ F x).prod p) := by
    have hinj : Function.Injective ((fderiv ℝ F x).prod p : E →ₗ[ℝ] (Fin c → ℝ) × (Fin n → ℝ)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : fderiv ℝ F x v = 0 := congrArg Prod.fst hv
      have h2 : κ (q v) = 0 := congrArg Prod.snd hv
      have h3 : q v = ⟨v, h1⟩ := LinearMap.congr_fun hq ⟨v, h1⟩
      exact congrArg Subtype.val (h3.symm.trans ((map_eq_zero_iff κ κ.injective).1 h2))
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
    simp [← hc]
  obtain ⟨V, B, g, hV, hxV, hB, hpB, hg, -, hgB, hgV⟩ := TangleGeneral.exists_smoothGraph hF hx p hp
  have hφg := hφ B g hB hg fun b hb => (hgB b hb).1.1
  obtain ⟨Φ, hΦ, W, hW, hxW, -, hΦW⟩ := exists_contDiff_eventuallyEq_of_contDiffAt
    (G := fun y => φ (g (p y))) (hB.preimage p.continuous) hpB fun y hy =>
      (hφg.contDiffAt (hB.mem_nhds hy)).comp y p.contDiff.contDiffAt
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
    mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)] with y hy hyV hyW
  rw [hΦW y hyW, (hgV y ⟨hy, hyV⟩).2]

/-- The graph of a map to `ℝ^n`, in coordinates `A` of the source. -/
def graphMap (A : E ≃L[ℝ] (Fin N → ℝ)) (φ : E → Fin n → ℝ) (x : E) :
    (Fin N → ℝ) × (Fin n → ℝ) := (A x, φ x)

variable (A : E ≃L[ℝ] (Fin N → ℝ)) {φ Φ : E → Fin n → ℝ} {x : E}

/-- The graph map of a smooth map is smooth. -/
theorem contDiff_graphMap (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (graphMap A Φ) :=
  A.contDiff.prodMk hΦ

/-- The derivative of the graph map is the derivative of the coordinates together with that of the
map. -/
theorem fderiv_graphMap (hΦ : ContDiff ℝ ∞ Φ) (x u : E) :
    fderiv ℝ (graphMap A Φ) x u = (A u, fderiv ℝ Φ x u) := by
  have h : HasFDerivAt (graphMap A Φ) ((A : E →L[ℝ] Fin N → ℝ).prod (fderiv ℝ Φ x)) x :=
    A.hasFDerivAt.prodMk (hΦ.differentiable (by simp) x).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The derivative of the graph map of a smooth map is injective. -/
theorem injective_fderiv_graphMap (hΦ : ContDiff ℝ ∞ Φ) (x : E) :
    Function.Injective (fderiv ℝ (graphMap A Φ) x) := fun u v h => by
  rw [fderiv_graphMap A hΦ, fderiv_graphMap A hΦ] at h
  exact A.injective (congrArg Prod.fst h)

/-- If two maps agree on `S` near `x`, then near `x` the graph of the second one over `S` lies in
the graph of the first. -/
theorem eventually_graphMap_mem (h : φ =ᶠ[𝓝[S] x] Φ) :
    ∀ᶠ z in 𝓝 x, z ∈ S → graphMap A Φ z ∈ graphMap A φ '' S := by
  filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz hzS
  exact ⟨z, hzS, Prod.ext rfl (hz hzS)⟩

/-- If two maps agree on `S` near `x`, then near the point over `x` the graph of the first one over
`S` lies in the graph of the second over `S` and any neighbourhood of `x`. -/
theorem eventually_mem_graphMap (h : φ =ᶠ[𝓝[S] x] Φ) {W : Set E} (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (graphMap A Φ x), y ∈ graphMap A φ '' S → y ∈ graphMap A Φ '' (S ∩ W) := by
  have ht : Tendsto (fun y : (Fin N → ℝ) × (Fin n → ℝ) => A.symm y.1) (𝓝 (graphMap A Φ x))
      (𝓝 x) := by
    have := (A.symm.continuous.comp continuous_fst).tendsto (graphMap A Φ x)
    simpa [graphMap, Function.comp_def] using this
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 h), ht.eventually hW]
  rintro _ hy hyW ⟨z, hzS, rfl⟩
  simp only [graphMap, ContinuousLinearEquiv.symm_apply_apply] at hy hyW
  exact ⟨z, ⟨hzS, hyW⟩, Prod.ext rfl (hy hzS).symm⟩

/-- Two maps that agree on `S` near a point of `S` have the same point of the graph there. -/
theorem graphMap_eq (h : φ =ᶠ[𝓝[S] x] Φ) (hx : x ∈ S) : graphMap A φ x = graphMap A Φ x :=
  Prod.ext rfl (h.eq_of_nhdsWithin hx)

/-- The graph of a smooth map on a submanifold is a submanifold. -/
theorem isSubmanifold_graphMap [FiniteDimensional ℝ E] (hS : IsSubmanifold n S)
    (hφ : IsSmoothOn S φ) : IsSubmanifold n (graphMap A φ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, F, hc, hF⟩ := hS x hx
  obtain ⟨Φ, hΦ, h⟩ := hφ x hx
  obtain ⟨c', F', hc', hF', -⟩ := hF.exists_image (contDiff_graphMap A hΦ)
    (injective_fderiv_graphMap A hΦ x) (eventually_graphMap_mem A h)
    fun W hW => eventually_mem_graphMap A h hW
  exact ⟨c', F', by omega, graphMap_eq A h hx ▸ hF'⟩

/-- A smooth map on a subset and its graph are continuous. -/
theorem continuous_graphMap (hφ : IsSmoothOn S φ) : Continuous fun x : S => graphMap A φ x := by
  refine (A.continuous.comp continuous_subtype_val).prodMk
    (continuous_iff_continuousAt.2 fun x => ?_)
  obtain ⟨Φ, hΦ, h⟩ := hφ x x.2
  refine (hΦ.continuous.comp continuous_subtype_val).continuousAt.congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_nhdsWithin_iff.1 h)]
    with y hy
  exact (hy y.2).symm

/-- The derivative of a smooth map on a subset at a point, as a map of the whole space that is
determined on tangent vectors. -/
def deriv (hφ : IsSmoothOn S φ) (x : S) : E →L[ℝ] (Fin n → ℝ) :=
  fderiv ℝ (hφ x x.2).choose x

/-- On tangent vectors the derivative of a smooth map on a submanifold is that of every smooth
extension. -/
theorem deriv_apply [FiniteDimensional ℝ E] (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ) (x : S)
    (hΦ : ContDiff ℝ ∞ Φ) (h : φ =ᶠ[𝓝[S] x.1] Φ) {u : E} (hu : u ∈ tangentSpace S x.1) :
    deriv hφ x u = fderiv ℝ Φ x u := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, -, hF⟩ := hS x x.2
  have hu' : u ∈ tangentConeAt ℝ S x.1 := coe_tangentSpace_eq_tangentConeAt hF x.2 ▸ hu
  obtain ⟨h₁, h₂⟩ := (hφ x x.2).choose_spec
  have hd₁ := (h₁.differentiable (by simp) x.1).hasFDerivAt.hasFDerivWithinAt (s := S)
  have hd₂ := (hΦ.differentiable (by simp) x.1).hasFDerivAt.hasFDerivWithinAt (s := S)
  exact (hd₁.congr_of_eventuallyEq h₂ (h₂.eq_of_nhdsWithin x.2)).unique_on
    (hd₂.congr_of_eventuallyEq h (h.eq_of_nhdsWithin x.2)) hu'

/-- The tangent vectors of a graph. -/
theorem mem_tangentSpace_graphMap_iff [FiniteDimensional ℝ E] (hS : IsSubmanifold n S)
    (hφ : IsSmoothOn S φ) (x : S) (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    v ∈ tangentSpace (graphMap A φ '' S) (graphMap A φ x) ↔
      ∃ u ∈ tangentSpace S x.1, (A u, deriv hφ x u) = v := by
  obtain ⟨c, F, hc, hF⟩ := hS x x.2
  obtain ⟨Φ, hΦ, h⟩ := hφ x x.2
  rw [graphMap_eq A h x.2, tangentSpace_image hF x.2 (contDiff_graphMap A hΦ)
    (injective_fderiv_graphMap A hΦ x) (eventually_graphMap_mem A h)
    fun W hW => eventually_mem_graphMap A h hW, Submodule.mem_map]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [deriv_apply hS hφ x hΦ h hu]
  exact (congrArg (· = v) (fderiv_graphMap A hΦ x u)).to_iff

/-- The derivative of a smooth map on a submanifold is continuous on tangent vectors. -/
theorem continuous_deriv [FiniteDimensional ℝ E] (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ) :
    Continuous fun p : {p : S × E // p.2 ∈ tangentSpace S p.1.1} => deriv hφ p.1.1 p.1.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨Φ, hΦ, h⟩ := hφ p₀.1.1 p₀.1.1.2
  have hpr : Continuous fun p : {p : S × E // p.2 ∈ tangentSpace S p.1.1} => p.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hc : Continuous fun p : {p : S × E // p.2 ∈ tangentSpace S p.1.1} =>
      fderiv ℝ Φ p.1.1.1 p.1.2 :=
    ((hΦ.continuous_fderiv (by simp)).comp hpr).clm_apply
      (continuous_snd.comp continuous_subtype_val)
  refine hc.continuousAt.congr ?_
  have h' : ∀ᶠ y in 𝓝[S] p₀.1.1.1, φ =ᶠ[𝓝[S] y] Φ := eventually_eventually_nhdsWithin.2 h
  filter_upwards [hpr.continuousAt.eventually (eventually_nhdsWithin_iff.1 h')] with p hp
  exact (deriv_apply hS hφ p.1.1 hΦ (hp p.1.1.2) p.2).symm

end Graph

variable {r N : ℕ} {S : Set ((Fin r → ℝ) × (Fin n → ℝ))}
  {φ : (Fin r → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
  (A : ((Fin r → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin N → ℝ))

/-- The point of the submanifold below a point of a graph. -/
def below (y : graphMap A φ '' S) : S :=
  ⟨A.symm y.1.1, by
    obtain ⟨_, x, hx, rfl⟩ := y
    simpa [graphMap] using hx⟩

/-- The point below the point of the graph over `x` is `x`. -/
theorem below_graphMap (x : S) (h : graphMap A φ x ∈ graphMap A φ '' S) :
    below A ⟨graphMap A φ x, h⟩ = x :=
  Subtype.ext (A.symm_apply_apply x.1)

/-- A point of the graph is the point of the graph over the point below it. -/
theorem graphMap_below (y : graphMap A φ '' S) : graphMap A φ (below A y) = y.1 := by
  obtain ⟨_, x, hx, rfl⟩ := y
  exact congrArg (fun z : S => graphMap A φ z) (below_graphMap A ⟨x, hx⟩ _)

/-- The point below a point of the graph depends continuously on it. -/
theorem continuous_below : Continuous (below A : graphMap A φ '' S → S) :=
  (A.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _

/-- Tangent vectors of a graph are tangent vectors of the submanifold below. -/
def tangentBelow (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ) (y : graphMap A φ '' S) :
    tangentSpace (graphMap A φ '' S) y.1 ≃ₗ[ℝ] tangentSpace S (below A y).1 :=
  LinearEquiv.ofBijective
    (((A.symm : (Fin N → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) ∘ₗ
      LinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ)).restrict fun v hv => by
        rw [← graphMap_below A y, mem_tangentSpace_graphMap_iff A hS hφ] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        simpa using hu) (by
    have hmem : ∀ v, v ∈ tangentSpace (graphMap A φ '' S) y.1 ↔
        ∃ u ∈ tangentSpace S (below A y).1, (A u, deriv hφ (below A y) u) = v := fun v => by
      rw [← mem_tangentSpace_graphMap_iff A hS hφ, graphMap_below A y]
    refine ⟨fun v w h => ?_, fun u => ⟨⟨(A u, deriv hφ (below A y) u), (hmem _).2 ⟨u, u.2, rfl⟩⟩,
      Subtype.ext (A.symm_apply_apply u.1)⟩⟩
    obtain ⟨u, hu, hv⟩ := (hmem _).1 v.2
    obtain ⟨u', hu', hw⟩ := (hmem _).1 w.2
    have h' : A.symm v.1.1 = A.symm w.1.1 := congrArg Subtype.val h
    rw [← hv, ← hw, A.symm_apply_apply, A.symm_apply_apply] at h'
    subst h'
    exact Subtype.ext (hv.symm.trans hw))

/-- Tangent vectors at the points of a submanifold. -/
abbrev Tangents {r : ℕ} (S : Set ((Fin r → ℝ) × (Fin n → ℝ))) : Type :=
  {p : S × ((Fin r → ℝ) × (Fin n → ℝ)) // p.2 ∈ tangentSpace S p.1.1}

/-- The tangent bundle of a graph is that of the submanifold below. -/
def tangentsBelow (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ) :
    Tangents (graphMap A φ '' S) ≃ₜ Tangents S where
  toFun p := ⟨(below A p.1.1, A.symm p.1.2.1), (tangentBelow A hS hφ p.1.1 ⟨p.1.2, p.2⟩).2⟩
  invFun p := ⟨(⟨graphMap A φ p.1.1, mem_image_of_mem _ p.1.1.2⟩, (A p.1.2, deriv hφ p.1.1 p.1.2)),
    (mem_tangentSpace_graphMap_iff A hS hφ p.1.1 _).2 ⟨_, p.2, rfl⟩⟩
  left_inv p := by
    obtain ⟨⟨⟨_, x, hx, rfl⟩, v⟩, hv⟩ := p
    obtain ⟨u, hu, rfl⟩ := (mem_tangentSpace_graphMap_iff A hS hφ ⟨x, hx⟩ v).1 hv
    refine Subtype.ext (Prod.ext (Subtype.ext (graphMap_below A _)) ?_)
    change (A (A.symm (A u)), deriv hφ (below A ⟨graphMap A φ x, _⟩) (A.symm (A u))) = _
    rw [A.symm_apply_apply]
    exact congrArg (fun z => (A u, deriv hφ z u)) (below_graphMap A ⟨x, hx⟩ _)
  right_inv p := Subtype.ext (Prod.ext (below_graphMap A p.1.1 _) (A.symm_apply_apply p.1.2))
  continuous_toFun := (((continuous_below A).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
    (A.symm.continuous.comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun p : Tangents S => p.1.1 := continuous_fst.comp continuous_subtype_val
    exact ((((continuous_graphMap A hφ).comp h).subtype_mk _).prodMk
      ((A.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_deriv hS hφ))).subtype_mk _

/-- A submanifold and its graph have the same points. -/
def aboveHomeomorph (hφ : IsSmoothOn S φ) : S ≃ₜ (graphMap A φ '' S : Set _) where
  toFun x := ⟨graphMap A φ x, mem_image_of_mem _ x.2⟩
  invFun := below A
  left_inv x := below_graphMap A x _
  right_inv y := Subtype.ext (graphMap_below A y)
  continuous_toFun := (continuous_graphMap A hφ).subtype_mk _
  continuous_invFun := continuous_below A

variable (ψ : ∀ y : S, tangentSpace S (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ))

/-- The framing of a graph that comes from the submanifold below. -/
def framing (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ) (y : graphMap A φ '' S) :
    tangentSpace (graphMap A φ '' S) y.1 ≃ₗ[ℝ] (Fin n → ℝ) :=
  (tangentBelow A hS hφ y).trans (ψ (below A y))

/-- The framing graph of a graph with the framing of the submanifold below. -/
def framedGraph (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ) : FrGraph n :=
  {g | ∃ (y : graphMap A φ '' S) (v : tangentSpace (graphMap A φ '' S) y.1),
    g = (toInf N n y, toInf N n v, framing A ψ hS hφ y v)}

/-- The graph of a smooth map on a framed submanifold, with the framing from below, is a framed
submanifold. -/
theorem isFramingGraph_framedGraph (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ)
    (hψ : IsHomeomorph fun p : Tangents S => ((p.1.1, ψ p.1.1 ⟨p.1.2, p.2⟩) : S × (Fin n → ℝ))) :
    IsFramingGraph (framedGraph A ψ hS hφ) := by
  refine ⟨N, graphMap A φ '' S, framing A ψ hS hφ, isSubmanifold_graphMap A hS hφ, ?_, rfl⟩
  let e := (tangentsBelow A hS hφ).trans (hψ.homeomorph.trans
    ((aboveHomeomorph A hφ).prodCongr (Homeomorph.refl (Fin n → ℝ))))
  have h : (fun p : Tangents (graphMap A φ '' S) => ((p.1.1, framing A ψ hS hφ p.1.1 ⟨p.1.2, p.2⟩) :
      (graphMap A φ '' S : Set _) × (Fin n → ℝ))) = e :=
    funext fun p => Prod.ext (Subtype.ext (graphMap_below A p.1.1).symm) rfl
  exact h ▸ e.isHomeomorph

/-- Equal tangent vectors at equal points have the same coordinates in the framing. -/
theorem framing_eq_of_eq {x x' : S} (h : x = x') {u : tangentSpace S x.1}
    {u' : tangentSpace S x'.1} (hu : u.1 = u'.1) : ψ x u = ψ x' u' := by
  subst h
  exact congrArg _ (Subtype.ext hu)

/-- The triples of a graph are those of the submanifold below, moved up. -/
theorem mem_framedGraph_iff (hS : IsSubmanifold n S) (hφ : IsSmoothOn S φ)
    (g : Inf n × Inf n × (Fin n → ℝ)) : g ∈ framedGraph A ψ hS hφ ↔
      ∃ (x : S) (u : tangentSpace S x.1), g = (toInf N n (graphMap A φ x),
        toInf N n (A u, deriv hφ x u), ψ x u) := by
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, ⟨v, hv⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (mem_tangentSpace_graphMap_iff A hS hφ ⟨x, hx⟩ v).1 hv
    exact ⟨⟨x, hx⟩, ⟨u, hu⟩, Prod.ext rfl (Prod.ext rfl
      (framing_eq_of_eq ψ (below_graphMap A ⟨x, hx⟩ _) (A.symm_apply_apply u)))⟩
  · rintro ⟨x, u, rfl⟩
    exact ⟨⟨graphMap A φ x, mem_image_of_mem _ x.2⟩, ⟨(A u, deriv hφ x u),
      (mem_tangentSpace_graphMap_iff A hS hφ x _).2 ⟨u, u.2, rfl⟩⟩, Prod.ext rfl (Prod.ext rfl
        (framing_eq_of_eq ψ (below_graphMap A x _) (A.symm_apply_apply u.1)).symm)⟩

end Placement

open Placement

/-- **Framed manifolds may be placed over any smooth map to Euclidean space.**  For every smooth map
`φ` from a framed manifold `M` to `ℝ^n` there is a copy of `M` whose last `n` coordinates are `φ`: a
framed manifold with framed embeddings from and to `M` that are inverse to each other. -/
theorem exists_copy (M : FramedManifold n) (φ : M.support → Fin n → ℝ)
    (hφ : IsSmoothMap (Sum.inr M : Piece n) φ) :
    ∃ (M' : FramedManifold n) (e : Emb1 (Sum.inr M : Piece n) (Sum.inr M'))
      (e' : Emb1 (Sum.inr M' : Piece n) (Sum.inr M)),
      e'.comp e = Emb1.id _ ∧ e.comp e' = Emb1.id _ ∧
        ∀ p : M.support, (Piece.incl (Sum.inr M' : Piece n) (e.map p)).2 = φ p := by
  classical
  obtain ⟨r, S, ψ, hS, hψ, hG⟩ := M.isFramingGraph
  have hGi : ∀ g, g ∈ M.graph ↔ ∃ (x : S) (u : tangentSpace S x.1),
      g = (toInf r n x, toInf r n u, ψ x u) := fun g => hG ▸ Iff.rfl
  have hmem : ∀ y : Inf n, y ∈ M.support ↔ ∃ x : S, toInf r n x = y := fun y => by
    constructor
    · rintro ⟨u, v, h⟩
      obtain ⟨x, w, hx⟩ := (hGi _).1 h
      exact ⟨x, (congrArg Prod.fst hx).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨toInf r n (0 : tangentSpace S x.1), ψ x 0, (hGi _).2 ⟨x, 0, rfl⟩⟩
  let φ' : (Fin r → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun x =>
    if h : toInf r n x ∈ M.support then φ ⟨_, h⟩ else 0
  have hφ'S : ∀ x : S, φ' x = φ ⟨_, (hmem _).2 ⟨x, rfl⟩⟩ := fun x => dif_pos _
  have hφ' : IsSmoothOn S φ' := isSmoothOn_of_forall hS fun U f hU hf hfS => by
    obtain ⟨f', hf', h⟩ := hφ r U f (fun y => ⟨_, (hmem _).2 ⟨⟨f y, hfS y y.2⟩, rfl⟩⟩) hU hf
      fun _ => rfl
    exact hf'.congr fun y hy => (hφ'S ⟨f y, hfS y hy⟩).trans (h ⟨y, hy⟩)
  let A : ((Fin r → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin (r + n) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let M' : FramedManifold n := ⟨framedGraph A ψ hS hφ', isFramingGraph_framedGraph A ψ hS hφ' hψ⟩
  have hG' : ∀ g, g ∈ M'.graph ↔ ∃ (x : S) (u : tangentSpace S x.1),
      g = (toInf (r + n) n (graphMap A φ' x), toInf (r + n) n (A u, deriv hφ' x u), ψ x u) :=
    mem_framedGraph_iff A ψ hS hφ'
  -- the points of the two manifolds
  let pt : M.support → S := fun p => ⟨cut r n p, by
    obtain ⟨x, hx⟩ := (hmem _).1 p.2
    rw [← hx, cut_toInf_self]
    exact x.2⟩
  have hpt : ∀ (p : M.support) (x : S), (p : Inf n) = toInf r n x → pt p = x := fun p x hx =>
    Subtype.ext ((congrArg (cut r n) hx).trans (cut_toInf_self _))
  have hpt' : ∀ p : M.support, toInf r n (pt p) = (p : Inf n) := fun p => by
    obtain ⟨x, hx⟩ := (hmem _).1 p.2
    rw [hpt p x hx.symm, hx]
  have hφpt : ∀ p : M.support, φ' (pt p) = φ p := fun p =>
    (hφ'S _).trans (congrArg φ (Subtype.ext (hpt' p)))
  have hmem' : ∀ x : S, toInf (r + n) n (graphMap A φ' x) ∈ M'.support := fun x =>
    ⟨_, _, (hG' _).2 ⟨x, 0, rfl⟩⟩
  have hmem'' : ∀ q : M'.support, ∃ x : S, (q : Inf n) = toInf (r + n) n (graphMap A φ' x) := by
    rintro ⟨q, u, v, h⟩
    obtain ⟨x, w, hx⟩ := (hG' _).1 h
    exact ⟨x, congrArg Prod.fst hx⟩
  have hback : ∀ x : S, A.symm (cut (r + n) n (toInf (r + n) n (graphMap A φ' x))).1 = x := by
    intro x
    rw [cut_toInf_self]
    exact A.symm_apply_apply x.1
  have hinv : ∀ q : M'.support, toInf r n (A.symm (cut (r + n) n q).1) ∈ M.support := fun q => by
    obtain ⟨x, hx⟩ := hmem'' q
    rw [hx, hback]
    exact (hmem _).2 ⟨x, rfl⟩
  let E : M.support ≃ₜ M'.support :=
    { toFun := fun p => ⟨toInf (r + n) n (graphMap A φ' (pt p)), hmem' _⟩
      invFun := fun q => ⟨toInf r n (A.symm (cut (r + n) n q).1), hinv q⟩
      left_inv := fun p => Subtype.ext ((congrArg (toInf r n) (hback _)).trans (hpt' p))
      right_inv := fun q => by
        obtain ⟨x, hx⟩ := hmem'' q
        refine Subtype.ext (Eq.trans ?_ hx.symm)
        refine congrArg (fun z : S => toInf (r + n) n (graphMap A φ' z)) (hpt _ x ?_)
        exact congrArg (toInf r n)
          ((congrArg (fun z => A.symm (cut (r + n) n z).1) hx).trans (hback x))
      continuous_toFun := ((continuous_toInf _ _).comp ((continuous_graphMap A hφ').comp
        (((continuous_cut r n).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := ((continuous_toInf _ _).comp (A.symm.continuous.comp (continuous_fst.comp
        ((continuous_cut _ n).comp continuous_subtype_val)))).subtype_mk hinv }
  have he : IsEmb1 (Sum.inr M) (Sum.inr M') (⟨E, E.continuous⟩ : C(M.support, M'.support)) 1 := by
    refine ⟨E.isOpenEmbedding, fun _ => rfl, fun s U f g hU hf hg => ?_⟩
    obtain ⟨f₁, hf₁, h₁⟩ := hφ s U f g hU hf hg
    have hx : ∀ y : U, (pt (g y)).1 = padCLM s r n (f y) := fun y =>
      (congrArg (cut r n) (hg y)).trans (cut_toInf _)
    refine ⟨r + n, fun y => (A (padCLM s r n (f y)), f₁ y),
      ((A.contDiff.comp (padCLM s r n).contDiff).comp_contDiffOn hf).prodMk hf₁, fun y => ⟨?_, ?_⟩⟩
    · exact congrArg (toInf (r + n) n)
        (Prod.ext (congrArg A (hx y)) ((hφpt (g y)).trans (h₁ y)))
    · intro v w hw
      obtain ⟨x, u, hxu⟩ := (hGi _).1 hw
      have hgx : pt (g y) = x := hpt _ x (congrArg Prod.fst hxu)
      have hu : padCLM s r n (fderiv ℝ f y v) = u.1 :=
        (cut_toInf _).symm.trans ((congrArg (fun g => cut r n g.2.1) hxu).trans (cut_toInf_self _))
      have hdf : HasFDerivAt f (fderiv ℝ f y) y.1 :=
        ((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt
      have hdf₁ : HasFDerivAt f₁ (fderiv ℝ f₁ y) y.1 :=
        ((hf₁.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt
      have hp := (padCLM s r n).hasFDerivAt.comp y.1 hdf
      obtain ⟨Φ, hΦ, hφΦ⟩ := hφ' x x.2
      have hxy : padCLM s r n (f y) = x.1 := (hx y).symm.trans (congrArg Subtype.val hgx)
      have hev : f₁ =ᶠ[𝓝 y.1] fun z => Φ (padCLM s r n (f z)) := by
        have ht : Tendsto (fun z => padCLM s r n (f z)) (𝓝 y.1) (𝓝 x.1) :=
          hxy ▸ hp.continuousAt
        filter_upwards [hU.mem_nhds y.2, ht.eventually (eventually_nhdsWithin_iff.1 hφΦ)]
          with z hz hz'
        have hzS := hx ⟨z, hz⟩
        rw [← h₁ ⟨z, hz⟩, ← hφpt, hzS]
        exact hz' (hzS ▸ (pt _).2)
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x.1) (padCLM s r n (f y)) :=
        hxy ▸ (hΦ.differentiable (by simp) _).hasFDerivAt
      have hd₁ : fderiv ℝ f₁ y v = deriv hφ' x u := by
        rw [((hΦd.comp y.1 hp).congr_of_eventuallyEq hev).fderiv, deriv_apply hS hφ' x hΦ hφΦ u.2,
          ← hu]
        rfl
      refine (hG' _).2 ⟨x, u, Prod.ext ?_ (Prod.ext ?_ (congrArg (fun g => g.2.2) hxu))⟩
      · exact congrArg (fun z : S => toInf (r + n) n (graphMap A φ' z)) hgx
      · have hd : HasFDerivAt (fun z => (A (padCLM s r n (f z)), f₁ z)) _ y.1 :=
          ((A : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (r + n) → ℝ)).hasFDerivAt.comp y.1
            hp).prodMk hdf₁
        exact (congrArg (fun T => toInf (r + n) n (T v)) hd.fderiv).trans
          (congrArg₂ (fun a b => toInf (r + n) n (a, b)) (congrArg A hu) hd₁)
  have he' : IsEmb1 (Sum.inr M') (Sum.inr M)
      (⟨E.symm, E.symm.continuous⟩ : C(M'.support, M.support)) 1 := by
    refine ⟨E.symm.isOpenEmbedding, fun _ => rfl, fun s U f g hU hf hg => ?_⟩
    let L : ((Fin s → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
      (A.symm : (Fin (r + n) → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)).comp
        ((ContinuousLinearMap.fst ℝ (Fin (r + n) → ℝ) (Fin n → ℝ)).comp (padCLM s (r + n) n))
    refine ⟨r, fun y => L (f y), L.contDiff.comp_contDiffOn hf, fun y => ⟨?_, fun v w hw => ?_⟩⟩
    · exact congrArg (fun z => toInf r n (A.symm z.1))
        ((congrArg (cut (r + n) n) (hg y)).trans (cut_toInf _))
    · obtain ⟨x, u, hxu⟩ := (hG' _).1 hw
      have hgx : (g y : Inf n) = toInf (r + n) n (graphMap A φ' x) := congrArg Prod.fst hxu
      have hu : L (fderiv ℝ f y v) = u.1 := by
        have h := (cut_toInf _).symm.trans
          ((congrArg (fun g => cut (r + n) n g.2.1) hxu).trans (cut_toInf_self _))
        exact (congrArg (fun z => A.symm z.1) h).trans (A.symm_apply_apply u.1)
      have hdf : HasFDerivAt f (fderiv ℝ f y) y.1 :=
        ((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt
      refine (hGi _).2 ⟨x, u, Prod.ext ?_ (Prod.ext ?_ (congrArg (fun g => g.2.2) hxu))⟩
      · exact congrArg (toInf r n)
          ((congrArg (fun z => A.symm (cut (r + n) n z).1) hgx).trans (hback x))
      · have hd : HasFDerivAt (fun z => L (f z)) _ y.1 := L.hasFDerivAt.comp y.1 hdf
        exact (congrArg (fun T => toInf r n (T v)) hd.fderiv).trans (congrArg (toInf r n) hu)
  refine ⟨M', ⟨(_, _), he⟩, ⟨(_, _), he'⟩, ?_, ?_, fun p => hφpt p⟩
  · exact Emb1.ext (ContinuousMap.ext fun p => E.symm_apply_apply p)
      (ContinuousMap.ext fun _ => one_mul _)
  · exact Emb1.ext (ContinuousMap.ext fun p => E.apply_symm_apply p)
      (ContinuousMap.ext fun _ => one_mul _)

end FurtherNotions

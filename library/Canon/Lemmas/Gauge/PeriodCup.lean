/-
The integral of the product of two closed twisted one-forms as a cup product of periods.
-/
import Canon.Lemmas.Analysis.TriangleCupIntegral
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.SingularHomology.PathChain
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Periods and the product of closed twisted one-forms

Two closed one-forms with values in a flat vector bundle have periods along all paths: functions
of paths that are additive up to the transport and that near every point are increments of
primitives.  For an invariant pairing `B` the integral over a smooth triangle of the two-form
`B(a ∧ b)` is the cup product of the periods on the edges `01` and `12`, corrected by the
coboundary of an iterated period of the edges; so over a two-cycle it is the cup product.

## Main results

* `Manifold.IsPeriodPairing`: the two-form is the product of the forms of the periods.
* `Manifold.IsPeriodPairing.integral_simplex`: the formula on a triangle.
* `Manifold.IsPeriodPairing.chainIntegral_eq`, `chainIntegral_eq_cup`: the formula on a chain and
  on a cycle.
* `Manifold.SmoothSimplex.periodCup_eq_vertexPath`: the cup product in the vertex paths.
-/

open Set Filter Topology MeasureTheory CategoryTheory Simplicial
open CubeTriangulation (iteratedIntegral)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {S : Type} [TopologicalSpace S] [ChartedSpace HM S]
  {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The data of two periods for a two-form: `z` and `z'` are twisted additive functions of paths,
invariant under homotopy, and near every point there are primitives `f`, `f'` with the increments
`ρ(g)(Δf)`, `ρ(g)(Δf')` as periods, for which the two-form is `B(df ∧ df')`. -/
structure IsPeriodPairing (τ : PathTransport S G) (ρ : G →* V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (β : (x : S) → TangentSpace IM x [⋀^Fin 2]→L[ℝ] ℝ)
    (z z' : ∀ {x y : S}, Path x y → V) : Prop where
  /-- The pairing is invariant. -/
  invariant : ∀ g u v, B (ρ g u) (ρ g v) = B u v
  /-- The periods only depend on the homotopy class. -/
  homotopic : ∀ {x y : S} {p p' : Path x y}, p.Homotopic p' → z p = z p' ∧ z' p = z' p'
  /-- The periods are additive up to the transport. -/
  trans : ∀ {x y w : S} (p : Path x y) (p' : Path y w),
    z (p.trans p') = z p + ρ (τ.toFun p) (z p') ∧ z' (p.trans p') = z' p + ρ (τ.toFun p) (z' p')
  /-- Local primitives. -/
  exists_local : ∀ y : S, ∃ (U : Set S) (g : S → G) (f f' : S → V), IsOpen U ∧ y ∈ U ∧
    ContMDiffOn IM 𝓘(ℝ, V) ∞ f U ∧ ContMDiffOn IM 𝓘(ℝ, V) ∞ f' U ∧
    (∀ {a b : S} (p : Path a b), (∀ t, p t ∈ U) →
      z p = ρ (g a) (f b - f a) ∧ z' p = ρ (g a) (f' b - f' a)) ∧
    ∀ x ∈ U, ∀ u : Fin 2 → TangentSpace IM x, β x u =
      B (mfderiv IM 𝓘(ℝ, V) f x (u 0)) (mfderiv IM 𝓘(ℝ, V) f' x (u 1)) -
        B (mfderiv IM 𝓘(ℝ, V) f x (u 1)) (mfderiv IM 𝓘(ℝ, V) f' x (u 0))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The image of a segment. -/
def segmentImage {F : X → S} (hF : Continuous F) (a b : X) : Path (F a) (F b) :=
  (Path.segment a b).map hF

/-- The images of the segments around a triangle are homotopic. -/
theorem segmentImage_trans_homotopic {F : X → S} (hF : Continuous F) (a b c : X) :
    ((segmentImage hF a b).trans (segmentImage hF b c)).Homotopic (segmentImage hF a c) := by
  have h : ((Path.segment a b).trans (Path.segment b c)).Homotopic (Path.segment a c) :=
    SimplyConnectedSpace.paths_homotopic _ _
  rw [segmentImage, segmentImage, ← Path.map_trans]
  exact h.map ⟨F, hF⟩

variable {τ : PathTransport S G} {ρ : G →* V →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {β : (x : S) → TangentSpace IM x [⋀^Fin 2]→L[ℝ] ℝ} {z z' : ∀ {x y : S}, Path x y → V}

/-- The period of a part of a path that starts at its source, as a function of the time. -/
def partialPeriod (z : ∀ {x y : S}, Path x y → V) {a b : S} (p : Path a b) (t : ℝ) : V :=
  z (p.subpath 0 (projIcc 0 1 zero_le_one t))

/-- The iterated period of a path. -/
def iteratedPeriod (B : V →L[ℝ] V →L[ℝ] ℝ) (z z' : ∀ {x y : S}, Path x y → V) {a b : S}
    (p : Path a b) : ℝ :=
  iteratedIntegral B (partialPeriod (fun {_ _} q => z q) p) (partialPeriod (fun {_ _} q => z' q) p)

/-- The path of a smooth simplex of dimension one. -/
abbrev SmoothSimplex.path (e : SmoothSimplex IM S 1) :=
  Hurewicz.simplexPath e.toSingular

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A function of paths takes equal values on paths with the same points. -/
theorem path_apply_congr (w : ∀ {x y : S}, Path x y → V) {a b a' b' : S} (p : Path a b)
    (p' : Path a' b') (h : ∀ t, p t = p' t) : w p = w p' :=
  VanKampen.congr_of_forall_eq (fun _ _ q => w q) p p' h

variable {F : (Fin 2 → ℝ) → S}

namespace IsPeriodPairing

variable (h : IsPeriodPairing τ ρ B β z z')

include h in
/-- The periods along the images of the segments from a point add up. -/
theorem segment_add (hF : Continuous F) (a b c : Fin 2 → ℝ) :
    z (segmentImage hF a c) =
        z (segmentImage hF a b) + ρ (τ.toFun (segmentImage hF a b)) (z (segmentImage hF b c)) ∧
      z' (segmentImage hF a c) =
        z' (segmentImage hF a b) +
          ρ (τ.toFun (segmentImage hF a b)) (z' (segmentImage hF b c)) := by
  obtain ⟨e, e'⟩ := h.homotopic (segmentImage_trans_homotopic hF a b c)
  rw [← e, ← e']
  exact h.trans _ _

include h in
/-- The period of a constant segment vanishes. -/
theorem segment_self (hF : Continuous F) (a : Fin 2 → ℝ) :
    z (segmentImage hF a a) = 0 ∧ z' (segmentImage hF a a) = 0 := by
  obtain ⟨e, e'⟩ := h.segment_add hF a a a
  have h1 : τ.toFun (segmentImage hF a a) = 1 := by
    rw [← τ.map_refl (F a)]
    exact τ.toFun_congr _ _ fun t => by simp [segmentImage]
  rw [h1, map_one] at e e'
  exact ⟨by simpa using e, by simpa using e'⟩

include h in
/-- The periods along the images of the segments from `0` are smooth, and the two-form pulls
back to the product of their differentials. -/
theorem exists_primitive (hF : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) IM ∞ F) (x₀ : Fin 2 → ℝ) :
    ContDiffAt ℝ ∞ (fun x => z (segmentImage hF.continuous 0 x)) x₀ ∧
    ContDiffAt ℝ ∞ (fun x => z' (segmentImage hF.continuous 0 x)) x₀ ∧
    ∀ u : Fin 2 → Fin 2 → ℝ, pullback 𝓘(ℝ, Fin 2 → ℝ) IM F β x₀ u =
      B (fderiv ℝ (fun x => z (segmentImage hF.continuous 0 x)) x₀ (u 0))
          (fderiv ℝ (fun x => z' (segmentImage hF.continuous 0 x)) x₀ (u 1)) -
        B (fderiv ℝ (fun x => z (segmentImage hF.continuous 0 x)) x₀ (u 1))
          (fderiv ℝ (fun x => z' (segmentImage hF.continuous 0 x)) x₀ (u 0)) := by
  obtain ⟨U, g, f, f', hU, hx₀, hf, hf', hz, hβ⟩ := h.exists_local (F x₀)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 ((hU.preimage hF.continuous).mem_nhds hx₀)
  set L : V →L[ℝ] V := (ρ (τ.toFun (segmentImage hF.continuous 0 x₀))).comp (ρ (g (F x₀)))
  have hev : ∀ᶠ x in 𝓝 x₀,
      z (segmentImage hF.continuous 0 x) =
          L (f (F x)) + (z (segmentImage hF.continuous 0 x₀) - L (f (F x₀))) ∧
        z' (segmentImage hF.continuous 0 x) =
          L (f' (F x)) + (z' (segmentImage hF.continuous 0 x₀) - L (f' (F x₀))) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    obtain ⟨e, e'⟩ := h.segment_add hF.continuous 0 x₀ x
    obtain ⟨l, l'⟩ := hz (segmentImage hF.continuous x₀ x) fun t => hrU <| by
      have hm : Path.segment x₀ x t ∈ range (Path.segment x₀ x) := mem_range_self t
      rw [Path.range_segment] at hm
      exact (convex_ball x₀ r).segment_subset (Metric.mem_ball_self hr) hx hm
    rw [e, e', l, l']
    simp only [L, ContinuousLinearMap.comp_apply, map_sub]
    constructor <;> abel
  have hd : ∀ {k : S → V}, ContMDiffOn IM 𝓘(ℝ, V) ∞ k U →
      ContDiffAt ℝ ∞ (fun x => k (F x)) x₀ ∧
        ∀ v : Fin 2 → ℝ, fderiv ℝ (fun x => k (F x)) x₀ v =
          (mfderiv IM 𝓘(ℝ, V) k (F x₀) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) IM F x₀ v) : V) := by
    intro k hk
    have hk' : ContMDiffAt IM 𝓘(ℝ, V) ∞ k (F x₀) := hk.contMDiffAt (hU.mem_nhds hx₀)
    refine ⟨contMDiffAt_iff_contDiffAt.1 (hk'.comp x₀ (hF x₀)), fun v => ?_⟩
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply x₀ (hk'.mdifferentiableAt (by simp))
      ((hF x₀).mdifferentiableAt (by simp)) v
  obtain ⟨sf, df⟩ := hd hf
  obtain ⟨sf', df'⟩ := hd hf'
  have ev1 : (fun x => z (segmentImage hF.continuous 0 x)) =ᶠ[𝓝 x₀] fun x =>
      L (f (F x)) + (z (segmentImage hF.continuous 0 x₀) - L (f (F x₀))) :=
    hev.mono fun x hx => hx.1
  have ev2 : (fun x => z' (segmentImage hF.continuous 0 x)) =ᶠ[𝓝 x₀] fun x =>
      L (f' (F x)) + (z' (segmentImage hF.continuous 0 x₀) - L (f' (F x₀))) :=
    hev.mono fun x hx => hx.2
  refine ⟨((L.contDiff.contDiffAt.comp x₀ sf).add contDiffAt_const).congr_of_eventuallyEq ev1,
    ((L.contDiff.contDiffAt.comp x₀ sf').add contDiffAt_const).congr_of_eventuallyEq ev2,
    fun u => ?_⟩
  have eL : ∀ {k : S → V}, ContDiffAt ℝ ∞ (fun x => k (F x)) x₀ → ∀ (c : V) (v : Fin 2 → ℝ),
      fderiv ℝ (fun x => L (k (F x)) + c) x₀ v = L (fderiv ℝ (fun x => k (F x)) x₀ v) := by
    intro k hk c v
    rw [fderiv_add_const]
    have hd' : HasFDerivAt (fun x => L (k (F x))) (L.comp (fderiv ℝ (fun x => k (F x)) x₀)) x₀ :=
      L.hasFDerivAt.comp x₀ (hk.differentiableAt (by simp)).hasFDerivAt
    rw [hd'.fderiv]
    rfl
  have hL : ∀ a b, B (L a) (L b) = B a b := fun a b => by
    simp only [L, ContinuousLinearMap.comp_apply, h.invariant]
  rw [ev1.fderiv_eq, ev2.fderiv_eq]
  simp only [eL sf, eL sf']
  rw [hL, hL, df, df', df, df']
  exact hβ (F x₀) hx₀ fun i => mfderiv 𝓘(ℝ, Fin 2 → ℝ) IM F x₀ (u i)

include h in
/-- The iterated period of an edge of the triangle is the iterated integral of the periods
from the vertex `0`. -/
theorem iteratedPeriod_eq (hF : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) IM ∞ F) {a b : Fin 2 → ℝ} {x y : S}
    (p : Path x y) (hp : ∀ s : unitInterval, p s = F (a + (s : ℝ) • (b - a))) :
    iteratedPeriod B (fun {_ _} q => z q) (fun {_ _} q => z' q) p =
      iteratedIntegral B (fun t => z (segmentImage hF.continuous 0 (a + t • (b - a))))
        (fun t => z' (segmentImage hF.continuous 0 (a + t • (b - a)))) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1,
      z (segmentImage hF.continuous 0 (a + t • (b - a))) =
          z (segmentImage hF.continuous 0 a) + ρ (τ.toFun (segmentImage hF.continuous 0 a))
            (partialPeriod (fun {_ _} q => z q) p t) ∧
        z' (segmentImage hF.continuous 0 (a + t • (b - a))) =
          z' (segmentImage hF.continuous 0 a) + ρ (τ.toFun (segmentImage hF.continuous 0 a))
            (partialPeriod (fun {_ _} q => z' q) p t) := by
    intro t ht
    obtain ⟨e, e'⟩ := h.segment_add hF.continuous 0 a (a + t • (b - a))
    have hpts : ∀ s, p.subpath 0 (projIcc 0 1 zero_le_one t) s =
        segmentImage hF.continuous a (a + t • (b - a)) s := fun s => by
      show p _ = F _
      rw [hp]
      congr 1
      rw [Path.segment_apply, AffineMap.lineMap_apply_module, projIcc_of_mem _ ht]
      simp only [Icc.convexComb, Set.Icc.coe_zero, mul_zero, zero_add, smul_sub,
        smul_add, sub_smul, one_smul, smul_smul]
      abel
    simp only [partialPeriod]
    rw [path_apply_congr (fun {_ _} q => z q) _ _ hpts,
      path_apply_congr (fun {_ _} q => z' q) _ _ hpts]
    exact ⟨e, e'⟩
  set c : G := τ.toFun (segmentImage hF.continuous 0 a)
  have hc : ∀ v, ρ c⁻¹ (ρ c v) = v := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have h00 : partialPeriod (fun {_ _} q => z q) p 0 = 0 := by
    rw [partialPeriod, ← (h.segment_self hF.continuous a).1]
    refine path_apply_congr (fun {_ _} q => z q) _ _ fun s => ?_
    show p _ = F _
    rw [hp]
    simp [Icc.convexComb]
  have hval : ∀ {w : ∀ {x y : S}, Path x y → V},
      (∀ t ∈ Icc (0 : ℝ) 1, w (segmentImage hF.continuous 0 (a + t • (b - a))) =
        w (segmentImage hF.continuous 0 a) + ρ c (partialPeriod (fun {_ _} q => w q) p t)) →
      ∀ t ∈ Icc (0 : ℝ) 1, partialPeriod (fun {_ _} q => w q) p t =
        ρ c⁻¹ (w (segmentImage hF.continuous 0 (a + t • (b - a))) -
          w (segmentImage hF.continuous 0 a)) := fun hw t ht => by
    rw [hw t ht, add_sub_cancel_left, hc]
  have v1 := hval fun t ht => (key t ht).1
  have v2 := hval fun t ht => (key t ht).2
  set Φ' : ℝ → V := fun t => z' (segmentImage hF.continuous 0 (a + t • (b - a)))
  have hΦ' : Differentiable ℝ Φ' := fun t => by
    have h2 := ((h.exists_primitive hF (a + t • (b - a))).2.1).differentiableAt (by simp)
    exact h2.comp t ((differentiableAt_id.smul_const (b - a)).const_add a)
  rw [iteratedPeriod, iteratedIntegral, iteratedIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hev : partialPeriod (fun {_ _} q => z' q) p =ᶠ[𝓝 t] fun t => ρ c⁻¹ (Φ' t -
      z' (segmentImage hF.continuous 0 a)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hIoo] with s hs using v2 s (Ioo_subset_Icc_self hs)
  have hd : deriv (partialPeriod (fun {_ _} q => z' q) p) t = ρ c⁻¹ (deriv Φ' t) := by
    rw [hev.deriv_eq]
    exact ((ρ c⁻¹).hasFDerivAt.comp_hasDerivAt t ((hΦ' t).hasDerivAt.sub_const _)).deriv
  rw [h00, sub_zero, v1 t (Ioo_subset_Icc_self hIoo), hd, h.invariant]
  rw [show z (segmentImage hF.continuous 0 (a + (0 : ℝ) • (b - a))) =
    z (segmentImage hF.continuous 0 a) from
      congrArg (fun x => z (segmentImage hF.continuous 0 x)) (by simp)]

/-- The cup product of the periods on the edges `01` and `12` of a smooth triangle. -/
def _root_.Manifold.SmoothSimplex.periodCup (τ : PathTransport S G) (ρ : G →* V →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (z z' : ∀ {x y : S}, Path x y → V) (σ : SmoothSimplex IM S 2) : ℝ :=
  B (z (σ.comap (Fin.succAbove 2)).path)
    (ρ (τ.toFun (σ.comap (Fin.succAbove 2)).path) (z' (σ.comap (Fin.succAbove 0)).path))

variable [CompleteSpace V]

include h in
/-- **The formula on a triangle.** -/
theorem integral_simplex (σ : SmoothSimplex IM S 2) :
    σ.integral IM β = σ.periodCup τ ρ B (fun {_ _} q => z q) (fun {_ _} q => z' q) +
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        iteratedPeriod B (fun {_ _} q => z q) (fun {_ _} q => z' q) (σ.comap i.succAbove).path := by
  obtain ⟨g, hg, hσ⟩ := σ.exists_eq_map_inclusion
  set F : (Fin 2 → ℝ) → S := fun x => g (Fin.cons (1 - ∑ j, x j) x)
  have hF : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) IM ∞ F :=
    hg.comp (AffineSimplex.contDiff_cons 2).contMDiff
  have hval : ∀ x, σ.1 x = g x.1 := fun x => by rw [hσ]; rfl
  have haff : ∀ x ∈ affineSimplex 2, σ.affine IM x = F x := fun x hx => by
    rw [σ.affine_of_mem hx, hval]
    rfl
  set Φ : (Fin 2 → ℝ) → V := fun x => z (segmentImage hF.continuous 0 x)
  set Φ' : (Fin 2 → ℝ) → V := fun x => z' (segmentImage hF.continuous 0 x)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun x => (h.exists_primitive hF x).1
  have hΦ' : ContDiff ℝ ∞ Φ' := contDiff_iff_contDiffAt.2 fun x => (h.exists_primitive hF x).2.1
  have hint : σ.integral IM β = ∫ x in affineSimplex 2,
      (B (fderiv ℝ Φ x ![1, 0]) (fderiv ℝ Φ' x ![0, 1]) -
        B (fderiv ℝ Φ x ![0, 1]) (fderiv ℝ Φ' x ![1, 0])) := by
    refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun x hx => ?_
    rw [σ.integrand_eq β isOpen_univ (subset_univ _) hF.contMDiffOn haff hx]
    have e0 : (Pi.single 0 1 : Fin 2 → ℝ) = ![1, 0] := by ext i; fin_cases i <;> simp
    have e1 : (Pi.single 1 1 : Fin 2 → ℝ) = ![0, 1] := by ext i; fin_cases i <;> simp
    rw [← e0, ← e1]
    exact (h.exists_primitive hF x).2.2 _
  rw [hint, CubeTriangulation.integral_affineSimplex_two_cup B
    (hΦ.of_le (by exact WithTop.coe_le_coe.2 le_top))
    (hΦ'.of_le (by exact WithTop.coe_le_coe.2 le_top))]
  have hpath : ∀ (i : Fin 3) (a b : Fin 2 → ℝ),
      (∀ s : ℝ, (FunOnFinite.linearMap ℝ ℝ i.succAbove ![1 - s, s] : Fin 3 → ℝ) =
        Fin.cons (1 - ∑ j, (a + s • (b - a)) j) (a + s • (b - a))) →
      ∀ s : unitInterval, (σ.comap i.succAbove).path s = F (a + (s : ℝ) • (b - a)) := by
    intro i a b hab s
    show (TopCat.of S).toSSetObjEquiv _ (σ.comap i.succAbove).toSingular _ = _
    rw [SmoothSimplex.toSingular_apply]
    show σ.1 (stdSimplex.map i.succAbove _) = _
    rw [hval]
    show g _ = g _
    rw [← hab s]
    rfl
  have p2 := hpath 2 0 ![1, 0] fun s => by
    ext j
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [Fin.succAbove, Fin.sum_univ_two]
  have p1 := hpath 1 0 ![0, 1] fun s => by
    ext j
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [Fin.succAbove, Fin.sum_univ_two]
  have p0 := hpath 0 ![1, 0] ![0, 1] fun s => by
    ext j
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [Fin.succAbove, Fin.sum_univ_two]; ring
  have hseg : ∀ (a b : Fin 2 → ℝ) {x y : S} (p : Path x y),
      (∀ s : unitInterval, p s = F (a + (s : ℝ) • (b - a))) →
      ∀ s, p s = segmentImage hF.continuous a b s := fun a b x y p hp s => by
    rw [hp]
    show F _ = F _
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    congr 1
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [Fin.sum_univ_three, h.iteratedPeriod_eq hF _ p0, h.iteratedPeriod_eq hF _ p1,
    h.iteratedPeriod_eq hF _ p2, SmoothSimplex.periodCup,
    path_apply_congr (fun {_ _} q => z q) _ _ (hseg _ _ _ p2),
    path_apply_congr (fun {_ _} q => z' q) _ _ (hseg _ _ _ p0),
    τ.toFun_congr _ _ (hseg _ _ _ p2)]
  have f2 : ∀ t : ℝ, (0 : Fin 2 → ℝ) + t • (![1, 0] - 0) = ![t, 0] := fun t => by simp
  have f1 : ∀ t : ℝ, (0 : Fin 2 → ℝ) + t • (![0, 1] - 0) = ![0, t] := fun t => by simp
  have f0 : ∀ t : ℝ, (![1, 0] : Fin 2 → ℝ) + t • (![0, 1] - ![1, 0]) = ![1 - t, t] := fun t => by
    ext j
    fin_cases j <;> simp
    ring
  have eqf : ∀ {w : (Fin 2 → ℝ) → V} {a b : Fin 2 → ℝ} {γ : ℝ → Fin 2 → ℝ},
      (∀ t : ℝ, a + t • (b - a) = γ t) → (fun t => w (a + t • (b - a))) = fun t => w (γ t) :=
    fun he => funext fun t => by rw [he t]
  rw [eqf (w := Φ) f0, eqf (w := Φ') f0, eqf (w := Φ) f1, eqf (w := Φ') f1, eqf (w := Φ) f2,
    eqf (w := Φ') f2]
  have hz0 : Φ 0 = 0 := (h.segment_self hF.continuous 0).1
  have hz1 : Φ' ![0, 1] - Φ' ![1, 0] = ρ (τ.toFun (segmentImage hF.continuous 0 ![1, 0]))
      (z' (segmentImage hF.continuous ![1, 0] ![0, 1])) := by
    simp only [Φ', (h.segment_add hF.continuous 0 ![1, 0] ![0, 1]).2, add_sub_cancel_left]
  rw [hz0, sub_zero, hz1]
  simp [Φ, Φ']
  ring

variable [IsManifold IM ∞ S]

include h in
/-- **The formula on a chain**: the integral of the two-form over a chain is the cup product of the
periods, and the iterated periods of the boundary. -/
theorem chainIntegral_eq (c : SmoothSimplex IM S 2 →₀ ℤ) :
    chainIntegral IM β c = Finsupp.linearCombination ℤ
      (SmoothSimplex.periodCup τ ρ B (fun {_ _} q => z q) (fun {_ _} q => z' q)) c +
        Finsupp.linearCombination ℤ (fun e : SmoothSimplex IM S 1 =>
          iteratedPeriod B (fun {_ _} q => z q) (fun {_ _} q => z' q) e.path)
            (chainBoundary 1 c) := by
  set κ := Finsupp.linearCombination ℤ fun e : SmoothSimplex IM S 1 =>
    iteratedPeriod B (fun {_ _} q => z q) (fun {_ _} q => z' q) e.path
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    abel
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul (chainBoundary 1),
      map_zsmul (chainIntegral IM β), map_zsmul (Finsupp.linearCombination ℤ _), map_zsmul κ,
      ← smul_add, chainBoundary_single, map_sum]
    simp [chainIntegral_single, h.integral_simplex σ, κ]

include h in
/-- **The formula on a cycle**: the integral of the two-form over a two-cycle is the cup product
of the periods. -/
theorem chainIntegral_eq_cup (c : SmoothSimplex IM S 2 →₀ ℤ) (hc : chainBoundary 1 c = 0) :
    chainIntegral IM β c =
      Finsupp.linearCombination ℤ
        (SmoothSimplex.periodCup τ ρ B (fun {_ _} q => z q) (fun {_ _} q => z' q)) c := by
  rw [h.chainIntegral_eq, hc, map_zero, add_zero]

end IsPeriodPairing

/-- The cup product of periods on a smooth triangle in the vertex paths of the underlying
singular triangle. -/
theorem SmoothSimplex.periodCup_eq_vertexPath (τ : PathTransport S G) (ρ : G →* V →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (z z' : ∀ {x y : S}, Path x y → V) (σ : SmoothSimplex IM S 2) :
    σ.periodCup τ ρ B (fun {_ _} q => z q) (fun {_ _} q => z' q) =
      B (z (SingularSimplex.vertexPath σ.toSingular 0 1))
        (ρ (τ.edgeValue σ.toSingular 0 1) (z' (SingularSimplex.vertexPath σ.toSingular 1 2))) := by
  have h : ∀ (k i j : Fin 3), k.succAbove 0 = i → k.succAbove 1 = j → ∀ t,
      (σ.comap k.succAbove).path t = SingularSimplex.vertexPath σ.toSingular i j t := by
    intro k i j hi hj t
    show (TopCat.of S).toSSetObjEquiv _ (σ.comap k.succAbove).toSingular _ =
      (TopCat.of S).toSSetObjEquiv _ σ.toSingular
        (stdSimplex.map ![i, j] (stdSimplexHomeomorphUnitInterval.symm t))
    rw [SmoothSimplex.toSingular_apply, SmoothSimplex.toSingular_apply]
    show σ.1 (stdSimplex.map k.succAbove _) = _
    rw [show k.succAbove = ![i, j] from funext fun l => by fin_cases l <;> simp [hi, hj]]
  rw [SmoothSimplex.periodCup, PathTransport.edgeValue,
    path_apply_congr (fun {_ _} q => z q) _ _ (h 2 0 1 rfl rfl),
    path_apply_congr (fun {_ _} q => z' q) _ _ (h 0 1 2 rfl rfl),
    τ.toFun_congr _ _ (h 2 0 1 rfl rfl)]

end Manifold

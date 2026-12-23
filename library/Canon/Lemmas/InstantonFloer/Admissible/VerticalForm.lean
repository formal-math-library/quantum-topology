/-
The vertical one-form of a smooth map to the space of irreducible connections modulo gauge.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ConnectionFamily
import Canon.Lemmas.InstantonFloer.Admissible.VerticalPart
import Canon.Lemmas.Manifold.ChernWeil.ChartField

/-!
# The vertical one-form of a family of connections

For a smooth map from a manifold `N` to the space of irreducible connections modulo gauge
transformations, the vertical parts of the tangent vectors of its local lifts are one-forms on `N`
with values in the sections.  From one lift to another they change like a connection, and their
curvature is the part of type `(2, 0)` of the curvature of the universal connection over `N × M`.

## Main results

* `InstantonFloer.Admissible.IsVerticalPart.carried`: the vertical parts along a smooth family under
  gauge transformations.
* `InstantonFloer.Admissible.ConnectionFamily.exists_verticalForm`: the one-forms of the lifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace InstantonFloer.Admissible

section Partial

variable {Q F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set Q} {V : Set (Coord 3)} {f : Q × Coord 3 → F} {q : Q} {x : Coord 3}

private theorem fderiv_fst (hf : DifferentiableAt ℝ f (q, x)) (v : Q) :
    fderiv ℝ (fun s => f (s, x)) q v = fderiv ℝ f (q, x) (v, 0) := by
  have e := hf.hasFDerivAt.comp (f := fun s => (s, x)) q
    ((hasFDerivAt_id q).prodMk (hasFDerivAt_const x q))
  exact congrArg (fun L : Q →L[ℝ] F => L v) e.fderiv

private theorem pderiv_snd (hf : DifferentiableAt ℝ f (q, x)) (μ : Fin 3) :
    pderiv μ (fun y => f (q, y)) x = fderiv ℝ f (q, x) (0, EuclideanSpace.single μ 1) := by
  have e := hf.hasFDerivAt.comp (f := fun y => (q, y)) x
    ((hasFDerivAt_const q x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun L : Coord 3 →L[ℝ] F => L (EuclideanSpace.single μ 1)) e.fderiv

variable (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) (hq : q ∈ U)
include hU hV hf hq

private theorem contDiffOn_fderiv_fst (v : Q) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun s => f (s, x)) q v) V := by
  have h : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (v, 0)) (U ×ˢ V) :=
    (hf.fderiv_of_isOpen (hU.prod hV) le_rfl).clm_apply contDiffOn_const
  refine (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨hq, hx⟩).congr
    fun x hx => fderiv_fst ((hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hq, hx⟩)).differentiableAt
      (by simp)) v

private theorem differentiableAt_fst (hx : x ∈ V) : DifferentiableAt ℝ (fun s => f (s, x)) q :=
  ((hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hq, hx⟩)).differentiableAt (by simp)).comp
    (f := fun s => (s, x)) q (differentiableAt_id.prodMk (differentiableAt_const x))

private theorem hasDerivAt_line (hx : x ∈ V) (v : Q) :
    HasDerivAt (fun t : ℝ => f (q + t • v, x)) (fderiv ℝ (fun s => f (s, x)) q v) 0 :=
  (differentiableAt_fst hU hV hf hq hx).hasFDerivAt.hasLineDerivAt v

/-- Derivatives in the parameter and along a coordinate commute. -/
private theorem fderiv_pderiv (hx : x ∈ V) (v : Q) (μ : Fin 3) :
    DifferentiableAt ℝ (fun s => pderiv μ (fun y => f (s, y)) x) q ∧
    fderiv ℝ (fun s => pderiv μ (fun y => f (s, y)) x) q v =
      pderiv μ (fun y => fderiv ℝ (fun s => f (s, y)) q v) x := by
  have hW := hU.prod hV
  have hd (z : Q × Coord 3) (hz : z ∈ U ×ˢ V) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (q, x) :=
    ((hf.fderiv_of_isOpen (m := ∞) hW le_rfl).contDiffAt
      (hW.mem_nhds ⟨hq, hx⟩)).differentiableAt (by simp)
  have h1 : (fun s => pderiv μ (fun y => f (s, y)) x) =ᶠ[𝓝 q]
      fun s => fderiv ℝ f (s, x) (0, EuclideanSpace.single μ 1) := by
    filter_upwards [hU.mem_nhds hq] with s hs using pderiv_snd (hd _ ⟨hs, hx⟩) μ
  have h2 : (fun y => fderiv ℝ (fun s => f (s, y)) q v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (q, y) (v, 0) := by
    filter_upwards [hV.mem_nhds hx] with y hy using fderiv_fst (hd _ ⟨hq, hy⟩) v
  have h3 (u : Q × Coord 3) : DifferentiableAt ℝ (fun z => fderiv ℝ f z u) (q, x) :=
    hf'.clm_apply (differentiableAt_const u)
  have h4 (u u' : Q × Coord 3) : fderiv ℝ (fun z => fderiv ℝ f z u) (q, x) u' =
      fderiv ℝ (fderiv ℝ f) (q, x) u' u := by
    rw [fderiv_clm_apply hf' (differentiableAt_const u)]
    simp
  have h5 := (h3 (0, EuclideanSpace.single μ 1)).comp (f := fun s => (s, x)) q
    (differentiableAt_id.prodMk (differentiableAt_const x))
  refine ⟨h5.congr_of_eventuallyEq h1, ?_⟩
  rw [h1.fderiv_eq, pderiv, h2.fderiv_eq, fderiv_fst (h3 _), ← pderiv, pderiv_snd (h3 _), h4, h4]
  exact ((hf.contDiffAt (hW.mem_nhds ⟨hq, hx⟩)).isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _

end Partial

section Change

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P P' : BifoldBundle A} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q}
  {τ : Q → FrameZeroForm A} {B B' : Q → FrameOneForm A} {q : Q} (hU : IsOpen U)
  (hτ : ∀ q ∈ U, P.IsBundleIso P' (τ q))
  (hs : ∀ i, ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => τ z.1 i z.2) (U ×ˢ A.domain i)) (hq : q ∈ U)
include hU hq

omit [TopologicalSpace M] [ChartedSpace H M] in
private theorem eventually_line (v : Q) : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ U := by
  have h : Continuous fun t : ℝ => q + t • v := by fun_prop
  exact h.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hq))

include hs hτ

/-- The derivative of a smooth family of isomorphisms of bundles is a section, read in the frames of
the target. -/
private theorem isZeroForm_fderiv_change (v : Q) : P'.IsZeroForm fun i =>
    (A.domain i).indicator fun x => fderiv ℝ (fun s => τ s i x) q v * star (τ q i x) := by
  have hd {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :=
    hasDerivAt_line hU (A.isOpen_domain i) (hs i) hq hx v
  have hu := eventually_line hU hq v
  refine ⟨fun i => ?_, fun i x hx => indicator_of_notMem hx _, fun i x => ?_,
    fun i j V ψ hl r hr hf => ?_⟩
  · refine (((contDiffOn_fderiv_fst hU (A.isOpen_domain i) (hs i) hq v).clm_comp
      (contDiff_star.comp_contDiffOn ((hτ q hq).1 i))).congr fun x hx => indicator_of_mem hx _)
  · by_cases hx : x ∈ A.domain i
    · show star ((A.domain i).indicator _ x) = -(A.domain i).indicator _ x
      rw [indicator_of_mem hx]
      have h1 := (hd hx).mul (hd hx).star
      have h2 : HasDerivAt (fun t : ℝ => τ (q + t • v) i x * star (τ (q + t • v) i x)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : End3)).congr_of_eventuallyEq
          (hu.mono fun t ht => mul_star_of_isRotation ((hτ _ ht).2.1 i x hx))
      have h3 := h1.unique h2
      simp only [zero_smul, add_zero] at h3
      rw [star_mul, star_star]
      exact eq_neg_of_add_eq_zero_right h3
    · show star ((A.domain i).indicator _ x) = -(A.domain i).indicator _ x
      rw [indicator_of_notMem hx, neg_zero]
      exact star_zero End3
  · have hx := hl.2.1 hr
    have hy := hl.2.2.1 hr
    have hc := (hl.2.2.2.2 r hr).symm
    have hy' : A.IsRegularPoint j (ψ r) := isRegularPoint_of_mem_domain hy
    have h1 := (hd hx).const_mul (P'.transition i j r (ψ r))
    have h2 := (hd hy).mul_const (P.transition i j r (ψ r))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hu.mono fun t ht =>
      (hτ _ ht).2.2 i j r (ψ r) ⟨hx, hf⟩ hy' hc))
    have h4 := (hτ q hq).2.2 i j r (ψ r) ⟨hx, hf⟩ hy' hc
    show (A.domain j).indicator _ (ψ r) * _ = _ * (A.domain i).indicator _ r
    rw [indicator_of_mem hx, indicator_of_mem hy, ← mul_assoc, h3, mul_assoc, mul_assoc]
    congr 1
    calc star (τ q j (ψ r)) * P'.transition i j r (ψ r)
        = star (τ q j (ψ r)) * (P'.transition i j r (ψ r) * τ q i r) * star (τ q i r) := by
          simp only [mul_assoc, mul_star_of_isRotation ((hτ q hq).2.1 i r hx), mul_one]
      _ = P.transition i j r (ψ r) * star (τ q i r) := by
          rw [h4, ← mul_assoc, ((hτ q hq).2.1 j _ hy).1, one_mul]

/-- The derivatives of a smooth family of connections and of the family it is carried to. -/
private theorem fderiv_carried (hc : ∀ q ∈ U, Carries (τ q) (B q) (B' q)) {i : A.Index}
    {μ : Fin 3} (hB : ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => B z.1 i z.2 μ) (U ×ˢ A.domain i))
    (hB' : ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => B' z.1 i z.2 μ) (U ×ˢ A.domain i)) (v : Q)
    {x : Coord 3} (hx : x ∈ A.domain i) :
    fderiv ℝ (fun s => B' s i x μ) q v =
      τ q i x * fderiv ℝ (fun s => B s i x μ) q v * star (τ q i x) -
        covDeriv (B' q) (fun i => (A.domain i).indicator fun x =>
          fderiv ℝ (fun s => τ s i x) q v * star (τ q i x)) i x μ := by
  have hV := A.isOpen_domain i
  have h1 := fderiv_pderiv hU hV (hs i) hq hx v μ
  have h2 := (hasDerivAt_line hU hV hB' hq hx v).mul (hasDerivAt_line hU hV (hs i) hq hx v)
  have h3 := ((hasDerivAt_line hU hV (hs i) hq hx v).mul (hasDerivAt_line hU hV hB hq hx v)).sub
    (h1.1.hasFDerivAt.hasLineDerivAt v)
  have h4 := h2.unique (h3.congr_of_eventuallyEq ((eventually_line hU hq v).mono fun t ht =>
    hc _ ht i x hx μ))
  rw [h1.2] at h4
  simp only [zero_smul, add_zero] at h4
  have hr := mul_star_of_isRotation ((hτ q hq).2.1 i x hx)
  set σ : Coord 3 → End3 := (A.domain i).indicator fun x =>
    fderiv ℝ (fun s => τ s i x) q v * star (τ q i x)
  have h5 : ∀ y ∈ A.domain i, σ y * τ q i y = fderiv ℝ (fun s => τ s i y) q v := fun y hy => by
    simp only [σ]
    rw [indicator_of_mem hy, mul_assoc, ((hτ q hq).2.1 i y hy).1, mul_one]
  have h6 : pderiv μ (fun y => fderiv ℝ (fun s => τ s i y) q v) x =
      pderiv μ σ x * τ q i x + σ x * pderiv μ (τ q i) x := by
    rw [← GaugeAnalysis.pderiv_mul
      ((((isZeroForm_fderiv_change hU hτ hs hq v).1 i).contDiffAt (hV.mem_nhds hx)).differentiableAt
        (by simp)) ((((hτ q hq).1 i).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))]
    exact congrArg (fun L : Coord 3 →L[ℝ] End3 => L (EuclideanSpace.single μ 1))
      (EventuallyEq.fderiv_eq (mem_of_superset (hV.mem_nhds hx) fun y hy => (h5 y hy).symm))
  have h7 := hc q hq i x hx μ
  have h8 : fderiv ℝ (fun s => B' s i x μ) q v * τ q i x =
      (τ q i x * fderiv ℝ (fun s => B s i x μ) q v * star (τ q i x) -
        (pderiv μ σ x + (B' q i x μ * σ x - σ x * B' q i x μ))) * τ q i x := by
    rw [sub_mul, mul_assoc _ (star _), ((hτ q hq).2.1 i x hx).1, mul_one, add_mul, sub_mul,
      mul_assoc (σ x), h7, mul_sub, eq_sub_of_add_eq h4, h6, ← h5 x hx]
    noncomm_ring
  rw [← mul_one (fderiv ℝ (fun s => B' s i x μ) q v), ← hr, ← mul_assoc, h8, mul_assoc _ (τ q i x),
    hr, mul_one]
  rfl

variable (g : BifoldMetric A)

/-- **The vertical parts of the derivatives of a smooth family of connections** and of the family it
is carried to by gauge transformations. -/
theorem IsVerticalPart.carried (hc : ∀ q ∈ U, Carries (τ q) (B q) (B' q))
    (hP : P.IsConnection (B q))
    (hB : ∀ i μ, ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => B z.1 i z.2 μ) (U ×ˢ A.domain i))
    (hB' : ∀ i μ, ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => B' z.1 i z.2 μ) (U ×ˢ A.domain i)) {v : Q}
    (hb : P.IsOneForm fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) {θ : FrameZeroForm A}
    (h : IsVerticalPart g P (B q) (fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) θ) :
    IsVerticalPart g P' (B' q) (fun i x μ => fderiv ℝ (fun s => B' s i x μ) q v)
      (conjSection (τ q) θ - fun i => (A.domain i).indicator fun x =>
        fderiv ℝ (fun s => τ s i x) q v * star (τ q i x)) :=
  h.change (hτ q hq) (hc q hq) hP hb (isZeroForm_fderiv_change hU hτ hs hq v) fun i _ hx μ =>
    fderiv_carried hU hτ hs hq hc (hB i μ) (hB' i μ) v hx

end Change

section Manifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- The derivative along a field of a chart, in the chart. -/
private theorem mfderiv_chartField {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {t₀ t : N}
    (ht : t ∈ (extChartAt J t₀).source) {f : N → G} {k : E' → G}
    (hk : DifferentiableAt ℝ k (extChartAt J t₀ t))
    (h : ∀ᶠ s in 𝓝 t, f s = k (extChartAt J t₀ s)) (v : E') :
    mfderiv J 𝓘(ℝ, G) f t (ChernWeil.chartField J t₀ v t) = fderiv ℝ k (extChartAt J t₀ t) v := by
  rw [EventuallyEq.mfderiv_eq h]
  exact ChernWeil.mvfderiv_comp_extChartAt ht hk v

/-- A smooth function on a set of `N × ℝ³`, in a chart of `N`. -/
private theorem contDiffOn_chart {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : N × Coord 3 → G} {W : Set N} {V : Set (Coord 3)}
    (hf : ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, G) ∞ f (W ×ˢ V)) (t₀ : N) :
    ContDiffOn ℝ ∞ (fun z : E' × Coord 3 => f ((extChartAt J t₀).symm z.1, z.2))
      (((extChartAt J t₀).target ∩ (extChartAt J t₀).symm ⁻¹' W) ×ˢ V) := by
  refine contMDiffOn_iff_contDiffOn.1 (hf.comp (((contMDiffOn_extChartAt_symm t₀).comp
    contDiff_fst.contMDiff.contMDiffOn fun z hz => hz.1.1).prodMk
      contDiff_snd.contMDiff.contMDiffOn) fun z hz => ⟨hz.1.2, hz.2⟩)

variable [J.Boundaryless] [FiniteDimensional ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)} [I.Boundaryless] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (g : BifoldMetric A) {P : BifoldBundle A}

namespace ConnectionFamily

/-- **The vertical one-forms of a smooth map** to the space of irreducible connections modulo gauge
transformations: they are smooth, they change from one lift to another like a connection, and their
curvature is the vertical curvature of the horizontal parts. -/
theorem exists_verticalForm (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (F : ConnectionFamily J N P) :
    ∃ Θ : F.Index → ∀ t : N, A.Index → Coord 3 → TangentSpace J t →L[ℝ] End3,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ v, P.IsOneForm (F.velocity a t v) ∧
        IsVerticalPart g P (F.connection a t) (F.velocity a t v) fun i x => Θ a t i x v) ∧
      (∀ a t₀ i, ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, E' →L[ℝ] End3) ∞
        (fun z : N × Coord 3 => (Θ a z.1 i z.2).comp (tangentCoordChange J t₀ z.1 z.1))
        ((F.baseSet a ∩ (extChartAt J t₀).source) ×ˢ A.domain i)) ∧
      (∀ a b, ∀ t ∈ F.baseSet a ∩ F.baseSet b, ∀ v i, ∀ x ∈ A.domain i,
        Θ b t i x v * F.change a b t i x = F.change a b t i x * Θ a t i x v -
          mvfderiv J (fun s => F.change a b s i x) t v) ∧
      ∀ a t₀, ∀ t ∈ F.baseSet a ∩ (extChartAt J t₀).source, ∀ v w b c,
        IsHorizontalPart g P (F.connection a t)
            (F.velocity a t (ChernWeil.chartField J t₀ v t)) b →
          IsHorizontalPart g P (F.connection a t)
            (F.velocity a t (ChernWeil.chartField J t₀ w t)) c →
          IsVerticalCurvature g P (F.connection a t) b c fun i x =>
            mvfderiv J (fun s => Θ a s i x (ChernWeil.chartField J t₀ w s)) t
                (ChernWeil.chartField J t₀ v t) -
              mvfderiv J (fun s => Θ a s i x (ChernWeil.chartField J t₀ v s)) t
                (ChernWeil.chartField J t₀ w t) +
              (Θ a t i x (ChernWeil.chartField J t₀ v t) *
                  Θ a t i x (ChernWeil.chartField J t₀ w t) -
                Θ a t i x (ChernWeil.chartField J t₀ w t) *
                  Θ a t i x (ChernWeil.chartField J t₀ v t)) := by
  let U (a : F.Index) (t₀ : N) : Set E' :=
    (extChartAt J t₀).target ∩ (extChartAt J t₀).symm ⁻¹' F.baseSet a
  let B (a : F.Index) (t₀ : N) (q : E') : FrameOneForm A :=
    F.connection a ((extChartAt J t₀).symm q)
  have hU (a t₀) : IsOpen (U a t₀) := (continuousOn_extChartAt_symm t₀).isOpen_inter_preimage
    (isOpen_extChartAt_target t₀) (F.isOpen_baseSet a)
  have hB (a t₀ i μ) : ContDiffOn ℝ ∞ (fun z : E' × Coord 3 => B a t₀ z.1 i z.2 μ)
    (U a t₀ ×ˢ A.domain i) := contDiffOn_chart (F.contMDiffOn_connection a i μ) t₀
  have hirr (a t₀) : ∀ q ∈ U a t₀, P.IsIrreducible (B a t₀ q) := fun q hq =>
    F.isIrreducible a _ hq.2
  choose Θ h1 h2 h3 using fun a t₀ =>
    Admissible.exists_verticalForm g ho hA (hU a t₀) (hirr a t₀) (hB a t₀)
  have hq {a t₀ t} (ht : t ∈ F.baseSet a) (ht' : t ∈ (extChartAt J t₀).source) :
      extChartAt J t₀ t ∈ U a t₀ :=
    ⟨(extChartAt J t₀).map_source ht', by rwa [mem_preimage, (extChartAt J t₀).left_inv ht']⟩
  have hBt (a) {t₀ t} (ht' : t ∈ (extChartAt J t₀).source) :
      B a t₀ (extChartAt J t₀ t) = F.connection a t :=
    congrArg (F.connection a) ((extChartAt J t₀).left_inv ht')
  have hv {a t₀ t} (ht : t ∈ F.baseSet a) (ht' : t ∈ (extChartAt J t₀).source) (v : E') :
      F.velocity a t (ChernWeil.chartField J t₀ v t) =
        fun i x μ => fderiv ℝ (fun s => B a t₀ s i x μ) (extChartAt J t₀ t) v := by
    funext i x μ
    refine mfderiv_chartField ht' ?_ ?_ v
    · by_cases hx : x ∈ A.domain i
      · exact differentiableAt_fst (hU a t₀) (A.isOpen_domain i) (hB a t₀ i μ) (hq ht ht') hx
      · refine (differentiableAt_const (0 : End3)).congr_of_eventuallyEq ?_
        filter_upwards [(hU a t₀).mem_nhds (hq ht ht')] with s hs
        exact congrFun ((hirr a t₀ s hs).1.2.1 i x hx) μ
    · filter_upwards [(isOpen_extChartAt_source t₀).mem_nhds ht'] with s hs
      exact (congrFun (congrFun (congrFun (hBt a hs) i) x) μ).symm
  have hc (t : N) (v : E') : ChernWeil.chartField J t v t = v :=
    tangentCoordChange_self (I := J) (v := v) (mem_extChartAt_source t)
  have hΘ {a t} (ht : t ∈ F.baseSet a) (v : E') : P.IsOneForm (F.velocity a t v) ∧
      IsVerticalPart g P (F.connection a t) (F.velocity a t v)
        fun i x => Θ a t (extChartAt J t t) i x v := by
    have h := h2 a t _ (hq ht (mem_extChartAt_source t)) v
    rwa [← hv ht (mem_extChartAt_source t), hc, hBt a (mem_extChartAt_source t)] at h
  have hi {a t₀ t} (ht : t ∈ F.baseSet a) (ht' : t ∈ (extChartAt J t₀).source) (v : E') :
      (fun i x => Θ a t (extChartAt J t t) i x (ChernWeil.chartField J t₀ v t)) =
        fun i x => Θ a t₀ (extChartAt J t₀ t) i x v := by
    have h := h2 a t₀ _ (hq ht ht') v
    rw [← hv ht ht', hBt a ht'] at h
    exact (hΘ ht _).2.unique g ho hA (F.isIrreducible a t ht) h.1 h.2
  refine ⟨fun a t => Θ a t (extChartAt J t t), fun a t ht v => hΘ ht v, fun a t₀ i => ?_,
    fun a b t ht v i x hx => ?_, fun a t₀ t ht v w b c hb hc' => ?_⟩
  · refine ((h1 a t₀ i).contMDiffOn.comp (((contMDiffOn_extChartAt (I := J) (x := t₀) (n := ∞)).comp
      contMDiffOn_fst fun z hz => by simpa using hz.1.2).prodMk_space contMDiffOn_snd)
        fun z hz => ⟨hq hz.1.1 hz.1.2, hz.2⟩).congr fun z hz => ContinuousLinearMap.ext fun v => ?_
    exact congrFun (congrFun (hi hz.1.1 hz.1.2 v) i) z.2
  · have ht' := mem_extChartAt_source (I := J) t
    have hW := (hU a t).inter (hU b t)
    have hqt : extChartAt J t t ∈ U a t ∩ U b t := ⟨hq ht.1 ht', hq ht.2 ht'⟩
    have hs (i) : ContDiffOn ℝ ∞ (fun z : E' × Coord 3 =>
        F.change a b ((extChartAt J t).symm z.1) i z.2) ((U a t ∩ U b t) ×ˢ A.domain i) :=
      (contDiffOn_chart (F.contMDiffOn_change a b i) t).mono
        (prod_mono_left fun q hq => ⟨hq.1.1, hq.1.2, hq.2.2⟩)
    have h4 := IsVerticalPart.carried hW
      (fun q hq => F.isBundleIso_change a b _ ⟨hq.1.2, hq.2.2⟩) hs hqt g
      (fun q hq => F.carries_change a b _ ⟨hq.1.2, hq.2.2⟩) (hirr a t _ hqt.1).1
      (fun i μ => (hB a t i μ).mono (prod_mono_left inter_subset_left))
      (fun i μ => (hB b t i μ).mono (prod_mono_left inter_subset_right))
      (h2 a t _ hqt.1 v).1 (h2 a t _ hqt.1 v).2
    have h5 := congrFun (congrFun ((h2 b t _ hqt.2 v).2.unique g ho hA (hirr b t _ hqt.2)
      (h2 b t _ hqt.2 v).1 h4) i) x
    have h6 : mvfderiv J (fun s => F.change a b s i x) t v = fderiv ℝ
        (fun q => F.change a b ((extChartAt J t).symm q) i x) (extChartAt J t t) v := by
      refine (congrArg (mvfderiv J (fun s => F.change a b s i x) t) (hc t v).symm).trans
        (mfderiv_chartField ht' (differentiableAt_fst hW (A.isOpen_domain i) (hs i) hqt hx) ?_ v)
      filter_upwards [(isOpen_extChartAt_source t).mem_nhds ht'] with s hs
      rw [(extChartAt J t).left_inv hs]
    have h7 := ((F.isBundleIso_change a b t ht).2.1 i x hx).1
    refine (congrArg (· * F.change a b t i x) h5).trans ?_
    refine Eq.trans ?_ (congrArg (F.change a b t i x * Θ a t (extChartAt J t t) i x v - ·) h6.symm)
    simp only [conjSection, Pi.sub_apply, indicator_of_mem hx, (extChartAt J t).left_inv ht']
    rw [sub_mul, mul_assoc, h7, mul_one, mul_assoc, h7, mul_one]
  · have hd (w : E') (i : A.Index) (x : Coord 3) :
        DifferentiableAt ℝ (fun s => Θ a t₀ s i x w) (extChartAt J t₀ t) := by
      by_cases hx : x ∈ A.domain i
      · exact (differentiableAt_fst (hU a t₀) (A.isOpen_domain i) (h1 a t₀ i) (hq ht.1 ht.2)
          hx).clm_apply (differentiableAt_const w)
      · refine (differentiableAt_const (0 : End3)).congr_of_eventuallyEq ?_
        filter_upwards [(hU a t₀).mem_nhds (hq ht.1 ht.2)] with s hs
        exact (h2 a t₀ s hs w).2.1.2.1 i x hx
    have hm (v w : E') (i : A.Index) (x : Coord 3) :=
      mfderiv_chartField ht.2 (f := fun s =>
        Θ a s (extChartAt J s s) i x (ChernWeil.chartField J t₀ w s)) (hd w i x) (by
          filter_upwards [(isOpen_extChartAt_source t₀).mem_nhds ht.2,
            (F.isOpen_baseSet a).mem_nhds ht.1] with s hs hs'
          exact congrFun (congrFun (hi hs' hs w) i) x) v
    rw [hv ht.1 ht.2, ← hBt a ht.2] at hb hc'
    have h := h3 a t₀ _ (hq ht.1 ht.2) v w b c hb hc'
    rw [hBt a ht.2] at h
    refine (congrArg (IsVerticalCurvature g P (F.connection a t) b c)
      (funext fun i => funext fun x => ?_)).mp h
    have hj (v : E') := (congrFun (congrFun (hi ht.1 ht.2 v) i) x).symm
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (hm v w i x).symm (hm w v i x).symm)
      (congrArg₂ (· - ·) (congrArg₂ (· * ·) (hj v) (hj w)) (congrArg₂ (· * ·) (hj w) (hj v)))

end ConnectionFamily

end Manifold

end InstantonFloer.Admissible

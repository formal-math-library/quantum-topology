/-
Kähler metrics on manifolds with holomorphic charts and Kähler structures.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.LeviCivitaChart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure

/-!
# Kähler metrics and Kähler structures

A Kähler structure on a manifold is a symplectic form with a compatible integrable complex
structure. On a manifold modelled on `ℝⁿ` with holomorphic charts for a complex structure `J` of
`ℝⁿ`, a metric `g` is a Kähler metric exactly when `J` and the form `g (J u, v)` are a Kähler
structure.

## Main definitions

* `FurtherNotions.WeightFiltration.kahlerForm J g`: the bilinear form `g (J u, v)`.

## Main results

* `FurtherNotions.WeightFiltration.isKahler_iff_exists_kahlerStructure`.
-/

open Bundle Manifold VectorField Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.WeightFiltration

section Alternating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear form as an alternating form of degree one. -/
def oneForm : (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv

/-- The alternating form `(B u v - B v u) / 2` of a bilinear form `B`, as a linear map in `B`. -/
def alternatingPart : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E ℝ).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E [⋀^Fin 1]→L[ℝ] ℝ) oneForm)

/-- The values of the alternating part. -/
theorem alternatingPart_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) :
    alternatingPart B v = (B (v 0) (v 1) - B (v 1) (v 0)) / 2 := by
  show (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((oneForm : (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ).comp B) v = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h : ∀ (a : E) (w : Fin 1 → E), oneForm (B a) w = B a (w 0) := fun _ _ => rfl
  simp only [ContinuousLinearMap.comp_apply, h]
  simp [Fin.removeNth]
  ring

end Alternating

open leviCivita

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

variable (J g) in
/-- The bilinear form `g (J u, v)` of a metric `g` and a linear map `J` of `ℝⁿ`. -/
def kahlerForm (x : M) : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from g.inner x).comp J

variable (J g) in
/-- The form `g (J u, v)` as an alternating form. -/
def kahlerTwoForm (x : M) : TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ from
    alternatingPart (E := EuclideanSpace ℝ (Fin n)) (kahlerForm J g x)

/-- The form in the chart at a point. -/
theorem localTwoForm_kahlerTwoForm (hM : CommutesWithCharts J M) {x : M}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) x).target) :
    Manifold.localTwoForm (𝓡 n) M (kahlerTwoForm J g) x z =
      alternatingPart ((chartMetric g x z).comp J) := by
  have hz' : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target := by simpa using hz
  have hs := (extChartAt (𝓡 n) x).map_target hz
  set q := (extChartAt (𝓡 n) x).symm z with hq
  have hD : (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (range (𝓡 n)) z) = tangentCoordChange (𝓡 n) x q q := by
    rw [show range (𝓡 n) = univ from by simp, mfderivWithin_univ, ← mfderiv_chartAt_symm hz']
    simp
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : ∀ a b : EuclideanSpace ℝ (Fin n),
      kahlerForm J g q (tangentCoordChange (𝓡 n) x q q a) (tangentCoordChange (𝓡 n) x q q b) =
        (chartMetric g x z).comp J a b := fun a b =>
    congrArg (fun w : EuclideanSpace ℝ (Fin n) => g.inner q w (tangentCoordChange (𝓡 n) x q q b))
      (hM x q q hs (mem_extChartAt_source q) a).symm
  rw [alternatingPart_apply, ← h, ← h, ← hD]
  exact alternatingPart_apply (E := EuclideanSpace ℝ (Fin n)) (kahlerForm J g q) _

/-- The derivatives of a skew-symmetric form `g (J u, v)` in a chart are skew-symmetric. -/
theorem fderiv_chartMetric_skew (hM : CommutesWithCharts J M)
    (hJ : ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
      kahlerForm J g x u v = -kahlerForm J g x v u) (x : M) (a b c : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) c (J a) b =
      -fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) c (J b) a := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := fun a b =>
    (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) a)
  have hG := differentiableAt_chartMetric g x
  have hL : ∀ a b, fderiv ℝ (fun z => L a b (chartMetric g x z)) (extChartAt (𝓡 n) x x) c =
      fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) c a b := fun a b =>
    congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T c)
      ((L a b).hasFDerivAt.comp _ hG.hasFDerivAt).fderiv
  have hev : (fun z => L (J a) b (chartMetric g x z)) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)]
      fun z => -L (J b) a (chartMetric g x z) := by
    refine eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz => ?_
    have hs := (extChartAt (𝓡 n) x).map_target hz
    set q := (extChartAt (𝓡 n) x).symm z with hq
    have h : ∀ a b : EuclideanSpace ℝ (Fin n), L (J a) b (chartMetric g x z) =
        kahlerForm J g q (tangentCoordChange (𝓡 n) x q q a)
          (tangentCoordChange (𝓡 n) x q q b) := fun a b =>
      congrArg (fun w : EuclideanSpace ℝ (Fin n) =>
        g.inner q w (tangentCoordChange (𝓡 n) x q q b)) (hM x q q hs (mem_extChartAt_source q) a)
    show L (J a) b (chartMetric g x z) = -L (J b) a (chartMetric g x z)
    rw [h, h]
    exact hJ q _ _
  rw [← hL, ← hL, hev.fderiv_eq, fderiv_fun_neg]
  rfl

/-- The exterior derivative of the form at a point, in the chart there. -/
theorem extDerivWithin_kahlerTwoForm (hM : CommutesWithCharts J M)
    (hJ : ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
      kahlerForm J g x u v = -kahlerForm J g x v u) (x : M)
    (v : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    extDerivWithin (Manifold.localTwoForm (𝓡 n) M (kahlerTwoForm J g) x) (range (𝓡 n))
        (extChartAt (𝓡 n) x x) v =
      fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) (v 0) (J (v 1)) (v 2) +
        fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) (v 1) (J (v 2)) (v 0) +
          fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) (v 2) (J (v 0)) (v 1) := by
  let C : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).flip J
  have hG := differentiableAt_chartMetric g x
  have hev : Manifold.localTwoForm (𝓡 n) M (kahlerTwoForm J g) x =ᶠ[𝓝 (extChartAt (𝓡 n) x x)]
      fun z => (alternatingPart.comp C) (chartMetric g x z) :=
    eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz => localTwoForm_kahlerTwoForm hM hz
  have hd : fderiv ℝ (Manifold.localTwoForm (𝓡 n) M (kahlerTwoForm J g) x)
      (extChartAt (𝓡 n) x x) =
        (alternatingPart.comp C).comp (fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x)) :=
    hev.fderiv_eq.trans ((alternatingPart.comp C).hasFDerivAt.comp _ hG.hasFDerivAt).fderiv
  rw [show range (𝓡 n) = univ from by simp, extDerivWithin_univ, _root_.extDeriv, hd,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have hv : ∀ (a : EuclideanSpace ℝ (Fin n)) (w : Fin 2 → EuclideanSpace ℝ (Fin n)),
      (alternatingPart.comp C).comp (fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x)) a w =
        fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) a (J (w 0)) (w 1) := fun a w => by
    refine (alternatingPart_apply _ w).trans ?_
    have h := fderiv_chartMetric_skew hM hJ x (w 1) (w 0) a
    show (fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) a (J (w 0)) (w 1) -
      fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x) a (J (w 1)) (w 0)) / 2 = _
    rw [h]
    ring
  rw [hv, hv, hv]
  set D := fderiv ℝ (chartMetric g x) (extChartAt (𝓡 n) x x)
  have h : D (v 1) (J (v 0)) (v 2) = -D (v 1) (J (v 2)) (v 0) :=
    fderiv_chartMetric_skew hM hJ x (v 0) (v 2) (v 1)
  show (-1 : ℤ) ^ 0 • D (v 0) (J (v 1)) (v 2) + (-1 : ℤ) ^ 1 • D (v 1) (J (v 0)) (v 2) +
    (-1 : ℤ) ^ 2 • D (v 2) (J (v 0)) (v 1) = _
  rw [h]
  simp

/-- The form is smooth in the charts. -/
theorem contDiffWithinAt_kahlerTwoForm (hM : CommutesWithCharts J M) (x : M) :
    ContDiffWithinAt ℝ ∞ (Manifold.localTwoForm (𝓡 n) M (kahlerTwoForm J g) x) (range (𝓡 n))
      (extChartAt (𝓡 n) x x) := by
  let C : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).flip J
  have hx : extChartAt (𝓡 n) x x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target := by simp
  have hG : ContDiffAt ℝ ∞ (chartMetric g x) (extChartAt (𝓡 n) x x) :=
    (isMetricOn_chartMetric g x).contDiffAt hx
  exact (((alternatingPart.comp C).contDiff.contDiffAt.comp _ hG).congr_of_eventuallyEq
    (eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz =>
      localTwoForm_kahlerTwoForm hM hz)).contDiffWithinAt

variable (J) in
/-- The field `J X`. -/
def turnField (X : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  (J (X x) : EuclideanSpace ℝ (Fin n))

/-- A linear map that commutes with the changes of charts acts on the components of fields. -/
theorem chartField_turnField (hM : CommutesWithCharts J M) (X : (x : M) → TangentSpace (𝓡 n) x)
    {x : M} {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) x).target) :
    chartField (turnField J X) x z = J (chartField X x z) :=
  hM _ x _ (mem_extChartAt_source _) ((extChartAt (𝓡 n) x).map_target hz) _

/-- A linear map that commutes with the changes of charts keeps smooth fields. -/
theorem contMDiff_turnField (hM : CommutesWithCharts J M) {X : (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x =>
      (⟨x, turnField J X x⟩ : TangentBundle (𝓡 n) M) := fun x => by
  have h := (contMDiffAt_section (IB := 𝓡 n) x).1 (hX x)
  refine (contMDiffAt_section (IB := 𝓡 n) x).2
    ((J.contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source (I := 𝓡 n) x)]
    with y hy
  exact hM y x y (mem_extChartAt_source y) hy (X y)

/-- The derivative of the components of the field `J X`. -/
theorem fderiv_chartField_turnField (hM : CommutesWithCharts J M)
    {X : (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) (x : M)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (chartField (turnField J X) x) (extChartAt (𝓡 n) x x) v =
      J (fderiv ℝ (chartField X x) (extChartAt (𝓡 n) x x) v) := by
  have hev : chartField (turnField J X) x =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] J ∘ chartField X x :=
    eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz => chartField_turnField hM X hz
  rw [hev.fderiv_eq, (J.hasFDerivAt.comp _ (differentiableAt_chartField
    ((hX x).mdifferentiableAt (by simp))).hasFDerivAt).fderiv]
  rfl

/-- A linear map with square minus one that commutes with the changes of charts is integrable. -/
theorem nijenhuis_eq_zero (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v)
    {X Y : (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) (x : M) :
    mlieBracket (𝓡 n) (turnField J X) (turnField J Y) x -
      turnField J (mlieBracket (𝓡 n) (turnField J X) Y) x -
        turnField J (mlieBracket (𝓡 n) X (turnField J Y)) x - mlieBracket (𝓡 n) X Y x = 0 := by
  let DX := fderiv ℝ (chartField X x) (extChartAt (𝓡 n) x x)
  let DY := fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x)
  have hX' := fderiv_chartField_turnField hM hX x
  have hY' := fderiv_chartField_turnField hM hY x
  have key : ∀ u v b₁ b₂ b₃ b₄ : EuclideanSpace ℝ (Fin n), b₁ = J (DY (J u)) - J (DX (J v)) →
      b₂ = DY (J u) - J (DX v) → b₃ = J (DY u) - DX (J v) → b₄ = DY u - DX v →
        b₁ - J b₂ - J b₃ - b₄ = 0 := by
    rintro u v _ _ _ _ rfl rfl rfl rfl
    simp only [map_sub, hJ]
    abel
  exact key (X x) (Y x) _ _ _ _
    ((mlieBracket_eq _ _ x).trans (congrArg₂ (· - ·) (hY' _) (hX' _)))
    ((mlieBracket_eq _ _ x).trans (congrArg (_ - ·) (hX' _)))
    ((mlieBracket_eq _ _ x).trans (congrArg (· - _) (hY' _))) (mlieBracket_eq _ _ x)

/-- **A metric is a Kähler metric for holomorphic charts exactly when the complex structure and the
form `g (J u, v)` are a Kähler structure.** -/
theorem isKahler_iff_exists_kahlerStructure [Nonempty M] (hM : CommutesWithCharts J M) :
    IsKahler J g ↔ ∃ K : KahlerStructure (𝓡 n) (kahlerForm J g), K.J = fun _ => J := by
  have hskew : (∀ v, J (J v) = -v) → (∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
      kahlerForm J g x (J u) (J v) = kahlerForm J g x u v) →
        ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
          kahlerForm J g x u v = -kahlerForm J g x v u := fun hJ hΩ x u v => by
    let G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner x
    have hG : ∀ a b, G a b = G b a := g.symm x
    show G (J u) v = -G (J v) u
    have h : G (J (J u)) (J v) = G (J u) v := hΩ x u v
    rw [← h, hJ, map_neg, neg_apply, hG]
  have happ : (∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
      kahlerForm J g x u v = -kahlerForm J g x v u) → ∀ (x : M) (v w : EuclideanSpace ℝ (Fin n)),
        kahlerTwoForm J g x ![v, w] = kahlerForm J g x v w := fun hs x v w => by
    refine (alternatingPart_apply (E := EuclideanSpace ℝ (Fin n)) _ _).trans ?_
    show (kahlerForm J g x v w - kahlerForm J g x w v) / 2 = _
    rw [hs x w v]
    ring
  constructor
  · intro h
    have hΩ : ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
        kahlerForm J g x (J u) (J v) = kahlerForm J g x u v := fun x u v => h.inner_apply x (J u) v
    have hs := hskew h.apply_apply hΩ
    have hpos : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), v ≠ 0 → 0 < kahlerForm J g x v (J v) :=
      fun x v hv => g.pos x (J v) fun h0 => hv (by
        have h1 := h.apply_apply v
        rwa [show J v = 0 from h0, map_zero, eq_comm, neg_eq_zero] at h1)
    refine ⟨{
      J := fun _ => J
      contMDiff_J := fun X hX => contMDiff_turnField hM hX
      J_J := fun _ v => h.apply_apply v
      symplecticForm := {
        toFun := kahlerTwoForm J g
        contDiffWithinAt := contDiffWithinAt_kahlerTwoForm hM
        closed := fun x => ContinuousAlternatingMap.ext fun v =>
          (extDerivWithin_kahlerTwoForm hM hs x v).trans (h.closed x _ _ _)
        nondegenerate := fun x v hv => by
          by_contra h0
          exact (hpos x v h0).ne' ((happ hs x v _).symm.trans (hv _)) }
      symplecticForm_apply := happ hs
      Ω_J := hΩ
      Ω_pos := hpos
      nijenhuis := fun X Y hX hY x => nijenhuis_eq_zero hM h.apply_apply hX hY x }, rfl⟩
  · rintro ⟨K, hK⟩
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hJ : ∀ v, J (J v) = -v := fun v => by
      have h := K.J_J x₀ v
      rw [hK] at h
      exact h
    have hΩ : ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
        kahlerForm J g x (J u) (J v) = kahlerForm J g x u v := fun x u v => by
      have h := K.Ω_J x u v
      rw [hK] at h
      exact h
    have hs := hskew hJ hΩ
    have hσ : K.symplecticForm.toFun = kahlerTwoForm J g :=
      funext fun x => ContinuousAlternatingMap.ext fun v => by
        have hv : v = ![v 0, v 1] := by
          ext i
          fin_cases i <;> rfl
        rw [hv, K.symplecticForm_apply]
        exact (happ hs x (v 0) (v 1)).symm
    refine ⟨hJ, hM, fun x u v => ?_, fun c u v w => ?_⟩
    · let G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner x
      have hG : ∀ a b, G a b = G b a := g.symm x
      have h : G (J u) (J v) = -G (J (J v)) u := hs x u (J v)
      show G (J u) (J v) = G u v
      rw [h, hJ, map_neg, neg_apply, neg_neg, hG]
    · have h := extDerivWithin_kahlerTwoForm hM hs c ![u, v, w]
      rw [← hσ, K.symplecticForm.closed] at h
      exact h.symm

end FurtherNotions.WeightFiltration

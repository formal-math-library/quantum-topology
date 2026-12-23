/-
Smooth families of equations of Dirac type over a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.DiracFamilies.Solve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Dirac

/-!
# Smooth families of equations

Over a closed manifold let an operator of Dirac type have a term of order zero which depends
smoothly on a parameter and on the point together.  If the operators have no kernel, the solutions
of a smooth family of equations form a smooth family.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_iff`: smooth families in the charts.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isOperatorFamily`: the operators in the charts.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_of_apply`: solutions of equations of
  first order.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_square_eq`,
  `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_of_square`: solutions of equations of
  second order.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_square_eq_smul`: the lowest eigensection of an
  equation of second order.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {F : MetricBundle T V}

/-- **Smooth families of sections in the charts.** -/
theorem isSmoothFamily_iff {f : P → SmoothSection F} :
    F.IsSmoothFamily U (fun p => f p) ↔ ∀ c, ContDiffOn ℝ ∞
      (fun z : P × E => F.readings.read c (f z.1) z.2) (U ×ˢ F.readings.domain c) := by
  refine ⟨fun hf c => ?_, fun h k => ?_⟩
  · exact ((hf (T.index (c : T.Base))).comp (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M) (Refined.toBase (c : T.Base))).mono
        (Refined.extChartAt_target_subset (c : T.Base))).comp contDiff_snd.contMDiff.contMDiffOn
          fun z hz => hz.2)) fun z hz =>
            ⟨hz.1, Refined.toBase_symm_mem (c : T.Base) hz.2⟩).contDiffOn
  · rintro ⟨p, x⟩ ⟨hp, hx⟩
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ DiracSystem.SectionCharts.chartIndex I T.Base,
        (chartPartition I T.Base).1 c x ≠ 0 := by
      by_contra! h0
      have h1 := DiracSystem.SectionCharts.sum_chartPartition (I := I) (M := T.Base) x
      rw [Finset.sum_eq_zero h0] at h1
      exact zero_ne_one h1
    have hs : (x : T.Base) ∈ (extChartAt I c).source :=
      DiracSystem.SectionCharts.tsupport_chartPartition c (subset_tsupport _ hcx)
    have hs' := (Refined.extChartAt_source c).subset hs
    have hl : x ∈ T.source (T.index c) := hs'.2
    have h1 : ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
        (fun z : P × M => F.read (T.index c) (f z.1) z.2)
        (U ×ˢ ((extChartAt I (Refined.toBase c)).source ∩ T.source (T.index c))) (p, x) := by
      have h0 : ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞
          (fun z : P × M => (z.1, extChartAt I (Refined.toBase c) z.2))
          (U ×ˢ ((extChartAt I (Refined.toBase c)).source ∩ T.source (T.index c))) (p, x) :=
        contMDiffWithinAt_fst.prodMk_space ((contMDiffAt_extChartAt' (by simpa using
          hs'.1)).comp_contMDiffWithinAt (p, x) contMDiffWithinAt_snd)
      have hm : MapsTo (fun z : P × M => (z.1, extChartAt I (Refined.toBase c) z.2))
          (U ×ˢ ((extChartAt I (Refined.toBase c)).source ∩ T.source (T.index c)))
          (U ×ˢ (extChartAt I c).target) := fun z hz =>
        ⟨hz.1, (extChartAt I c).map_source ((Refined.extChartAt_source c).superset hz.2)⟩
      refine ((h ⟨c, hc⟩ (p, extChartAt I c x) ⟨hp, (extChartAt I c).map_source hs⟩
        ).contMDiffWithinAt.comp (p, x) h0 hm).congr (fun z hz => ?_) ?_
      · exact congrArg (fun y => F.read (T.index c) (f z.1) y)
          ((extChartAt I (Refined.toBase c)).left_inv hz.2.1).symm
      · exact congrArg (fun y => F.read (T.index c) (f p) y)
          ((extChartAt I (Refined.toBase c)).left_inv hs'.1).symm
    have h2 : ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
        (fun z : P × M => F.read k (f z.1) z.2)
        (U ×ˢ ((extChartAt I (Refined.toBase c)).source ∩ T.source (T.index c))) (p, x) := by
      refine (((F.contMDiffAt_change hx hl).comp_contMDiffWithinAt (p, x)
        contMDiffWithinAt_snd).clm_apply h1).congr (fun z hz => ?_) ?_
      · exact (F.change_read k (T.index c) (f z.1) z.2).symm
      · exact (F.change_read k (T.index c) (f p) x).symm
    refine h2.mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (((isOpen_extChartAt_source (Refined.toBase c)).inter (T.isOpen_source _)).mem_nhds hs'))

/-- A field of linear maps of the fibres in a chart. -/
private def fieldInChart (F : MetricBundle T V) (Y : M → V →L[ℝ] V)
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) (y : E) : V →L[ℝ] V :=
  ((F.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y)).toContinuousLinearEquiv :
      V →L[ℝ] V) ∘L Y ((extChartAt I (c : T.Base)).symm y) ∘L
    ((F.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm
      y)).symm.toContinuousLinearEquiv : V →L[ℝ] V)

private theorem fieldInChart_read (F : MetricBundle T V) (Y : M → V →L[ℝ] V)
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) (y : E) (u : SmoothSection F) :
    F.fieldInChart Y c y (F.readings.read c u y) =
      F.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y)
        (Y ((extChartAt I (c : T.Base)).symm y) (u ((extChartAt I (c : T.Base)).symm y))) :=
  congrArg (fun v => F.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y)
      (Y ((extChartAt I (c : T.Base)).symm y) v))
    ((F.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y)).symm_apply_apply _)

private theorem contDiffOn_fieldInChart {Y : P → M → V →L[ℝ] V}
    (hY : ∀ k q, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
      (fun z : P × M => F.turn k z.2 (Y z.1 z.2 ((F.turn k z.2).symm q))) (U ×ˢ T.source k))
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) :
    ContDiffOn ℝ ∞ (fun z : P × E => F.fieldInChart (Y z.1) c z.2) (U ×ˢ F.readings.domain c) :=
  contDiffOn_clm_apply.2 fun q => ((hY (T.index (c : T.Base)) q).comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk (((contMDiffOn_extChartAt_symm (n := ∞) (I := I)
      (M := M) (Refined.toBase (c : T.Base))).mono (Refined.extChartAt_target_subset
        (c : T.Base))).comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2)) fun _ hz =>
          ⟨hz.1, Refined.toBase_symm_mem (c : T.Base) hz.2⟩).contDiffOn

private theorem contDiffOn_fieldInChart_const {Y : M → V →L[ℝ] V} (hY : ∀ k q,
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => F.turn k x (Y x ((F.turn k x).symm q))) (T.source k))
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) :
    ContDiffOn ℝ ∞ (F.fieldInChart Y c) (F.readings.domain c) := by
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × E => F.fieldInChart Y c z.2)
      (univ ×ˢ F.readings.domain c) := contDiffOn_fieldInChart (Y := fun _ => Y) (fun k q =>
    (hY k q).comp contMDiff_snd.contMDiffOn fun _ hz => hz.2) c
  exact h.comp (f := fun y => ((0 : ℝ), y)) (contDiff_prodMk_right 0).contDiffOn
    fun _ hy => ⟨mem_univ _, hy⟩

/-- A smooth field of linear maps of the fibres, acting on the smooth sections. -/
def fieldMap (F : MetricBundle T V) (Y : M → V →L[ℝ] V) (hY : ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
    (fun x => F.turn k x (Y x ((F.turn k x).symm q))) (T.source k)) : End ℝ (SmoothSection F) where
  toFun u := SmoothSection.mk F (fun x => Y x (u x)) fun k => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => ∑ l, ⟪b l, F.read k u x⟫ •
        F.turn k x (Y x ((F.turn k x).symm (b l)))) (T.source k) :=
      contMDiffOn_finsetSum fun l _ =>
        ((innerSL ℝ (b l)).contMDiff.comp_contMDiffOn (u.isSmooth k)).smul (hY k (b l))
    refine h1.congr fun x _ => ?_
    have h : F.turn k x (Y x (u x)) = F.turn k x (Y x ((F.turn k x).symm (F.read k u x))) :=
      congrArg (fun v => F.turn k x (Y x v)) ((F.turn k x).symm_apply_apply (u x)).symm
    refine h.trans ?_
    conv_lhs => rw [← b.sum_repr (F.read k u x)]
    simp only [map_sum, map_smul, b.repr_apply_apply]
  map_add' u v := DFunLike.ext _ _ fun x => map_add (Y x) (u x) (v x)
  map_smul' c u := DFunLike.ext _ _ fun x => map_smul (Y x) c (u x)

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- A linear map of the fibres which commutes with the gauges is a smooth field. -/
private theorem contMDiffOn_turn_field {ζ : V →L[ℝ] V}
    (hζt : ∀ k, ∀ x ∈ T.source k, ∀ q, F.turn k x (ζ q) = ζ (F.turn k x q)) (k : T.Index) (q : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => F.turn k x (ζ ((F.turn k x).symm q))) (T.source k) :=
  (contMDiffOn_const (c := ζ q)).congr fun x hx => by
    rw [hζt k x hx, LinearIsometryEquiv.apply_symm_apply]

/-- A symmetric linear map of the fibres acts on the sections as one. -/
private theorem isSymmetric_fieldMap {ζ : V →L[ℝ] V} (hζ : ∀ q r, ⟪ζ q, r⟫ = ⟪q, ζ r⟫)
    (h : ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => F.turn k x (ζ ((F.turn k x).symm q)))
      (T.source k)) : (F.fieldMap (fun _ => ζ) h).IsSymmetric := fun u v => by
  borelize M
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => hζ (u x) (v x))

section Dirac

variable {σ : Fin n → V →L[ℝ] V} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hturn : ∀ k, ∀ x ∈ T.source k, ∀ i p,
    F.turn k x (σ i p) = ∑ j, T.turn k x j i • σ j (F.turn k x p))

include hskew hcl hturn

section Square

variable {Y : M → V →L[ℝ] V} (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun x => F.turn k x (Y x ((F.turn k x).symm p))) (T.source k))
    {D : End ℝ (SmoothSection F)} (hD : ∀ u x, D u x = ∑ i, σ i (F.deriv i u x) + Y x (u x))
    (hsymm : D.IsSymmetric) {ζ : V →L[ℝ] V} (hζζ : ∀ q, ζ (ζ q) = ζ q)
    (hζ : ∀ q r, ⟪ζ q, r⟫ = ⟪q, ζ r⟫)
    (hζt : ∀ k, ∀ x ∈ T.source k, ∀ q, F.turn k x (ζ q) = ζ (F.turn k x q))
    {ρ : M → V →L[ℝ] V} (hρ : ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun x => F.turn k x (ρ x ((F.turn k x).symm q))) (T.source k))
    (hR : ∀ u : SmoothSection F, (∀ x, ζ (u x) = u x) → ∀ x,
      D (D u) x = ζ (D (D u) x) + ρ x (u x))
include hY hD hsymm hζζ hζ hζt hρ hR

/-- The square of an operator of Dirac type which keeps the sections with values in the image of a
projection up to a term of order zero, in the scale of the operator. -/
private theorem exists_fieldMap : ∃ (hT : SpectralFlow.SolvableOperator D)
    (Z R : End ℝ (SmoothSection F)), (∀ u x, Z u x = ζ (u x)) ∧
      (∀ (m : ℕ) (x : UniformSpace.Completion (SmoothSection F)),
        (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ p, hT.embed m p = x) ∧
      (∀ u, Z (Z u) = Z u) ∧ Z.IsSymmetric ∧ (∀ m, hT.IsScaleBounded m m Z) ∧
      (∀ u, D (D (Z u)) = Z (D (D (Z u))) + R (Z u)) ∧ ∀ m, hT.IsScaleBounded m m R := by
  obtain ⟨a, b, h⟩ := exists_isDirac hskew hcl hturn hY hD hsymm
  have hζs := contMDiffOn_turn_field hζt
  set Z := F.fieldMap (fun _ => ζ) hζs
  have hZ (u x) : Z u x = ζ (u x) := rfl
  have hZZ {u} (x) : ζ (Z u x) = Z u x := hζζ (u x)
  set R := F.fieldMap ρ hρ
  have hRx (u x) : R u x = ρ x (u x) := rfl
  refine ⟨h.solvableOperator, Z, R, hZ, fun m x hx => h.exists_embed_eq_of_mem_range m hx,
    fun u => DFunLike.ext _ _ fun x => hZZ x, isSymmetric_fieldMap hζ hζs,
    h.isScaleBounded_of_zeroOrder Z (β := fun _ _ => ζ) (fun _ => contDiffOn_const)
      fun c u y hy => hζt _ _ (Refined.toBase_symm_mem (c : T.Base) hy) _,
    fun u => DFunLike.ext _ _ fun x => ?_,
    h.isScaleBounded_of_zeroOrder R (β := fun c => F.fieldInChart ρ c)
      (contDiffOn_fieldInChart_const hρ) fun c u y hy => (F.fieldInChart_read ρ c y u).symm⟩
  rw [SmoothSection.coe_add, Pi.add_apply, hRx, hZ (D (D (Z u)))]
  exact hR (Z u) hZZ x

/-- **An equation of second order is solvable.**  The square of an operator of Dirac type keeps the
sections with values in the image of the projection `ζ` up to a term of order zero, and the operator
has no kernel there. -/
theorem exists_square_eq (hker : ∀ u : SmoothSection F, (∀ x, ζ (u x) = u x) → D u = 0 → u = 0)
    (w : SmoothSection F) :
    ∃ u : SmoothSection F, (∀ x, ζ (u x) = u x) ∧ ∀ x, ζ (D (D u) x) = ζ (w x) := by
  obtain ⟨hT, Z, R, hZ, hS, hZZ, hZs, hZb, hR', hRb⟩ :=
    exists_fieldMap hskew hcl hturn hY hD hsymm hζζ hζ hζt hρ hR
  obtain ⟨G, hG, hG', -, -⟩ := hT.exists_inverse_square hS hZZ hZs hZb hR' hRb fun u hu =>
    hker _ (fun x => by rw [← hZ, hZZ]) hu
  exact ⟨G w, fun x => by rw [← hZ, hG], fun x => by rw [← hZ, ← hZ, hG']⟩

/-- **The lowest eigensection of an equation of second order.**  The square of an operator of Dirac
type keeps the sections with values in the image of the projection `ζ` up to a term of order zero,
and there is such a section which does not vanish. -/
theorem exists_square_eq_smul {w : SmoothSection F} (hw : ∀ x, ζ (w x) = w x) (hw0 : w ≠ 0) :
    ∃ (μ : ℝ) (u : SmoothSection F), (∀ x, ζ (u x) = u x) ∧ ‖u‖ = 1 ∧
      (∀ x, ζ (D (D u) x) = μ • u x) ∧
      ∀ v : SmoothSection F, (∀ x, ζ (v x) = v x) → μ * ‖v‖ ^ 2 ≤ ‖D v‖ ^ 2 := by
  obtain ⟨hT, Z, R, hZ, hS, hZZ, hZs, hZb, hR', hRb⟩ :=
    exists_fieldMap hskew hcl hturn hY hD hsymm hζζ hζ hζt hρ hR
  obtain ⟨μ, u, hu, hu1, hu2, h⟩ := hT.exists_lowest_eigenvector hS hZZ hZs hZb hR' hRb
    (DFunLike.ext _ _ fun x => (hZ w x).trans (hw x)) hw0
  exact ⟨μ, u, fun x => by rw [← hZ, hu], hu1, fun x => by rw [← hZ, hu2]; rfl, fun v hv =>
    h v (DFunLike.ext _ _ fun x => (hZ v x).trans (hv x))⟩

end Square

variable {Y : P → M → V →L[ℝ] V} (hY : ∀ k q, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
    (fun z : P × M => F.turn k z.2 (Y z.1 z.2 ((F.turn k z.2).symm q))) (U ×ˢ T.source k))
  {D : P → End ℝ (SmoothSection F)}
  (hD : ∀ p ∈ U, ∀ u x, D p u x = ∑ i, σ i (F.deriv i u x) + Y p x (u x))
  (hsymm : ∀ p ∈ U, (D p).IsSymmetric)
include hY hD hsymm

/-- **A family of operators of Dirac type in the charts.** -/
theorem exists_isOperatorFamily : ∃ a b, F.readings.IsOperatorFamily (finBasis ℝ E) U D a b ∧
    ∀ p ∈ U, F.readings.IsDirac (finBasis ℝ E) (D p) (fun c i y => a c i (p, y))
      fun c y => b c (p, y) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, 0, ⟨by simp, by simp, by simp⟩, by simp⟩
  obtain ⟨a, b, h₀⟩ := exists_isDirac hskew hcl hturn (Y := Y p₀) (fun k q => (hY k q).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨hp₀, hx⟩) (hD p₀ hp₀)
      (hsymm p₀ hp₀)
  have hW (c) : ContDiffOn ℝ ∞ (fun z : P × E => F.fieldInChart (fun x => Y z.1 x - Y p₀ x) c z.2)
      (U ×ˢ F.readings.domain c) :=
    contDiffOn_fieldInChart (Y := fun p x => Y p x - Y p₀ x) (fun k q => ((hY k q).sub
      ((hY k q).comp ((contMDiff_const (c := p₀)).prodMk contMDiff_snd).contMDiffOn
        fun _ hz => ⟨hp₀, hz.2⟩)).congr fun z _ => map_sub (F.turn k z.2) _ _) c
  have hr : ∀ p ∈ U, ∀ c u, ∀ y ∈ F.readings.domain c, F.readings.read c (D p u) y =
      (∑ i, a c i y (fderiv ℝ (F.readings.read c u) y (finBasis ℝ E i))) +
        (b c y + F.fieldInChart (fun x => Y p x - Y p₀ x) c y) (F.readings.read c u y) := by
    intro p hp c u y hy
    set x : M := (extChartAt I (c : T.Base)).symm y
    have h1 : D p u x = D p₀ u x + (Y p x - Y p₀ x) (u x) := by
      rw [hD p hp, hD p₀ hp₀, _root_.sub_apply]
      abel
    rw [_root_.add_apply, ← add_assoc, ← h₀.read_apply c u y hy, fieldInChart_read]
    exact (congrArg (F.turn (T.index (c : T.Base)) x) h1).trans (map_add _ _ _)
  exact ⟨fun c i z => a c i z.2, fun c z => b c z.2 +
      F.fieldInChart (fun x => Y z.1 x - Y p₀ x) c z.2,
    ⟨fun c i => (h₀.contDiffOn_symbol c i).comp contDiffOn_snd fun z hz => hz.2, fun c =>
      ((h₀.contDiffOn_zeroOrder c).comp contDiffOn_snd fun z hz => hz.2).add (hW c), hr⟩,
    fun p hp => ⟨hsymm p hp, h₀.contDiffOn_symbol, fun c => (h₀.contDiffOn_zeroOrder c).add
      ((hW c).comp (contDiff_prodMk_right p).contDiffOn fun y hy => ⟨hp, hy⟩), hr p hp,
        h₀.exists_gram⟩⟩

variable [FiniteDimensional ℝ P] (hU : IsOpen U)
include hU

/-- **Equations of Dirac type without kernel are solved in smooth families.** -/
theorem isSmoothFamily_of_apply (hker : ∀ p ∈ U, ∀ u, D p u = 0 → u = 0) {f : P → SmoothSection F}
    (hf : F.IsSmoothFamily U fun p => D p (f p)) : F.IsSmoothFamily U fun p => f p := by
  obtain ⟨a, b, h, h'⟩ := exists_isOperatorFamily hskew hcl hturn hY hD hsymm
  exact isSmoothFamily_iff.2 (F.readings.contDiffOn_read_of_isDirac hU h h' hker
    (isSmoothFamily_iff.1 hf))

/-- **Equations of second order are solved in smooth families.**  The squares of the operators keep
the sections with values in the image of the projection `ζ` up to terms of order zero, and the
operators have no kernel there. -/
theorem isSmoothFamily_of_square {ζ : V →L[ℝ] V} (hζζ : ∀ q, ζ (ζ q) = ζ q)
    (hζ : ∀ q r, ⟪ζ q, r⟫ = ⟪q, ζ r⟫)
    (hζt : ∀ k, ∀ x ∈ T.source k, ∀ q, F.turn k x (ζ q) = ζ (F.turn k x q))
    {ρ : P → M → V →L[ℝ] V} (hρ : ∀ p ∈ U, ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun x => F.turn k x (ρ p x ((F.turn k x).symm q))) (T.source k))
    (hR : ∀ p ∈ U, ∀ u : SmoothSection F, (∀ x, ζ (u x) = u x) → ∀ x,
      D p (D p u) x = ζ (D p (D p u) x) + ρ p x (u x))
    (hker : ∀ p ∈ U, ∀ u : SmoothSection F, (∀ x, ζ (u x) = u x) → D p u = 0 → u = 0)
    {f : P → SmoothSection F} (hf : ∀ p ∈ U, ∀ x, ζ (f p x) = f p x)
    (hf' : F.IsSmoothFamily U fun p x => ζ (D p (D p (f p)) x)) :
    F.IsSmoothFamily U fun p => f p := by
  classical
  obtain ⟨a, b, h, h'⟩ := exists_isOperatorFamily hskew hcl hturn hY hD hsymm
  have hζs := contMDiffOn_turn_field hζt
  set Z := F.fieldMap (fun _ => ζ) hζs
  have hZ (u x) : Z u x = ζ (u x) := rfl
  have hZZ {u} (x) : ζ (Z u x) = Z u x := hζζ (u x)
  let R : P → End ℝ (SmoothSection F) := fun p =>
    if hp : p ∈ U then F.fieldMap (ρ p) (hρ p hp) else 0
  have hRx : ∀ p ∈ U, ∀ u x, R p u x = ρ p x (u x) := fun p hp u x => by
    simp only [R, dif_pos hp]
    rfl
  refine isSmoothFamily_iff.2 (F.readings.contDiffOn_read_of_square hU h h' (Z := Z)
    (fun u => DFunLike.ext _ _ fun x => hζζ _) (isSymmetric_fieldMap hζ hζs) (ζ := fun _ _ => ζ)
    (fun _ => contDiffOn_const)
    (fun c u y hy => hζt _ _ (Refined.toBase_symm_mem (c : T.Base) hy) _) (R := R)
    (fun p hp u => DFunLike.ext _ _ fun x => ?_) (ρ := fun p c => F.fieldInChart (ρ p) c)
    (fun p hp c => ?_) (fun p hp c u y hy => ?_) (fun p hp u hu => hker p hp _ hZZ hu)
    (fun p hp => DFunLike.ext _ _ fun x => hf p hp x)
    (isSmoothFamily_iff (f := fun p => Z (D p (D p (f p)))).1 hf'))
  · rw [SmoothSection.coe_add, Pi.add_apply, hRx p hp, hZ (D p (D p (Z u)))]
    exact hR p hp (Z u) hZZ x
  · exact contDiffOn_fieldInChart_const (hρ p hp) c
  · exact (congrArg (F.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y))
      (hRx p hp u _)).trans (F.fieldInChart_read (ρ p) c y u).symm

end Dirac

end FurtherProofs.InstantonKnot.MetricBundle

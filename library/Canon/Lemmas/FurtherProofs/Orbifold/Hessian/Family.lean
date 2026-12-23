/-
Smooth families of equations of Dirac type over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.DiracFamilies.Solve
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Dirac

/-!
# Smooth families of equations over orbifolds

Over a closed orbifold let an operator of Dirac type have a term of order zero which depends
smoothly on a parameter and on the point together.  If the operators have no kernel, the solutions
of a smooth family of equations form a smooth family.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_iff`: smooth families in the charts.
* `FurtherProofs.Orbifold.MetricBundle.exists_isOperatorFamily`: the operators in the charts.
* `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_of_apply`: solutions of equations of first
  order.
* `FurtherProofs.Orbifold.MetricBundle.exists_square_eq`,
  `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_of_square`: solutions of equations of second
  order.
* `FurtherProofs.Orbifold.MetricBundle.exists_square_eq_smul`: the lowest eigensection of an
  equation of second order.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {F : MetricBundle T V}

/-- A linear map of the fibres which commutes with the gauges is a smooth field. -/
private theorem contMDiffOn_turn_field {ζ : V →L[ℝ] V} (hζt : ∀ k, ∀ u ∈ T.cover.source k, ∀ q,
    F.cover.turn k u (ζ q) = ζ (F.cover.turn k u q)) (k : T.cover.Index) (q : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun u => F.cover.turn k u (ζ ((F.cover.turn k u).symm q)))
      (T.cover.source k) :=
  (contMDiffOn_const (c := ζ q)).congr fun u hu => by
    rw [hζt k u hu, LinearIsometryEquiv.apply_symm_apply]

/-- The family of sections `f p` with parameters in `U` is smooth near `(p, u)` on the manifold. -/
private def IsSmoothNear (F : MetricBundle T V) (U : Set P) (f : P → X → V) (p : P)
    (u : Cover I X) : Prop :=
  ∃ k, u ∈ T.cover.source k ∧ ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
    (fun z : P × Cover I X => F.cover.read k (f z.1 ∘ proj) z.2) (U ×ˢ univ) (p, u)

section Near

variable {f : P → X → V} {p : P} {u : Cover I X}

private theorem contMDiffWithinAt_comp {g g' : P × Cover I X → V} {φ : Cover I X → Cover I X}
    (hg : ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ g (U ×ˢ univ) (p, φ u))
    (hφ : ContMDiffAt I I ∞ φ u) (hp : p ∈ U)
    (h : ∀ᶠ v in 𝓝 u, ∀ q ∈ U, g' (q, v) = g (q, φ v)) :
    ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ g' (U ×ˢ univ) (p, u) := by
  have h1 : ContMDiffWithinAt (𝓘(ℝ, P).prod I) (𝓘(ℝ, P).prod I) ∞
      (fun z : P × Cover I X => (z.1, φ z.2)) (U ×ˢ univ) (p, u) :=
    contMDiffWithinAt_fst.prodMk (hφ.comp_contMDiffWithinAt (p, u) contMDiffWithinAt_snd)
  refine (hg.comp (p, u) h1 (t := U ×ˢ univ) fun z hz => ⟨hz.1, mem_univ _⟩
    ).congr_of_eventuallyEq ?_ (h.self_of_nhds p hp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.eventually h)] with z hz hz' using hz' z.1 hz.1

variable [FiniteDimensional ℝ V]

private theorem IsSmoothNear.read (h : F.IsSmoothNear U f p u) {k : T.cover.Index}
    (hk : u ∈ T.cover.source k) : ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
      (fun z : P × Cover I X => F.cover.read k (f z.1 ∘ proj) z.2) (U ×ˢ univ) (p, u) := by
  obtain ⟨l, hl, h⟩ := h
  refine (((F.cover.contMDiffAt_change hk hl).comp_contMDiffWithinAt (p, u)
    contMDiffWithinAt_snd).clm_apply h).congr (fun z _ => ?_) ?_
  · exact (F.cover.change_read k l (f z.1 ∘ proj) z.2).symm
  · exact (F.cover.change_read k l (f p ∘ proj) u).symm

variable [I.Boundaryless] {m : Move I X} (hf : ∀ p ∈ U, F.IsSmooth (f p)) (hp : p ∈ U)
  (hu : u ∈ (move m).source)
include hf hp hu

/-- Moves carry smooth families to smooth families. -/
private theorem isSmoothNear_move_iff :
    F.IsSmoothNear U f p (move m u) ↔ F.IsSmoothNear U f p u := by
  have hk := T.cover.mem_source_index u
  have hk' := T.mem_source_carry hu hk
  have hs := ((move m).open_source.inter (T.cover.isOpen_source _)).mem_nhds ⟨hu, hk⟩
  have hu' := (move m).map_source hu
  refine ⟨fun h => ⟨_, hk, contMDiffWithinAt_comp (h.read hk') ((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds hu)) hp ?_⟩, fun h => ⟨_, hk', contMDiffWithinAt_comp
      (φ := (move m).symm) (g := fun z => F.cover.read (T.cover.index u) (f z.1 ∘ proj) z.2)
      (by rw [(move m).left_inv hu]; exact h.read hk) ((contMDiffOn_move_symm m).contMDiffAt
        ((move m).open_target.mem_nhds hu')) hp ?_⟩⟩
  · filter_upwards [hs] with v hv q hq using ((hf q hq).eqOn_read_carry m _ hv).symm
  · have h1 := (move m).continuousAt_symm hu'
    rw [ContinuousAt, (move m).left_inv hu] at h1
    filter_upwards [h1.eventually hs, (move m).open_target.mem_nhds hu'] with v hv hv' q hq
    have h2 := (hf q hq).eqOn_read_carry m _ hv
    rwa [Function.comp_apply, (move m).right_inv hv'] at h2

omit hu in
/-- Smoothness near a point depends on its projection. -/
private theorem IsSmoothNear.of_proj_eq {v : Cover I X} (h : F.IsSmoothNear U f p v)
    (huv : proj v = proj u) : F.IsSmoothNear U f p u := by
  have h1 := lift_mem_source v
  rw [← move_base v, isSmoothNear_move_iff hf hp h1, huv,
    ← isSmoothNear_move_iff hf hp (lift_mem_source u), move_base] at h
  exact h

end Near

variable [FiniteDimensional ℝ V] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [CompactSpace X]

/-- A smooth field of linear maps of the fibres, acting on the smooth sections. -/
def fieldMap (F : MetricBundle T V) (Y : X → V →L[ℝ] V) (hY : ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
    (fun u => F.cover.turn k u (Y (proj u) ((F.cover.turn k u).symm q))) (T.cover.source k)) :
    End ℝ (SmoothSection F) where
  toFun u := SmoothSection.mk F (fun x => Y x (u x)) fun k => by
    let b := stdOrthonormalBasis ℝ V
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun v => ∑ l, ⟪b l, F.cover.read k (u ∘ proj) v⟫ •
        F.cover.turn k v (Y (proj v) ((F.cover.turn k v).symm (b l)))) (T.cover.source k) :=
      contMDiffOn_finsetSum fun l _ =>
        ((innerSL ℝ (b l)).contMDiff.comp_contMDiffOn (u.isSmooth k)).smul (hY k (b l))
    refine h1.congr fun v _ => ?_
    have h : F.cover.turn k v (Y (proj v) (u (proj v))) = F.cover.turn k v (Y (proj v)
        ((F.cover.turn k v).symm (F.cover.read k (u ∘ proj) v))) :=
      congrArg (fun w => F.cover.turn k v (Y (proj v) w))
        ((F.cover.turn k v).symm_apply_apply (u (proj v))).symm
    refine h.trans ?_
    conv_lhs => rw [← b.sum_repr (F.cover.read k (u ∘ proj) v)]
    simp only [map_sum, map_smul, b.repr_apply_apply]
  map_add' u v := DFunLike.ext _ _ fun x => map_add (Y x) (u x) (v x)
  map_smul' c u := DFunLike.ext _ _ fun x => map_smul (Y x) c (u x)

/-- A symmetric linear map of the fibres acts on the sections as one. -/
private theorem isSymmetric_fieldMap {ζ : V →L[ℝ] V} (hζ : ∀ q r, ⟪ζ q, r⟫ = ⟪q, ζ r⟫)
    (h : ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun u => F.cover.turn k u (ζ ((F.cover.turn k u).symm q))) (T.cover.source k)) :
    (F.fieldMap (fun _ => ζ) h).IsSymmetric := fun u v => by
  borelize X
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => hζ (u x) (v x))

variable [T2Space X]

/-- **Smooth families of sections in the charts.** -/
theorem isSmoothFamily_iff {f : P → SmoothSection F} :
    F.IsSmoothFamily U (fun p => f p) ↔ ∀ c, ContDiffOn ℝ ∞
      (fun z : P × E => F.readings.read c (f z.1) z.2) (U ×ˢ F.readings.domain c) := by
  refine ⟨fun hf c => ?_, fun h k => ?_⟩
  · exact ((hf (T.cover.index (lift (c : X)))).comp (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (lift (c : X) : Cover I X)).mono
        inter_subset_left).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)) fun z hz =>
            ⟨hz.1, T.window_subset_gauge c hz.2.2⟩).contDiffOn
  · rintro ⟨p, u⟩ ⟨hp, hu⟩
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ T.chartIndex, T.weight c (proj u) ≠ 0 := by
      by_contra! h0
      have h1 := T.sum_weight (proj u)
      rw [Finset.sum_eq_zero h0] at h1
      exact zero_ne_one h1
    obtain ⟨v, hv, hvu⟩ := T.tsupport_weight_subset c (subset_tsupport _ hcx)
    have hs := T.window_subset_source c hv
    have hy : chart I c v ∈ T.windowImage c := T.image_window c ▸ mem_image_of_mem _ hv
    have h1 : F.IsSmoothNear U (fun p => f p) p v := by
      refine ⟨_, T.window_subset_gauge c hv, ?_⟩
      have h0 : ContMDiffWithinAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞
          (fun z : P × Cover I X => (z.1, chart I c z.2)) (U ×ˢ T.window c) (p, v) :=
        contMDiffWithinAt_fst.prodMk_space ((contMDiffAt_extChartAt' (by simpa using
          hs)).comp_contMDiffWithinAt (p, v) contMDiffWithinAt_snd)
      have hm : MapsTo (fun z : P × Cover I X => (z.1, chart I c z.2)) (U ×ˢ T.window c)
          (U ×ˢ T.windowImage c) := fun z hz =>
        ⟨hz.1, T.image_window c ▸ mem_image_of_mem _ hz.2⟩
      refine (((h ⟨c, hc⟩ (p, chart I c v) ⟨hp, hy⟩).contMDiffWithinAt.comp (p, v) h0 hm).congr
        (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin ?_
      · exact congrArg (F.cover.read (T.cover.index (lift c)) (f z.1 ∘ proj))
          ((chart I c).left_inv (T.window_subset_source c hz.2)).symm
      · exact congrArg (F.cover.read (T.cover.index (lift c)) (f p ∘ proj))
          ((chart I c).left_inv hs).symm
      · rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((T.isUniformized_window c).isOpen.mem_nhds hv))
    exact ((h1.of_proj_eq (fun p _ => (f p).isSmooth) hp hvu).read hu).mono
      (prod_mono_right (subset_univ _))

/-- A field of linear maps of the fibres in a chart. -/
private def fieldInChart (F : MetricBundle T V) (Y : X → V →L[ℝ] V) (c : T.chartIndex) (y : E) :
    V →L[ℝ] V :=
  ((F.cover.turn (T.cover.index (lift (c : X)))
      ((chart I (c : X)).symm y)).toContinuousLinearEquiv : V →L[ℝ] V) ∘L
    Y (proj ((chart I (c : X)).symm y)) ∘L ((F.cover.turn (T.cover.index (lift (c : X)))
      ((chart I (c : X)).symm y)).symm.toContinuousLinearEquiv : V →L[ℝ] V)

private theorem fieldInChart_read (F : MetricBundle T V) (Y : X → V →L[ℝ] V) (c : T.chartIndex)
    (y : E) (u : SmoothSection F) : F.fieldInChart Y c y (F.readings.read c u y) =
      F.cover.turn (T.cover.index (lift (c : X))) ((chart I (c : X)).symm y)
        (Y (proj ((chart I (c : X)).symm y)) (u (proj ((chart I (c : X)).symm y)))) :=
  congrArg (fun v => F.cover.turn (T.cover.index (lift (c : X))) ((chart I (c : X)).symm y)
      (Y (proj ((chart I (c : X)).symm y)) v))
    ((F.cover.turn (T.cover.index (lift (c : X))) ((chart I (c : X)).symm y)).symm_apply_apply _)

private theorem contDiffOn_fieldInChart {Y : P → X → V →L[ℝ] V}
    (hY : ∀ k q, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × Cover I X =>
      F.cover.turn k z.2 (Y z.1 (proj z.2) ((F.cover.turn k z.2).symm q)))
        (U ×ˢ T.cover.source k)) (c : T.chartIndex) :
    ContDiffOn ℝ ∞ (fun z : P × E => F.fieldInChart (Y z.1) c z.2) (U ×ˢ F.readings.domain c) :=
  contDiffOn_clm_apply.2 fun q => ((hY (T.cover.index (lift (c : X))) q).comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk (((contMDiffOn_extChartAt_symm (n := ∞) (I := I)
      (lift (c : X) : Cover I X)).mono inter_subset_left).comp contDiff_snd.contMDiff.contMDiffOn
        fun _ hz => hz.2)) fun _ hz => ⟨hz.1, T.window_subset_gauge c hz.2.2⟩).contDiffOn

private theorem contDiffOn_fieldInChart_const {Y : X → V →L[ℝ] V} (hY : ∀ k q,
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun u => F.cover.turn k u (Y (proj u) ((F.cover.turn k u).symm q)))
      (T.cover.source k)) (c : T.chartIndex) :
    ContDiffOn ℝ ∞ (F.fieldInChart Y c) (F.readings.domain c) := by
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × E => F.fieldInChart Y c z.2)
      (univ ×ˢ F.readings.domain c) := contDiffOn_fieldInChart (Y := fun _ => Y) (fun k q =>
    (hY k q).comp contMDiff_snd.contMDiffOn fun _ hz => hz.2) c
  exact h.comp (f := fun y => ((0 : ℝ), y)) (contDiff_prodMk_right 0).contDiffOn
    fun _ hy => ⟨mem_univ _, hy⟩

section Dirac

variable {σ : Fin n → V →L[ℝ] V} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hturn : ∀ k, ∀ u ∈ T.cover.source k, ∀ i p,
    F.cover.turn k u (σ i p) = ∑ j, T.cover.turn k u j i • σ j (F.cover.turn k u p))

include hskew hcl hturn

section Square

variable {Y : X → V →L[ℝ] V} (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun u => F.cover.turn k u (Y (proj u) ((F.cover.turn k u).symm p))) (T.cover.source k))
    {D : End ℝ (SmoothSection F)} (hD : ∀ u x, D u x = ∑ i, σ i (F.deriv i u x) + Y x (u x))
    (hsymm : D.IsSymmetric) {ζ : V →L[ℝ] V} (hζζ : ∀ q, ζ (ζ q) = ζ q)
    (hζ : ∀ q r, ⟪ζ q, r⟫ = ⟪q, ζ r⟫)
    (hζt : ∀ k, ∀ u ∈ T.cover.source k, ∀ q, F.cover.turn k u (ζ q) = ζ (F.cover.turn k u q))
    {ρ : X → V →L[ℝ] V} (hρ : ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun u => F.cover.turn k u (ρ (proj u) ((F.cover.turn k u).symm q))) (T.cover.source k))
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
      fun c u y hy => hζt _ _ (T.window_subset_gauge c hy.2) _,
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

variable {Y : P → X → V →L[ℝ] V} (hY : ∀ k q, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
    (fun z : P × Cover I X => F.cover.turn k z.2 (Y z.1 (proj z.2) ((F.cover.turn k z.2).symm q)))
      (U ×ˢ T.cover.source k))
  {D : P → End ℝ (SmoothSection F)}
  (hD : ∀ p ∈ U, ∀ u x, D p u x = ∑ i, σ i (F.deriv i u x) + Y p x (u x))
  (hsymm : ∀ p ∈ U, (D p).IsSymmetric)
include hY hD hsymm

/-- **A family of operators of Dirac type in the charts.** -/
theorem exists_isOperatorFamily : ∃ a b, F.readings.IsOperatorFamily
    (finBasis ℝ E)
    U D a b ∧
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
        fun _ hz => ⟨hp₀, hz.2⟩)).congr fun z _ => map_sub (F.cover.turn k z.2) _ _) c
  have hr : ∀ p ∈ U, ∀ c u, ∀ y ∈ F.readings.domain c, F.readings.read c (D p u) y =
      (∑ i, a c i y (fderiv ℝ (F.readings.read c u) y (finBasis ℝ E i))) +
        (b c y + F.fieldInChart (fun x => Y p x - Y p₀ x) c y) (F.readings.read c u y) := by
    intro p hp c u y hy
    set v : Cover I X := (chart I (c : X)).symm y
    have h1 : D p u (proj v) = D p₀ u (proj v) + (Y p (proj v) - Y p₀ (proj v)) (u (proj v)) := by
      rw [hD p hp, hD p₀ hp₀, _root_.sub_apply]
      abel
    rw [_root_.add_apply, ← add_assoc, ← h₀.read_apply c u y hy, fieldInChart_read]
    exact (congrArg (F.cover.turn (T.cover.index (lift (c : X))) v) h1).trans (map_add _ _ _)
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
theorem isSmoothFamily_of_apply
    (hker : ∀ p ∈ U, ∀ u, D p u = 0 → u = 0)
    {f : P → SmoothSection F}
    (hf : F.IsSmoothFamily U fun p => D p (f p)) : F.IsSmoothFamily U fun p => f p := by
  obtain ⟨a, b, h, h'⟩ := exists_isOperatorFamily hskew hcl hturn hY hD hsymm
  exact isSmoothFamily_iff.2 (F.readings.contDiffOn_read_of_isDirac hU h h' hker
    (isSmoothFamily_iff.1 hf))

/-- **Equations of second order are solved in smooth families.**  The squares of the operators keep
the sections with values in the image of the projection `ζ` up to terms of order zero, and the
operators have no kernel there. -/
theorem isSmoothFamily_of_square {ζ : V →L[ℝ] V}
    (hζζ : ∀ q, ζ (ζ q) = ζ q)
    (hζ : ∀ q r, ⟪ζ q, r⟫ = ⟪q, ζ r⟫)
    (hζt : ∀ k, ∀ u ∈ T.cover.source k, ∀ q, F.cover.turn k u (ζ q) = ζ (F.cover.turn k u q))
    {ρ : P → X → V →L[ℝ] V} (hρ : ∀ p ∈ U, ∀ k q, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun u => F.cover.turn k u (ρ p (proj u) ((F.cover.turn k u).symm q))) (T.cover.source k))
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
    (fun c u y hy => hζt _ _ (T.window_subset_gauge c hy.2) _) (R := R)
    (fun p hp u => DFunLike.ext _ _ fun x => ?_) (ρ := fun p c => F.fieldInChart (ρ p) c)
    (fun p hp c => ?_) (fun p hp c u y hy => ?_) (fun p hp u hu => hker p hp _ hZZ hu)
    (fun p hp => DFunLike.ext _ _ fun x => hf p hp x)
    (isSmoothFamily_iff (f := fun p => Z (D p (D p (f p)))).1 hf'))
  · rw [SmoothSection.coe_add, Pi.add_apply, hRx p hp, hZ (D p (D p (Z u)))]
    exact hR p hp (Z u) hZZ x
  · exact contDiffOn_fieldInChart_const (hρ p hp) c
  · exact (congrArg (F.cover.turn (T.cover.index (lift (c : X))) ((chart I (c : X)).symm y))
      (hRx p hp u _)).trans (F.fieldInChart_read (ρ p) c y u).symm

end Dirac

end FurtherProofs.Orbifold.MetricBundle

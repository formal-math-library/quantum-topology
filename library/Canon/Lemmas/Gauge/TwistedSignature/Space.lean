/-
The inner product space of smooth pairs of a one-form and a three-form.
-/
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Gauge.TwistedSignature.Basic
import Canon.Lemmas.Gauge.TwistedSignature.Frames
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth pairs of forms as sections with an inner product

Over a chart, a pair of a one-form and a three-form with values in an inner product space `W` is
read as four functions with values in `W`: the values of the one-form on the frame of the chart
and that of the three-form on the whole frame.  With the volume of the metric as density these
readings make the smooth sections of the bundle of pairs an inner product space, in which the two
slots are orthogonal and whose members are exactly the pairs in the domain of the twisted
operators.

## Main definitions

* `Gauge.pairCharts`: the readings of pairs and the density.
* `Gauge.pairEmbed`: a section as a pair of families of forms.

## Main results

* `Gauge.range_pairEmbed`: the sections are the domain of the twisted operators.
* `Gauge.sectionInner_eq_zero_of_slots`: the two slots are orthogonal.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The values at a point of a pair of a one-form and a three-form. -/
abbrev PairFibre (x : M) : Type _ :=
  (TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) × (TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W)

/-- The volume form of the metric at a point. -/
def pointVolume (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  haveI : Fact (finrank ℝ (TangentSpace (𝓡 3) x) = finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨rfl⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  (o.toFun x).volumeFormL finrank_euclideanSpace_fin.symm

variable {W} in
/-- The coordinates of a pair in the frame of a chart. -/
def pairCoord (c x : M) : PairFibre W x →ₗ[ℝ] PiLp 2 (fun _ : Fin 4 => W) where
  toFun p := WithLp.toLp 2 (Fin.snoc (fun i => p.1 ![chartBasis g o c x i])
    (p.2 fun j => chartBasis g o c x j))
  map_add' p q := by
    ext i
    induction i using Fin.lastCases <;>
      simp only [PiLp.add_apply, Fin.snoc_last, Fin.snoc_castSucc, Prod.fst_add, Prod.snd_add,
        ContinuousAlternatingMap.add_apply]
  map_smul' r p := by
    ext i
    induction i using Fin.lastCases <;>
      simp only [RingHom.id_apply, PiLp.smul_apply, Fin.snoc_last, Fin.snoc_castSucc,
        Prod.smul_fst, Prod.smul_snd, ContinuousAlternatingMap.smul_apply]

variable {W} in
/-- The pair with given coordinates in the frame of a chart. -/
def pairVector (c x : M) : PiLp 2 (fun _ : Fin 4 => W) →ₗ[ℝ] PairFibre W x where
  toFun f := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) W (0 : Fin 1)
      (∑ i : Fin 3, (g.inner x (chartBasis g o c x i)).smulRight (f i.castSucc)),
    (pointVolume g o x).smulRight (f (Fin.last 3)))
  map_add' f f' := by
    refine Prod.ext (ContinuousAlternatingMap.ext fun v => ?_)
      (ContinuousAlternatingMap.ext fun v => ?_)
    · simp [smul_add, Finset.sum_add_distrib]
    · simp [smul_add]
  map_smul' r f := by
    refine Prod.ext (ContinuousAlternatingMap.ext fun v => ?_)
      (ContinuousAlternatingMap.ext fun v => ?_)
    · simp [Finset.smul_sum, smul_comm r]
    · simp [smul_comm r]

variable {g o W}

omit [FiniteDimensional ℝ W] in
/-- The first three coordinates are the values of the one-form on the frame. -/
theorem pairCoord_castSucc (c x : M) (p : PairFibre W x) (i : Fin 3) :
    pairCoord g o c x p i.castSucc = p.1 ![chartBasis g o c x i] := by
  simp [pairCoord]

omit [FiniteDimensional ℝ W] in
/-- The last coordinate is the value of the three-form on the frame. -/
theorem pairCoord_last (c x : M) (p : PairFibre W x) :
    pairCoord g o c x p (Fin.last 3) = p.2 fun j => chartBasis g o c x j := by
  simp only [pairCoord, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]

omit [FiniteDimensional ℝ W] in
/-- The one-form with given coordinates. -/
theorem pairVector_fst_apply (c x : M) (f : PiLp 2 (fun _ : Fin 4 => W))
    (v : TangentSpace (𝓡 3) x) :
    (pairVector g o c x f).1 ![v] =
      ∑ i : Fin 3, g.inner x (chartBasis g o c x i) v • f i.castSucc := by
  simp [pairVector]

omit [FiniteDimensional ℝ W] in
/-- The three-form with given coordinates. -/
theorem pairVector_snd_apply (c x : M) (f : PiLp 2 (fun _ : Fin 4 => W))
    (v : Fin 3 → TangentSpace (𝓡 3) x) :
    (pairVector g o c x f).2 v = pointVolume g o x v • f (Fin.last 3) := by
  simp [pairVector]

/-- The volume form is one on the frames. -/
theorem pointVolume_chartBasis {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    pointVolume g o x (fun j => chartBasis g o c x j) = 1 :=
  Manifold.volumeFormL_orthonormalBasis_eq_one g o finrank_euclideanSpace_fin
    (chartBasis g o c x) (chartBasis_spec hx).2.1 (chartBasis_spec hx).2.2
    finrank_euclideanSpace_fin.symm rfl

omit [FiniteDimensional ℝ W] in
/-- The value on a single vector of a one-form, expanded in an orthonormal basis. -/
theorem apply_one_eq_sum {x : M} (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (a : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (v : TangentSpace (𝓡 3) x) :
    a ![v] = ∑ j, g.inner x (B j) v • a ![B j] := by
  set L := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) W (0 : Fin 1)).symm a
    with hL
  have hLa : ∀ u, a ![u] = L u := fun u => by
    rw [show a ![u] = a fun _ => u from congrArg a (funext fun i => by fin_cases i; rfl)]
    rw [hL]
    rfl
  simp only [hLa, ← map_smul, ← map_sum, sum_inner_smul_basis B hB v]

omit [FiniteDimensional ℝ W] in
/-- The inner products of the values of two one-forms on an orthonormal basis do not depend on the
basis. -/
theorem sum_inner_apply_eq {x : M} (B B' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (hB' : ∀ i j, g.inner x (B' i) (B' j) = if i = j then 1 else 0)
    (a a' : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) :
    ∑ i, ⟪a ![B i], a' ![B i]⟫ = ∑ i, ⟪a ![B' i], a' ![B' i]⟫ := by
  calc ∑ i, ⟪a ![B i], a' ![B i]⟫
      = ∑ i, ∑ j, g.inner x (B' j) (B i) * ⟪a ![B' j], a' ![B i]⟫ :=
        Finset.sum_congr rfl fun i _ => by
          conv_lhs => rw [apply_one_eq_sum B' hB' a (B i)]
          simp [sum_inner, real_inner_smul_left]
    _ = ∑ j, ∑ i, ⟪a ![B' j], g.inner x (B i) (B' j) • a' ![B i]⟫ := by
        rw [Finset.sum_comm]
        simp only [real_inner_smul_right, g.symm x]
    _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [← inner_sum, ← apply_one_eq_sum B hB a' (B' j)]

/-- The coordinate vectors of the frame have a determinant that is not zero. -/
theorem det_chartTriple_ne_zero {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i => chartTriple g o c i (extChartAt (𝓡 3) c x)) ≠ 0 := by
  intro h
  have hB := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det
    (chartBasis g o c x : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))).ne_zero
  have he : ⇑(chartBasis g o c x : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) =
      (tangentCoordChange (𝓡 3) c x x).toLinearMap ∘
        fun i => chartTriple g o c i (extChartAt (𝓡 3) c x) :=
    funext fun i => (chartBasis_spec hx).1 i
  refine hB ((congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det he).trans ?_)
  rw [Basis.det_comp, h, mul_zero]

variable (g o) in
/-- The coefficient of the volume in the chart at the point. -/
def pointDensity (x : M) : ℝ :=
  |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    fun i => chartTriple g o x i (extChartAt (𝓡 3) x x)|⁻¹

/-- The coefficient of the volume in a chart is the inverse determinant of the frame. -/
theorem chartJac_mul_pointDensity {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    Manifold.chartJac (𝓡 3) c x * pointDensity g o x =
      |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun i => chartTriple g o c i (extChartAt (𝓡 3) c x)|⁻¹ := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hxx := mem_extChartAt_source (I := 𝓡 3) x
  have h := apply_chartBasis_eq (g := g) (o := o) hx hxx
    (b.det : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] ℝ)
  have hc : b.det (fun i => (chartBasis g o c x i : EuclideanSpace ℝ (Fin 3))) =
      (tangentCoordChange (𝓡 3) c x x).det *
        b.det fun i => chartTriple g o c i (extChartAt (𝓡 3) c x) := by
    rw [← Basis.det_comp]
    exact congrArg _ (funext fun i => (chartBasis_spec hx).1 i)
  have hd : b.det (fun i => (chartBasis g o x x i : EuclideanSpace ℝ (Fin 3))) =
      b.det fun i => chartTriple g o x i (extChartAt (𝓡 3) x x) :=
    congrArg _ (funext fun i => ((chartBasis_spec hxx).1 i).trans
      (tangentCoordChange_self (I := 𝓡 3) (v := chartTriple g o x i (extChartAt (𝓡 3) x x)) hxx))
  have hne := det_chartTriple_ne_zero (g := g) (o := o) hx
  have hne' := det_chartTriple_ne_zero (g := g) (o := o) hxx
  have key : (tangentCoordChange (𝓡 3) c x x).det *
      (b.det fun i => chartTriple g o c i (extChartAt (𝓡 3) c x)) =
      b.det fun i => chartTriple g o x i (extChartAt (𝓡 3) x x) :=
    hc.symm.trans (Eq.trans h hd)
  rw [pointDensity, Manifold.chartJac, ← key, abs_mul]
  have hA : |(tangentCoordChange (𝓡 3) c x x).det| ≠ 0 := abs_ne_zero.2 fun h0 => hne' <| by
    rw [← key, h0, zero_mul]
  field_simp

variable (g o W) in
/-- The readings of pairs of forms in the frames of the charts, with the volume as density. -/
def pairCharts : DiracSystem.SectionCharts (𝓡 3) M (PairFibre W)
    (PiLp 2 (fun _ : Fin 4 => W)) where
  fibre _ := ⊤
  coord := pairCoord g o
  vector := pairVector g o
  vector_mem _ _ _ _ := Submodule.mem_top
  coord_vector c x hx p := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      rw [pairCoord_last, pairVector_snd_apply, pointVolume_chartBasis hx, one_smul]
    | cast i =>
      rw [pairCoord_castSucc, pairVector_fst_apply]
      simp [(chartBasis_spec hx).2.1]
  vector_coord c x hx w _ := by
    refine Prod.ext (ContinuousAlternatingMap.ext fun v => ?_)
      (ContinuousAlternatingMap.ext fun v => ?_)
    · rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, pairVector_fst_apply,
        apply_one_eq_sum (chartBasis g o c x) (chartBasis_spec hx).2.1 w.1 (v 0)]
      simp only [pairCoord_castSucc]
    · have h := apply_eq_det_smul (chartBasis g o c x) (pointVolume g o x).toAlternatingMap v
      rw [pairVector_snd_apply, pairCoord_last]
      refine Eq.trans ?_ (apply_eq_det_smul (chartBasis g o c x) w.2.toAlternatingMap v).symm
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at h ⊢
      rw [h, pointVolume_chartBasis hx, smul_eq_mul, mul_one]
  inner_coord c d x hc hd w _ w' _ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_castSucc (n := 3), pairCoord_castSucc,
      pairCoord_last]
    rw [sum_inner_apply_eq (chartBasis g o c x) (chartBasis g o d x) (chartBasis_spec hc).2.1
        (chartBasis_spec hd).2.1,
      show w.2 (fun j => chartBasis g o c x j) = w.2 (fun j => chartBasis g o d x j) from
        apply_chartBasis_eq hc hd w.2.toAlternatingMap,
      show w'.2 (fun j => chartBasis g o c x j) = w'.2 (fun j => chartBasis g o d x j) from
        apply_chartBasis_eq hc hd w'.2.toAlternatingMap]
  contDiffOn_transition c d f O hO hOd hf := by
    refine (contDiffOn_piLp 2).2 fun i => ?_
    have hf' := (contDiffOn_piLp 2).1 hf
    induction i using Fin.lastCases with
    | last =>
      refine (hf' (Fin.last 3)).congr fun z hz => ?_
      rw [pairCoord_last, pairVector_snd_apply,
        pointVolume_chartBasis ((extChartAt (𝓡 3) c).map_target (hO hz)), one_smul]
    | cast i =>
      refine ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ) fun j _ =>
        (contDiffOn_inner_chartBasis (g := g) (o := o) hO hOd i j).smul (hf' j.castSucc))
        fun z _ => ?_
      rw [pairCoord_castSucc, pairVector_fst_apply]
      rfl
  density := pointDensity g o
  contDiffOn_density c := by
    have hdet : ContDiffOn ℝ ∞ (fun z => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun i => chartTriple g o c i z) (extChartAt (𝓡 3) c).target := by
      simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have := fun i j => (contDiffOn_piLp 2).1 (contDiffOn_chartTriple g o c i) j
      fun_prop
    have hne : ∀ z ∈ (extChartAt (𝓡 3) c).target, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun i => chartTriple g o c i z) ≠ 0 := fun z hz => by
      have h := det_chartTriple_ne_zero (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
      rwa [(extChartAt (𝓡 3) c).right_inv hz] at h
    refine ((hdet.norm ℝ hne).inv fun z hz => norm_ne_zero_iff.2 (hne z hz)).congr fun z hz => ?_
    rw [chartJac_mul_pointDensity ((extChartAt (𝓡 3) c).map_target hz),
      (extChartAt (𝓡 3) c).right_inv hz, Pi.inv_apply, Real.norm_eq_abs]
  density_pos c x hx := by
    rw [chartJac_mul_pointDensity hx]
    exact inv_pos.2 (abs_pos.2 (det_chartTriple_ne_zero hx))

omit g o W in
/-- An alternating map on a permutation or a repetition of given vectors is a fixed multiple of
its value on them. -/
theorem exists_apply_comp_eq_smul (t : Fin 3 → Fin 3) :
    ∃ s : ℝ, ∀ (V : Type _) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (X : Type _) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X [⋀^Fin 3]→L[ℝ] V)
      (u : Fin 3 → X), f (fun i => u (t i)) = s • f u := by
  by_cases ht : Function.Injective t
  · obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), t = σ :=
      ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 ht), rfl⟩
    exact ⟨((Equiv.Perm.sign σ : ℤ) : ℝ), fun V _ _ X _ _ f u =>
      (f.toAlternatingMap.map_perm u σ).trans (Int.cast_smul_eq_zsmul ℝ _ _).symm⟩
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ht
    refine ⟨0, fun V _ _ X _ _ f u => ?_⟩
    rw [zero_smul]
    exact f.map_eq_zero_of_eq _ (by rw [hij]) hne

variable (g o) in
/-- A pair of families of forms is a smooth section exactly when both are smooth forms. -/
theorem mem_sections_iff
    (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W)
    (b : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W) :
    (fun x => (a x, b x)) ∈ (pairCharts g o W).sections ↔
      Manifold.IsSmoothForm (𝓡 3) a ∧ Manifold.IsSmoothForm (𝓡 3) b := by
  rw [isSmoothForm_iff_chartBasis (g := g) (o := o),
    isSmoothForm_iff_chartBasis (g := g) (o := o)]
  refine ⟨fun h => ⟨fun c t => ?_, fun c t => ?_⟩, fun h => ⟨fun _ => Submodule.mem_top,
    fun c => (contDiffOn_piLp 2).2 fun i => ?_⟩⟩
  · refine ((contDiffOn_piLp 2).1 (h.2 c) (t 0).castSucc).congr fun z hz => ?_
    show _ = pairCoord g o c _ _ _
    rw [pairCoord_castSucc]
    congr 1
    funext i
    fin_cases i
    rfl
  · obtain ⟨s, hs⟩ := exists_apply_comp_eq_smul t
    refine (((contDiffOn_piLp 2).1 (h.2 c) (Fin.last 3)).const_smul s).congr fun z hz => ?_
    show _ = s • pairCoord g o c _ _ _
    rw [pairCoord_last]
    exact hs W (EuclideanSpace ℝ (Fin 3)) (b _) _
  · show ContDiffOn ℝ ∞ (fun z => pairCoord g o c _ _ i) _
    induction i using Fin.lastCases with
    | last => simp only [pairCoord_last]; exact h.2 c id
    | cast i =>
      simp only [pairCoord_castSucc]
      refine (h.1 c ![i]).congr fun z _ => congrArg _ (funext fun j => ?_)
      fin_cases j
      rfl

variable (g o) in
/-- The Hodge duals of the members of a smooth pair are smooth. -/
theorem mem_twistedPairs_iff
    (p : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W)) :
    p ∈ twistedPairs g o W ↔
      Manifold.IsSmoothForm (𝓡 3) p.1 ∧ Manifold.IsSmoothForm (𝓡 3) p.2 := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · refine (isSmoothForm_iff_chartBasis (g := g) (o := o) _).2 fun c t => ?_
    have ha := (isSmoothForm_iff_chartBasis (g := g) (o := o) _).1 h.1 c
    obtain ⟨i, s, hs⟩ : ∃ (i : Fin 3) (s : ℝ), ∀ (x : M) (η : TangentSpace (𝓡 3) x
        [⋀^Fin 2]→L[ℝ] W) (u : Fin 3 → TangentSpace (𝓡 3) x),
          η (fun j => u (t j)) = s • η ![u (i + 1), u (i + 2)] := by
      by_cases h01 : t 0 = t 1
      · exact ⟨0, 0, fun x η u => by
          rw [zero_smul]
          exact η.map_eq_zero_of_eq _ (i := 0) (j := 1) (by rw [h01]) (by decide)⟩
      · have h4 : ∀ a : Fin 3, a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by decide
        rcases (show t 1 = t 0 + 1 ∨ t 0 = t 1 + 1 from by omega) with h' | h'
        · refine ⟨t 0 + 2, 1, fun x η u => ?_⟩
          rw [one_smul]
          congr 1
          funext j
          fin_cases j
          · exact congrArg u (h4 _).1.symm
          · exact congrArg u (h'.trans (h4 _).2.symm)
        · refine ⟨t 1 + 2, -1, fun x η u => ?_⟩
          have hsw := η.toAlternatingMap.map_swap (fun j => u (t j))
            (show (0 : Fin 2) ≠ 1 by decide)
          rw [neg_one_smul, eq_comm, neg_eq_iff_eq_neg]
          refine Eq.trans ?_ hsw
          refine congrArg η (funext fun j => ?_)
          fin_cases j
          · exact congrArg u (h4 _).1
          · exact congrArg u ((h4 _).2.trans h'.symm)
    refine ((ha ![i]).const_smul s).congr fun z hz => ?_
    obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
    show Manifold.hodgeStar g o 2 p.1 _ _ = s • _
    rw [hs, Manifold.hodgeStar_one_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin _
      hB ho p.1 i]
    congr 2
    funext j
    fin_cases j
    rfl
  · refine (isSmoothForm_iff_chartBasis (g := g) (o := o) _).2 fun c t => ?_
    refine ((isSmoothForm_iff_chartBasis (g := g) (o := o) _).1 h.2 c id).congr fun z hz => ?_
    obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
    show Manifold.hodgeStar g o 0 p.2 _ _ = _
    rw [show (fun i => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (t i)) = ![] from
      funext fun i => i.elim0,
      Manifold.hodgeStar_three_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin _
        hB ho p.2]
    congr 1
    funext j
    fin_cases j <;> rfl

variable (g o W) in
/-- A section of the bundle of pairs as a pair of families of forms. -/
def pairEmbed : (pairCharts g o W).SmoothSection →ₗ[ℝ]
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W) where
  toFun p := (fun x => (p.1 x).1, fun x => (p.1 x).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ W] in
/-- The embedding of the sections is injective. -/
theorem pairEmbed_injective : Function.Injective (pairEmbed g o W) := fun _ _ h =>
  Subtype.ext (funext fun x =>
    Prod.ext (congrFun (congrArg Prod.fst h) x) (congrFun (congrArg Prod.snd h) x))

/-- **The sections are the domain of the twisted operators.** -/
theorem range_pairEmbed : LinearMap.range (pairEmbed g o W) = twistedPairs g o W := by
  ext p
  rw [LinearMap.mem_range, mem_twistedPairs_iff]
  constructor
  · rintro ⟨q, rfl⟩
    exact (mem_sections_iff g o _ _).1 q.2
  · exact fun h => ⟨⟨_, (mem_sections_iff g o p.1 p.2).2 h⟩, rfl⟩

omit [FiniteDimensional ℝ W] in
/-- The integrand of the inner product of two sections. -/
theorem innerDensity_pairCharts (p q : (pairCharts g o W).SmoothSection) (x : M) :
    (pairCharts g o W).innerDensity p.1 q.1 x = pointDensity g o x *
      (∑ i, ⟪(p.1 x).1 ![chartBasis g o x x i], (q.1 x).1 ![chartBasis g o x x i]⟫ +
        ⟪(p.1 x).2 fun j => chartBasis g o x x j, (q.1 x).2 fun j => chartBasis g o x x j⟫) := by
  show pointDensity g o x * ⟪pairCoord g o x x (p.1 x), pairCoord g o x x (q.1 x)⟫ = _
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc (n := 3), pairCoord_castSucc,
    pairCoord_last]

omit [FiniteDimensional ℝ W] in
/-- **The two slots are orthogonal.** -/
theorem sectionInner_eq_zero_of_slots [T2Space M] [CompactSpace M]
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]
    {p q : (pairCharts g o W).SmoothSection} (hp : (pairEmbed g o W p).2 = 0)
    (hq : (pairEmbed g o W q).1 = 0) : (pairCharts g o W).sectionInner μ p.1 q.1 = 0 := by
  have h0 : (pairCharts g o W).innerDensity p.1 q.1 = fun _ => 0 := funext fun x => by
    rw [innerDensity_pairCharts, show (p.1 x).2 = 0 from congrFun hp x,
      show (q.1 x).1 = 0 from congrFun hq x]
    simp
  simp [DiracSystem.SectionCharts.sectionInner, Manifold.chartIntegral, h0]

end Gauge

end

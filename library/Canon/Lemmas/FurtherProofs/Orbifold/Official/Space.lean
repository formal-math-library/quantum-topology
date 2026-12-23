/-
The orbifold of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Charts

/-!
# The orbifold of a bifold atlas

Countably many charts of a bifold atlas cover the bifold.  They are charts of an orbifold: each of
them is the quotient of an open set of Euclidean space by even sign changes, and a change of charts
has an invertible derivative also at a singular point.

## Main definitions

* `FurtherProofs.Orbifold.Official.Bifold`: the bifold as a space.
* `FurtherProofs.Orbifold.Official.signs`: the even sign changes as a group.

## Main result

* `FurtherProofs.Orbifold.Official.isOrbifoldAtlas`: the charts are those of an orbifold.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb TopologicalSpace MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ}

/-- The even sign changes of the axes in `T`, as a group. -/
def signs (T : Finset (Fin n)) : Subgroup (Fin n → ℤˣ) where
  carrier := signGroup T
  mul_mem' hs ht := ⟨fun k hk => by rw [Pi.mul_apply, hs.1 k hk, ht.1 k hk, one_mul], by
    simp [Finset.prod_mul_distrib, hs.2, ht.2]⟩
  one_mem' := ⟨fun _ _ => rfl, by simp⟩
  inv_mem' hs := ⟨fun k hk => by rw [Pi.inv_apply, hs.1 k hk, inv_one], by simp [hs.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- The space of a bifold. -/
@[nolint unusedArguments]
def Bifold (_ : BifoldAtlas n I M S) : Type _ := M

variable (A : BifoldAtlas n I M S)

instance : TopologicalSpace (Bifold A) := inferInstanceAs (TopologicalSpace M)

instance [T2Space M] : T2Space (Bifold A) := inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (Bifold A) := inferInstanceAs (CompactSpace M)

instance [MeasurableSpace M] : MeasurableSpace (Bifold A) := inferInstanceAs (MeasurableSpace M)

instance [MeasurableSpace M] [BorelSpace M] : BorelSpace (Bifold A) :=
  inferInstanceAs (BorelSpace M)

/-- The domain of a chart as a manifold. -/
def piece (i : A.Index) : Opens (Coord n) := ⟨A.domain i, A.isOpen_domain i⟩

instance (i : A.Index) : SigmaCompactSpace (piece A i) :=
  have := (A.isOpen_domain i).locallyCompactSpace
  inferInstanceAs (SigmaCompactSpace (A.domain i))

instance (i : A.Index) : MulAction (signs (A.axes i)) (piece A i) where
  smul s x := ⟨signAct s.1 x.1, A.stable_domain i _ s.2 x.2⟩
  one_smul x := Subtype.ext (PiLp.ext fun k => by
    show (((1 : ℤˣ) : ℤ) : ℝ) * x.1 k = x.1 k
    simp)
  mul_smul s t x := Subtype.ext (PiLp.ext fun k => by
    show (((s.1 k * t.1 k : ℤˣ) : ℤ) : ℝ) * x.1 k = ((s.1 k : ℤ) : ℝ) * (((t.1 k : ℤ) : ℝ) * x.1 k)
    push_cast
    exact mul_assoc _ _ _)

theorem coe_smul {i : A.Index} (s : signs (A.axes i)) (x : piece A i) :
    ((s • x : piece A i) : Coord n) = signAct s.1 x := rfl

/-- A chart is an open map. -/
theorem isOpenMap_chart (i : A.Index) :
    IsOpenMap fun y : piece A i => (A.chart i y : Bifold A) := fun U hU =>
  (congrArg (IsOpen (X := M)) (image_image (A.chart i) Subtype.val U)).mp
    (A.isOpen_image i _ ((A.isOpen_domain i).isOpenMap_subtype_val U hU)
      (image_subset_iff.2 fun x _ => x.2))

/-- A chart is the quotient of its domain by the even sign changes of its axes. -/
theorem isFiniteQuotient (i : A.Index) : IsFiniteQuotient 𝓘(ℝ, Coord n) (signs (A.axes i))
    (rangeFactorization fun y : piece A i => (A.chart i y : Bifold A)) where
  contMDiff_smul g := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((GaugeAnalysis.contDiff_signAct g.1).contMDiff.comp contMDiff_subtype_val)
  continuous := (continuousOn_iff_continuous_domRestrict.1 (A.continuousOn_chart i)).subtype_mk _
  isOpenMap := (isOpenMap_chart A i).subtype_mk _
  surjective := rangeFactorization_surjective
  eq_iff {y z} := Subtype.ext_iff.trans ((A.chart_eq_iff i y y.2 z z.2).trans
    ⟨fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, Subtype.ext h.symm⟩,
      fun ⟨s, h⟩ => ⟨s.1, s.2, congrArg Subtype.val h.symm⟩⟩)
  null_fixed {_ _ g} c hg := by
    obtain ⟨k, hk⟩ : ∃ k, g.1 k ≠ 1 := by
      by_contra! h
      exact hg (Subtype.ext (funext h))
    refine measure_mono_null (t := (EuclideanSpace.proj (𝕜 := ℝ) k : Coord n →L[ℝ] ℝ).ker) ?_
      (Measure.addHaar_submodule _ _ fun h => ?_)
    · rintro z ⟨hz, h⟩
      have h1 : (((extChartAt 𝓘(ℝ, Coord n) c).symm z : piece A i) : Coord n) = z :=
        (extChartAt 𝓘(ℝ, Coord n) c).right_inv hz
      have h2 := congrArg (fun u : piece A i => (u : Coord n) k) h
      rw [coe_smul, h1] at h2
      have h3 : ((g.1 k : ℤ) : ℝ) * z k = z k := h2
      rw [(Int.units_eq_one_or _).resolve_left hk] at h3
      have h4 : z k = 0 := by
        push_cast at h3
        linarith
      exact h4
    · have h1 : EuclideanSpace.single k (1 : ℝ) ∈
          (EuclideanSpace.proj (𝕜 := ℝ) k : Coord n →L[ℝ] ℝ).ker := h ▸ Submodule.mem_top
      have h2 : (EuclideanSpace.single k (1 : ℝ) : Coord n) k = 0 := h1
      simp at h2

/-- Changes of charts lift to local diffeomorphisms. -/
theorem exists_lift {i j : A.Index} {y : piece A i} {z : piece A j}
    (e : A.chart i y = A.chart j z) : ∃ φ : OpenPartialHomeomorph (piece A i) (piece A j),
      ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ.symm φ.target ∧
      (∀ u ∈ φ.source, A.chart j (φ u) = A.chart i u) ∧ y ∈ φ.source := by
  obtain ⟨U, ψ, hU, hyU, hUd, -, hm, hψ, ho⟩ := A.exists_lift i j y y.2 z z.2 e
  have hc {x : Coord n} (hx : x ∈ U) : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt (hU.mem_nhds hx)
  have hd {x : Coord n} (hx : x ∈ U) : ∃ L : Coord n ≃L[ℝ] Coord n,
      HasFDerivAt ψ (L : Coord n →L[ℝ] Coord n) x :=
    ⟨(fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero
      (GaugeAnalysis.det_fderiv_lift_ne_zero ⟨hU, hUd, hm, hψ, ho⟩ hx),
      ((hc hx).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨L, hL⟩ := hd hyU
  let θ := ((hc hyU).toOpenPartialHomeomorph ψ hL (by simp)).restrOpen U hU
  have hθ {v : Coord n} (hv : v ∈ θ.target) : ContDiffAt ℝ ∞ θ.symm v :=
    have h := (θ.map_target hv).2
    θ.contDiffAt_symm hv (hd h).choose_spec (hc h)
  let φ := ((piece A i).openPartialHomeomorphSubtypeCoe ⟨y⟩).trans
    (θ.trans ((piece A j).openPartialHomeomorphSubtypeCoe ⟨z⟩).symm)
  have h1 {u : piece A i} (hu : u ∈ φ.source) : (φ u : Coord n) = ψ u :=
    ((piece A j).openPartialHomeomorphSubtypeCoe ⟨z⟩).right_inv hu.2.2
  have h2 {v : piece A j} (hv : v ∈ φ.target) : (φ.symm v : Coord n) = θ.symm v :=
    ((piece A i).openPartialHomeomorphSubtypeCoe ⟨y⟩).right_inv hv.2
  refine ⟨φ, fun u hu => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_,
    fun v hv => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_, fun u hu => ?_,
    mem_univ _, ⟨(hc hyU).mem_toOpenPartialHomeomorph_source hL (by simp), hyU⟩, ?_⟩
  · exact ((hc hu.2.1.2).contMDiffAt.comp u
      contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt.congr (fun _ => h1) (h1 hu)
  · exact ((hθ hv.1.2).contMDiffAt.comp v
      contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt.congr (fun _ => h2) (h2 hv)
  · exact (congrArg (A.chart j) (h1 hu)).trans (ho _ hu.2.1.2)
  · exact ((piece A j).openPartialHomeomorphSubtypeCoe_target ⟨z⟩).symm.subset (hm hyU)

variable [LindelofSpace M]

/-- Countably many charts with a nonempty domain cover the bifold. -/
theorem exists_charts : ∃ s : Set A.Index, s.Countable ∧ (∀ i ∈ s, (A.domain i).Nonempty) ∧
    ∀ p, ∃ i ∈ s, ∃ x ∈ A.domain i, A.chart i x = p := by
  obtain ⟨s, hs, h⟩ := isLindelof_univ.elim_countable_subcover (fun i => A.chart i '' A.domain i)
    (fun i => A.isOpen_image i _ (A.isOpen_domain i) subset_rfl) fun p _ => by
      obtain ⟨i, x, hx, e⟩ := A.exists_chart p
      exact mem_iUnion.2 ⟨i, x, hx, e⟩
  refine ⟨{i ∈ s | (A.domain i).Nonempty}, hs.mono fun i hi => hi.1, fun i hi => hi.2, fun p => ?_⟩
  obtain ⟨i, hi, x, hx, e⟩ := mem_iUnion₂.1 (h (mem_univ p))
  exact ⟨i, ⟨hi, x, hx⟩, x, hx, e⟩

/-- Countably many charts which cover the bifold. -/
def charts : Set A.Index := (exists_charts A).choose

instance : Countable (charts A) := (exists_charts A).choose_spec.1.to_subtype

/-- **The charts of a bifold atlas** are charts of an orbifold. -/
theorem isOrbifoldAtlas : IsOrbifoldAtlas (X := Bifold A) 𝓘(ℝ, Coord n)
    (fun i : charts A => signs (A.axes i)) fun i (y : piece A i) => A.chart i y where
  isFiniteQuotient i := isFiniteQuotient A i
  isOpen_range i := (isOpenMap_chart A i).isOpen_range
  exists_eq x := by
    obtain ⟨i, hi, y, hy, e⟩ := (exists_charts A).choose_spec.2.2 x
    exact ⟨⟨i, hi⟩, ⟨y, hy⟩, e⟩
  exists_lift {i j y z} _ e := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_lift A e
    exact ⟨φ, h1, h2, h3, y, h4, rfl⟩

instance [T2Space M] : OrbifoldSpace 𝓘(ℝ, Coord n) (Bifold A) := (isOrbifoldAtlas A).orbifoldSpace

end FurtherProofs.Orbifold.Official

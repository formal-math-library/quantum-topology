/-
The constant equations on four-manifolds which are unions of cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.DisjointUnion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Cylinder

/-!
# The constant equations on unions of cylinders

On a union of cylinders we consider the equations of the slices, constant in time.  The linearised
equations are those on the cylinders, so their index is the sum of the flows of the limits.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant`: the families which
  have these equations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant.linearization_comp`: the
  linearised equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant.hasDimension`: the
  index.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.IsConstant.isRegular`: monopoles
  which are regular on each cylinder.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Cobordism.IsCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c) {P : S.Family Unit} {u v : M → PairSpace} {Φ Φ' : Type*}
  {C : Unit → (M → PairSpace) → Φ}

/-- The equations of the family `P` are those of the slices, constant in time. -/
structure IsConstant (P : S.Family Unit) : Prop where
  metric_eq : P.metric () = 1
  term_eq (i : ι) (v : M → PairSpace) (x : M) : x ∈ (c i).target →
    P.term () v x = (h.neck i).term 1 v x

namespace IsConstant

variable {h} (hP : h.IsConstant P)
include hP

/-- The perturbations on the cylinders. -/
theorem term_comp (i : ι) (v : M → PairSpace) (p : ℝ × (N i).Slice) :
    P.term () v (c i p) = ((N i).family Unit).term () (v ∘ c i) p := by
  rw [hP.term_eq i v _ ((c i).map_source (h.mem_source i p)), SliceDatum.family_term]
  exact (h.neck i).term_one_map v (mem_univ p.1) p.2

variable [BoundarylessManifold I M]

/-- The equation on the cylinders. -/
theorem equation_comp (hv : S.pairs.IsSmooth v) (i : ι) (p : ℝ × (N i).Slice)
    {C' : Unit → (ℝ × (N i).Slice → PairSpace) → Φ'} :
    (((N i).family Unit).problem C').equation ((), v ∘ c i) p =
      (P.problem C).equation ((), v) (c i p) := by
  refine congrArg₂ (· + ·) ?_ (hP.term_comp i v p).symm
  refine SpincBundle.theory_equation_comp (h.isIdentification_plus i) (h.mem_source i p)
    (.of_forall fun q => ?_) hv
  exact congrArg (fun G : T.Stretch => G.toFun (c i q)) hP.metric_eq

/-- The equation with gauge fixing on the cylinders. -/
theorem sliceEquation_comp (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) (i : ι)
    (p : ℝ × (N i).Slice) {C' : Unit → (ℝ × (N i).Slice → PairSpace) → Φ'} :
    (((N i).family Unit).problem C').sliceEquation ((), u ∘ c i) ((), v ∘ c i) p =
      (P.problem C).sliceEquation ((), u) ((), v) (c i p) := by
  refine congrArg₂ (· + ·) (hP.equation_comp (hu.add hv) i p) ?_
  refine SpincBundle.theory_fixing_comp (h.isIdentification_plus i) (h.mem_source i p)
    (.of_forall fun q => ?_) u hv
  exact congrArg (fun G : T.Stretch => G.toFun (c i q)) hP.metric_eq

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M]
  {L : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
  {L' : ∀ i, Unit × (N i).spinc.pairs.jets →L[ℝ] Lp PairSpace 2 (N i).metric.cylinder.volume × Unit}

omit [Fintype ι] [SigmaCompactSpace M] [T2Space M] in
/-- **The linearised equations** are those on the cylinders. -/
theorem linearization_comp (hv : S.pairs.IsSmooth v)
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), v) L) {i : ι}
    {L' : Unit × (N i).spinc.pairs.jets →L[ℝ] Lp PairSpace 2 (N i).metric.cylinder.volume × Unit}
    (hL' : (((N i).family Unit).problem fun _ _ => ()).IsLinearization ((), v ∘ c i) L')
    {J : S.pairs.jets} {K : (N i).spinc.pairs.jets} {w : M → PairSpace} (hJ : S.pairs.IsJet J.1 w)
    (hK : (N i).spinc.pairs.IsJet K.1 (w ∘ c i)) :
    ∀ᵐ p ∂(N i).metric.cylinder.volume, (L ((), J)).1 (c i p) = (L' ((), K)).1 p := by
  have h1 := isIdentification_pairs (h.isIdentification_plus i)
  filter_upwards [h1.toIsIdentification.ae_comp (hL () J w hJ).1, (hL' () K _ hK).1] with p h2 h3
  refine (h2 (h.mem_source i p)).unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
  exact (hP.sliceEquation_comp hv (hJ.isSmooth.const_smul s) i p).symm

/-- The linearised equations are Fredholm operators, or isomorphisms, if those on the cylinders are.
-/
private theorem isFredholm_isInvertible (hv : S.pairs.IsSmooth v)
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), v) L)
    (hL' : ∀ i, (((N i).family Unit).problem fun _ _ => ()).IsLinearization ((), v ∘ c i) (L' i)) :
    ((∀ i, (L' i).IsFredholm) →
      L.IsFredholm ∧ L.toLinearMap.index = ∑ i, (L' i).toLinearMap.index) ∧
    ((∀ i, (L' i).IsInvertible) → L.IsInvertible) :=
  isFredholm_of_parts (F' := fun i => (N i).spinc.pairs)
    (fun i => isIdentification_pairs (h.isIdentification_plus i)) h.source_eq h.disjoint
    h.iUnion_target fun i _ _ _ hJ hK => hP.linearization_comp hv hL (hL' i) hJ hK

/-- **The index** of the linearised equations is the sum of the flows of the limits. -/
theorem hasDimension (hPW : P.IsAdapted W.toEnd) {x y : ∀ i, MonopoleFloer.Field (N i).Slice}
    (hx : ∀ i, (N i).IsNondegenerate (x i)) (hy : ∀ i, (N i).IsNondegenerate (y i))
    (hv : IsAsymptotic W.toEnd v fun | .inl i => x i | .inr i => y i) :
    (P.problem fun _ _ => ()).HasDimension ((), v) (∑ i, (N i).flow (x i) (y i)) := by
  choose L' hL' hF hi using fun i => SliceDatum.hasDimension_family (l := ()) (C := fun _ _ => ())
    ((N i).spinc.theory.isCondition_of_contDiff contDiff_const) (hx i) (hy i)
      (h.isAsymptotic_comp hv i)
  obtain ⟨d, L, hL, -, -⟩ := Family.exists_hasDimension W.isEndSystem (P := P) (l := ())
    (C := fun _ _ => ()) (x := fun | .inl i => x i | .inr i => y i)
    (Sum.rec (fun i => (hx i).1) fun i => (hy i).1) (Sum.rec (fun i => (hx i).2) fun i => (hy i).2)
    hPW (fun y => hP.metric_eq ▸ Matrix.PosDef.one)
    (S.theory.isCondition_of_contDiff contDiff_const) hv.1 hv.2
  obtain ⟨h1, h2⟩ := (hP.isFredholm_isInvertible hv.1 hL hL').1 hF
  refine ⟨L, hL, h1, h2.trans (Finset.sum_congr rfl fun i _ => (hi i).trans ?_)⟩
  exact add_sub_cancel_right _ _

/-- **Monopoles which are regular on each cylinder** are regular. -/
theorem isRegular (hPW : P.IsAdapted W.toEnd) {x y : ∀ i, MonopoleFloer.Field (N i).Slice}
    (hx : ∀ i, (N i).IsNondegenerate (x i)) (hy : ∀ i, (N i).IsNondegenerate (y i))
    (hv : IsAsymptotic W.toEnd v fun | .inl i => x i | .inr i => y i)
    (hr : ∀ i, (((N i).family Unit).problem fun _ _ => ()).IsRegular ((), v ∘ c i)) :
    (P.problem fun _ _ => ()).IsRegular ((), v) := by
  choose L' hL' hI using hr
  obtain ⟨L, hL, -, -⟩ := hP.hasDimension hPW hx hy hv
  exact ⟨L, hL, (hP.isFredholm_isInvertible hv.1 hL hL').2 hI⟩

end IsConstant

end SpincBundle.Cobordism.IsCylinder

end FurtherProofs.MonopoleKnot

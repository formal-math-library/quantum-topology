/-
The operators of critical connections on weighted paths of smooth pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.RestrictedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedSections

/-!
# The operators of critical connections

The operator that orients a critical connection of an admissible bundle is, on the paths of smooth
pairs, the derivative in time and the extended Hessian, moved early to its complex linear part.

## Main definition

* `FurtherProofs.InstantonKnot.Official.fieldEnd`: the complex structure on smooth pairs.

## Main result

* `FurtherProofs.InstantonKnot.Official.isPathOperator_endOperator`: the operator on paths.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold UniformSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply)
open InstantonFloer.Admissible (UnitField restrictPair timeDeriv deformedHessian endOperator
  weightedSections FramePairPath)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A linear map on a combination of three vectors. -/
private theorem map_combination {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {R : V → W} (h : IsLinearMap ℝ R) (r q t : ℝ) (a b c : V) :
    R (r • a - q • b + t • c) = r • R a - q • R b + t • R c := by
  rw [h.map_add, h.map_sub, h.map_smul, h.map_smul, h.map_smul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B B' : FrameOneForm A} (hB : P.IsConnection B)

/-- The complex structure of a unit vector field on smooth pairs. -/
def fieldEnd :
    Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) where
  toFun u := .mk _ _ (isSmooth_fieldMap (I := I) ho hA ξ hB u.isSmooth)
  map_add' u v := DFunLike.ext _ _ fun x =>
    map_add ((fieldMap (fieldValue (I := I) ho hA ξ x)).restrict (fieldMap_mem _)) (u x) (v x)
  map_smul' c u := DFunLike.ext _ _ fun x =>
    map_smul ((fieldMap (fieldValue (I := I) ho hA ξ x)).restrict (fieldMap_mem _)) c (u x)

/-- The values of the complex structure. -/
theorem fieldEnd_apply (u : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)
    (x : M) : fieldEnd ho hA ξ hB u x =
      (fieldMap (fieldValue (I := I) ho hA ξ x)).restrict (fieldMap_mem _) (u x) := rfl

/-- The complex structure of smooth pairs is that of pairs of forms. -/
theorem symm_fieldEnd (u : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    ((pairEquiv g ho hA hB).symm (fieldEnd ho hA ξ hB u)).1 =
      ξ.pairI ((pairEquiv g ho hA hB).symm u).1 := by
  obtain ⟨w, rfl⟩ := (pairEquiv (I := I) g ho hA hB).surjective u
  have h : fieldEnd ho hA ξ hB (pairEquiv g ho hA hB w) =
      pairEquiv g ho hA hB ⟨ξ.pairI w.1, pairI_mem_pairForms ho ξ w.2⟩ :=
    DFunLike.ext _ _ fun x => (pairEquiv_pairI ho hA ξ hB w x).symm
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The complex structure squares to minus one. -/
theorem fieldEnd_fieldEnd
    (u : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    fieldEnd ho hA ξ hB (fieldEnd ho hA ξ hB u) = -u :=
  DFunLike.ext _ _ fun x => Subtype.ext (fieldMap_fieldMap (sum_fieldValue_sq ho hA ξ x) (u x).1)

/-- The complex structure is skew. -/
theorem inner_fieldEnd (u v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    ⟪fieldEnd ho hA ξ hB u, v⟫ = -⟪u, fieldEnd ho hA ξ hB v⟫ := by
  borelize M
  rw [SmoothSection.inner_def, SmoothSection.inner_def, ← MeasureTheory.integral_neg]
  exact MeasureTheory.integral_congr_ae (.of_forall fun x => inner_fieldMap _ (u x).1 (v x).1)

omit [I.Boundaryless] [T2Space M] in
/-- The derivative of a path of sections. -/
theorem hasDerivAt_ofSection {f : ℝ → M → ℍ[ℝ]} {f' : M → ℍ[ℝ]} {t : ℝ}
    (h : ∀ x, HasDerivAt (fun s => f s x) (f' x) t) (i : A.Index) (x : Coord 3) :
    HasDerivAt (fun s => ofSection (I := I) g ho hA P (f s) i x)
      (ofSection (I := I) g ho hA P f' i x) t := by
  unfold ofSection
  split_ifs
  · exact skewOf.hasFDerivAt.comp_hasDerivAt t ((chartTurn (I := I) g ho hA P i
      (A.chart i x)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (h _))
  · exact hasDerivAt_const _ _

/-- **The derivative in time** of a path of pairs of forms. -/
theorem restrictPair_timeDeriv {u : FramePairPath A} (hu : ∀ t, u t ∈ pairForms P) {t : ℝ}
    {q : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs}
    (h : ∀ x, HasDerivAt (fun s => pairEquiv g ho hA hB ⟨u s, hu s⟩ x) (q x) t) :
    restrictPair (timeDeriv u t) = ((pairEquiv g ho hA hB).symm q).1 := by
  have e (s : ℝ) : u s = ((pairEquiv g ho hA hB).symm (pairEquiv g ho hA hB ⟨u s, hu s⟩)).1 := by
    rw [LinearEquiv.symm_apply_apply]
  have h1 := hasDerivAt_ofSection (g := g) (P := P) ho hA (f' := fun x => (q x).1.fst) (t := t)
    (f := fun s x => (pairEquiv g ho hA hB ⟨u s, hu s⟩ x).1.fst) fun x =>
      ((WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∘L
        Submodule.subtypeL _).hasFDerivAt.comp_hasDerivAt t (h x)
  have h2 := hasDerivAt_ofForm (I := I) g ho hA (P := P) (a' := fun x => (q x).1.snd) (t := t)
    (a := fun s x => (pairEquiv g ho hA hB ⟨u s, hu s⟩ x).1.snd) fun x =>
      ((WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∘L
        Submodule.subtypeL _).hasFDerivAt.comp_hasDerivAt t (h x)
  refine Eq.trans ?_ (restrictPair_eq_self ((pairEquiv g ho hA hB).symm q).2)
  congr 1
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · refine Eq.trans ?_ (h1 i x).deriv
    exact congrArg (fun f => deriv f t)
      (funext fun s => congrArg (fun v : FramePair A => v.1 i x) (e s))
  · refine Eq.trans ?_ (h2 i x μ).deriv
    exact congrArg (fun f => deriv f t)
      (funext fun s => congrArg (fun v : FramePair A => v.2 i x μ) (e s))

/-- Sums of pairs cut down to the charts. -/
private theorem restrictPair_add_eq {a b : FramePair A}
    {q r v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs}
    (ha : restrictPair a = ((pairEquiv g ho hA hB).symm q).1)
    (hb : restrictPair b = ((pairEquiv g ho hA hB).symm r).1) (h : q + r = v) :
    restrictPair (a + b) = ((pairEquiv g ho hA hB).symm v).1 := by
  rw [isLinearMap_restrictPair.map_add, ha, hb, ← h, map_add]
  rfl

variable [MeasurableSpace M] [BorelSpace M] {w : Set M} (π : Perturbation A univ w)
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S) (hB' : P.IsConnection B')
  {T Q : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
  (hQ : ∀ v x, ((Q - T) v x).1 = ((quaternionBundle (I := I) g ho hA hB).hessian
    (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) v x).1 +
      WithLp.toLp 2 (0, S.deriv (toForm (I := I) g ho hA (B' - B)) (fun y => (v y).1.snd) x))

include hS hQ

/-- The extended Hessian of smooth pairs is that of pairs of forms. -/
theorem restrictPair_extendedHessian
    (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair (extendedHessian g π L B' ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm ((Q - T) v)).1 := by
  obtain ⟨u, rfl⟩ := (pairEquiv (I := I) g ho hA hB).surjective v
  rw [LinearEquiv.symm_apply_apply]
  set r : pairForms P := ⟨_, indicator_extendedHessian_mem g ho hA hB hS hB' u⟩
  have h1 : pairEquiv g ho hA hB r = (Q - T) (pairEquiv g ho hA hB u) := DFunLike.ext _ _ fun x =>
    Subtype.ext <| Eq.trans (WithLp.ofLp_injective 2 <| Prod.ext (congrArg spinValue
      (indicator_of_mem (inv_spec (mem_baseChart (I := I) g ho hA x)).1 _))
        (congrFun (toForm_indicator g ho hA (extendedHessian g π L B' u.1).2) x))
          ((toPair_extendedHessian g ho hA hB hS hB' u x).trans (hQ _ x).symm)
  rw [← h1, LinearEquiv.symm_apply_apply]
  exact restrictPair_eq_indicator _

/-- The operators of the path from the extended Hessian to its complex linear part. -/
theorem restrictPair_deformedHessian (s : ℝ)
    (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) :
    restrictPair (deformedHessian ξ π L s B' ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm ((switchedTerm T Q (fieldEnd ho hA ξ hB) s - T) v)).1 := by
  have h1 : restrictPair (ξ.pairI (extendedHessian g π L B'
      (ξ.pairI ((pairEquiv g ho hA hB).symm v).1))) = ((pairEquiv g ho hA hB).symm
        (fieldEnd ho hA ξ hB ((Q - T) (fieldEnd ho hA ξ hB v)))).1 := by
    rw [restrictPair_pairI, ← symm_fieldEnd, restrictPair_extendedHessian ho hA hB π hS hB' hQ,
      ← symm_fieldEnd]
  have h2 : restrictPair (ξ.pairI ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm (fieldEnd ho hA ξ hB v)).1 := by
    rw [← symm_fieldEnd, restrictPair_eq_self (Subtype.property _)]
  have h4 : (switchedTerm T Q (fieldEnd ho hA ξ hB) s - T) v = (1 - s / 2) • (Q - T) v -
      (s / 2) • fieldEnd ho hA ξ hB ((Q - T) (fieldEnd ho hA ξ hB v)) +
        s • fieldEnd ho hA ξ hB v := by
    simp only [switchedTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      complexPart_apply]
    module
  rw [h4]
  refine (map_combination isLinearMap_restrictPair _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (map_combination ((pairForms P).subtype ∘ₗ
    (pairEquiv g ho hA hB).symm.toLinearMap).isLinear _ _ _ _ _ _).symm
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg _ (restrictPair_extendedHessian ho hA hB π
    hS hB' hQ v)) (congrArg _ h1)) (congrArg _ h2)

omit hQ in
/-- The value of the operator along a path of connections on a path of smooth pairs. -/
theorem pathOperator_apply_eq {ι : Type*} [Fintype ι]
    {bas : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))} {a b}
    (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac bas T a b)
    {C : ℝ → FrameOneForm A} {s : ℝ → ℝ} {t : ℝ} (hC : P.IsConnection (C t))
    (hQ : ∀ v x, ((Q - T) v x).1 = ((quaternionBundle (I := I) g ho hA hB).hessian
      (isSmooth_toForm g ho hA hB (isOneForm_sub hC hB)) v x).1 +
        WithLp.toLp 2 (0, S.deriv (toForm (I := I) g ho hA (C t - B)) (fun y => (v y).1.snd) x))
    {K : ℝ → Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
    (hK : K t = switchedTerm T Q (fieldEnd ho hA ξ hB) (s t)) {u v : weightedSubmodule (P := P)}
    (hs : SolvesPath T K (sectionPath g ho hA hB v) (sectionPath g ho hA hB u)) :
    InstantonFloer.Admissible.pathOperator ξ π L C s u.1 t = v.1 t := by
  obtain ⟨i, hi⟩ := ((isPathSpace_weightedSections g ho hA hB h).mem_range_iff _).1 ⟨u, rfl⟩
  have e (v : weightedSubmodule (P := P)) : ((pairEquiv g ho hA hB).symm
      (sectionPath g ho hA hB v t)).1 = v.1 t :=
    congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply (atTime P t v))
  have h1 := restrictPair_timeDeriv ho hA hB (u := u.1) (fun s => u.2.1 s) (t := t)
    fun x => hasDerivAt_apply h (hi ⟨1, mem_Ioi.2 one_pos⟩) (hs t) x
  have h2 := restrictPair_deformedHessian ho hA ξ hB π hS hC hQ (s t) (sectionPath g ho hA hB u t)
  rw [e, ← hK] at h2
  have h3 := restrictPair_add_eq ho hA hB (v := sectionPath g ho hA hB v t) h1 h2 (by
    rw [LinearMap.sub_apply]
    abel)
  exact h3.trans (e v)

/-- **The operator of a critical connection** on paths of smooth pairs. -/
theorem isPathOperator_endOperator {ι : Type*} [Fintype ι]
    {bas : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))} {a b}
    (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac bas T a b) :
    IsPathOperator T (fun t => switchedTerm T Q (fieldEnd ho hA ξ hB) (Real.smoothTransition (-t)))
      (sectionPath g ho hA hB) (endOperator ξ π L B') := fun _ _ hs => funext fun t =>
  pathOperator_apply_eq ho hA ξ hB π hS h (C := fun _ => B')
    (s := fun t => Real.smoothTransition (-t)) (t := t) hB' hQ rfl hs

end FurtherProofs.InstantonKnot.Official

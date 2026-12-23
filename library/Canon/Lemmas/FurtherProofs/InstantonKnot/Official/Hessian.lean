/-
The extended Hessian of the Chern-Simons function on a marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeHessian
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Reference

/-!
# The extended Hessian

The pairs of a section and a one-form with values in the adjoint bundle of a marked bundle are the
smooth pairs of the quaternion bundle.  Then the extended Hessian of the perturbed Chern-Simons
function is that of the quaternion bundle with the derivative of the perturbation.

## Main definitions

* `toPair`: the function of a pair.
* `pairEquiv`: the pairs are the smooth pairs of the quaternion bundle.

## Main results

* `gradientDeriv_eq`: the derivative of the gradient of a perturbation.
* `toPair_extendedHessian`: the extended Hessian.
* `isNondegenerate_iff`: non-degenerate connections.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' : FrameOneForm A}

/-- A pair of a section and a one-form as a function. -/
def toPair (u : FramePair A) (p : M) : pairsIn imaginary (valuesIn 3 imaginary) :=
  ⟨WithLp.toLp 2 (toSection (I := I) g ho hA u.1 p, toForm (I := I) g ho hA u.2 p),
    re_toSection g ho hA u.1 p, fun _ => spin_re _⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

section Pairs

variable {g ho hA} (hB : P.IsConnection B)
  (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)

/-- The first part of a smooth pair is a section. -/
theorem isZeroForm_ofSection_fst :
    P.IsZeroForm (ofSection (I := I) g ho hA P fun x => (v x).1.fst) :=
  have h := QuaternionBundle.isSmooth_imaginaryPairs.1 v.isSmooth
  isZeroForm_ofSection g ho hA hB h.1

/-- The second part of a smooth pair is a one-form. -/
theorem isOneForm_ofForm_snd : P.IsOneForm (ofForm (I := I) g ho hA P fun x => (v x).1.snd) :=
  have h := QuaternionBundle.isSmooth_imaginaryPairs.1 v.isSmooth
  isOneForm_ofForm g ho hA hB h.2

end Pairs

variable [T2Space M]

/-- **The pairs of a section and a one-form are the smooth pairs.** -/
def pairEquiv (hB : P.IsConnection B) :
    pairForms P ≃ₗ[ℝ] SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs where
  toFun u := .mk _ (toPair g ho hA u.1) (QuaternionBundle.isSmooth_imaginaryPairs.2
    ⟨isSmooth_toSection g ho hA hB u.2.1, isSmooth_toForm g ho hA hB u.2.2⟩)
  map_add' u v := DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_add g ho hA u.1.1 v.1.1) x) (congrFun (toForm_add g ho hA u.1.2 v.1.2) x)
  map_smul' c u := DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_smul g ho hA c u.1.1) x) (congrFun (toForm_smul g ho hA c u.1.2) x)
  invFun v := ⟨(ofSection (I := I) g ho hA P fun x => (v x).1.fst,
    ofForm (I := I) g ho hA P fun x => (v x).1.snd), isZeroForm_ofSection_fst hB v,
      isOneForm_ofForm_snd hB v⟩
  left_inv u := Subtype.ext <| Prod.ext (ofSection_toSection g ho hA u.2.1)
    (ofForm_toForm g ho hA hB u.2.2)
  right_inv v := DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_ofSection g ho hA P fun p => (v p).2.1) x)
    (congrFun (toForm_ofForm g ho hA P fun p => (v p).2.2) x)

/-- The values of the smooth pair of a pair. -/
theorem pairEquiv_apply (hB : P.IsConnection B) (u : pairForms P) (p : M) :
    pairEquiv (I := I) g ho hA hB u p = toPair (I := I) g ho hA u.1 p := rfl

variable [MeasurableSpace M] [BorelSpace M] {U w : Set M} {π : Perturbation A U w}
  {L : SpinLift P (U \ (∅ ∪ w))} (hB : P.IsConnection B)
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
  (hB' : P.IsConnection B')

include hS hB'

omit [I.Boundaryless] in
/-- **The derivative of the gradient of a perturbation.** -/
theorem gradientDeriv_eq {b : FrameOneForm A} (hb : P.IsOneForm b) :
    π.gradientDeriv g L B' b = ofForm (I := I) g ho hA P
      (S.deriv (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA b)) := by
  set a := toForm (I := I) g ho hA (B' - B)
  set c := toForm (I := I) g ho hA b
  have hp : (quaternionBundle (I := I) g ho hA hB).IsConnectionPath fun s => a + s • c :=
    (isConnection_toForm g ho hA hB (isOneForm_sub hB' hB)).line (isConnection_toForm g ho hA hB hb)
  have h1 (s : ℝ) : π.gradient g L (B' + s • b) =
      ofForm (I := I) g ho hA P (S.toFun (a + s • c)) := by
    have hs := isConnection_add hB' (isOneForm_smul s hb)
    have h2 : a + s • c = toForm (I := I) g ho hA (B' + s • b - B) := by
      rw [add_sub_right_comm, toForm_add, toForm_smul]
    rw [h2, hS _ hs, ofForm_toForm g ho hA hB (isOneForm_gradient π g L hs)]
  have h2 (q : M) : HasDerivAt (fun s : ℝ => S.toFun (a + s • c) q) (S.deriv a c q) 0 := by
    have h := S.hasDerivAt 0 q hp
    have h3 (y : M) : deriv (fun s : ℝ => (a + s • c) y) 0 = c y := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (c y)).const_add (a y)).deriv
    simp only [h3, zero_smul, add_zero] at h
    exact h
  funext i x μ
  rw [Perturbation.gradientDeriv]
  simp only [h1]
  exact (hasDerivAt_ofForm g ho hA h2 i x μ).deriv

/-- **The extended Hessian of a pair.** -/
theorem toPair_extendedHessian (u : pairForms P) (p : M) :
    (toPair (I := I) g ho hA (extendedHessian g π L B' u.1) p).1 =
      ((quaternionBundle (I := I) g ho hA hB).hessian
        (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) (pairEquiv g ho hA hB u) p).1 +
      WithLp.toLp 2 (0, S.deriv (toForm (I := I) g ho hA (B' - B))
        (toForm (I := I) g ho hA u.1.2) p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · refine Eq.trans ?_ (add_zero _).symm
    refine Eq.trans ?_ (QuaternionBundle.hessian_fst _ _ _).symm
    refine Eq.trans ?_ (divergence_toForm_add g ho hA hB hB' u.2.2 p).symm
    exact congrFun (toSection_neg g ho hA _) p
  · refine Eq.trans ?_ (congrArg (· + _) (QuaternionBundle.hessian_snd _ _ _ i).symm)
    have h0 : ∀ i x μ ν, covCurl B' u.1.2 i x ν μ = -covCurl B' u.1.2 i x μ ν := fun i x μ ν => by
      simp only [covCurl]
      abel
    have h1 : toForm (I := I) g ho hA (extendedHessian g π L B' u.1).2 p i =
        toForm (I := I) g ho hA (starTwo g (covCurl B' u.1.2)) p i +
          toForm (I := I) g ho hA (π.gradientDeriv g L B' u.1.2) p i -
            toForm (I := I) g ho hA (covDeriv B' u.1.1) p i := by
      rw [extendedHessian, toForm_sub, toForm_add]
      rfl
    have h2 : toForm (I := I) g ho hA (π.gradientDeriv g L B' u.1.2) =
        S.deriv (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA u.1.2) := by
      rw [gradientDeriv_eq g ho hA hB hS hB' u.2.2, toForm_ofForm]
      exact (SliceTerm.isConnection_deriv (isConnection_toForm g ho hA hB (isOneForm_sub hB' hB))
        (isConnection_toForm g ho hA hB u.2.2)).2
    refine h1.trans ?_
    rw [toForm_starTwo g ho hA h0, h2, ← covExtDeriv_toForm g ho hA hB hB' u.2.2,
      ← covForm_toSection g ho hA hB hB' u.2.1]
    exact add_sub_right_comm _ _ _

omit [I.Boundaryless] in
/-- The extended Hessian of a pair is a pair. -/
theorem indicator_extendedHessian_mem (u : pairForms P) :
    ((fun i => (A.domain i).indicator ((extendedHessian g π L B' u.1).1 i),
      fun i => (A.domain i).indicator ((extendedHessian g π L B' u.1).2 i)) : FramePair A) ∈
        pairForms P := by
  have h : (((0 : FrameZeroForm A), π.gradientDeriv g L B' u.1.2) : FramePair A) ∈ pairForms P := by
    refine ⟨(pairForms P).zero_mem.1, ?_⟩
    rw [gradientDeriv_eq g ho hA hB hS hB' u.2.2]
    exact isOneForm_ofForm g ho hA hB (SliceTerm.isConnection_deriv
      (isConnection_toForm g ho hA hB (isOneForm_sub hB' hB))
        (isConnection_toForm g ho hA hB u.2.2)).1
  convert (pairForms P).add_mem (freePart_mem g ho hB' u.2) h using 1
  refine Prod.ext (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · by_cases hx : x ∈ A.domain i <;> simp [freePart, extendedHessian, hx]
  · by_cases hx : x ∈ A.domain i
    · simp only [freePart, extendedHessian, indicator_of_mem hx, Prod.snd_add, Pi.add_apply,
        Pi.sub_apply]
      abel
    · have h1 := h.2.2.1 i x hx
      simp only at h1
      simp [freePart, indicator_of_notMem hx, h1]

/-- The extended Hessian of a pair vanishes when its function does. -/
theorem toPair_extendedHessian_eq_zero_iff (u : pairForms P) :
    (∀ p, (toPair (I := I) g ho hA (extendedHessian g π L B' u.1) p).1 = 0) ↔
      ∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B' u.1).1 i x = 0 ∧
        (extendedHessian g π L B' u.1).2 i x = 0 := by
  set v : pairForms P := ⟨_, indicator_extendedHessian_mem g ho hA hB hS hB' u⟩
  have h1 (p : M) : (pairEquiv g ho hA hB v p).1 =
      (toPair (I := I) g ho hA (extendedHessian g π L B' u.1) p).1 :=
    WithLp.ofLp_injective 2 <| Prod.ext (congrArg spinValue
      (indicator_of_mem (inv_spec (mem_baseChart (I := I) g ho hA p)).1 _))
        (congrFun (toForm_indicator g ho hA (extendedHessian g π L B' u.1).2) p)
  have h2 : (∀ p, (toPair (I := I) g ho hA (extendedHessian g π L B' u.1) p).1 = 0) ↔ v = 0 := by
    rw [← (pairEquiv (I := I) g ho hA hB).map_eq_zero_iff]
    exact ⟨fun h => DFunLike.ext _ _ fun p => Subtype.ext ((h1 p).trans (h p)),
      fun h p => (h1 p).symm.trans (congrArg (fun w => (w p).1) h)⟩
  rw [h2]
  refine ⟨fun h i x hx => ?_, fun h => Subtype.ext (Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => ?_))⟩
  · have h3 := congrArg Subtype.val h
    exact ⟨(indicator_of_mem hx _).symm.trans (congrFun (congrFun (congrArg Prod.fst h3) i) x),
      (indicator_of_mem hx _).symm.trans (congrFun (congrFun (congrArg Prod.snd h3) i) x)⟩
  · by_cases hx : x ∈ A.domain i
    · exact (indicator_of_mem hx _).trans (h i x hx).1
    · exact indicator_of_notMem hx _
  · by_cases hx : x ∈ A.domain i
    · exact (indicator_of_mem hx _).trans (h i x hx).2
    · exact indicator_of_notMem hx _

/-- **Non-degenerate connections** are those whose extended Hessian has no kernel. -/
theorem isNondegenerate_iff : IsNondegenerate g π L B' ↔
    ∀ v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs,
      (∀ p, ((quaternionBundle (I := I) g ho hA hB).hessian
        (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) v p).1 +
          WithLp.toLp 2 (0, S.deriv (toForm (I := I) g ho hA (B' - B)) (fun y => (v y).1.snd) p) =
            0) → v = 0 := by
  refine ⟨fun h v hv => ?_, fun h u h1 h2 h3 => ?_⟩
  · obtain ⟨u, rfl⟩ := (pairEquiv (I := I) g ho hA hB).surjective v
    have h1 := (toPair_extendedHessian_eq_zero_iff g ho hA hB hS hB' u).1 fun p =>
      (toPair_extendedHessian g ho hA hB hS hB' u p).trans (hv p)
    rw [show u = 0 from Subtype.ext (h u.1 u.2.1 u.2.2 h1), map_zero]
  · have h4 := h (pairEquiv g ho hA hB ⟨u, h1, h2⟩) fun p =>
      (toPair_extendedHessian g ho hA hB hS hB' ⟨u, h1, h2⟩ p).symm.trans
        ((toPair_extendedHessian_eq_zero_iff g ho hA hB hS hB' ⟨u, h1, h2⟩).2 h3 p)
    exact congrArg Subtype.val ((pairEquiv (I := I) g ho hA hB).map_eq_zero_iff.1 h4)

end FurtherProofs.InstantonKnot.Official

/-
The extended Hessian of the Chern-Simons function over a closed three-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr

/-!
# The extended Hessian over an orbifold

Let `A` be a connection of a bundle of quaternion algebras over a closed orbifold of dimension
three.  The extended Hessian of the Chern-Simons function at `A` carries a pair `(f, a)` of an
imaginary section and an imaginary one-form to the pair of the covariant divergence of `a` and of
the form `*d_A a - d_A f`.  It is symmetric.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.imaginaryPairs`: the bundle of the pairs.
* `FurtherProofs.Orbifold.QuaternionBundle.hessian`: the extended Hessian.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.hessian_fst`,
  `FurtherProofs.Orbifold.QuaternionBundle.hessian_snd`: the two parts.
* `FurtherProofs.Orbifold.QuaternionBundle.isSymmetric_hessian`: it is symmetric.
-/

open Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (hessianBracket hessianBracket_snd hessianMap hessianSymbol imaginary
  inner_hessianMap pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : X → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)} {x : X}

/-- The first part of the operator with the symbol of the extended Hessian. -/
theorem sum_hessianMap_fst (hu : (F.prod F.forms).IsDiffAt u x) :
    (∑ i, hessianMap i ((F.prod F.forms).deriv i u x)).fst =
      F.divergence (fun y => (u y).snd) x :=
  InstantonKnot.sum_hessianMap_fst hu.lift

/-- The second part of the operator with the symbol of the extended Hessian. -/
theorem sum_hessianMap_snd (hu : (F.prod F.forms).IsDiffAt u x) (j : Fin 3) :
    (∑ i, hessianMap i ((F.prod F.forms).deriv i u x)).snd j =
      F.extDeriv (fun y => (u y).snd) (j + 1) (j + 2) x - F.deriv j (fun y => (u y).fst) x :=
  InstantonKnot.sum_hessianMap_snd hu.lift j

end Values

namespace QuaternionBundle

/-- The bundle of the pairs of a section and a one-form with imaginary values. -/
def imaginaryPairs (F : QuaternionBundle T) :
    MetricBundle T (pairsIn imaginary (valuesIn 3 imaginary)) :=
  MetricBundle.restrict (F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms)

/-- A pair is smooth if both parts are. -/
theorem isSmooth_imaginaryPairs {F : QuaternionBundle T}
    {u : X → pairsIn imaginary (valuesIn 3 imaginary)} : F.imaginaryPairs.IsSmooth u ↔
      F.IsSmooth (fun x => (u x).1.fst) ∧ F.forms.IsSmooth fun x => (u x).1.snd :=
  (MetricBundle.isSmooth_restrict _).trans MetricBundle.isSmooth_prod

/-- The smooth pairs do not depend on the reference connection. -/
theorem isSmooth_imaginaryPairs_recentre {F : QuaternionBundle T}
    {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
    {u : X → pairsIn imaginary (valuesIn 3 imaginary)} :
    (F.recentre hA).imaginaryPairs.IsSmooth u ↔ F.imaginaryPairs.IsSmooth u := by
  rw [isSmooth_imaginaryPairs, isSmooth_imaginaryPairs]
  exact and_congr (isSmooth_recentre hA) (isSmooth_forms_recentre hA)

/-- The symbol of the extended Hessian on the pairs with imaginary values is parallel. -/
theorem isParallelSymbol_imaginaryPairs (F : QuaternionBundle T) :
    IsParallelSymbol F.imaginaryPairs F.imaginaryPairs
      fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i) :=
  (isParallelSymbol_hessianSymbol F.toMetricBundle).restrict _ _ hessianSymbol_mem

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X]
  {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The extended Hessian at the reference connection. -/
private def hessianZero (F : QuaternionBundle T) : End ℝ (SmoothSection F.imaginaryPairs) :=
  F.isParallelSymbol_imaginaryPairs.operator

/-- The extended Hessian at the reference connection in terms of its symbol. -/
private theorem coe_hessianZero (u : SmoothSection F.imaginaryPairs) (x : X) :
    (F.hessianZero u x).1 =
      ∑ i, hessianMap i ((F.prod F.forms).deriv i (fun y => (u y).1) x) := by
  refine (congrArg Subtype.val (F.isParallelSymbol_imaginaryPairs.operator_apply u x)).trans ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => congrArg (hessianMap i) ?_
  exact MetricBundle.coe_deriv_restrict _ i u x

/-- A smooth pair for another reference connection. -/
private def recentreSection (hA : F.forms.IsSmooth A) (u : SmoothSection F.imaginaryPairs) :
    SmoothSection (F.recentre hA).imaginaryPairs :=
  .mk _ u ((isSmooth_imaginaryPairs_recentre hA).2 u.isSmooth)

/-- A smooth pair for another reference connection as one for the first. -/
private def uncentreSection (hA : F.forms.IsSmooth A)
    (u : SmoothSection (F.recentre hA).imaginaryPairs) : SmoothSection F.imaginaryPairs :=
  .mk _ u ((isSmooth_imaginaryPairs_recentre hA).1 u.isSmooth)

/-- There is an operator with the values of the extended Hessian of the bundle with the reference
connection `A`. -/
private theorem exists_hessian (hA : F.forms.IsSmooth A) :
    ∃ S : End ℝ (SmoothSection F.imaginaryPairs),
      ∀ u x, S u x = (F.recentre hA).hessianZero (recentreSection hA u) x := by
  have h (w : SmoothSection (F.recentre hA).imaginaryPairs) (x : X) :
      uncentreSection hA w x = w x := rfl
  have h₁ (u v : SmoothSection F.imaginaryPairs) :
      recentreSection hA (u + v) = recentreSection hA u + recentreSection hA v :=
    DFunLike.ext _ _ fun x => rfl
  have h₂ (c : ℝ) (u : SmoothSection F.imaginaryPairs) :
      recentreSection hA (c • u) = c • recentreSection hA u :=
    DFunLike.ext _ _ fun x => rfl
  have h₃ (u v : SmoothSection (F.recentre hA).imaginaryPairs) :
      uncentreSection hA (u + v) = uncentreSection hA u + uncentreSection hA v :=
    DFunLike.ext _ _ fun x => rfl
  have h₄ (c : ℝ) (u : SmoothSection (F.recentre hA).imaginaryPairs) :
      uncentreSection hA (c • u) = c • uncentreSection hA u :=
    DFunLike.ext _ _ fun x => rfl
  exact ⟨⟨⟨fun u => uncentreSection hA ((F.recentre hA).hessianZero (recentreSection hA u)),
    fun u v => (congrArg (fun w => uncentreSection hA ((F.recentre hA).hessianZero w))
      (h₁ u v)).trans ((congrArg (fun w => uncentreSection hA w)
        (map_add (F.recentre hA).hessianZero (recentreSection hA u) (recentreSection hA v))).trans
          (h₃ _ _))⟩,
    fun c u => (congrArg (fun w => uncentreSection hA ((F.recentre hA).hessianZero w))
      (h₂ c u)).trans ((congrArg (fun w => uncentreSection hA w)
        (map_smul (F.recentre hA).hessianZero c (recentreSection hA u))).trans (h₄ c _))⟩,
    fun u x => h ((F.recentre hA).hessianZero (recentreSection hA u)) x⟩

/-- **The extended Hessian** at the connection `A`, the operator with the values in
`hessian_recentre`. -/
def hessian (hA : F.forms.IsSmooth A) : End ℝ (SmoothSection F.imaginaryPairs) :=
  (exists_hessian hA).choose

variable (hA : F.forms.IsSmooth A) (u : SmoothSection F.imaginaryPairs) (x : X)

/-- The extended Hessian at `A` is that of the bundle with the reference connection `A`. -/
theorem hessian_recentre : F.hessian hA u x =
    (F.recentre hA).isParallelSymbol_imaginaryPairs.operator
      (.mk _ u ((isSmooth_imaginaryPairs_recentre hA).2 u.isSmooth)) x :=
  (exists_hessian hA).choose_spec u x

/-- The first part of the extended Hessian. -/
theorem hessian_fst : (F.hessian hA u x).1.fst =
    F.divergence (fun y => (u y).1.snd) x + ∑ i, ⁅A x i, (u x).1.snd i⁆ := by
  rw [hessian_recentre]
  refine (congrArg WithLp.fst (coe_hessianZero (recentreSection hA u) x)).trans
    ((sum_hessianMap_fst ?_).trans (divergence_recentre hA (fun y => (u y).1.snd) x))
  exact ((MetricBundle.isSmooth_restrict _).1 (recentreSection hA u).isSmooth).isDiffAt x

/-- The second part of the extended Hessian. -/
theorem hessian_snd (i : Fin 3) : (F.hessian hA u x).1.snd i =
    F.covExtDeriv A (fun y => (u y).1.snd) (i + 1) (i + 2) x -
      F.covForm A (fun y => (u y).1.fst) x i := by
  rw [hessian_recentre]
  refine (congrArg (fun p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) => p.snd i)
    (coe_hessianZero (recentreSection hA u) x)).trans
    ((sum_hessianMap_snd ?_ i).trans ?_)
  · exact ((MetricBundle.isSmooth_restrict _).1 (recentreSection hA u).isSmooth).isDiffAt x
  · exact congrArg₂ (· - ·) (extDeriv_recentre hA (fun y => (u y).1.snd) _ _ x)
      (deriv_recentre hA i (fun y => (u y).1.fst) x)

/-- **The extended Hessian in terms of that of the reference connection.** -/
theorem coe_hessian : (F.hessian hA u x).1 =
    ∑ i, hessianMap i ((F.prod F.forms).deriv i (fun y => (u y).1) x) +
      hessianBracket (A x) (u x).1 := by
  have hu : (F.prod F.forms).IsDiffAt (fun y => (u y).1) x :=
    ((MetricBundle.isSmooth_restrict _).1 u.isSmooth).isDiffAt x
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · exact (hessian_fst hA u x).trans (congrArg (· + _) (sum_hessianMap_fst hu).symm)
  · refine (hessian_snd hA u x i).trans ?_
    refine Eq.trans ?_ (congrArg (· + _) (sum_hessianMap_snd hu i).symm)
    refine Eq.trans ?_ (congrArg (_ + ·) (hessianBracket_snd (A x) (u x).1 i).symm)
    rw [covExtDeriv, covForm_apply]
    abel

/-- **The extended Hessian is symmetric.** -/
theorem isSymmetric_hessian [T2Space X] : (F.hessian hA).IsSymmetric := fun u v => by
  borelize X
  have h := (F.recentre hA).isParallelSymbol_imaginaryPairs.isSymmetric_operator
    (fun i p q => inner_hessianMap i p.1 q.1) (recentreSection hA u) (recentreSection hA v)
  rw [SmoothSection.inner_def, SmoothSection.inner_def] at h ⊢
  simp only [hessian_recentre]
  exact h

end QuaternionBundle

end FurtherProofs.Orbifold

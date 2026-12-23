/-
Extended Hessians of flat connections with a term on the sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm

/-!
# Terms on the sections

A function on a three-orbifold acts on the pairs of a section and a one-form by the multiplication
of the section.  At a flat connection whose extended Hessian has no kernel, the sum of the Hessian
and of this term has no kernel either.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.headTerm`

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_hessian_add_headTerm`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (imaginary pairsIn valuesIn)
open OrbifoldSpace (Cover proj)

/-- The first part of a pair with a factor. -/
def scaleHead {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c : ℝ) :
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ] WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) where
  toFun p := WithLp.toLp 2 (c • p.fst, 0)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (smul_add _ _ _) (add_zero _).symm)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext (smul_comm _ _ _) (smul_zero _).symm)

/-- The first part of a pair with imaginary values, with a factor. -/
def headMap (c : ℝ) : pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) :=
  (scaleHead c).restrict fun _ hp => ⟨imaginary.smul_mem _ hp.1, fun _ => imaginary.zero_mem⟩

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} (F : QuaternionBundle T) {c : X → ℝ}
  (hc : IsSmoothFunction I c)
include hc

/-- The multiplication of the section by a smooth function is a smooth field. -/
theorem isSmoothField_headMap : F.imaginaryPairs.IsSmoothField fun x => headMap (c x) :=
  fun w hw => by
    have h1 := (InstantonKnot.MetricBundle.isSmooth_restrict _).1 hw
    refine (InstantonKnot.MetricBundle.isSmooth_restrict _).2 ?_
    have h2 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y : Cover I X => c (proj y) := hc
    exact InstantonKnot.MetricBundle.isSmooth_prod.2
      ⟨((InstantonKnot.MetricBundle.isSmooth_prod.1 h1).1).smul h2,
        InstantonKnot.MetricBundle.isSmooth_zero⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X]

/-- The multiplication of the section of a pair by a smooth function. -/
def headTerm : End ℝ (SmoothSection F.imaginaryPairs) where
  toFun u := .mk _ (fun x => headMap (c x) (u x)) ((F.isSmoothField_headMap hc).isSmooth u.isSmooth)
  map_add' u w := DFunLike.ext _ _ fun x => map_add (headMap (c x)) (u x) (w x)
  map_smul' a u := DFunLike.ext _ _ fun x => map_smul (headMap (c x)) a (u x)

theorem isFieldTerm_headTerm : IsFieldTerm (F.headTerm hc) :=
  ⟨_, F.isSmoothField_headMap hc, fun _ _ => rfl⟩

theorem isSymmetric_headTerm : (F.headTerm hc).IsSymmetric := fun u w => by
  borelize X
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 : ⟪F.headTerm hc u x, w x⟫ = ⟪c x • (u x).1.fst, (w x).1.fst⟫ :=
    (WithLp.prod_inner_apply _ _).trans ((congrArg (_ + ·) (inner_zero_left _)).trans (add_zero _))
  have h2 : ⟪u x, F.headTerm hc w x⟫ = ⟪(u x).1.fst, c x • (w x).1.fst⟫ :=
    (WithLp.prod_inner_apply _ _).trans ((congrArg (_ + ·) (inner_zero_right _)).trans (add_zero _))
  exact h1.trans ((real_inner_smul_left _ _ _).trans ((real_inner_smul_right _ _ _).symm.trans
    h2.symm))

variable {F} [T2Space X]

/-- **Flat connections**: with a term on the sections the extended Hessian has no kernel if it has
none without this term. -/
theorem eq_zero_of_hessian_add_headTerm {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.forms.IsSmooth A) (hF : ∀ i x, F.curvature A (i + 1) (i + 2) x = 0)
    (hker : ∀ u, F.hessian hA u = 0 → u = 0) {u : SmoothSection F.imaginaryPairs}
    (hu : (F.hessian hA + F.headTerm hc) u = 0) : u = 0 := by
  borelize X
  have h1 : IsSmoothFunction I fun _ : X => (1 : ℝ) := contMDiff_const
  set p := F.headTerm h1 u
  set q := F.hessian hA p
  set γ := fun x => (u x).1.fst
  have hγ : F.IsSmooth γ := (isSmooth_imaginaryPairs.1 u.isSmooth).1
  have h0 (x : X) : F.forms.IsDiffAt 0 x := MetricBundle.isSmooth_zero.isDiffAt x
  have hp1 : (fun x => (p x).1.fst) = γ := funext fun x => one_smul ℝ (γ x)
  have hp2 : (fun x => (p x).1.snd) = (0 : ℝ) • 0 := (zero_smul ℝ _).symm
  have hq1 (x : X) : (q x).1.fst = 0 := by
    refine (hessian_fst hA p x).trans ?_
    refine (congrArg (fun a => F.covDivergence A a x) hp2).trans ?_
    rw [covDivergence_smul (h0 x), zero_smul]
  have hq2 : (fun x => (q x).1.snd) = (-1 : ℝ) • F.covForm A γ := funext fun x => by
    refine PiLp.ext fun i => (hessian_snd hA p x i).trans ?_
    rw [hp1, hp2, covExtDeriv_smul (h0 x), zero_smul, zero_sub]
    exact (neg_one_smul ℝ _).symm
  have hr (x : X) : (F.hessian hA q x).1.snd = 0 := by
    refine PiLp.ext fun i => (hessian_snd hA q x i).trans ?_
    have h2 : (fun x => (q x).1.fst) = fun _ => 0 := funext hq1
    rw [hq2, h2, covExtDeriv_smul (isDiffAt_covForm (hA.isDiffAt x) (hγ.isSmoothAt x)),
      covExtDeriv_covForm (hA.isDiffAt x) (hγ.isSmoothAt x), hF,
      covForm_eq_zero_of_notMem_tsupport A (by simp), Ring.lie_def, zero_mul, mul_zero, sub_zero,
      smul_zero]
    exact sub_zero _
  have e (v w : SmoothSection F.imaginaryPairs) (x : X) :
      ⟪v x, w x⟫ = ⟪(v x).1.fst, (w x).1.fst⟫ + ⟪(v x).1.snd, (w x).1.snd⟫ :=
    WithLp.prod_inner_apply _ _
  have h2 : q = 0 := by
    have e1 : ⟪p, F.hessian hA q⟫ = ⟪u, F.hessian hA q⟫ := by
      rw [SmoothSection.inner_def, SmoothSection.inner_def]
      refine integral_congr_ae (.of_forall fun x => ?_)
      refine (e _ _ x).trans (Eq.trans ?_ (e _ _ x).symm)
      rw [hr, inner_zero_right, inner_zero_right]
      exact congrArg (⟪·, _⟫ + 0) (congrFun hp1 x)
    have e2 : ⟪F.headTerm hc u, q⟫ = 0 := by
      rw [SmoothSection.inner_def]
      refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero X ℝ)
      refine (e _ _ x).trans ?_
      rw [hq1, inner_zero_right, zero_add]
      exact inner_zero_left _
    rw [← inner_self_eq_zero (𝕜 := ℝ), isSymmetric_hessian hA p q, e1, ← isSymmetric_hessian hA u q,
      eq_neg_of_add_eq_zero_left hu, inner_neg_left, e2, neg_zero]
  have h3 : p = 0 := hker p h2
  have h4 : F.headTerm hc u = 0 := DFunLike.ext _ _ fun x => Subtype.ext ?_
  · rw [LinearMap.add_apply, h4, add_zero] at hu
    exact hker u hu
  · have h5 : γ x = 0 := by
      have h6 := congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.fst) h3
      exact (congrFun hp1 x).symm.trans h6
    exact congrArg (fun a => WithLp.toLp 2 (a, 0)) ((congrArg (c x • ·) h5).trans (smul_zero _))

end QuaternionBundle

end FurtherProofs.Orbifold

end

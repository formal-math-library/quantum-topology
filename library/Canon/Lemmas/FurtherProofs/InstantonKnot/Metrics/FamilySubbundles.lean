/-
Subbundles of the bundles for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyEquiv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero

/-!
# Isomorphisms of subbundles with the bundles of a family

Let a bundle be isomorphic to the bundles for the metrics of a smooth family, and let the
isomorphisms preserve a subspace of the fibre.  Then the subbundles are isomorphic, too.  So the
one-forms with imaginary values for one metric correspond to those for the others.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.formMapEquiv`: the change of the components of
  one-forms with imaginary values.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv.restrict`: subbundles.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isFamilyEquiv_imaginaryForms`: one-forms with
  imaginary values.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Set M}

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} {G : P → T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V₀ : Submodule ℝ V} {F : MetricBundle T V} {B : ∀ s, MetricBundle (T.stretch (G s)) V}
  {Y : P → M → V ≃L[ℝ] V}

/-- One bundle for the metrics of a smooth family. -/
theorem isFamilyEquiv_stretch (F : MetricBundle T V) (hG : MetricFrame.IsSmoothFamily G)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) :
    IsFamilyEquiv K F (fun s => F.stretch (G s)) fun _ _ => .refl ℝ V where
  isFamily := hG.isFamily_stretch F
  contMDiffOn k p := contMDiffOn_const.congr fun z _ => (F.turn k z.2).apply_symm_apply p
  eq_refl _ _ _ := rfl
  isIdentification s hK := F.isIdentification_stretch hK.isOpen_compl (h s)

/-- The potentials of a subbundle. -/
private theorem coe_gaugeForm_restrict (h : F.IsInvariant V₀) (k : T.Index) (i : Fin n) (x : M)
    (p : V₀) : ((MetricBundle.restrict h).gaugeForm k i x p : V) = F.gaugeForm k i x p := by
  rw [gaugeForm_apply, gaugeForm_apply, Submodule.coe_sum]
  rfl

/-- **Subbundles.** -/
theorem IsFamilyEquiv.restrict (hY : IsFamilyEquiv K F B Y) (h : F.IsInvariant V₀)
    (h' : ∀ s, (B s).IsInvariant V₀) {Z : P → M → V₀ ≃L[ℝ] V₀}
    (hZ : ∀ s x p, (Z s x p : V) = Y s x p) :
    IsFamilyEquiv K (MetricBundle.restrict h) (fun s => MetricBundle.restrict (h' s)) Z where
  isFamily k i p := (V₀.orthogonalProjectionOnto.contMDiff.comp_contMDiffOn
    (hY.isFamily k i p)).congr fun z _ =>
      (V₀.orthogonalProjectionOnto_mem_subspace_eq_self _).symm.trans
        (congrArg V₀.orthogonalProjectionOnto (coe_gaugeForm_restrict (h' z.1) k i z.2 p))
  contMDiffOn k p := (V₀.orthogonalProjectionOnto.contMDiff.comp_contMDiffOn
    (hY.contMDiffOn k p)).congr fun z _ =>
      (V₀.orthogonalProjectionOnto_mem_subspace_eq_self _).symm.trans
        (congrArg (fun q => V₀.orthogonalProjectionOnto ((B z.1).turn k z.2 q)) (hZ z.1 z.2 _))
  eq_refl s x hx := ContinuousLinearEquiv.ext (funext fun p => Subtype.ext (by
    rw [hZ, hY.eq_refl s hx]
    rfl))
  isIdentification s hK := (hY.isIdentification s hK).restrict (h' s) h

end MetricBundle

variable {T : MetricFrame I M 4} {G : P → T.Stretch}

/-- The components of one-forms with imaginary values along the frame of another metric. -/
def MetricFrame.Stretch.formMapEquiv (G : T.Stretch) (x : M) :
    ImaginaryForm 4 ≃L[ℝ] ImaginaryForm 4 :=
  .equivOfInverse (G.formMap x) (G.inv.formMap x) (G.formMap_inv_formMap x)
    (G.formMap_formMap_inv x)

/-- **One-forms with imaginary values** for the metrics of a smooth family. -/
theorem QuaternionBundle.isFamilyEquiv_imaginaryForms [FiniteDimensional ℝ E]
    (F : QuaternionBundle T) (hG : MetricFrame.IsSmoothFamily G)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) :
    MetricBundle.IsFamilyEquiv K F.imaginaryForms (fun s => (F.stretch (G s)).imaginaryForms)
      fun s => (G s).formMapEquiv :=
  ((F.toMetricBundle.isFamilyEquiv_stretch hG h).forms hG h).restrict F.isInvariant_imaginary.forms
    (fun s => (F.stretch (G s)).isInvariant_imaginary.forms) fun s x p =>
      (G s).toForm_formMap x p

end FurtherProofs.InstantonKnot

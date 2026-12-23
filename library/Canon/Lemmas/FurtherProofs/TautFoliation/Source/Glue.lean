/-
One-forms on a three-manifold that are given in local coordinates with a period.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.TautFoliation.MollifyForm
import Canon.Manifold.Orientation.Euclidean

/-!
# Changing a one-form in a tube

A tube is a local diffeomorphism from a part of space that identifies some of its points.  A form on
this part with the same values at points with the same image is the pull-back of a form on the
manifold.  This form is Lipschitz, with a positive or non-negative contact volume, where the given
one is so.

## Main results

* `FurtherProofs.TautFoliation.exists_pushforward`: the form on the manifold.
* `FurtherProofs.TautFoliation.isLipschitzAt_of_preservesAt`,
  `FurtherProofs.TautFoliation.hasNonnegVolumeAt_of_preservesAt`,
  `FurtherProofs.TautFoliation.hasPositiveVolumeAt_of_preservesAt`: its properties.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame)
open Manifold (pullback)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {X : Space3 → M} {D : Set Space3} {z : Space3}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}

/-- A form on a part of space with the same values at points with the same image under a local
diffeomorphism is a pull-back. -/
theorem exists_pushforward (hD : ∀ z ∈ D, (Manifold.Orientation.euclidean 3).PreservesAt o X z)
    (h : ∀ z ∈ D, ∀ z' ∈ D, X z = X z' → a z = a z' ∧
      ∀ v : Space3, (mfderiv (𝓡 3) (𝓡 3) X z v : Space3) = mfderiv (𝓡 3) (𝓡 3) X z' v)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x ∉ X '' D, α' x = α x) ∧
      ∀ z ∈ D, ∀ v : Space3, α' (X z) (fun _ => mfderiv (𝓡 3) (𝓡 3) X z v) = a z fun _ => v := by
  have : ∀ z, Nonempty (TangentSpace (𝓡 3) z ≃ₗ[ℝ] TangentSpace (𝓡 3) (X z)) := fun _ =>
    ⟨LinearEquiv.refl ℝ Space3⟩
  choose! A hA using hD
  let L : Space3 → Space3 ≃L[ℝ] Space3 := fun z =>
    (show Space3 ≃ₗ[ℝ] Space3 from A z).toContinuousLinearEquiv
  classical
  refine ⟨fun x => if h : x ∈ X '' D then (a h.choose).compContinuousLinearMap
    ((L h.choose).symm : Space3 →L[ℝ] Space3) else α x, fun x hx => dif_neg hx, fun z hz v => ?_⟩
  have hx : X z ∈ X '' D := mem_image_of_mem X hz
  obtain ⟨h1, h2⟩ := h z hz _ hx.choose_spec.1 hx.choose_spec.2.symm
  have h3 : (L hx.choose).symm (mfderiv (𝓡 3) (𝓡 3) X z v) = v := by
    rw [h2, ← (hA _ hx.choose_spec.1).1 v]
    exact (L hx.choose).symm_apply_apply v
  refine (congrArg (fun p : Space3 [⋀^Fin 1]→L[ℝ] ℝ => p fun _ => mfderiv (𝓡 3) (𝓡 3) X z v)
    (dif_pos hx)).trans ?_
  rw [h1]
  exact congrArg (a hx.choose) (funext fun _ => h3)

/-- Where a smooth map of space preserves the orientation it has a local inverse. -/
theorem exists_localInverse (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hz : (Manifold.Orientation.euclidean 3).PreservesAt o X z) :
    ∃ f : M → Space3, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (X z) ∧ f (X z) = z ∧
      (∀ᶠ x in 𝓝 (X z), X (f x) = x) ∧ (∀ᶠ w in 𝓝 z, f (X w) = w) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) f (X z) := by
  obtain ⟨A, hA, -⟩ := id hz
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ X z :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hX y)
      ((funext hA : (A : TangentSpace (𝓡 3) z → TangentSpace (𝓡 3) (X z)) = _) ▸ A.bijective)
  refine ⟨hd.localInverse, hd.localInverse_contMDiffAt,
    hd.localInverse_left_inv hd.localInverse_mem_target, hd.localInverse_eventuallyEq_right,
    hd.localInverse_eventuallyEq_left, Manifold.Orientation.PreservesAt.of_comp_right hz ?_
      (hd.localInverse_contMDiffAt.mdifferentiableAt (by simp))
      (hd.contMDiffAt.mdifferentiableAt (by simp))⟩
  exact (Manifold.Orientation.preservesAt_id _ z).congr_of_eventuallyEq
    hd.localInverse_eventuallyEq_left.symm

/-- A form with a given pull-back is locally a pull-back of it. -/
theorem eventually_eq_pullback (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X) {f : M → Space3}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (X z)) (hfz : f (X z) = z)
    (hXf : ∀ᶠ x in 𝓝 (X z), X (f x) = x)
    (h : ∀ᶠ w in 𝓝 z, ∀ v : Space3, α (X w) (fun _ => mfderiv (𝓡 3) (𝓡 3) X w v) = a w fun _ => v) :
    ∀ᶠ x in 𝓝 (X z), α x = pullback (𝓡 3) (𝓡 3) (N := Space3) f a x := by
  rw [← hfz] at h
  filter_upwards [hf.continuousAt.eventually h, hXf.eventually_nhds,
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))] with x h1 h2 h3
  refine ContinuousAlternatingMap.ext fun v => Eq.trans ?_
    (Manifold.pullback_apply (I := 𝓡 3) (I' := 𝓡 3) (N := Space3) f a x v).symm
  have h4 : mfderiv (𝓡 3) (𝓡 3) (X ∘ f) x = ContinuousLinearMap.id ℝ Space3 :=
    (show X ∘ f =ᶠ[𝓝 x] id from h2).mfderiv_eq.trans mfderiv_id
  rw [mfderiv_comp x ((hX _).mdifferentiableAt (by simp)) (h3.mdifferentiableAt one_ne_zero)] at h4
  have h5 := h1 (mfderiv (𝓡 3) (𝓡 3) f x (v 0))
  rw [show (fun i => mfderiv (𝓡 3) (𝓡 3) f x (v i)) = fun _ => mfderiv (𝓡 3) (𝓡 3) f x (v 0) from
    funext fun i => by rw [Subsingleton.elim i 0]]
  refine Eq.trans ?_ h5
  have h6 : mfderiv (𝓡 3) (𝓡 3) X (f x) (mfderiv (𝓡 3) (𝓡 3) f x (v 0)) = v 0 :=
    DFunLike.congr_fun h4 (v 0)
  rw [h6]
  have h7 : ∀ y, y = x → α x v = α y fun _ => (v 0 : Space3) := by
    rintro y rfl
    exact congrArg (α y) (funext fun i => by rw [Subsingleton.elim i 0])
  exact h7 _ h2.self_of_nhds

section

variable (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
  (hz : (Manifold.Orientation.euclidean 3).PreservesAt o X z)
  (ha : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K a U)
  (h : ∀ᶠ w in 𝓝 z, ∀ v : Space3, α (X w) (fun _ => mfderiv (𝓡 3) (𝓡 3) X w v) = a w fun _ => v)

include hX hz ha h

/-- A form is Lipschitz where its pull-back is so. -/
theorem isLipschitzAt_of_preservesAt : IsLipschitzAt α (X z) := by
  obtain ⟨f, hf, hfz, hXf, -, -⟩ := exists_localInverse hX hz
  exact IsLipschitzAt.of_pullback (N := Space3) hf (hfz.symm ▸ isLipschitzAt_space3_iff.2 ha)
    (eventually_eq_pullback hX hf hfz hXf h)

/-- The contact volume of a form is non-negative where that of its pull-back is so. -/
theorem hasNonnegVolumeAt_of_preservesAt
    (hv : HasNonnegVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) a z) :
    HasNonnegVolumeAt o α (X z) := by
  obtain ⟨f, hf, hfz, hXf, -, ho⟩ := exists_localInverse hX hz
  exact HasNonnegVolumeAt.of_pullback (N := Space3) hf ho
    (hfz.symm ▸ isLipschitzAt_space3_iff.2 ha) (hfz.symm ▸ hv)
    (eventually_eq_pullback hX hf hfz hXf h)

/-- The contact volume of a form is positive where that of its pull-back is so. -/
theorem hasPositiveVolumeAt_of_preservesAt
    (hv : HasPositiveVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) a z) :
    HasPositiveVolumeAt o α (X z) := by
  obtain ⟨f, hf, hfz, hXf, -, ho⟩ := exists_localInverse hX hz
  exact HasPositiveVolumeAt.of_pullback (N := Space3) hf ho
    (hfz.symm ▸ isLipschitzAt_space3_iff.2 ha) (hfz.symm ▸ hv)
    (eventually_eq_pullback hX hf hfz hXf h)

end

/-- The pull-back of a one-form on a manifold to space. -/
def pullbackForm (X : Space3 → M) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓡 3) (𝓡 3) (M := Space3) X α

/-- The pull-back of a Lipschitz form is Lipschitz. -/
theorem exists_lipschitzOnWith_pullbackForm (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hα : ∀ x, IsLipschitzAt α x) (z : Space3) :
    ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K (pullbackForm X α) U :=
  isLipschitzAt_space3_iff.1
    (IsLipschitzAt.of_pullback (M := Space3) (hX z) (hα _) (.of_forall fun _ => rfl))

/-- An open map: the image of a neighbourhood of a point where the map preserves the orientation. -/
theorem image_mem_nhds_of_preservesAt (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hz : (Manifold.Orientation.euclidean 3).PreservesAt o X z) {U : Set Space3} (hU : U ∈ 𝓝 z) :
    X '' U ∈ 𝓝 (X z) := by
  obtain ⟨f, hf, hfz, hXf, -, -⟩ := exists_localInverse hX hz
  filter_upwards [hf.continuousAt.eventually (hfz.symm ▸ hU), hXf] with x h1 h2 using ⟨f x, h1, h2⟩

end FurtherProofs.TautFoliation

/-
Splittings carried along by a diffeomorphism.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Ordered
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HandleCalculus.GoodSide.Surgery
import Canon.Manifold.Orientation

/-!
# Splittings carried along by a diffeomorphism

A diffeomorphism carries fields to fields, flows to flows, cuts to cuts and splittings of Morse
functions to such. Where it is the identity nothing changes.

## Main definitions and results

* `FurtherTheory.FloerNaturality.pushField`: the image of a field;
* `FurtherTheory.FloerNaturality.isSplitting_pushField`: the image of a splitting.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {f k : M → ℝ} {X : M → E3} {φ : ℝ → M → M}

/-- The image of a field under a diffeomorphism. -/
def pushField (X : M → E3) (y : M) : E3 := differential (𝓡 3) (𝓡 3) e (e.symm y) (X (e.symm y))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a field at the image of a point. -/
theorem pushField_apply (x : M) : pushField e X (e x) = differential (𝓡 3) (𝓡 3) e x (X x) := by
  rw [pushField, e.symm_apply_apply]

/-- The image of a smooth field is smooth. -/
theorem contMDiff_pushField
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, pushField e X x⟩ : TangentBundle (𝓡 3) M) := by
  have h := ((e.contMDiff (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)).comp
    (hX.comp e.symm.contMDiff)
  refine h.congr fun y => ?_
  have key : ∀ {y z : M} (v : E3), y = z →
      (⟨y, v⟩ : TangentBundle (𝓡 3) M) = (⟨z, v⟩ : TangentBundle (𝓡 3) M) := by
    rintro y _ v rfl
    rfl
  exact key (pushField e X y) (e.apply_symm_apply y).symm

/-- The image of a flow is the flow of the image of its field. -/
theorem isFlowOf_pushField (hφ : IsFlowOf φ X) :
    IsFlowOf (fun t x => e (φ t (e.symm x))) (pushField e X) where
  contMDiff := e.contMDiff.comp (hφ.contMDiff.comp
    (contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd)))
  map_zero x := by simp [hφ.map_zero]
  map_add s t x := by simp [hφ.map_add]
  isIntegralCurve x t := by
    have h1 := hφ.isIntegralCurve (e.symm x) t
    have h2 := ((e.contMDiff (n := ∞)).mdifferentiableAt (by simp)
      (x := φ t (e.symm x))).hasMFDerivAt.comp t h1
    refine h2.congr_mfderiv (ContinuousLinearMap.ext fun (s : ℝ) => ?_)
    show mfderiv (𝓡 3) (𝓡 3) e (φ t (e.symm x)) (s • X (φ t (e.symm x))) =
      s • pushField e X (e (φ t (e.symm x)))
    rw [pushField_apply]
    exact map_smul _ s _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a function at the field is carried along. -/
theorem differential_comp_symm_pushField (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) (pushField e X (e x)) =
      differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) :=
    (hf.comp e.symm.contMDiff).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) e x := e.contMDiff.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp x h1 h2
  rw [show (f ∘ e.symm) ∘ e = f from funext fun y => by simp] at h3
  rw [pushField_apply]
  exact (DFunLike.congr_fun h3 (X x)).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- Critical points are carried along. -/
theorem isCriticalPoint_comp_symm_iff (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    IsCriticalPoint (𝓡 3) (f ∘ e.symm) (e x) ↔ IsCriticalPoint (𝓡 3) f x := by
  rw [MorseTransfer.isCriticalPoint_comp_iff (e.symm.isLocalDiffeomorph _)
    (hf.mdifferentiableAt (by simp)), e.symm_apply_apply]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Low critical points are carried along. -/
theorem isLowCritical_comp_symm_iff (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    IsLowCritical (f ∘ e.symm) (e x) ↔ IsLowCritical f x := by
  rw [isLowCritical_comp_iff' (e.symm.isLocalDiffeomorph _) hf, e.symm_apply_apply]

/-- The image of a Morse function is one. -/
theorem isMorseFunction_comp_symm (hf : IsMorseFunction (𝓡 3) f) :
    IsMorseFunction (𝓡 3) (f ∘ e.symm) :=
  ⟨hf.1.comp e.symm.contMDiff, fun x hx => (hf.2 _ (by
    obtain ⟨y, rfl⟩ : ∃ y, e y = x := e.surjective x
    rwa [e.symm_apply_apply, ← isCriticalPoint_comp_symm_iff e hf.1])).comp_isLocalDiffeomorphAt
      (e.symm.isLocalDiffeomorph x)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a cut is a cut. -/
theorem isFlowCut_pushField (hk : IsFlowCut X k) : IsFlowCut (pushField e X) (k ∘ e.symm) where
  contMDiff := hk.contMDiff.comp e.symm.contMDiff
  pos y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
    rw [differential_comp_symm_pushField e hk.contMDiff]
    exact hk.pos x (by simpa using hy)

/-- **The image of a splitting is a splitting.** -/
theorem isSplitting_pushField (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : IsSplitting f X k) :
    IsSplitting (f ∘ e.symm) (pushField e X) (k ∘ e.symm) where
  pseudoGradient :=
    { contMDiff_field := contMDiff_pushField e hs.pseudoGradient.contMDiff_field
      eq_zero := fun y hy => by
        obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
        rw [pushField_apply, hs.pseudoGradient.eq_zero x ((isCriticalPoint_comp_symm_iff e hf x).1 hy)]
        exact map_zero _
      pos := fun y hy => by
        obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
        rw [differential_comp_symm_pushField e hf]
        exact hs.pseudoGradient.pos x fun h => hy ((isCriticalPoint_comp_symm_iff e hf x).2 h) }
  cut := isFlowCut_pushField e hs.cut
  neg_iff y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
    rw [isLowCritical_comp_symm_iff e hf, comp_apply, e.symm_apply_apply]
    exact hs.neg_iff x ((isCriticalPoint_comp_symm_iff e hf x).1 hy)

/-- The image of an ordered function is ordered. -/
theorem IsOrdered.pushField (h : IsOrdered f X) : IsOrdered (f ∘ e.symm) (pushField e X) :=
  ⟨isMorseFunction_comp_symm e h.morse, isSplitting_pushField e h.morse.1 h.splitting⟩

variable {e}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where a diffeomorphism is the identity it does not change a function or a field. -/
theorem eventuallyEq_of_eventually_eq {x : M} (h : ∀ᶠ y in 𝓝 x, e y = y) (f : M → ℝ) (X : M → E3) :
    f ∘ e.symm =ᶠ[𝓝 x] f ∧ pushField e X =ᶠ[𝓝 x] X := by
  have h1 : ∀ᶠ y in 𝓝 x, e.symm y = y := h.mono fun y hy =>
    (congrArg e.symm hy).symm.trans (e.symm_apply_apply y)
  refine ⟨h1.mono fun y hy => by simp [hy], ?_⟩
  filter_upwards [h.eventually_nhds, h1] with y hy hy1
  have h2 : mfderiv (𝓡 3) (𝓡 3) e y = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) y) :=
    (Filter.EventuallyEq.mfderiv_eq (f₁ := e) (f := id) hy).trans mfderiv_id
  show differential (𝓡 3) (𝓡 3) e (e.symm y) (X (e.symm y)) = X y
  rw [hy1]
  exact DFunLike.congr_fun h2 (X y)

end FurtherTheory.FloerNaturality

end

/-
Parallel fields of frames which an action of the circle preserves.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.InvariantFrame

/-!
# The velocity of an action of the circle as a parallel field

Let an action of the circle preserve a frame whose first field is a multiple of the velocity, and
let the angle not change along the other fields.  Then the first field is parallel, and the action
is a motion along it.

## Main results

* `FurtherProofs.PropertyP.IsCircleAction.mlieBracket_motionVelocity`: invariant fields commute
  with the velocity.
* `FurtherProofs.PropertyP.IsCircleAction.isParallelField`: the first field is parallel.
* `FurtherProofs.PropertyP.IsCircleAction.isCircleMotion`: the motion.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {G : Type*} [Group G] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

namespace IsCircleAction

variable {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ} (h : IsCircleAction I g Θ ζ)
include h

/-- Fields which the motion preserves commute with its velocity. -/
theorem mlieBracket_motionVelocity {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hΘ : ∀ s x, mfderiv I I (Θ s) x (v x) = v (Θ s x)) (x : M) :
    VectorField.mlieBracket I (motionVelocity I Θ) v x = 0 := by
  have h0 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ fun s : ℝ => (⟨s, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ fun s : ℝ => (⟨s, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h2 : ContMDiff I I.tangent ∞ fun x : M => (⟨x, 0⟩ : TangentBundle I M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))
  let X : Fin 2 → (z : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) z :=
    ![fun z => ((1 : ℝ), (0 : E)), fun z => ((0 : ℝ), (v z.2 : E))]
  have hX : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun z => (⟨z, X i z⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) := Fin.forall_fin_two.2
    ⟨contMDiff_equivTangentBundleProd_symm.comp ((h0.comp contMDiff_fst).prodMk
      (h2.comp contMDiff_snd)), contMDiff_equivTangentBundleProd_symm.comp
        ((h1.comp contMDiff_fst).prodMk (hv.comp contMDiff_snd))⟩
  have h3 := InstantonKnot.mfderiv_mlieBracket_of_eventually (x := ((0 : ℝ), x))
    (π := (Prod.fst : ℝ × M → ℝ)) (Y := ![fun _ => (1 : ℝ), fun _ => (0 : ℝ)]) contMDiffAt_fst
    (fun i => (hX i).contMDiffAt) (Fin.forall_fin_two.2 ⟨h0.contMDiffAt, h1.contMDiffAt⟩)
    (Fin.forall_fin_two.2 ⟨.of_forall fun z => by rw [mfderiv_fst]; rfl,
      .of_forall fun z => by rw [mfderiv_fst]; rfl⟩) 0 1
  have h4 := InstantonKnot.mfderiv_mlieBracket_of_eventually (x := ((0 : ℝ), x))
    (π := (Prod.snd : ℝ × M → M)) (Y := ![fun _ => (0 : E), v]) contMDiffAt_snd
    (fun i => (hX i).contMDiffAt) (Fin.forall_fin_two.2 ⟨h2.contMDiffAt, hv.contMDiffAt⟩)
    (Fin.forall_fin_two.2 ⟨.of_forall fun z => by rw [mfderiv_snd]; rfl,
      .of_forall fun z => by rw [mfderiv_snd]; rfl⟩) 0 1
  have h5 := InstantonKnot.mfderiv_mlieBracket_of_eventually (x := ((0 : ℝ), x))
    (π := fun z : ℝ × M => Θ z.1 z.2) (Y := ![motionVelocity I Θ, v])
    (h.contMDiff.contMDiffAt.of_le ENat.LEInfty.out)
    (fun i => (hX i).contMDiffAt)
    (Fin.forall_fin_two.2 ⟨h.contMDiff_motionVelocity.contMDiffAt, hv.contMDiffAt⟩)
    (Fin.forall_fin_two.2 ⟨.of_forall fun z => ?_, .of_forall fun z => ?_⟩) 0 1
  · have h6 : VectorField.mlieBracket (𝓘(ℝ, ℝ).prod I) (X 0) (X 1) ((0 : ℝ), x) = 0 := by
      rw [mfderiv_fst] at h3
      rw [mfderiv_snd] at h4
      refine Prod.ext (h3.trans ?_) (h4.trans ?_)
      · exact congrFun VectorField.mlieBracket_zero_right _
      · exact congrFun VectorField.mlieBracket_zero_left _
    rw [h6, map_zero, h.zero] at h5
    exact h5.symm
  · refine (mfderiv_prod_eq_add_apply (h.contMDiff.mdifferentiableAt (by simp))).trans ?_
    exact (congrArg (_ + ·) (map_zero _)).trans ((add_zero _).trans (h.mfderiv_orbit z.1 z.2))
  · refine (mfderiv_prod_eq_add_apply (h.contMDiff.mdifferentiableAt (by simp))).trans ?_
    exact (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans (hΘ z.1 z.2))

variable {f : Fin 4 → (x : M) → TangentSpace I x} (hf : IsLocalFrameOn I E ∞ f univ)
  (hΘ : ∀ s i x, mfderiv I I (Θ s) x (f i x) = f i (Θ s x)) {c : ℝ} (hc : c ≠ 0)
  (h0 : ∀ x, f 0 x = c • motionVelocity I Θ x)
include hΘ hc h0

/-- **The velocity is a parallel field** if the motion preserves the frame and the angle does not
change along the other fields. -/
theorem isParallelField (hζ : ∀ (i : Fin 3) x, frameDeriv f i.succ ζ x = 0) :
    IsParallelField hf 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h1 : ∀ i j x, structureFunction hf 0 i j x = 0 := fun i j x => by
    have h1 := VectorField.mlieBracket_const_smul_left (I := I) (c := c) (W := f i)
      (h.contMDiff_motionVelocity.mdifferentiable (by simp) x)
    rw [h.mlieBracket_motionVelocity (contMDiffOn_univ.1 (hf.contMDiffOn i)) (fun s => hΘ s i),
      smul_zero] at h1
    rw [structureFunction, show f 0 = c • motionVelocity I Θ from funext h0, h1, map_zero]
  refine ⟨h1, fun i j x => ?_⟩
  have h2 : frameDeriv f 0 ζ x ≠ 0 := by
    have h2 : frameDeriv f 0 ζ x = c • ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ) := by
      rw [frameDeriv, h0]
      exact (map_smul _ _ _).trans (congrArg _ (h.mfderiv_angle_motionVelocity x))
    have h3 : ζ x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_angle])
    simp [h2, h3, hc, Real.pi_ne_zero]
  induction i using Fin.cases with
  | zero => exact h1 _ _ _
  | succ i =>
  induction j using Fin.cases with
  | zero => rw [structureFunction_neg, h1, neg_zero]
  | succ j =>
  have h3 := frameDeriv_frameDeriv_sub hf i.succ j.succ h.contMDiff_angle x
  have h4 : ∀ i : Fin 3, frameDeriv f i.succ ζ = fun _ => 0 := fun i => funext (hζ i)
  simp only [h4, frameDeriv_fun_const, sub_self, Fin.sum_univ_succ (n := 3), smul_zero,
    Finset.sum_const_zero, add_zero] at h3
  exact (smul_eq_zero.1 h3.symm).resolve_right h2

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M]

/-- **The action is a motion** along the first field of the frame. -/
theorem isCircleMotion : IsCircleMotion I f univ 0 c⁻¹ g Θ where
  contMDiffOn := h.contMDiff.contMDiffOn
  mem _ _ _ := mem_univ _
  zero x _ := h.zero x
  one x _ := h.one x
  smul k s x _ := h.smul k s x
  mfderiv_eq s x _ := by rw [h.mfderiv_orbit, h0, inv_smul_smul₀ hc]
  measurePreserving s := by
    rw [Measure.restrict_univ]
    exact measurePreserving_of_diffeomorph (F := ⟨⟨Θ s, Θ (-s), h.neg_apply s, h.apply_neg s⟩,
      h.contMDiff_apply s, h.contMDiff_apply (-s)⟩) fun x i => hΘ s i x

end IsCircleAction

end FurtherProofs.PropertyP

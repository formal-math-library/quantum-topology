/-
The radial field of a tube about a link.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FamilyVelocity
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.CoreGeneralPosition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The radial field of a tube

A tube about a link has a smooth field on the whole manifold that in the closed tube points to the
core and has the length of the disc coordinate.

## Main results

* `FurtherProofs.ContactClass.exists_radialField`: the field.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The radial curves of a tube and their velocities. -/
theorem hasMFDerivAt_radialCurve (T : Knot.Tube L) (i : Fin n) (t : ℝ) (w : ℂ) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => T i (t, Real.exp (-s) * w)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, Real.exp (-s) * w)
          ((0 : ℝ), -(Real.exp (-s) * w)))) := by
  have h1 : HasDerivAt (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ) * w) (-(Real.exp (-s) * w)) s :=
    (((hasDerivAt_id s).neg.exp.ofReal_comp).mul_const w).congr_deriv (by simp)
  have h3 := HasMFDerivAt.comp (g := T i) s
    ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
    ((hasDerivAt_const s t).prodMk h1).hasFDerivAt.hasMFDerivAt
  refine h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, Real.exp (-s) * w)) (one_smul ℝ _)).trans
    (one_smul ℝ _).symm

/-- **The radial field.** -/
theorem exists_radialField [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]
    (T : Knot.Tube L) : ∃ W : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        W (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), -p.2) := by
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {u | ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → T i p = x →
      u = (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), -p.2))})
    (fun x u hu v hv a b _ _ hab i p hp hx => by
      rw [hu i p hp hx, hv i p hp hx]
      exact Convex.combo_self hab _) fun x₀ => ?_).elim fun W hW =>
    ⟨fun x => W x, W.contMDiff, fun i p hp => hW _ i p hp rfl⟩
  by_cases hx₀ : x₀ ∈ T.closedTube
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx₀
    obtain ⟨U, hU, hxU, g, hg, hgi⟩ : ∃ U : Set M, IsOpen U ∧ T i p ∈ U ∧ ∃ g : M → ℝ × ℂ,
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ g U ∧ ∀ y ∈ U, T i (g y) = y :=
      have hT := T.isLocalDiffeomorphAt_self' i p
      ⟨hT.localInverse.source, hT.localInverse.open_source, hT.localInverse_mem_source,
        hT.localInverse, hT.localInverse_contMDiffOn, fun y hy => hT.localInverse_right_inv hy⟩
    refine ⟨U, hU.mem_nhds hxU, fun y => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => T i ((g y).1, Real.exp (-s) * (g y).2)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
      fun y hy => ?_, fun y hy k q hq hqy => ?_⟩
    · refine (contMDiffAt_velocity (G := fun (s : ℝ) (y : M) =>
        T i ((g y).1, Real.exp (-s) * (g y).2)) ?_ ?_).contMDiffWithinAt
      · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (ℝ × ℂ)) ∞
            (fun p : ℝ × M => (p.1, g p.2)) (0, y) :=
          contMDiffAt_fst.prodMk_space
            ((hg.contMDiffAt (hU.mem_nhds hy)).comp (0, y) contMDiffAt_snd)
        have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => (p.2.1, (Real.exp (-p.1) : ℂ) * p.2.2) :=
          (contDiff_fst.comp contDiff_snd).prodMk ((Complex.ofRealCLM.contDiff.comp
            contDiff_fst.neg.exp).mul (contDiff_snd.comp contDiff_snd))
        exact ((T.contMDiff_self i).comp h2.contMDiff).contMDiffAt.comp (0, y) h1
      · filter_upwards [hU.mem_nhds hy] with z hz
        simpa using hgi z hz
    · obtain ⟨rfl, h1, m, hm⟩ := T.injective ((hgi y hy).trans hqy.symm)
      have key : ∀ z : ℂ, z = q.2 → (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (q.1, z) ((0 : ℝ), -z)) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q ((0 : ℝ), -q.2) := by
        rintro _ rfl
        rfl
      refine Eq.trans ?_ (key (Real.exp (-(0 : ℝ)) * q.2) (by simp))
      have h2 := (hasMFDerivAt_radialCurve T i q.1 q.2 0).mfderiv
      rw [← show (fun s : ℝ => T i ((g y).1, Real.exp (-s) * (g y).2)) =
        fun s : ℝ => T i (q.1, Real.exp (-s) * q.2) from
          funext fun s => T.apply_eq_iff.2 ⟨rfl, by rw [h1], m, hm⟩] at h2
      exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h2).trans (one_smul ℝ _)
  · refine ⟨T.closedTubeᶜ, T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx₀, fun _ => 0,
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)).contMDiffOn,
      fun y hy i p hp hpy => (hy ?_).elim⟩
    exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by simpa using hp⟩, hpy⟩

end FurtherProofs.ContactClass

/-
Smooth arcs across the disc are the official links with one arc in the disc.
-/
import Canon.Lemmas.Links2.Proofs.PlaneCurves.Drawing
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs

/-!
# Smooth arcs across the disc

`Canon.PlaneCurves.IsSmoothDiscArc u` says that `u` is on `[0, 1]` a smooth embedded arc across the
closed unit disc that meets the circle in its ends only, at an angle, and is smooth beyond them.
The official notion is a link with one arc and no circle in the closed disc,
`Clasper.Link (𝓡∂ 2) (Manifold.ClosedBall 2) P 0`.

## Main results

* `Published2.Links.PlaneCurves.isSmoothDiscArc_iff`: the two notions agree.
* `Published2.Links.PlaneCurves.exists_isSmoothDiscArc`: every link with one arc comes from an arc.
-/

open Set Function Clasper Complex
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PlaneCurves

open Canon.PlaneCurves Manifold

/-- The closed unit disc of the Euclidean plane as the one of the complex plane. -/
def disc (x : ClosedBall 2) : ℂ :=
  orthonormalBasisOneI.repr.symm x.val

/-- The norm is the same in both planes. -/
theorem norm_disc (x : ClosedBall 2) : ‖disc x‖ = ‖x.val‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The closed disc is the region of the plane where `1 - |z|²` is not negative. -/
theorem isDrawing_disc : IsDrawing (𝓡∂ 2) disc (fun z => 1 - normSq z) where
  contMDiff := orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp ClosedBall.contMDiff_val
  injective _ _ h := ClosedBall.ext (orthonormalBasisOneI.repr.symm.injective h)
  injective_mfderiv x := by
    have e := mfderiv_comp x
      (orthonormalBasisOneI.repr.symm.differentiable x.val).mdifferentiableAt
      ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, LinearIsometryEquiv.fderiv] at e
    rw [show disc = orthonormalBasisOneI.repr.symm ∘ ClosedBall.val from rfl, e]
    exact orthonormalBasisOneI.repr.symm.injective.comp (ClosedBall.injective_mfderiv_val x)
  contMDiff_of_comp {E' _ _ H' _ I' X _ _ f} h := by
    have h' := ClosedBall.contMDiff_mk (m := ⊤)
      (orthonormalBasisOneI.repr.contDiff.contMDiff.comp h)
      fun x => by simpa [norm_disc] using (f x).norm_val_le
    convert h' using 1
    exact funext fun x => ClosedBall.ext (orthonormalBasisOneI.repr.apply_symm_apply _).symm
  range_eq := by
    ext z
    rw [mem_ofPred_eq, sub_nonneg, normSq_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg z)]
    refine ⟨?_, fun hz => ⟨ClosedBall.mk (orthonormalBasisOneI.repr z) (by simpa using hz),
      orthonormalBasisOneI.repr.symm_apply_apply z⟩⟩
    rintro ⟨x, rfl⟩
    exact (norm_disc x).trans_le x.norm_val_le
  mem_boundary_iff x := by
    rw [ClosedBall.boundary_eq, mem_ofPred_eq, sub_eq_zero, normSq_eq_norm_sq, norm_disc, eq_comm,
      ← sq_eq_sq₀ zero_le_one (norm_nonneg _), one_pow, eq_comm]
  contDiff := contDiff_const.sub
    ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff))
  exists_curve z w hz hw := by
    have hz' : z.re * z.re + z.im * z.im = 1 := (sub_eq_zero.1 hz).symm
    have hw' : z.re * w.re + z.im * w.im = 0 := by
      have h := (((reCLM.hasFDerivAt (x := z)).mul reCLM.hasFDerivAt).add
        (imCLM.hasFDerivAt.mul imCLM.hasFDerivAt)).const_sub 1
      have e := (congrArg (fun A : ℂ →L[ℝ] ℝ => A w) h.fderiv).symm.trans hw
      simp at e
      linarith
    set l : ℝ := z.re * w.im - z.im * w.re
    refine ⟨fun s => exp ((l * s : ℝ) * I) * z,
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp.mul
        contDiff_const, by simp, ?_, fun s => ?_⟩
    · have h := ((((hasDerivAt_id (0 : ℝ)).const_mul l).ofReal_comp.mul_const I).cexp.mul_const z)
      refine h.deriv.trans (Complex.ext ?_ ?_)
      · simp [l]
        linear_combination w.re * hz' - z.re * hw'
      · simp [l]
        linear_combination w.im * hz' - z.im * hw'
    · rw [map_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I, one_pow, one_mul]
      exact hz

/-- **Smooth arcs across the disc are the official links with one arc**: a curve is a smooth arc
across the disc exactly when it is smooth beyond the ends of `[0, 1]` and is there the arc of a link
with one arc and no circle in the closed disc. -/
theorem isSmoothDiscArc_iff {u : ℝ → ℂ} : IsSmoothDiscArc u ↔
    (∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ u U) ∧
      ∃ (P : Fin 1 × Bool → ClosedBall 2) (γ : Link (𝓡∂ 2) (ClosedBall 2) P 0),
        ∀ t, disc (γ.arc 0 t) = u t := by
  have hρ : ∀ {z : ℂ}, 1 - normSq z = 0 ↔ ‖z‖ = 1 := fun {z} => by
    rw [sub_eq_zero, eq_comm, normSq_eq_norm_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
  have hρ' : ∀ {z : ℂ}, 0 < 1 - normSq z ↔ ‖z‖ < 1 := fun {z} => by
    rw [sub_pos, normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg z)]
  have hsub : ∀ t, deriv (fun s => 1 - normSq (u s)) t = -deriv (fun s => normSq (u s)) t :=
    fun t => deriv_const_sub 1
  have key : ∀ hu : ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ u U, _ := fun hu =>
    isDrawing_disc.exists_link_iff (u := fun _ : Fin 1 => u) fun _ => hu
  simp only [Fin.forall_fin_one, hρ, hρ', hsub, neg_ne_zero, true_and] at key
  constructor
  · intro h
    refine ⟨h.smooth, (key h.smooth).2 ⟨h.deriv_ne, fun s hs t ht e => h.injOn hs ht e,
      fun t ht => mem_ball_zero_iff.1 (h.mapsTo ht), fun t ht => ⟨?_, h.transverse t ht⟩⟩⟩
    rcases ht with rfl | rfl
    exacts [h.norm_zero, h.norm_one]
  · rintro ⟨hu, hγ⟩
    obtain ⟨hd, hinj, hpos, hend⟩ := (key hu).1 hγ
    obtain ⟨U, hU, hsub, hs⟩ := hu
    exact { continuousOn := hs.continuousOn.mono hsub
            injOn := fun s hs t ht e => hinj s hs t ht e
            norm_zero := (hend 0 (Or.inl rfl)).1
            norm_one := (hend 1 (Or.inr rfl)).1
            mapsTo := fun t ht => mem_ball_zero_iff.2 (hpos t ht)
            smooth := ⟨U, hU, hsub, hs⟩
            deriv_ne := hd
            transverse := fun t ht => (hend t ht).2 }

/-- Every link with one arc and no circle in the closed disc comes from a smooth arc. -/
theorem exists_isSmoothDiscArc {P : Fin 1 × Bool → ClosedBall 2}
    (γ : Link (𝓡∂ 2) (ClosedBall 2) P 0) :
    ∃ u : ℝ → ℂ, IsSmoothDiscArc u ∧ ∀ t, disc (γ.arc 0 t) = u t := by
  obtain ⟨u, hu, hγ⟩ := isDrawing_disc.exists_contDiff γ 0
  exact ⟨u, isSmoothDiscArc_iff.2 ⟨⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩, P, γ, hγ⟩, hγ⟩

end Published2.Links.PlaneCurves

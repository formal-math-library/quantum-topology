/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.FrameSimplices
import Canon.Lemmas.KTheory.Transgression.UniversalTorsor
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Lift
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.LineBundles
import Canon.FurtherNotions.BorelFrames

/-!
# The frames of a twisting over the Borel construction are a bundle of frames

## Main results

* `Supplements.isFrameAction_borelAct`: the unitary operators act on the frames.
* `Supplements.isFrameBundle_borelProjection`: the frames are a bundle of frames.
-/

open KTheory TopGSpace

noncomputable section

namespace Supplements

variable {G X H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- **Simplices lift** to the frames of a twisting. -/
theorem exists_frames (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ f : C(stdSimplex ℝ (Fin (n + 1)), P), ∀ z, τ.proj (f z) = σ z := by
  classical
  have hs : Function.Surjective τ.proj := fun x => by
    obtain ⟨U, -, hx, φ, hφ, -⟩ := τ.exists_trivialization x
    exact ⟨φ.symm (⟨x, hx⟩, ⟨id, 1, fun T => by simp⟩), by rw [← hφ, φ.apply_symm_apply]⟩
  obtain ⟨f, hf⟩ := exists_comp_simplex_eq (p := ⟨τ.proj, τ.continuous_proj⟩) hs (fun x => by
    obtain ⟨U, hU, hx, φ, hφ, -⟩ := τ.exists_trivialization x
    let T := fun q b => if h : τ.proj q ∈ U ∧ b ∈ U then
      (φ.symm (⟨b, h.2⟩, (φ ⟨q, h.1⟩).2)).1 else q
    have hT : ∀ q b (h : τ.proj q ∈ U ∧ b ∈ U),
      T q b = (φ.symm (⟨b, h.2⟩, (φ ⟨q, h.1⟩).2)).1 := fun q b h => dif_pos h
    refine ⟨U, hU, hx, T, ?_, fun q b hq hb => ?_, fun q hq => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact Continuous.congr (f := fun z : {z : P × X // τ.proj z.1 ∈ U ∧ z.2 ∈ U} =>
        (φ.symm (⟨z.1.2, z.2.2⟩, (φ ⟨z.1.1, z.2.1⟩).2)).1) (by fun_prop) fun z => (hT _ _ z.2).symm
    · refine (congrArg τ.proj (hT q b ⟨hq, hb⟩)).trans ?_
      rw [← hφ, φ.apply_symm_apply]
    · have e : φ ⟨q, hq⟩ = (⟨τ.proj q, hq⟩, (φ ⟨q, hq⟩).2) := Prod.ext (Subtype.ext (hφ _)) rfl
      exact (hT _ _ ⟨hq, hq⟩).trans (congrArg Subtype.val ((φ.symm_apply_eq).2 e.symm))) n σ
  exact ⟨f, fun z => congrArg (fun g => g z) hf⟩

variable (EG : TopGSpace G) [IsTopologicalGroup G]

/-- The unitary operators act on the frames, the scalars trivially. -/
theorem isFrameAction_borelAct : IsFrameAction (borelAct τ EG) where
  act_one x := by
    induction x using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (τ.act_one p.2))
  act_mul x u v := by
    induction x using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (τ.act_mul p.2 u.out v.out))
  act_phase x θ := by
    induction x using Quot.ind with
    | mk p =>
      have h := τ.act_phase_mul p.2 θ 1
      rw [mul_one] at h
      exact congrArg (Quot.mk _) (Prod.ext rfl (h.trans (τ.act_one p.2)))

attribute [local instance] pointAction continuousSMul_point

variable {EG}

/-- **The frames of a twisting over the Borel construction are a bundle of frames.** -/
theorem isFrameBundle_borelProjection (hEG : IsUniversalFree G EG) :
    IsFrameBundle (borelProjection τ EG) (borelAct τ EG) := by
  let A := gSpace G P τ.continuous_smul
  let B := gSpace G X continuous_smul
  have hA := isSimplexTorsor_borelBase hEG A
  have hB := isSimplexTorsor_borelBase hEG B
  refine { isFrameAction_borelAct τ EG with
    proj_act := fun x u => ?_
    exists_scalar := fun {x u} hu => ?_
    exists_lift := fun n y => ?_
    exists_act := fun {n x y} hxy => ?_ }
  · induction x using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (τ.proj_act p.2 u.out))
  · induction x using Quot.ind with
    | mk p =>
      obtain ⟨d, hd⟩ := hA.exists_difference
      have e := hd ⟨((p.1, τ.act p.2 u.out), p), hu⟩
      have e₁ := (isSimplexTorsor_orbitProjection hEG).free _ _ (congrArg Prod.fst e)
      rw [e₁, one_smul] at e
      obtain ⟨θ, hθ⟩ := τ.exists_phase_of_act_eq ((congrArg Prod.snd e).trans (τ.act_one p.2).symm)
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact ⟨r, hθ.trans (mul_one _)⟩
  · obtain ⟨z, hz⟩ := hB.exists_lift n y
    obtain ⟨f, hf⟩ := exists_frames τ n (ContinuousMap.snd.comp z)
    refine ⟨(borelBase EG A).comp ((ContinuousMap.fst.comp z).prodMk f), ?_⟩
    rw [← hz]
    exact ContinuousMap.ext fun t => congrArg (Quot.mk _) (Prod.ext rfl (hf t))
  · obtain ⟨x', hx⟩ := hA.exists_lift n x
    obtain ⟨y', hy⟩ := hA.exists_lift n y
    let π : C(EG.obj.V × P, EG.obj.V × X) := .prodMap (.id _) ⟨τ.proj, τ.continuous_proj⟩
    obtain ⟨g, hg⟩ := hB.exists_smul_eq (π.comp x') (π.comp y') (by
      subst hx hy
      exact hxy)
    have hW := FurtherProofs.PushForward.hasTrivialLineBundles_of_convex
      (convex_stdSimplex ℝ (Fin (n + 1))) (isCompact_stdSimplex ℝ (Fin (n + 1)))
    obtain ⟨θ, hθ, hθx⟩ := τ.exists_unitaryLift hW (f := fun t => (y' t).2)
      (g := fun t => g t • (x' t).2) (continuous_snd.comp y'.continuous)
      (τ.continuous_smul.comp (g.continuous.prodMk (continuous_snd.comp x'.continuous))) fun t =>
        ((τ.proj_smul _ _).trans (congrArg Prod.snd (hg t))).symm
    refine ⟨⟨fun t => StrongUnitary.mk (θ t), StrongUnitary.continuous_iff.2 fun v =>
      continuousOn_univ.1 (hθ v)⟩, ContinuousMap.ext fun t => ?_⟩
    have e₁ : borelBase EG A (g t • x' t) = x t :=
      (hA.proj_smul _ _).trans (congrArg (fun f => f t) hx)
    have e₂ : g t • (x' t).1 = (y' t).1 := congrArg Prod.fst (hg t)
    refine (congrArg (fun z => borelAct τ EG (z, StrongUnitary.mk (θ t))) e₁.symm).trans ?_
    exact (congrArg (Quot.mk _) (Prod.ext e₂ (hθx t))).trans (congrArg (fun f => f t) hy)

end Supplements

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Frames of the powers of a twisting

A frame of the `k`-th exterior power of a twisting is, up to unitary operators, a product of `k`
frames of the twisting.

## Main results

* `KTheory.ConjugationTwisting.PowerSystem.exists_productFrame`: products of frames.
-/

noncomputable section

namespace KTheory.ConjugationTwisting.PowerSystem

variable {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- **The product of `k` frames** of a twisting is a frame of its `k`-th power. -/
theorem exists_productFrame (T : PowerSystem τ d) (k : ℕ) :
    ∃ (θ : (Fin k → unitary (K →L[ℂ] K)) →* unitary (K →L[ℂ] K))
      (F : (Fin k → τ.PullbackFrames
        (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))) →
          T.Frames k),
      Continuous F ∧ (∀ q i, (T.twisting k).proj (F q) i = (τ.suspension d).proj (q i)) ∧
      (∀ (g : Fin k → G) q, F (fun i => g i • q i) = g • F q) ∧
      (∀ q u, F (fun i => (τ.suspension d).act (q i) (u i)) = (T.twisting k).act (F q) (θ u)) ∧
      (∀ (e : Fin k → UnitAddCircle) u, θ (fun i => phase (e i) * u i) = phase (∑ i, e i) * θ u) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (u : Fin k → Y → unitary (K →L[ℂ] K)) (s : Set Y),
        (∀ i, IsStrongOn (u i) s) → IsStrongOn (fun y => θ fun i => u i y) s := by
  induction k with
  | zero =>
    obtain ⟨U, -, hx, φ, -⟩ := (T.twisting 0).exists_trivialization Fin.elim0
    let p := (φ.symm (⟨_, hx⟩, Frame.one)).1
    refine ⟨1, fun _ => p, continuous_const, fun _ i => i.elim0, fun g _ => ?_, fun _ _ => ?_,
      fun e u => ?_, fun u s _ => isStrongOn_const 1 s⟩
    · rw [Subsingleton.elim g 1, one_smul]
    · rw [MonoidHom.one_apply, (T.twisting 0).act_one]
    · simp
  | succ k ih =>
    obtain ⟨θ, F, hF, hFp, hFg, hFa, hθp, hθs⟩ := ih
    let μ := T.pairing k
    obtain ⟨η, hη, hηp, hηs⟩ := exists_tensorUnitary μ.inner_tensor μ.dense_tensor
    have hl : ∀ p q u, μ.frame (((T.twisting k).along _).act p u) q =
        (T.twisting (k + 1)).act (μ.frame p q) (η (u, 1)) := fun p q u => by
      obtain ⟨w, hw, h⟩ := μ.frame_act_left p q u
      rw [h]
      congr 1
      exact Subtype.ext (μ.ext_of_tensor fun v w' => by rw [hw, μ.left_tensor, hη]; rfl)
    have hr : ∀ p q v, μ.frame p (((τ.suspension d).along _).act q v) =
        (T.twisting (k + 1)).act (μ.frame p q) (η (1, v)) := fun p q v => by
      obtain ⟨w, hw, h⟩ := μ.frame_act_right p q v
      rw [h]
      congr 1
      exact Subtype.ext (μ.ext_of_tensor fun v w' => by rw [hw, μ.right_tensor, hη]; rfl)
    refine ⟨η.comp ((θ.comp (MonoidHom.mk' (fun u i => u i.castSucc) fun _ _ => rfl)).prod
        (Pi.evalMonoidHom _ (Fin.last k))),
      fun q => μ.frame (Along.mk _ (F fun i => q i.castSucc)) (Along.mk _ (q (Fin.last k))),
      ?_, fun q i => ?_, fun g q => ?_, fun q u => ?_, fun e u => ?_, fun u s h => ?_⟩
    · have h : Continuous fun q : Fin (k + 1) → τ.PullbackFrames (EquivariantMap.fst :
          EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) =>
          F fun i => q i.castSucc := hF.comp (continuous_pi fun i => continuous_apply i.castSucc)
      exact μ.continuous_frame.comp (h.prodMk (continuous_apply (Fin.last k)))
    · refine (congrFun (μ.proj_frame _ _) i).trans ?_
      induction i using Fin.lastCases with
      | last => exact Fin.snoc_last (α := fun _ => Suspended G (Conjugation G) d) _ _
      | cast i =>
        refine (Fin.snoc_castSucc (α := fun _ => Suspended G (Conjugation G) d) _ _ i).trans ?_
        exact hFp _ i
    · refine Eq.trans ?_ (μ.frame_smul g _ _)
      exact congrArg (fun p => μ.frame (Along.mk _ p) _) (hFg (fun i => g i.castSucc) _)
    · refine Eq.trans (congrArg (fun p => μ.frame (Along.mk _ p) _)
        (hFa (fun i => q i.castSucc) fun i => u i.castSucc)) ?_
      refine (hl _ _ _).trans ?_
      refine (congrArg (fun p => (T.twisting (k + 1)).act p _) (hr _ _ _)).trans ?_
      rw [(T.twisting (k + 1)).act_mul, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
      rfl
    · rw [Fin.sum_univ_castSucc]
      exact (congrArg (fun p => η (p, _)) (hθp (fun i => e i.castSucc) fun i => u i.castSucc)).trans
        (hηp _ _ _ _)
    · exact hηs _ _ s (hθs (fun i => u i.castSucc) s fun i => h i.castSucc) (h (Fin.last k))

end KTheory.ConjugationTwisting.PowerSystem

end

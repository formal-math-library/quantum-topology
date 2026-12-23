/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Invariant
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.Fields
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.LineClass

/-!
# The frames over the second torus

The frames over a product of tori are compared with those over the second torus, which the
translations of the first torus move by linear maps.  A line at the frames becomes a field of lines
at these.

## Main definitions

* `KTheory.CompactOperatorBundle.TorusFrames.baseFrame`: the frames over the second torus.

## Main results

* `KTheory.CompactOperatorBundle.TorusFrames.exists_lineField`: the field of lines.
-/

noncomputable section

open Topology InnerProductSpace

namespace KTheory

namespace CompactOperatorBundle.TorusFrames

variable {K B H P κ W V : Type} [TopologicalSpace B] [Group K] [TopologicalSpace K] [MulAction K B]
  [ContinuousSMul K B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K B H P}
  [Fintype κ] [AddCommGroup W] [TopologicalSpace W] [DistribMulAction K W] [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [MulAction K V] (D : τ.TorusFrames κ W V)

/-- The embedding, with the factors exchanged. -/
def embedding (q : W × TorusPair K κ) : B × V :=
  D.J.1 (q.2, q.1)

/-- The frames, with the factors exchanged. -/
def frame (q : W × TorusPair K κ) : P × V :=
  (D.F (q.2, q.1), (D.embedding q).2)

/-- **The frames over the second torus**, moved by the translations of the first. -/
def baseFrame (q : W × TorusPair K κ) : P × V :=
  (D.F (WithTrivialAction.mk (1, q.2.out.2), q.1), (D.embedding q).2)

/-- The embedding is open. -/
theorem isOpenEmbedding_embedding : IsOpenEmbedding D.embedding :=
  D.isOpenEmbedding.comp (Homeomorph.prodComm W (TorusPair K κ)).isOpenEmbedding

/-- The embedding at a point translated along the first torus. -/
theorem embedding_mul (s : κ → Circle) (w : W) (x : TorusPair K κ) :
    D.embedding (w, WithTrivialAction.mk (s * x.out.1, x.out.2)) =
      ((D.embedding (w, x)).1, D.ρ s (D.embedding (w, x)).2) :=
  D.map_mul s x.out.1 x.out.2 w

/-- The embedding is equivariant. -/
theorem embedding_smul (k : K) (q : W × TorusPair K κ) :
    D.embedding (k • q) = k • D.embedding q :=
  D.J.2 k (q.2, q.1)

/-- The frames are continuous. -/
theorem continuous_frame' : Continuous D.frame :=
  (D.continuous_frame.comp continuous_swap).prodMk
    (continuous_snd.comp D.isOpenEmbedding_embedding.continuous)

/-- The frames over the second torus are continuous. -/
theorem continuous_baseFrame : Continuous D.baseFrame := by
  refine (D.continuous_frame.comp (Continuous.prodMk ?_ continuous_fst)).prodMk
    (continuous_snd.comp D.isOpenEmbedding_embedding.continuous)
  exact (continuous_const (y := (1 : κ → Circle))).prodMk
    ((continuous_snd (X := κ → Circle)).comp (continuous_snd (X := W)))

/-- The base frames at a point translated along the first torus. -/
theorem baseFrame_mul (s : κ → Circle) (w : W) (x : TorusPair K κ) :
    D.baseFrame (w, WithTrivialAction.mk (s * x.out.1, x.out.2)) =
      ((D.baseFrame (w, x)).1, D.ρ s (D.baseFrame (w, x)).2) :=
  Prod.ext rfl (congrArg Prod.snd (D.embedding_mul s w x) :)

variable [ContinuousSMul K V]

/-- The frames lie over the embedding. -/
theorem proj_frame' (q : W × TorusPair K κ) : (τ.prodSpace V).proj (D.frame q) = D.embedding q :=
  Prod.ext (D.proj_frame _) rfl

/-- The frames over the second torus lie over the embedding. -/
theorem proj_baseFrame (q : W × TorusPair K κ) :
    (τ.prodSpace V).proj (D.baseFrame q) = D.embedding q := by
  refine Prod.ext ((D.proj_frame _).trans ?_) rfl
  have h := D.embedding_mul q.2.out.1 q.1 (WithTrivialAction.mk (1, q.2.out.2))
  refine (congrArg Prod.fst h).symm.trans (congrArg (fun x => (D.embedding (q.1, x)).1) ?_)
  exact congrArg WithTrivialAction.mk (Prod.ext (mul_one _) rfl)

/-- The group moves the frames by a representation. -/
theorem smul_frame' (k : K) (q : W × TorusPair K κ) :
    k • D.frame q = (τ.prodSpace V).act (D.frame (k • q)) (D.π k) :=
  Prod.ext (D.smul_frame k _) (congrArg Prod.snd (D.embedding_smul k q)).symm

/-- The group moves the frames over the second torus by the same representation. -/
theorem smul_baseFrame (k : K) (q : W × TorusPair K κ) :
    k • D.baseFrame q = (τ.prodSpace V).act (D.baseFrame (k • q)) (D.π k) :=
  Prod.ext (D.smul_frame k _) (congrArg Prod.snd (D.embedding_smul k q)).symm

/-- **The field of lines** at the base frames of a line at the frames. -/
theorem exists_lineField {v₀ : H} (hv₀ : ‖v₀‖ = 1) {ν : K → ℂ}
    (hν : ∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀) :
    ∃ L : W × TorusPair K κ → H →L[ℂ] H, Continuous L ∧
      (∀ q (u : unitary (H →L[ℂ] H)), (τ.prodSpace V).act (D.frame q) u = D.baseFrame q →
        L q = star (u : H →L[ℂ] H) * rankOne ℂ v₀ v₀ * (u : H →L[ℂ] H)) ∧
      (∀ q, ∃ w : H, ‖w‖ = 1 ∧ L q = rankOne ℂ w w) ∧
      (∀ (k : K) q, L (k • q) = (D.π k : H →L[ℂ] H) * L q * star (D.π k : H →L[ℂ] H)) ∧
      (∀ w x₂, L (w, WithTrivialAction.mk (1, x₂)) = rankOne ℂ v₀ v₀) ∧
      ∀ a b, L (0, torusPoint K κ a b) =
        rankOne ℂ ((D.θ a b : H →L[ℂ] H) v₀) ((D.θ a b : H →L[ℂ] H) v₀) := by
  obtain ⟨L, hL, hLu⟩ := (τ.prodSpace V).exists_frameField D.continuous_baseFrame
    D.continuous_frame' (fun q => (D.proj_baseFrame q).trans (D.proj_frame' q).symm)
    (isCompactOperator_rankOne_apply v₀ v₀)
  refine ⟨L, hL, hLu, fun q => ?_, fun k q => ?_, fun w x₂ => ?_, fun a b => ?_⟩
  · obtain ⟨u, hu⟩ := (τ.prodSpace V).exists_act_eq (D.frame q) (D.baseFrame q)
      ((D.proj_frame' q).trans (D.proj_baseFrame q).symm)
    refine ⟨(star u : H →L[ℂ] H) v₀, (Unitary.norm_map (star u) v₀).trans hv₀,
      (hLu q u hu).trans ?_⟩
    have h := unitary_mul_rankOne_mul_star (star u) v₀ v₀
    rwa [Unitary.coe_star, star_star] at h
  · obtain ⟨u, hu⟩ := (τ.prodSpace V).exists_act_eq (D.frame q) (D.baseFrame q)
      ((D.proj_frame' q).trans (D.proj_baseFrame q).symm)
    have h : (τ.prodSpace V).act (D.frame (k • q)) (D.π k * u * star (D.π k)) =
        D.baseFrame (k • q) := by
      rw [← (τ.prodSpace V).act_mul, ← (τ.prodSpace V).act_mul, ← D.smul_frame',
        ← (τ.prodSpace V).smul_act, hu, D.smul_baseFrame, (τ.prodSpace V).act_mul,
        Unitary.mul_star_self, (τ.prodSpace V).act_one]
    have hT := mul_rankOne_eq (norm_ne_zero_iff.1 (hv₀ ▸ one_ne_zero)) (hν k) (hν k)
    have hT' : star (D.π k : H →L[ℂ] H) * (rankOne ℂ v₀ v₀ * (D.π k : H →L[ℂ] H)) =
        rankOne ℂ v₀ v₀ := by
      rw [← hT, ← mul_assoc, Unitary.star_mul_self_of_mem (D.π k).2, one_mul]
    rw [hLu _ _ h, hLu _ _ hu]
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (rankOne ℂ v₀ v₀) (D.π k : H →L[ℂ] H), ← mul_assoc (star (D.π k : H →L[ℂ] H)),
      hT']
  · have h : (τ.prodSpace V).act (D.frame (w, WithTrivialAction.mk (1, x₂))) 1 =
        D.baseFrame (w, WithTrivialAction.mk (1, x₂)) := (τ.prodSpace V).act_one _
    rw [hLu _ _ h]
    simp
  · have h : (τ.prodSpace V).act (D.frame (0, torusPoint K κ a b)) (star (D.θ a b)) =
        D.baseFrame (0, torusPoint K κ a b) := by
      refine Prod.ext ?_ rfl
      change τ.act (D.F (torusPoint K κ a b, 0)) (star (D.θ a b)) = _
      rw [D.frame_eq, τ.act_mul, Unitary.mul_star_self, τ.act_one]
      refine congrArg (fun x => D.F (WithTrivialAction.mk x, 0)) (Prod.ext (funext fun i => ?_) rfl)
      simp
    rw [hLu _ _ h, ← unitary_mul_rankOne_mul_star, Unitary.coe_star, star_star]

end CompactOperatorBundle.TorusFrames

end KTheory

end

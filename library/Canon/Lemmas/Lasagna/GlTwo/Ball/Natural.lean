/-
Cobordisms inside and outside a moving ball act on the two factors.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Sweep

/-!
# Naturality of the products for balls

A cobordism outside a moving ball and one inside it act on the two factors of the product for the
ball: normalised to the unit ball, they are on the two sides of the quarter turn.

## Main results

* `SphereTheory.map_ballProd`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {L L' K K' : SpaceLink}

/-- Straightened links are disjoint. -/
theorem Straightens.disjoint {φ : S3 → S3} (h : Straightens φ L K) :
    ∀ i j s t, L.2 i s ≠ K.2 j t := fun i j s t e => by
  obtain ⟨x, hx, hneg⟩ := h.left _ (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨x', hx', hpos⟩ := h.right _ (mem_iUnion.2 ⟨j, t, rfl⟩)
  rw [e] at hx
  rw [Knot.stereoInv_injective (hx.trans hx'.symm)] at hneg
  exact lt_asymm hneg hpos

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- **Cobordisms outside and inside a moving ball act on the two factors.** -/
theorem SphereTheory.map_ballProd {o : ℝ → R3} {ρ : ℝ → ℝ} (ho : ContDiff ℝ ∞ o)
    (hρ : ContDiff ℝ ∞ ρ) {o₀ o₁ : R3} {ρ₀ ρ₁ : ℝ} (h : IsBallSplit L K o₀ ρ₀)
    (h' : IsBallSplit L' K' o₁ ρ₁) (S : Knot.LinkCobordism L.2 L'.2)
    (S' : Knot.LinkCobordism K.2 K'.2)
    (T : Knot.LinkCobordism (L.insert K h).2 (L'.insert K' h').2)
    (hrest : ∃ ε > 0, (∀ t < ε, o t = o₀ ∧ ρ t = ρ₀) ∧ ∀ t > 1 - ε, o t = o₁ ∧ ρ t = ρ₁)
    (hpos : ∀ t, 0 < ρ t) (hS : ∀ p ∈ S.carrier, p.1 ∉ closedBall (o p.2) (ρ p.2))
    (hS' : ∀ p ∈ S'.carrier, p.1 ∈ ball (o p.2) (ρ p.2)) (hT : IsUnionOf T S S') {a b c : ℤ}
    (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    A.map T c (B.ballProd P h hc x y) = B.ballProd P h' hc (A.map S a x) (A.map S' b y) := by
  set σ₀ := similarity o₀ ρ₀⁻¹ (inv_pos.2 h.pos) with hσ₀
  set σ₁ := similarity o₁ ρ₁⁻¹ (inv_pos.2 h'.pos) with hσ₁
  have hne : ∀ (v : R3) (s : ℝ) (hs : 0 < s) (X : SpaceLink) (i : Fin X.1) (t : ℝ),
      similarity v s hs (Knot.stereoInv (X.2 i t)) ≠ Knot.spherePole := fun v s hs X i t => by
    rw [similarity_stereoInv]
    exact Knot.stereoInv_ne_spherePole _
  obtain ⟨L₀, hL₀, -⟩ := exists_image σ₀ L (hne _ _ _ L)
  obtain ⟨K₀, hK₀, -⟩ := exists_image σ₀ K (hne _ _ _ K)
  obtain ⟨L₁, hL₁, -⟩ := exists_image σ₁ L' (hne _ _ _ L')
  obtain ⟨K₁, hK₁, -⟩ := exists_image σ₁ K' (hne _ _ _ K')
  have hs₀ : Straightens (pencilTurn 1 0) L₀ K₀ :=
    Straightens.of_comp (g := σ₀) (ψ := pencilTurn 1 0) h.straightens hL₀ hK₀
  have hs₁ : Straightens (pencilTurn 1 0) L₁ K₁ :=
    Straightens.of_comp (g := σ₁) (ψ := pencilTurn 1 0) h'.straightens hL₁ hK₁
  obtain ⟨Ŝ, cS, eS⟩ := B.exists_carried_normalize ho hρ hpos h.pos h'.pos hrest S hL₀ hL₁
  obtain ⟨Ŝ', cS', eS'⟩ := B.exists_carried_normalize ho hρ hpos h.pos h'.pos hrest S' hK₀ hK₁
  obtain ⟨T₁, cT, eT⟩ := B.exists_carried_normalize ho hρ hpos h.pos h'.pos hrest T
    (hL₀.union h.disjoint hs₀.disjoint hK₀) (hL₁.union h'.disjoint hs₁.disjoint hK₁)
  have hdisj : Disjoint S.carrier S'.carrier :=
    disjoint_left.2 fun p hp hp' => hS p hp (ball_subset_closedBall (hS' p hp'))
  refine (B.act σ₁ (preserves_similarity o₁ (inv_pos.2 h'.pos)) _ _
    (hL₁.union h'.disjoint hs₁.disjoint hK₁) c).injective ?_
  refine (eT c _).symm.trans ?_
  have e₀ := B.act_prodAlong_trans P (preserves_similarity o₀ (inv_pos.2 h.pos))
    (preserves_pencilTurn 1 0) (preserves_ballMap o₀ h.pos) h.straightens hs₀
    (hd := h.disjoint) (hd' := hs₀.disjoint) hL₀ hK₀ hc x y
  have e₁ := B.act_prodAlong_trans P (preserves_similarity o₁ (inv_pos.2 h'.pos))
    (preserves_pencilTurn 1 0) (preserves_ballMap o₁ h'.pos) h'.straightens hs₁
    (hd := h'.disjoint) (hd' := hs₁.disjoint) hL₁ hK₁ hc (A.map S a x) (A.map S' b y)
  refine (congrArg (A.map T₁ c) e₀).trans (Eq.trans ?_ e₁.symm)
  rw [B.map_prodAlong P (preserves_pencilTurn 1 0) hs₀ hs₁ (cT.isUnionOf cS cS' hT hdisj)
    (fun p hp => ?_) (fun p hp => ?_) hc, eS, eS']
  · rw [cS.carrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine exists_side_neg ?_
    have hout := hS q hq
    rw [mem_closedBall, not_le, dist_eq_norm] at hout
    simpa [normalizeBall, ballMap] using (ballMap_neg_iff (o q.2) (hpos q.2) q.1).2 hout
  · rw [cS'.carrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine exists_side_pos ?_
    have hin := hS' q hq
    rw [mem_ball, dist_eq_norm] at hin
    simpa [normalizeBall, ballMap] using (ballMap_pos_iff (o q.2) (hpos q.2) q.1).2 hin

end Lasagna.GlTwo

end

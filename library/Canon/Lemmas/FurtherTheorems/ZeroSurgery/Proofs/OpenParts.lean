/-
The parts of the edge of a piece off the sutures.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim

/-!
# The open parts of the edge

Along the fibres of a straight band the part of the edge on one side of the sutures is pushed off
them.  So the open part is connected, and a map to the circle that is constant along the fibres has
no lift on it, if this holds for the closed part.

## Main results

* `FurtherTheorems.ZeroSurgery.openPart_of_isStraight`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {P : Piece N} {α : N → ℂ} {δ ε : ℝ}

/-- The part of the edge on one side of the sutures is pushed off them along the fibres of a
straight band. -/
theorem exists_push_openPart (hs : P.IsStraight α δ) (hε : |ε| = 1) :
    ∃ F : N → N, ContinuousOn F (P.edge ∩ {x | 0 ≤ ε * P.sign x}) ∧
      (∀ x ∈ P.edge ∩ {x | 0 ≤ ε * P.sign x},
        F x ∈ P.edge ∩ {x | 0 < ε * P.sign x} ∧ α (F x) = α x) ∧
      ∀ x ∈ P.edge ∩ {x | 0 < ε * P.sign x}, ∃ S ⊆ P.edge ∩ {x | 0 < ε * P.sign x},
        IsPreconnected S ∧ x ∈ S ∧ F x ∈ S := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨id, continuousOn_id, fun x => hN.elim x, fun x => hN.elim x⟩
  have hδ := hs.1
  obtain ⟨e, he, hα⟩ := hs.exists_isBandChart
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hIcc : ∀ t, t ∈ Icc (-δ) δ ↔ |ε * t| ≤ δ := fun t => by
    rw [abs_mul, hε, one_mul, abs_le, mem_Icc]
  -- the new value of the suture function
  let m : ℝ → ℝ := fun t => (t + ε * δ) / 2
  have hεm : ∀ t, ε * m t = (ε * t + δ) / 2 := fun t => by
    simp only [m]
    linear_combination δ / 2 * hε2
  have hm : ∀ t ∈ Icc (-δ) δ, 0 ≤ ε * t → m t ∈ Icc (-δ) δ := fun t ht h0 => by
    have := (abs_le.1 ((hIcc t).1 ht)).2
    rw [hIcc, hεm, abs_le]
    constructor <;> linarith
  set B : Set (N × ℝ) := P.sutures ×ˢ Icc (-δ) δ
  set A : Set N := P.edge ∩ {x | 0 ≤ ε * P.sign x}
  let i : N → N × ℝ := invFunOn e B
  have hi : ∀ x ∈ P.edge, |P.sign x| ≤ δ →
      ∃ y ∈ P.sutures, P.sign x ∈ Icc (-δ) δ ∧ i x = (y, P.sign x) ∧ e (y, P.sign x) = x :=
    fun x hx hxs => by
      have h1 := invFunOn_mem (he.bijOn.surjOn ⟨hx, hxs⟩)
      have h2 := invFunOn_eq (he.bijOn.surjOn ⟨hx, hxs⟩)
      have h3 : (i x).2 = P.sign x := (he.sign _ h1.1 _ h1.2).symm.trans (congrArg P.sign h2)
      exact ⟨(i x).1, h1.1, abs_le.1 hxs, Prod.ext rfl h3, by rw [← h3]; exact h2⟩
  let F : N → N := fun x => if |P.sign x| ≤ δ then e ((i x).1, m (P.sign x)) else x
  have hF : ∀ x ∈ A, δ ≤ |P.sign x| → F x = x := fun x hx hxs => by
    by_cases h : |P.sign x| ≤ δ
    · obtain ⟨y, hy, -, hiy, hey⟩ := hi x hx.1 h
      have h1 : ε * P.sign x = δ := by
        rw [← abs_of_nonneg (show 0 ≤ ε * P.sign x from hx.2), abs_mul, hε, one_mul]
        exact le_antisymm h hxs
      have h2 : m (P.sign x) = P.sign x := by
        have h3 : ε * m (P.sign x) = ε * P.sign x := by rw [hεm, h1, add_self_div_two]
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hε2) h3
      simp only [F, if_pos h, hiy, h2, hey]
    · exact if_neg h
  have hA : IsClosed A := P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const (continuous_const.mul P.contMDiff_sign.continuous))
  have hs := P.contMDiff_sign.continuous.abs
  refine ⟨F, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ContinuousOn F (A ∩ {x | |P.sign x| ≤ δ}) := by
      have h2 : ContinuousOn i {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} := he.bijOn.image_eq ▸
        continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc) he.continuousOn
          he.bijOn.injOn
      have h3 : ContinuousOn (fun x => ((i x).1, m (P.sign x))) (A ∩ {x | |P.sign x| ≤ δ}) :=
        (continuous_fst.comp_continuousOn (h2.mono fun x hx => ⟨hx.1.1, hx.2⟩)).prodMk
          ((P.contMDiff_sign.continuous.add continuous_const).div_const 2).continuousOn
      refine (he.continuousOn.comp h3 fun x hx => ?_).congr fun x hx => if_pos hx.2
      obtain ⟨y, hy, hxI, hiy, -⟩ := hi x hx.1.1 hx.2
      exact ⟨by rw [hiy]; exact hy, hm _ hxI hx.1.2⟩
    exact (h1.union_of_isClosed (continuousOn_id.congr fun x hx => hF x hx.1 hx.2)
      (hA.inter (isClosed_le hs continuous_const))
      (hA.inter (isClosed_le continuous_const hs))).mono fun x hx =>
        (le_total |P.sign x| δ).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  · by_cases h : |P.sign x| ≤ δ
    · obtain ⟨y, hy, hxI, hiy, hey⟩ := hi x hx.1 h
      have h1 := hm _ hxI hx.2
      simp only [F, if_pos h, hiy]
      refine ⟨⟨(he.bijOn.mapsTo ⟨hy, h1⟩).1, ?_⟩, ?_⟩
      · show 0 < ε * P.sign (e (y, m (P.sign x)))
        rw [he.sign y hy _ h1, hεm]
        have : 0 ≤ ε * P.sign x := hx.2
        linarith
      · rw [hα y hy _ h1, ← hα y hy _ hxI, hey]
    · rw [hF x hx (not_le.1 h).le]
      refine ⟨⟨hx.1, (show 0 ≤ ε * P.sign x from hx.2).lt_of_ne fun h0 => h ?_⟩, rfl⟩
      rw [(mul_eq_zero.1 h0.symm).resolve_left (left_ne_zero_of_mul_eq_one hε2), abs_zero]
      exact hδ.le
  · have hxA : x ∈ A := ⟨hx.1, (show 0 < ε * P.sign x from hx.2).le⟩
    by_cases h : |P.sign x| ≤ δ
    · obtain ⟨y, hy, hxI, hiy, hey⟩ := hi x hx.1 h
      refine ⟨(fun t => e (y, t)) '' (Icc (-δ) δ ∩ {t | 0 < ε * t}), ?_, ?_,
        ⟨P.sign x, ⟨hxI, hx.2⟩, hey⟩, ⟨m (P.sign x), ⟨hm _ hxI hxA.2, ?_⟩, ?_⟩⟩
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨(he.bijOn.mapsTo ⟨hy, ht.1⟩).1, ?_⟩
        show 0 < ε * P.sign (e (y, t))
        rw [he.sign y hy t ht.1]
        exact ht.2
      · exact (((convex_Icc _ _).inter ((convex_Ioi 0).linear_preimage
          (LinearMap.mulLeft ℝ ε))).isPreconnected).image _ (he.continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hy, ht.1⟩)
      · show 0 < ε * m (P.sign x)
        rw [hεm]
        linarith [show 0 < ε * P.sign x from hx.2]
      · simp only [F, if_pos h, hiy]
    · exact ⟨{x}, singleton_subset_iff.2 hx, isPreconnected_singleton, rfl,
        hF x hxA (not_le.1 h).le⟩

/-- **The open part of the edge** on one side of the sutures is connected, and a map to the circle
that is straight near the sutures has no lift on it, if this holds for the closed part. -/
theorem openPart_of_isStraight (hs : P.IsStraight α δ) (hε : |ε| = 1)
    (hc : IsPreconnected (P.edge ∩ {x | 0 ≤ ε * P.sign x}))
    (hn : ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ {x | 0 ≤ ε * P.sign x}) ∧
      ∀ x ∈ P.edge ∩ {x | 0 ≤ ε * P.sign x}, (Circle.exp (θ x) : ℂ) = α x) :
    IsPreconnected (P.edge ∩ {x | 0 < ε * P.sign x}) ∧
      ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ {x | 0 < ε * P.sign x}) ∧
        ∀ x ∈ P.edge ∩ {x | 0 < ε * P.sign x}, (Circle.exp (θ x) : ℂ) = α x := by
  obtain ⟨F, hF, hFx, hFS⟩ := exists_push_openPart hs hε
  refine ⟨isPreconnected_of_forall_pair fun x hx y hy => ?_, fun ⟨θ, hθ, h⟩ => hn
    ⟨θ ∘ F, hθ.comp hF fun x hx => (hFx x hx).1, fun x hx =>
      (h _ (hFx x hx).1).trans (hFx x hx).2⟩⟩
  obtain ⟨S, hS, hSc, hxS, hFxS⟩ := hFS x hx
  obtain ⟨S', hS', hSc', hyS, hFyS⟩ := hFS y hy
  have hmem : ∀ z ∈ P.edge ∩ {x | 0 < ε * P.sign x},
      F z ∈ F '' (P.edge ∩ {x | 0 ≤ ε * P.sign x}) := fun z hz =>
    mem_image_of_mem F ⟨hz.1, (show 0 < ε * P.sign z from hz.2).le⟩
  refine ⟨S ∪ F '' (P.edge ∩ {x | 0 ≤ ε * P.sign x}) ∪ S', union_subset (union_subset hS ?_) hS',
    .inl (.inl hxS), .inr hyS, (hSc.union _ hFxS (hmem x hx) (hc.image F hF)).union _
      (.inr (hmem y hy)) hFyS hSc'⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hFx z hz).1

end FurtherTheorems.ZeroSurgery

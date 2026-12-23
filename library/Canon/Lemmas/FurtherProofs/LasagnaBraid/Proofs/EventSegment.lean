/-
Births and deaths of pairs of crossings as segments of a family of links.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Loop
import Canon.FoamCategories.Ball.Proofs.StagedLoops.PairMove
import Canon.Lemmas.Diagram.EventBigon
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Birth
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.EventParallel
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.FrozenSegment

/-!
# Births and deaths as move segments

Near a nondegenerate tangency of the projection of a moving link the motion is, up to isotopy with
the same ends, one second move in a disc followed by a run with regular projection: first only
what lies over the disc follows the time, then the rest catches up.  Over the disc one side of
the move has no double point and the other has two; when the two branches run alike at the
tangency these are a parallel pair.

## Main definitions

* `FurtherProofs.LasagnaBraid.MakesPairOver`: no double point over a disc, and two.

## Main results

* `FurtherProofs.LasagnaBraid.makesPairOver_of_addsBigon`: the two sides of a bigon.
* `FurtherProofs.LasagnaBraid.exists_eventSegment`: **the segments of a tangency.**
-/

noncomputable section

open FoamCat Knot Set Filter Metric
open Diagram (PlaneDiagram vertProj SameParam freeze IsBumpAt IsTangencyTime)
open FoamCat.DrawingCode (IsDouble)
open FloerLinks.Sweep (IsMoveSegment)
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ}

/-- Over the disc the first link has no double point and the second has exactly two. -/
def MakesPairOver (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  (∀ l θ, IsDouble L (L l θ) → vertProj (L l θ) ∉ closedBall c r) ∧
    ∃ p q : Fin n × ℝ,
      (∀ u, u = p ∨ u = q →
        IsDouble L' (L' (u : Fin n × ℝ).1 u.2) ∧ vertProj (L' u.1 u.2) ∈ ball c r) ∧
      planeProj (L' p.1 p.2) ≠ planeProj (L' q.1 q.2) ∧
      ∀ l θ, IsDouble L' (L' l θ) → vertProj (L' l θ) ∈ closedBall c r →
        planeProj (L' l θ) = planeProj (L' p.1 p.2) ∨
          planeProj (L' l θ) = planeProj (L' q.1 q.2)

/-- A double point over a disc that meets a diagram in two arcs without double points of their
own is a meeting of the two. -/
theorem exists_mem_arcMeet_of_isDouble {G : PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hG : G.IsProjectionOf L)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n} {a b a' b' : ℝ}
    {O : Fin n → ℝ → Prop}
    (hm : G.MeetsDisc c r
      (fun k u => PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) O)
    (hi : G.arcSelfMeet i a b = ∅) (hj : G.arcSelfMeet j a' b' = ∅) {l : Fin n} {θ : ℝ}
    (hd : IsDouble L (L l θ)) (hin : vertProj (L l θ) ∈ closedBall c r) :
    ∃ w ∈ G.arcMeet i a b j a' b', G i w.1 = vertProj (L l θ) := by
  obtain ⟨-, z, hz, hne, hzu⟩ := hd
  obtain ⟨l', θ', rfl⟩ := mem_iUnion.1 hz
  have hvv : vertProj (L l' θ') = vertProj (L l θ) := (vertProj_eq_iff _ _).2 hzu
  have hper : ∀ k u (q : ℤ), G k (u + q * (2 * Real.pi)) = G k u := fun k u q =>
    (G.periodic k).int_mul q u
  have hself : ∀ k α β, G.arcSelfMeet k α β = ∅ → ∀ u ∈ Icc α β, ∀ v ∈ Icc α β,
      G k u = G k v → u = v := by
    intro k α β h u hu v hv huv
    by_contra huv'
    rcases lt_or_gt_of_ne huv' with hlt | hlt
    · exact (h ▸ (⟨hu, hv, hlt, huv⟩ : (u, v) ∈ G.arcSelfMeet k α β) : (u, v) ∈ (∅ : Set (ℝ × ℝ)))
    · exact (h ▸ (⟨hv, hu, hlt, huv.symm⟩ : (v, u) ∈ G.arcSelfMeet k α β) :
        (v, u) ∈ (∅ : Set (ℝ × ℝ)))
  have hsame : ∀ {u v : ℝ} {p q : ℤ}, l' = l → u = θ' + p * (2 * Real.pi) →
      v = θ + q * (2 * Real.pi) → u = v → False := by
    rintro u v p q rfl rfl rfl huv
    refine hne ?_
    rw [show θ' = θ + ((q - p : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith]
    exact (L.periodic l').int_mul (q - p) θ
  have hC : PlaneDiagram.OnArc i a b l θ ∨ PlaneDiagram.OnArc j a' b' l θ :=
    (hm.1 l θ).1 (by rw [hG.1]; exact hin)
  have hC' : PlaneDiagram.OnArc i a b l' θ' ∨ PlaneDiagram.OnArc j a' b' l' θ' :=
    (hm.1 l' θ').1 (by rw [hG.1, hvv]; exact hin)
  rcases hC with ⟨hl, q, hq⟩ | ⟨hl, q, hq⟩ <;> rcases hC' with ⟨hl', p, hp⟩ | ⟨hl', p, hp⟩
  · exact (hsame (hl'.trans hl.symm) rfl rfl (hself i a b hi _ hp _ hq (by
      subst hl hl'
      rw [hper, hper, hG.1, hG.1, hvv]))).elim
  · refine ⟨(_, _), ⟨hq, hp, ?_⟩, by rw [hper, ← hl, hG.1]⟩
    rw [hper, hper, ← hl, ← hl', hG.1, hG.1, hvv]
  · refine ⟨(_, _), ⟨hp, hq, ?_⟩, by rw [hper, ← hl', hG.1, hvv]⟩
    rw [hper, hper, ← hl, ← hl', hG.1, hG.1, hvv]
  · exact (hsame (hl'.trans hl.symm) rfl rfl (hself j a' b' hj _ hp _ hq (by
      subst hl hl'
      rw [hper, hper, hG.1, hG.1, hvv]))).elim

/-- **The two sides of a bigon.** -/
theorem makesPairOver_of_addsBigon {D H : PlaneDiagram n}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L)
    (hH : H.IsProjectionOf L') {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
    {a b a' b' : ℝ} {p q : ℝ × ℝ} (h : D.AddsBigon H c r i j a b a' b' p q) :
    MakesPairOver L L' c r := by
  obtain ⟨⟨-, hmD, hmH⟩, s₁, s₂, s₃, s₄, s₅, s₆, hpq, -, -⟩ := id h
  have hpt : ∀ w ∈ H.arcMeet i a b j a' b',
      IsDouble L' (L' i w.1) ∧ vertProj (L' i w.1) ∈ ball c r := by
    intro w hw
    refine ⟨⟨mem_iUnion.2 ⟨i, w.1, rfl⟩, L' j w.2, mem_iUnion.2 ⟨j, w.2, rfl⟩, fun he => ?_,
      (vertProj_eq_iff _ _).1 (by rw [← hH.1, ← hH.1]; exact hw.2.2.symm)⟩, ?_⟩
    · exact h.not_sameParam hw.1 hw.2.1 (L'.injective he.symm)
    · rw [← hH.1]
      exact h.apply_mem_ball hw
  refine ⟨fun l θ hd hin => ?_, (i, p.1), (i, q.1), ?_, fun he => ?_, fun l θ hd hin => ?_⟩
  · obtain ⟨w, hw, -⟩ := exists_mem_arcMeet_of_isDouble hD hmD s₁ s₂ hd hin
    rw [s₃] at hw
    exact hw
  · rintro u (rfl | rfl)
    exacts [hpt p h.fst_mem_arcMeet, hpt q h.snd_mem_arcMeet]
  · have hmem : (p.1, q.1) ∈ H.arcSelfMeet i a b := ⟨h.fst_mem_arcMeet.1, h.snd_mem_arcMeet.1,
      hpq, by rw [hH.1, hH.1]; exact (vertProj_eq_iff _ _).2 he⟩
    rw [s₄] at hmem
    exact hmem
  · obtain ⟨w, hw, hwl⟩ := exists_mem_arcMeet_of_isDouble hH hmH s₄ s₅ hd hin
    rw [s₆] at hw
    rw [hH.1] at hwl
    rcases hw with rfl | rfl
    exacts [.inl ((vertProj_eq_iff _ _).1 hwl.symm), .inr ((vertProj_eq_iff _ _).1 hwl.symm)]

/-- **The segments of a tangency.**  For a small bump `χ` of radius `ρ` at the point of a tangency
and times `s < e < t` close to it there is a two-parameter family in which only what lies over
the disc follows the time along the lower edge and the rest follows along the upper one: the lower
edge is one move that makes or removes a pair over a disc, the right edge is regular, and the
diagonal is isotopic to the motion from `s` to `t`.  If the velocities at the tangency have
positive inner product, the pair is a parallel one. -/
theorem exists_eventSegment {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : Link.IsLinkFamily Φ) {e : ℝ} {i j : Fin n} {σ τ : ℝ}
    (he : IsTangencyTime (fun u i t => vertProj (Φ u i t)) e i j σ τ)
    (hh : Φ e j τ 2 < Φ e i σ 2) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (Φ e i σ)) ρ →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ u)) →
        ∃ (K : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hK : Link.IsLinkFamily K)
          (h₀ : K (0, 0) = Φ s) (h₁ : K (1, 1) = Φ t) (R : ℝ),
          2 * ρ ≤ R ∧ IsMoveSegment K ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) (vertProj (Φ e i σ)) R ∧
          (MakesPairOver (Φ s) (K (1, 0)) (vertProj (Φ e i σ)) R ∨
            MakesPairOver (K (1, 0)) (Φ s) (vertProj (Φ e i σ)) R) ∧
          IsPairMove (Φ s) (K (1, 0)) (vertProj (Φ e i σ)) R ∧
          (0 < ⟪deriv (fun θ => vertProj (Φ e i θ)) σ, deriv (fun θ => vertProj (Φ e j θ)) τ⟫ →
            MakesParallelPair (Φ s) (K (1, 0)) (vertProj (Φ e i σ)) R ∨
              MakesParallelPair (K (1, 0)) (Φ s) (vertProj (Φ e i σ)) R) ∧
          (∀ v ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (K (1, v))) ∧
          (∀ w ∈ Icc (0 : ℝ) 1, ∀ v l θ, K (w, v) l θ = freeze (fun u l => Φ u l) e χ l
            ((s, s + (t - s) * w, Real.smoothTransition v), θ)) ∧
          (Link.Isotopy.alongTo hK h₀ h₁).IsIsotopic
            (Link.Isotopy.alongTo hΦ (rfl : Φ s = Φ s) (rfl : Φ t = Φ t)) := by
  have hF : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 l p.2 := fun l => by
    have := hΦ l
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
  obtain ⟨ρ₁, hρ₁, hmove⟩ := he.exists_addsBigon Φ hF hh
  obtain ⟨ρ₂, hρ₂, hseg⟩ := exists_frozenSegment hΦ (x := vertProj (Φ e i σ))
    (Or.inr (Or.inl ⟨i, j, σ, τ, he, rfl⟩))
  obtain ⟨ρ₃, hρ₃, hpair⟩ : ∃ ρ₃ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₃ → ∀ χ,
      IsBumpAt χ (vertProj (Φ e i σ)) ρ → ∃ δ > 0, ∀ s t, |s - e| < δ → |t - e| < δ →
      0 < ⟪deriv (fun θ => vertProj (Φ e i θ)) σ, deriv (fun θ => vertProj (Φ e j θ)) τ⟫ →
      ∀ (G : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D H : PlaneDiagram n),
        (∀ l θ, G l θ = Φ (s + (t - s) * χ (vertProj (Φ e l θ))) l θ) →
        D.IsProjectionOf (Φ s) → H.IsProjectionOf G → ∀ R a b a' b' p q, 2 * ρ ≤ R →
          (D.AddsBigon H (vertProj (Φ e i σ)) R i j a b a' b' p q →
            IsParallelPair H (vertProj (Φ e i σ)) R) ∧
          (H.AddsBigon D (vertProj (Φ e i σ)) R i j a b a' b' p q →
            IsParallelPair D (vertProj (Φ e i σ)) R) := by
    by_cases hpar : 0 < ⟪deriv (fun θ => vertProj (Φ e i θ)) σ,
        deriv (fun θ => vertProj (Φ e j θ)) τ⟫
    · obtain ⟨ρ₃, hρ₃, h⟩ := exists_parallelBigon Φ hF he hh hpar
      refine ⟨ρ₃, hρ₃, fun ρ hρ hρ' χ hχ => ?_⟩
      obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
      exact ⟨δ, hδ, fun s t hs ht _ => h s t hs ht⟩
    · exact ⟨1, one_pos, fun _ _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ h => absurd h hpar⟩⟩
  refine ⟨min (min ρ₁ ρ₂) ρ₃, lt_min (lt_min hρ₁ hρ₂) hρ₃, fun ρ hρ hρle χ hχ => ?_⟩
  obtain ⟨hρ₁', hρ₂', hρ₃'⟩ : ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ := by simpa [and_assoc] using hρle
  obtain ⟨δ₁, hδ₁, hmove⟩ := hmove ρ hρ hρ₁' χ hχ
  obtain ⟨δ₂, hδ₂, hseg⟩ := hseg ρ hρ hρ₂' χ hχ
  obtain ⟨δ₃, hδ₃, hpair⟩ := hpair ρ hρ hρ₃' χ hχ
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃,
    fun s t hs hse het ht hgen => ?_⟩
  have hs' := (min_le_left (min δ₁ δ₂) δ₃).trans (min_le_left δ₁ δ₂)
  have hs'' := (min_le_left (min δ₁ δ₂) δ₃).trans (min_le_right δ₁ δ₂)
  have hs₃ := min_le_right (min δ₁ δ₂) δ₃
  obtain ⟨K, hK, h₀, h₁, hval, hregK, hhyb, hrest, hiso⟩ :=
    hseg s t (by linarith) hse het (by linarith) hgen
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hts : s + (t - s) * 1 = t := by ring
  obtain ⟨D, hD⟩ := hgen s ⟨le_rfl, by linarith⟩ hse.ne
  obtain ⟨H, hH, hover⟩ := hhyb D hD
  have hG : ∀ l θ, K (1, 0) l θ = Φ (s + (t - s) * χ (vertProj (Φ e l θ))) l θ := fun l θ => by
    rw [hval 1 h11, Real.smoothTransition.zero, hts, Diagram.freeze_zero]
  obtain ⟨R, a, b, a', b', p, q, hR, hkind⟩ :=
    hmove s t (by linarith) hse het (by linarith) (K (1, 0)) D H hG hD hH hover
  refine ⟨K, hK, h₀, h₁, R, hR, ⟨?_, ?_, ?_⟩, ?_, ?_, fun hpar => ?_, fun v _ =>
    hregK 1 h11 (by rw [hts]; exact het.ne') v, hval, hiso⟩
  · -- one singular position
    refine ⟨(e - s) / (t - s), fun w hw hne => ?_⟩
    rw [show ((0 : ℝ), (0 : ℝ)) + w • (((1 : ℝ), (0 : ℝ)) - (0, 0)) = (w, 0) by simp]
    exact hregK w hw (fun he => hne (by
      rw [eq_div_iff (by linarith : t - s ≠ 0)]; linarith)) 0
  · -- the arcs of the bigon
    rcases hkind with hk | hk
    · exact ⟨_, _, _, _, _, h₀ ▸ hD, hH, FloerLinks.MoveStep.exists_isMoveArcs_bigon hk⟩
    · exact ⟨_, _, _, _, _, h₀ ▸ hD, hH,
        (FloerLinks.MoveStep.exists_isMoveArcs_bigon hk).swap (by norm_num)⟩
  · -- rest outside the disc
    intro v hv l θ hout
    rw [segment_eq_image'] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simp only [show ((0 : ℝ), (0 : ℝ)) + w • (((1 : ℝ), (0 : ℝ)) - (0, 0)) = (w, 0) by simp,
      h₀] at hout ⊢
    exact hrest R hR w hw l θ hout
  · rcases hkind with hk | hk
    exacts [.inl (makesPairOver_of_addsBigon hD hH hk),
      .inr (makesPairOver_of_addsBigon hH hD hk)]
  · rcases hkind with hk | hk
    · exact ⟨_, _, _, _, hD, hH, FloerLinks.MoveStep.exists_isMoveArcs_bigon hk⟩
    · exact IsPairMove.symm
        ⟨_, _, _, _, hH, hD, FloerLinks.MoveStep.exists_isMoveArcs_bigon hk⟩
  · obtain ⟨hDH, hHD⟩ := hpair s t (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) hpar (K (1, 0)) D H hG hD hH R a b a' b' p q hR
    rcases hkind with hk | hk
    · exact .inl ⟨_, _, _, _, hD, hH, FloerLinks.MoveStep.exists_isMoveArcs_bigon hk, hDH hk⟩
    · exact .inr ⟨_, _, _, _, hH, hD, FloerLinks.MoveStep.exists_isMoveArcs_bigon hk, hHD hk⟩

end FurtherProofs.LasagnaBraid

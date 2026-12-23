/-
Forks whose third edge ends in no point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.HalfStick
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkCut

/-!
# The choice of a fork

A lollipop tree with two or more points has a fork whose third edge ends in no point, unless it has
genus zero and at most three points.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.count_le_card_pointEnds`.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_isFork`.
-/

open scoped Manifold ContDiff
open Set Function Checks.BandedGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {S E : BordismB.ExtendedSurface} {P : WRT.BandedPoints S} {H : BordismB.ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}

omit [T2Space F] in
/-- There are at most as many points as ends of the graph. -/
theorem IsFlatPresentation.count_le_card_pointEnds (hκ : IsFlatPresentation G o point P H κ) :
    P.count ≤ G.pointEnds.card := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  choose h hh _ ε _ hε using hκ.ends
  refine (Fintype.card_fin P.count).symm.trans_le
    (Finset.card_le_card_of_injOn h (fun i _ => hh i) fun i _ j _ hij => ?_)
  have h1 := hε i 0 h0
  have h2 := hε j 0 h0
  rw [mul_zero] at h1 h2
  have h3 := H.toBordismB.isOpenEmbedding_outCollar.injective
    (hκ.injective (h1.trans ((by rw [hij] : _ = _).trans h2.symm)))
  exact (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd h3)).1

/-- **A fork whose third edge ends in no point.** -/
theorem IsFlatPresentation.exists_isFork (hκ : IsFlatPresentation G o point P H κ)
    (hG : IsGraphLikeTree G loop) (h2 : 2 ≤ P.count) (h3 : ¬(g = 0 ∧ P.count ≤ 3)) :
    ∃ h₁ h₂ h₃, IsFork G h₁ h₂ h₃ ∧ (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1 := by
  classical
  have hcount := hκ.count_le_card_pointEnds
  obtain ⟨u, u', huu, hu, hu'⟩ := hκ.exists_ne h2
  have hg : P.count ≤ 3 → ∃ e, G.ends e false = G.ends e true := fun h => by
    obtain ⟨i⟩ : Nonempty (Fin g) := ⟨⟨0, Nat.pos_of_ne_zero fun hg => h3 ⟨hg, h⟩⟩⟩
    exact ⟨loop i, (hG.loops.2 i true).symm⟩
  have hE : nE ≠ 1 := by
    rintro rfl
    obtain ⟨e, he⟩ := hg (hcount.trans ((Finset.card_le_univ _).trans (by simp)))
    obtain ⟨h, hh⟩ := Finset.card_eq_one.1 hu
    have hmem : ∀ b, (e, b) ∈ G.halfEdges u := fun b => by
      have h1 : h ∈ G.halfEdges u := by simp [hh]
      have h4 := (Finset.mem_filter.1 h1).2
      rw [Subsingleton.elim h.1 e] at h4
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← h4]
      cases b <;> cases h.2 <;> simp [he]
    have h5 := (hh ▸ hmem false : (e, false) ∈ ({h} : Finset _))
    have h6 := (hh ▸ hmem true : (e, true) ∈ ({h} : Finset _))
    rw [Finset.mem_singleton] at h5 h6
    simpa using h5.trans h6.symm
  obtain ⟨h₁, h₂, h₃, hf⟩ := FurtherTheorems.GraphLikeBasis.exists_isFork hG hE huu hu hu'
  refine ⟨h₁, h₂, h₃, hf, fun hw => ?_⟩
  -- the graph is a tripod
  have hF : ∃ g, Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧
      Topology.IsDeformationRetract G.support := by
    rcases hG with h | ⟨-, h⟩
    exacts [⟨g, h.1, h.2.1⟩, ⟨0, h.1, h.2.1⟩]
  obtain ⟨g', hF, hr⟩ := hF
  have hends : ∀ {h}, h = h₁ ∨ h = h₂ ∨ h = h₃ → G.ends h.1 h.2 = G.ends h₃.1 h₃.2 ∧
      (G.halfEdges (G.ends h.1 !h.2)).card = 1 := by
    rintro h (rfl | rfl | rfl)
    exacts [⟨hf.ends_left, hf.left⟩, ⟨hf.ends_right, hf.right⟩, ⟨rfl, hw⟩]
  have hedge : ∀ e b, (G.ends e b = G.ends h₃.1 h₃.2 ∨ ∃ h, (h = h₁ ∨ h = h₂ ∨ h = h₃) ∧
      G.ends e b = G.ends h.1 !h.2) → ∃ b', (e, b') = h₁ ∨ (e, b') = h₂ ∨ (e, b') = h₃ := by
    rintro e b (h | ⟨h, hh, he⟩)
    · have : (e, b) ∈ G.halfEdges (G.ends h₃.1 h₃.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [hf.eq] at this
      exact ⟨b, by simpa using this⟩
    · have := eq_of_card_eq_one (h := (h.1, !h.2)) (h' := (e, b)) (hends hh).2 he
      exact ⟨h.2, by rwa [show e = h.1 from congrArg Prod.fst this]⟩
  have hall : ∀ e, ∃ b, (e, b) = h₁ ∨ (e, b) = h₂ ∨ (e, b) = h₃ := fun e => by
    refine hedge e false ((forall_iff_of_edges hF hr (p := fun v => v = G.ends h₃.1 h₃.2 ∨
      ∃ h, (h = h₁ ∨ h = h₂ ∨ h = h₃) ∧ v = G.ends h.1 !h.2) (fun e => ?_) _ _).1 (Or.inl rfl))
    have key : ∀ b b', (G.ends e b = G.ends h₃.1 h₃.2 ∨ ∃ h, (h = h₁ ∨ h = h₂ ∨ h = h₃) ∧
        G.ends e b = G.ends h.1 !h.2) → (G.ends e b' = G.ends h₃.1 h₃.2 ∨
          ∃ h, (h = h₁ ∨ h = h₂ ∨ h = h₃) ∧ G.ends e b' = G.ends h.1 !h.2) := fun b b' h => by
      obtain ⟨c, hc⟩ := hedge e b h
      rcases Bool.eq_or_eq_not b' c with rfl | rfl
      · exact Or.inl (hends hc).1
      · exact Or.inr ⟨_, hc, rfl⟩
    exact ⟨key _ _, key _ _⟩
  have hcard : G.pointEnds.card ≤ 3 := by
    refine (Finset.card_le_card (t := {(h₁.1, !h₁.2), (h₂.1, !h₂.2), (h₃.1, !h₃.2)})
      fun h hh => ?_).trans Finset.card_le_three
    obtain ⟨b, hb⟩ := hall h.1
    have hne : h.2 ≠ b := by
      rintro rfl
      have h4 := (Finset.mem_filter.1 hh).2
      rw [(hends (h := h) hb).1, hf.card] at h4
      omega
    rw [Bool.eq_not_of_ne hne.symm] at hb
    rcases hb with rfl | rfl | rfl <;> simp
  obtain ⟨e, he⟩ := hg (hcount.trans hcard)
  obtain ⟨b, hb⟩ := hall e
  have h4 := (hends hb).2
  have h5 := hf.card
  rw [← (hends hb).1] at h5
  have h6 : G.ends e b = G.ends e !b := by cases b <;> simp [he]
  simp only at h4 h5
  rw [h6, h4] at h5
  omega

end FurtherTheorems.GraphLikeBasis

/-
The small colourings of a tree with at most three ends.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkColourings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StraightEnds

/-!
# The colourings of a ball with coloured points

A lollipop tree of genus zero with at most three ends is a point, an edge or a tripod.  It has a
small colouring if and only if the colours of its ends agree, or are admissible.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.count_ne_one`: there is never a single end.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.nonempty_colourings_two`: two ends.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.nonempty_colourings_three`: three ends.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Manifold Skein TemperleyLiebB Checks.BandedGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {loop : Fin 0 → Fin nE} {p : ℕ}

/-- A lollipop tree of genus zero with ends has no other vertices than univalent and trivalent
ones. -/
theorem IsGraphLikeTree.card_halfEdges (hG : IsGraphLikeTree G loop) (h : G.pointEnds.Nonempty) :
    Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)) ∧
      Topology.IsDeformationRetract G.support ∧
        ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1 := by
  rcases hG with ⟨h2, h3, -, -, h4, -⟩ | ⟨-, h2, h3, h4⟩
  · exact ⟨h2, h3, (h4.resolve_left fun h => absurd h.1 (by norm_num)).2⟩
  · refine ⟨h2, h3, h4.resolve_left ?_⟩
    rintro ⟨-, rfl⟩
    obtain ⟨x, -⟩ := h
    exact x.1.elim0

/-- A lollipop tree of genus zero does not have a single end. -/
theorem IsGraphLikeTree.card_pointEnds_ne_one (hG : IsGraphLikeTree G loop) :
    G.pointEnds.card ≠ 1 := by
  intro h1
  obtain ⟨hF, hr, hv⟩ := hG.card_halfEdges (Finset.card_pos.1 (by omega))
  have hE := card_edges_add_one hF hr
  have hsum : ∑ v, (G.halfEdges v).card + 2 * G.pointEnds.card = nV * 3 := by
    rw [card_pointEnds, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_const_nat (m := 3) fun v _ => ?_).trans (by simp)
    rcases hv v with h | h <;> simp [h]
  rw [sum_card_halfEdges] at hsum
  omega

/-- A lollipop tree with two ends is a single edge, and one with three ends a tripod. -/
theorem IsGraphLikeTree.edge_or_tripod (hG : IsGraphLikeTree G loop) (h2 : 2 ≤ G.pointEnds.card)
    (h3 : G.pointEnds.card ≤ 3) :
    (G.pointEnds.card = 2 ∧ (∀ e e' : Fin nE, e = e') ∧ ∀ v, (G.halfEdges v).card = 1) ∨
      G.pointEnds.card = 3 ∧ ∃ v, (∀ w, (G.halfEdges w).card = 1 ↔ w ≠ v) ∧
        ∀ h, (h.1, !h.2) ∈ G.pointEnds ↔ h ∈ G.halfEdges v := by
  rcases exists_hub hG h2 h3 with ⟨e, he, hv⟩ | ⟨v, hv, hend⟩
  · refine Or.inl ⟨?_, fun e₁ e₂ => (he e₁).trans (he e₂).symm, hv⟩
    have h4 : Fintype.card (Fin nE) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun e₁ e₂ => (he e₁).trans (he e₂).symm
    have h5 := Finset.card_le_univ G.pointEnds
    rw [Fintype.card_prod, Fintype.card_bool] at h5
    omega
  have key : ∀ h, (h.1, !h.2) ∈ G.pointEnds ↔ h ∈ G.halfEdges v := fun h => by
    have h4 : (G.halfEdges (G.ends h.1 !h.2)).card = 1 ↔ G.ends h.1 h.2 = v :=
      (hv _).trans (by simpa using hend h.1 !h.2)
    exact ⟨fun h5 => Finset.mem_filter.2 ⟨Finset.mem_univ _, h4.1 (Finset.mem_filter.1 h5).2⟩,
      fun h5 => Finset.mem_filter.2 ⟨Finset.mem_univ _, h4.2 (Finset.mem_filter.1 h5).2⟩⟩
  refine Or.inr ⟨?_, v, hv, key⟩
  have h4 := (hG.card_halfEdges (Finset.card_pos.1 (by omega))).2.2 v
  rw [← h4.resolve_right fun h => (hv v).1 h rfl]
  exact (Finset.card_nbij' (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2))
    (fun x hx => (key x).2 hx) (fun x hx => (key _).1 (by simpa using hx)) (fun x _ => by simp)
    fun x _ => by simp).symm

variable [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface} {P : BandedPoints S}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}

section

variable (hκ : IsFlatPresentation G o point P H κ) (hG : IsGraphLikeTree G loop)
include hκ hG

/-- A ball with coloured points never has a single one. -/
theorem IsFlatPresentation.count_ne_one : P.count ≠ 1 := by
  obtain ⟨e, -⟩ := hκ.exists_equiv_pointEnds
  have h := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h ▸ hG.card_pointEnds_ne_one

/-- **Two coloured points of a ball** have a small colouring if and only if their colours agree. -/
theorem IsFlatPresentation.nonempty_colourings_two (h2 : P.count = 2) {i₁ i₂ : Fin P.count}
    (h : i₁ ≠ i₂) :
    Nonempty (lollipopColourings G loop p point) ↔ P.colour i₁ = P.colour i₂ := by
  obtain ⟨e, he⟩ := hκ.exists_equiv_pointEnds
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe, h2] at hcard
  obtain ⟨-, he₀, hv⟩ := (hG.edge_or_tripod hcard.le (by omega)).resolve_right fun h => by omega
  constructor
  · rintro ⟨σ, -, h1, -⟩
    have key : ∀ i, P.colour i = σ (e i).1.1 := fun i => by
      rw [← (he i).1, ← h1 _ (hv _) (e i).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)]
    rw [key, key, he₀ (e i₁).1.1]
  · intro hc
    refine ⟨fun _ => P.colour i₁, fun i => i.elim0, fun w _ h' hh' => ?_, fun w hw => ?_⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨h', Finset.mem_filter.2 ⟨Finset.mem_univ _, hv _⟩⟩
      have h3 := (he i).1
      rw [hi, (Finset.mem_filter.1 hh').2] at h3
      have h4 : i = i₁ ∨ i = i₂ := by omega
      show P.colour i₁ = point w
      rcases h4 with rfl | rfl
      exacts [h3.symm, hc.trans h3.symm]
    · rw [hv] at hw
      norm_num at hw

/-- **Three coloured points of a ball** have a small colouring if and only if their colours are
admissible. -/
theorem IsFlatPresentation.nonempty_colourings_three (h3 : P.count = 3) {i₁ i₂ i₃ : Fin P.count}
    (h₁₂ : i₁ ≠ i₂) (h₂₃ : i₂ ≠ i₃) (h₃₁ : i₃ ≠ i₁) :
    Nonempty (lollipopColourings G loop p point) ↔
      TuraevViro.Admissible p (P.colour i₁) (P.colour i₂) (P.colour i₃) := by
  obtain ⟨e, he⟩ := hκ.exists_equiv_pointEnds
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe, h3] at hcard
  obtain ⟨-, v, hv, hend⟩ := (hG.edge_or_tripod (by omega) hcard.ge).resolve_left fun h => by omega
  have hv3 := ((hG.card_halfEdges (Finset.card_pos.1 (by omega))).2.2 v).resolve_right fun h =>
    (hv v).1 h rfl
  -- the half-edges at the middle
  let t : Fin P.count → Fin nE × Bool := fun i => ((e i).1.1, !(e i).1.2)
  have ht : ∀ i, t i ∈ G.halfEdges v := fun i => (hend _).1 (by simp [t])
  have hti : Injective t := fun i i' h => by
    obtain ⟨h4, h5⟩ := Prod.mk.inj h
    exact e.injective (Subtype.ext (Prod.ext h4 (Bool.not_inj h5)))
  constructor
  · rintro ⟨σ, -, h1, h2⟩
    have key : ∀ i, P.colour i = σ (t i).1 := fun i => by
      rw [← (he i).1, ← h1 _ (Finset.mem_filter.1 (e i).2).2 (e i).1
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)]
    rw [key, key, key]
    exact h2 v hv3 _ (ht _) _ (ht _) _ (ht _) (hti.ne h₁₂) (hti.ne h₂₃) (hti.ne h₃₁)
  · intro hadm
    have hnot : ∀ {h : Fin nE × Bool}, h ∈ G.halfEdges v → (h.1, !h.2) ∉ G.halfEdges v :=
      fun {h} hh hh' => (hv _).1 (Finset.mem_filter.1 ((hend h).2 hh)).2 (Finset.mem_filter.1 hh').2
    have hex : ∀ e', ∃ i, (e i).1.1 = e' := fun e' => by
      obtain ⟨b, hb⟩ : ∃ b, (e', b) ∈ G.pointEnds := by
        by_cases h : G.ends e' true = v
        · exact ⟨false, (hend (e', true)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
        · exact ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hv _).2 h⟩⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨_, hb⟩
      exact ⟨i, by rw [hi]⟩
    choose i hi using hex
    refine ⟨fun e' => P.colour (i e'), fun i => i.elim0, fun w hw h hh => ?_,
      fun w hw h hh h' hh' h'' hh'' h1 h2 h4 => ?_⟩
    · have h1 : (e (i h.1)).1 = h := by
        refine Prod.ext (hi _) ((Bool.eq_or_eq_not _ _).resolve_right fun h2 => (hv w).1 hw ?_)
        have h4 := (hend h).1 (by
          rw [← show (e (i h.1)).1 = (h.1, !h.2) from Prod.ext (hi _) h2]
          exact (e (i h.1)).2)
        exact (Finset.mem_filter.1 hh).2.symm.trans (Finset.mem_filter.1 h4).2
      have h2 := (he (i h.1)).1
      rw [h1, (Finset.mem_filter.1 hh).2] at h2
      exact h2.symm
    · obtain rfl : w = v := by
        by_contra h
        rw [(hv w).2 h] at hw
        norm_num at hw
      have hne : ∀ {h h' : Fin nE × Bool}, h ∈ G.halfEdges w → h' ∈ G.halfEdges w → h ≠ h' →
          i h.1 ≠ i h'.1 := fun {h h'} hh hh' hne he' => by
        have h5 : h.1 = h'.1 := by rw [← hi h.1, he', hi]
        refine hnot hh ?_
        rwa [← show h' = (h.1, !h.2) from Prod.ext h5.symm ((Bool.eq_or_eq_not _ _).resolve_left
          fun h6 => hne (Prod.ext h5 h6.symm))]
      have h5 := hne hh hh' h1
      have h6 := hne hh' hh'' h2
      have h7 := hne hh'' hh h4
      have hall : ∀ j : Fin P.count, j = i₁ ∨ j = i₂ ∨ j = i₃ := fun j => by omega
      show TuraevViro.Admissible p (P.colour (i h.1)) (P.colour (i h'.1)) (P.colour (i h''.1))
      obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ := admissible_of_perm hadm
      rcases hall (i h.1) with h8 | h8 | h8 <;> rcases hall (i h'.1) with h9 | h9 | h9 <;>
        rcases hall (i h''.1) with h10 | h10 | h10 <;> rw [h8, h9] at h5 <;>
        rw [h9, h10] at h6 <;> rw [h10, h8] at h7 <;> rw [h8, h9, h10] <;>
        first | assumption | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl h7

end

end FurtherTheorems.GraphLikeBasis

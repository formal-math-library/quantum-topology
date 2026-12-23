/-
Readings of nodes joined by moves.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.OneTwo
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.TwoThree
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Chains.Readable
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Chains.Steps
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.ReadingMoves
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Main

/-!
# Readings along chains of nodes

Every move carries a reading forwards to one related to it by moves.  Backwards it keeps at least
the existence of a reading: a pair of indices one and two is only born where the lower side is
that of a node of a Morse function.  As two readings of one node are related, readings of nodes
of Morse functions on one manifold are related by moves.

## Main results

* `HandleCalculus.IsReading.exists_of_isMove`: readings run forwards.
* `HandleCalculus.exists_isReading_of_isMove`: readings exist backwards.
* `HandleCalculus.moveEquivalent_of_isMove`: readings of the two nodes of a move are related.
* `HandleCalculus.moveEquivalent_of_nodes`: readings of any two nodes are related.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (IsMorseFunction)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 4) M}
  {N N' : Cerf.Node M} {D D' : KirbyDiagram}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- Moves by flows run backwards. -/
theorem Cerf.Node.IsAmbient.symm (h : N.IsAmbient N') : N'.IsAmbient N := by
  obtain ⟨ψ, e, hψ, hlow, hlev, htube⟩ := h
  obtain ⟨φ, hφ, hl, -⟩ := hψ.exists_inverse
  refine ⟨φ, e.symm, hφ, ?_, ?_, fun i p => ?_⟩
  · rw [← hlow, hl.image_image]
  · rw [← hlev, hl.image_image]
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply, htube, hl]

/-- **A move carries a reading** to one related to it by moves. -/
theorem IsReading.exists_of_isMove (hD : IsReading N o D) (h : N.IsMove N') :
    ∃ D', IsReading N' o D' ∧ D.MoveEquivalent D' := by
  obtain ⟨hN, hN', h | h | h | h | ⟨-, h⟩ | h⟩ := h
  · exact ⟨D, hD.of_isAmbient hN hN' h, .refl _⟩
  · exact ⟨D, hD.of_isTubeIsotopy hN hN' h, .refl _⟩
  · exact hD.exists_of_isReparam hN hN' h
  · exact hD.exists_of_isSlide hN hN' h
  · obtain ⟨N'', D₁, D₂, hN'', hI, hD₂, hiso, hpair⟩ :=
      exists_isReading_of_isBirthOneTwo hN hN' h hD
    exact ⟨D₂, hD₂.of_isTubeIsotopy hN'' hN' hI.symm,
      .trans _ _ _ (.rel _ _ (.inl hiso)) (.rel _ _ (.inr (.inr (.inl hpair))))⟩
  · obtain ⟨N'', D₁, D₂, hN'', hI, hD₂, hiso, hadd⟩ :=
      exists_isReading_of_isBirthTwoThree hN hN' h hD
    exact ⟨D₂, hD₂.of_isTubeIsotopy hN'' hN' hI.symm,
      .trans _ _ _ (.rel _ _ (.inl hiso)) (.rel _ _ (.inr (.inr (.inr hadd))))⟩

/-- **A move carries readability backwards.** -/
theorem exists_isReading_of_isMove [ConnectedSpace M] (h : N.IsMove N')
    (hD' : IsReading N' o D') : ∃ D, IsReading N o D := by
  have key : N.low = N'.low → N.level = N'.level → ∃ D, IsReading N o D := fun hl hv =>
    let ⟨D, hD, _⟩ := hD'.exists_of_level h.2.1 h.1 hl hv
    ⟨D, hD⟩
  obtain ⟨hN, hN', h | h | h | h | ⟨⟨f, N₀, hf, hN₀, hl, hv⟩, -⟩ | h⟩ := h
  · exact ⟨D', hD'.of_isAmbient hN' hN h.symm⟩
  · exact key h.1.symm h.2.1.symm
  · exact key h.1.symm h.2.1.symm
  · exact key h.1.symm h.2.1.symm
  · exact exists_isReading_of_sameLow hf hN₀ hN hl.symm hv.symm o
  · exact key h.1.symm h.2.1.symm

variable (hU : ∀ {N : Cerf.Node M} {D D' : KirbyDiagram}, N.IsRegular → IsReading N o D →
  IsReading N o D' → KirbyDiagram.MoveEquivalent D D')

include hU

/-- **Readings of the two nodes of a move are related by moves.** -/
theorem moveEquivalent_of_isMove (h : N.IsMove N') (hD : IsReading N o D)
    (hD' : IsReading N' o D') : KirbyDiagram.MoveEquivalent D D' := by
  obtain ⟨D₁, hD₁, hrel⟩ := hD.exists_of_isMove h
  exact hrel.trans _ _ _ (hU h.2.1 hD₁ hD')

variable [ConnectedSpace M]

/-- Regular nodes joined by moves are read together, with related readings. -/
theorem moveEquivalent_of_eqvGen (hN : N.IsRegular)
    (h : Relation.EqvGen Cerf.Node.IsMove N N') (hD : IsReading N o D)
    (hD' : IsReading N' o D') : KirbyDiagram.MoveEquivalent D D' := by
  suffices ∀ A B : Cerf.Node M, Relation.EqvGen Cerf.Node.IsMove A B →
      (A.IsRegular ↔ B.IsRegular) ∧ ((∃ D, IsReading A o D) ↔ ∃ D, IsReading B o D) ∧
        (A.IsRegular → ∀ D D', IsReading A o D → IsReading B o D' →
          KirbyDiagram.MoveEquivalent D D') from
    (this N N' h).2.2 hN D D' hD hD'
  intro A B hAB
  induction hAB with
  | rel A B h =>
    exact ⟨iff_of_true h.1 h.2.1, ⟨fun ⟨_, hD⟩ => let ⟨D', hD', _⟩ := hD.exists_of_isMove h
      ⟨D', hD'⟩, fun ⟨_, hD⟩ => exists_isReading_of_isMove h hD⟩,
      fun _ D D' hD hD' => moveEquivalent_of_isMove hU h hD hD'⟩
  | refl A => exact ⟨Iff.rfl, Iff.rfl, fun hA D D' hD hD' => hU hA hD hD'⟩
  | symm A B _ ih =>
    exact ⟨ih.1.symm, ih.2.1.symm, fun hB D D' hD hD' =>
      (ih.2.2 (ih.1.2 hB) D' D hD' hD).symm _ _⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, fun hA D D'' hD hD'' => ?_⟩
    obtain ⟨D', hD'⟩ := ih.2.1.1 ⟨D, hD⟩
    exact (ih.2.2 hA D D' hD hD').trans _ _ _ (ih'.2.2 (ih.1.1 hA) D' D'' hD' hD'')

/-- **Diagrams read on nodes of Morse functions** on one manifold are related by moves, as two
readings of one node are. -/
theorem moveEquivalent_of_nodes {f g : M → ℝ} (hf : IsMorseFunction (𝓡 4) f)
    (hN : Cerf.IsNodeOf f N) (hg : IsMorseFunction (𝓡 4) g) (hN' : Cerf.IsNodeOf g N')
    (hD : IsReading N o D) (hD' : IsReading N' o D') : KirbyDiagram.MoveEquivalent D D' :=
  moveEquivalent_of_eqvGen hU hN.isRegular
    (Cerf.eqvGen_isMove_of_isNodeOf hf hN hg hN') hD hD'

end HandleCalculus

end

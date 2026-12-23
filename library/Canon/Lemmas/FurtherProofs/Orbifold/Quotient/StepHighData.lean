/-
Equations without solutions of low energy over quotients of sums with the projective plane.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ConjugateStep
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.HighData

/-!
# Quotients of sums with the projective plane: equations without solutions of low energy

## Main results

* `FurtherProofs.Orbifold.ConjugateStep.exists_time_pos`: the manifold over the quotient has no
  closed part.
* `FurtherProofs.Orbifold.ConjugateStep.eventually_mem_highData`: if the circle of latitude is
  near a vertex, then the equations have no solutions of low energy, even without their terms.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {s : Finset (Move I X)} {m : Move I X}

/-- **Images of open and closed sets** in a quotient by an involution. -/
theorem OrbifoldSpace.IsInvolution.isClopen_image_proj (hs : OrbifoldSpace.IsInvolution s m)
    {U : Set (Cover I X)} (hU : IsClopen U) : IsClopen (proj '' U : Set X) := by
  have hc : Continuous (move m : Cover I X → Cover I X) :=
    continuousOn_univ.1 (hs.source_eq ▸ (move m).continuousOn)
  have h1 : (proj '' U : Set X)ᶜ = proj '' (U ∪ move m ⁻¹' U)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨lift x, fun h => hx ?_, proj_lift x⟩, ?_⟩
    · rcases h with h | h
      exacts [⟨_, h, proj_lift x⟩, ⟨_, h, (hs.proj_move _).trans (proj_lift x)⟩]
    · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
      rcases hs.eq_or_eq_move hzy.symm with rfl | rfl
      · exact hy (.inl hz)
      · exact hy (.inr hz)
  refine ⟨isOpen_compl_iff.1 (h1 ▸ isOpenMap_proj _ ?_), isOpenMap_proj _ hU.isOpen⟩
  exact (hU.isClosed.union (hU.isClosed.preimage hc)).isOpen_compl

variable {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)] (P : ConjugateStep N m)

/-- **Open and closed sets** of the manifold over the quotient reach the ends. -/
theorem ConjugateStep.exists_time_pos (hs : OrbifoldSpace.IsInvolution s m) {U : Set (Cover I X)}
    (hU : IsClopen U) (hne : U.Nonempty) : ∃ x ∈ U, 0 < P.coverEnds.time x := by
  obtain ⟨W, h1, h2⟩ := P.exists_isBelow
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC, hxC, ⟨y, hy, h3⟩, -⟩ := P.exists_isPreconnected (proj x)
  obtain ⟨z, hz, rfl⟩ := hC.subset_isClopen (hs.isClopen_image_proj hU)
    ⟨_, hxC, mem_image_of_mem _ hx⟩ hy
  exact ⟨z, hz, by rwa [h2.time_eq, ← h1.time_proj]⟩

variable {P} [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [ConnectedSpace (Cover (𝓡 3) N.Slice)]

/-- **Near a vertex the terms may be switched off**: there are no solutions of low energy. -/
theorem ConjugateStep.eventually_mem_highData (hs : OrbifoldSpace.IsInvolution s m)
    (D : InstantonKnot.LatitudeSum P.coverEnds) (hE : finrank ℝ E = 4) (hN : N.term = 0)
    (hN' : N.onCover.term.IsRegular)
    (hT : ∀ B, N.onCover.term.IsCritical B →
      N.onCover.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B) {j : Fin 3}
    (hj : j ≠ 2) (hd : D.HasDiscs j) :
    ∀ᶠ σ in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ r > 0, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ (G : P.frame.Stretch) (τ : (X → FormSpace) → X → FormSpace),
        (∀ y, G.toFun (proj y) = (D.metric σ).toFun y) →
        (∀ A, P.bundle.IsConnection A → ∀ y,
          τ A (proj y) = D.partialTerm r σ c (A ∘ proj) y) →
          (G, τ) ∈ P.ends.highData (Real.pi ^ 2 / 4) := by
  obtain ⟨W', h1, h2⟩ := P.exists_isBelow
  obtain ⟨δ, hδ, h3⟩ := h1.exists_eventually_mem_highData h2 hs D hE hN hN'
    (fun U hU h => P.exists_time_pos hs hU h) hT hj isCompact_empty (by simp) (L := ∅)
    (by rw [preimage_empty, union_empty]; exact hd) 0
  filter_upwards [h3] with σ h3 r hr c hc G τ hG hτ
  refine h3 r hr c hc G τ ∅ .empty (empty_subset _) (fun y _ => hG y) (fun _ h => h.1.elim)
    (fun A hA y _ => hτ A hA y) fun _ _ _ => ⟨?_, ?_⟩
  · simpa using hδ.le
  · simpa using hδ.le

end FurtherProofs.Orbifold

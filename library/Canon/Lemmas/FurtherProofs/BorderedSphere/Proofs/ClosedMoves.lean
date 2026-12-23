/-
Moves of bordered diagrams with a sphere as boundary are moves of closed diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.ClosedDiagram

/-!
# Moves of the closed diagram

Isotopies and slides of the circles of a diagram with sphere boundary keep away from the puncture.
So they join the closed diagrams by admissible moves.

## Main results

* `FurtherProofs.BorderedSphere.areJoined_of_isBetaIsotopy`: isotopies.
* `FurtherProofs.BorderedSphere.areJoined_of_isSlide`: slides.
-/

open scoped Manifold ContDiff Topology
open Set Function BorderedFloer FloerAnalysis FloerTheory.BorderedMoves

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} {S T : AnalyticBorderedDiagram Z}

/-- Systems with the same circles are joined. -/
theorem systemsJoined_of_range_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {avoid : Set X} {n : ℕ} {γ γ' : Fin n → Circle → X} (h : MOV.IsSystem avoid γ)
    (h' : MOV.IsSystem avoid γ') (hr : range (range ∘ γ') = range (range ∘ γ)) :
    MOV.SystemsJoined avoid γ γ' :=
  .single ⟨h, h', .inl (h.isSmoothCircleIsotopy hr)⟩

/-- An isotopy of the surface that fixes a neighbourhood of a point joins systems off the point. -/
theorem systemsJoined_map {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] {p : X} {n : ℕ} {γ : Fin n → Circle → X}
    (h : MOV.IsSystem {p} γ) {N : Set X} (hN : N ∈ 𝓝 p) (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N) :
    MOV.IsSystem {p} (fun i => A.map 1 ∘ γ i) ∧
      MOV.SystemsJoined {p} γ fun i => A.map 1 ∘ γ i := by
  have hmap : ∀ t, MOV.IsSystem {p} fun i => A.map t ∘ γ i := fun t => by
    have h' := h.map (A.map t)
    rwa [image_singleton, A.map_eq_self t p (mem_of_mem_nhds hN)] at h'
  refine ⟨hmap 1, .single ⟨h, hmap 1, .inl ⟨fun i v => A.map v.1 (γ i v.2), fun i => ?_, ?_, rfl,
    fun t _ => ⟨fun i => ⟨(hmap t).isSmoothEmbedding i, (hmap t).disjoint_avoid i⟩,
      (hmap t).disjoint⟩⟩⟩⟩
  · exact A.contMDiff_map.comp
      (contMDiff_fst.prodMk ((h.isSmoothEmbedding i).contMDiff.comp contMDiff_snd))
  · simp only [A.map_zero]
    rfl

/-- The closed diagrams are joined when a match of the surfaces carries the circles to joined
ones. -/
theorem areJoined_of_match (e : SurfaceMatch S T) (hS : 0 < S.genus) (hT : 0 < T.genus)
    (hg : S.genus = T.genus) (haS : S.IsProvinciallyAdmissible) (haT : T.IsProvinciallyAdmissible)
    (hl : MOV.SystemsJoined {T.puncture} (fun i => e.map ∘ alphaCircle S i)
      fun i => alphaCircle T (i.cast hg))
    (hu : MOV.SystemsJoined {T.puncture} (fun i => e.map ∘ S.beta i)
      fun i => T.beta (i.cast hg)) :
    (closedDiagram S hS).AreJoinedByAdmissibleMoves ∅ (closedDiagram T hT) ∅ := by
  have hw : range (closedDiagram T hT).w ∪ ∅ = {T.puncture} := by
    rw [union_empty, range_const]
  refine MOV.areJoined_of_diffeomorph rfl rfl hg (isAdmissible_closedDiagram hS haS)
    (isAdmissible_closedDiagram hT haT) (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _) (fun _ => disjoint_empty _) e.map e.positive ?_ (image_empty _)
    (MOV.exists_admissiblePartner rfl finite_empty) (hw ▸ hl) (hw ▸ hu)
  rw [range_const, range_const, image_singleton, e.map_puncture]

/-- The circles of a diagram form systems off the puncture. -/
theorem isSystem_circles {H : AnalyticBorderedDiagram Z} (hd : 0 < H.genus) :
    MOV.IsSystem {H.puncture} (alphaCircle H) ∧ MOV.IsSystem {H.puncture} H.beta := by
  have hw : range (closedDiagram H hd).w ∪ ∅ = {H.puncture} := by rw [union_empty, range_const]
  exact ⟨hw ▸ MOV.isSystem_lower (D := closedDiagram H hd) rfl fun _ => disjoint_empty _,
    hw ▸ MOV.isSystem_upper (D := closedDiagram H hd) rfl fun _ => disjoint_empty _⟩

/-- A match carries systems off the puncture to such systems. -/
theorem isSystem_match (e : SurfaceMatch S T) {n : ℕ} {γ : Fin n → Circle → S.Surface}
    (h : MOV.IsSystem {S.puncture} γ) : MOV.IsSystem {T.puncture} fun i => e.map ∘ γ i := by
  have h' := h.map e.map
  rwa [image_singleton, e.map_puncture] at h'

/-- Sets numbered in two ways are the same. -/
theorem range_eq_of_equiv {X ι κ : Type*} {f : ι → Set X} {g : κ → Set X} (σ : ι ≃ κ)
    (h : ∀ i, f i = g (σ i)) : range g = range f :=
  (σ.surjective.range_comp g).symm.trans (congrArg range (funext fun i => (h i).symm))

/-- Matched α-circles are joined. -/
theorem systemsJoined_of_matchesAlpha {e : SurfaceMatch S T} (hS : 0 < S.genus)
    (hg : S.genus = T.genus) (h : e.MatchesAlpha) :
    MOV.SystemsJoined {T.puncture} (fun i => e.map ∘ alphaCircle S i)
      fun i => alphaCircle T (i.cast hg) := by
  obtain ⟨σ, hσ⟩ := h
  refine systemsJoined_of_range_eq (isSystem_match e (isSystem_circles hS).1)
    ((isSystem_circles (hg ▸ hS)).1.reindex (finCongr hg)) (range_eq_of_equiv
      (((finCongr (Nat.zero_add S.alphaCount)).trans (σ.trans
        (finCongr (Nat.zero_add T.alphaCount)).symm)).trans (finCongr hg).symm) fun i => ?_)
  exact (range_comp _ _).trans (hσ _)

/-- Matched β-circles are joined. -/
theorem systemsJoined_of_matchesBeta {e : SurfaceMatch S T} (hS : 0 < S.genus)
    (hg : S.genus = T.genus) (h : e.MatchesBeta) :
    MOV.SystemsJoined {T.puncture} (fun i => e.map ∘ S.beta i) fun i => T.beta (i.cast hg) := by
  obtain ⟨σ, hσ⟩ := h
  refine systemsJoined_of_range_eq (isSystem_match e (isSystem_circles hS).2)
    ((isSystem_circles (hg ▸ hS)).2.reindex (finCongr hg)) (range_eq_of_equiv
      (σ.trans (finCongr hg).symm) fun i => ?_)
  exact (range_comp _ _).trans (hσ _)

/-- **Isotopies of the β-circles** join the closed diagrams. -/
theorem areJoined_of_isBetaIsotopy (hS : 0 < S.genus) (hT : 0 < T.genus)
    (haS : S.IsProvinciallyAdmissible) (haT : T.IsProvinciallyAdmissible)
    (h : IsBetaIsotopy S T) :
    (closedDiagram S hS).AreJoinedByAdmissibleMoves ∅ (closedDiagram T hT) ∅ := by
  obtain ⟨e, ha, -, N, hN, A, σ, hσ⟩ := h
  have hg : S.genus = T.genus := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain ⟨h1, h2⟩ := systemsJoined_map (isSystem_match e (isSystem_circles hS).2) hN A
  refine areJoined_of_match e hS hT hg haS haT (systemsJoined_of_matchesAlpha hS hg ha)
    (h2.trans (systemsJoined_of_range_eq h1 ((isSystem_circles hT).2.reindex (finCongr hg))
      (range_eq_of_equiv (σ.trans (finCongr hg).symm) fun i => ?_)))
  exact ((range_comp _ _).trans (congrArg _ (range_comp _ _))).trans (hσ _)

/-- **Slides** join the closed diagrams. -/
theorem areJoined_of_isSlide (hS : 0 < S.genus) (hT : 0 < T.genus)
    (haS : S.IsProvinciallyAdmissible) (haT : T.IsProvinciallyAdmissible)
    (h : IsBetaSlide S T ∨ IsAlphaSlide S T) :
    (closedDiagram S hS).AreJoinedByAdmissibleMoves ∅ (closedDiagram T hT) ∅ := by
  rcases h with ⟨e, ha, -, N, hN, A, hs⟩ | ⟨e, hb, -, hs⟩
  · obtain ⟨σ, -⟩ := id hs
    have hg : S.genus = T.genus := Fin.equiv_iff_eq.1 ⟨σ⟩
    obtain ⟨h1, h2⟩ := systemsJoined_map (isSystem_match e (isSystem_circles hS).2) hN A
    exact areJoined_of_match e hS hT hg haS haT (systemsJoined_of_matchesAlpha hS hg ha)
      (h2.trans (.single ⟨h1, (isSystem_circles hT).2.reindex (finCongr hg),
        .inr (isSmoothHandleslide_reindex hs (Equiv.refl _) (finCongr hg).symm (fun _ => rfl)
          fun _ => rfl)⟩))
  · obtain ⟨σ, hσ⟩ := id hb
    have hg : S.genus = T.genus := Fin.equiv_iff_eq.1 ⟨σ⟩
    have harc : {T.puncture} ∪ ⋃ i, range (T.arc i) = {T.puncture} := by
      rw [iUnion_eq_empty.2 fun i => i.elim0, union_empty]
    refine areJoined_of_match e hS hT hg haS haT (.single
      ⟨isSystem_match e (isSystem_circles hS).1,
        (isSystem_circles hT).1.reindex (finCongr hg), .inr ?_⟩)
      (systemsJoined_of_matchesBeta hS hg hb)
    rw [harc] at hs
    exact isSmoothHandleslide_reindex hs (finCongr (Nat.zero_add S.alphaCount))
      ((finCongr (Nat.zero_add T.alphaCount)).symm.trans (finCongr hg).symm) (fun _ => rfl)
      fun _ => rfl

end FurtherProofs.BorderedSphere

end

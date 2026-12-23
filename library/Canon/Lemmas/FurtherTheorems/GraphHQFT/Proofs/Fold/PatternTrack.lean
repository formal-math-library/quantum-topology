/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSystem
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.PathClass
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Track
import Canon.Lemmas.Topology.GoodCoverLoops

/-!
# Tracks of a map of a triangulated surface

Classes of paths from the corners of the triangles of a closed pattern to their images extend to
tracks of all points if the sides of the triangles are moved to their images along them.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsMoved`: a path is moved to its image.

## Main results

* `FurtherTheorems.GraphHQFT.exists_isTrack`: the tracks.
-/

open Function Set
open Relation (EqvGen)
open FieldTheoryResults.DeltaSurface (IsClosedPattern EdgeStep)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- Near a point of the open set `B` the preimages under a map of a compact space are joined, over
`B`, to preimages of the point. -/
theorem exists_isOpen_joinedIn {P M : Type*} [TopologicalSpace P] [CompactSpace P]
    [LocallyPathConnectedSpace P] [TopologicalSpace M] [T2Space M] (f : C(P, M)) {B : Set M}
    (hB : IsOpen B) {q : M} (hq : q ∈ B) : ∃ O, IsOpen O ∧ q ∈ O ∧
      ∀ z, f z ∈ O → ∃ r, f r = q ∧ JoinedIn (f ⁻¹' B) z r := by
  have hF : IsOpen (f ⁻¹' B) := hB.preimage f.continuous
  set W := ⋃ r ∈ f ⁻¹' {q}, pathComponentIn (f ⁻¹' B) r
  have hW : IsOpen W := isOpen_biUnion fun r _ => hF.pathComponentIn r
  refine ⟨(f '' Wᶜ)ᶜ, ((hW.isClosed_compl.isCompact.image f.continuous).isClosed).isOpen_compl,
    ?_, fun z hz => ?_⟩
  · rintro ⟨r, hr, rfl⟩
    exact hr (mem_biUnion (show f r = f r from rfl) (mem_pathComponentIn_self hq))
  · obtain ⟨r, hr, h⟩ := mem_iUnion₂.1 (not_not.1 fun h => hz ⟨z, h, rfl⟩ : z ∈ W)
    exact ⟨r, hr, JoinedIn.symm h⟩

variable {S : Type} [TopologicalSpace S] {h : C(S, S)}

/-- A path is moved to its image along the classes at its ends. -/
def IsMoved (h : C(S, S)) {a b : S} (d : Path.Homotopic.Quotient a (h a))
    (d' : Path.Homotopic.Quotient b (h b)) (p : Path a b) : Prop :=
  (Path.Homotopic.Quotient.mk p).trans d' =
    d.trans (Path.Homotopic.Quotient.mk (p.map h.continuous))

section IsMoved

variable {a b c : S} {d : Path.Homotopic.Quotient a (h a)} {d' : Path.Homotopic.Quotient b (h b)}
  {d'' : Path.Homotopic.Quotient c (h c)} {p : Path a b} {q : Path b c}

theorem IsMoved.trans (hp : IsMoved h d d' p) (hq : IsMoved h d' d'' q) :
    IsMoved h d d'' (p.trans q) := by
  unfold IsMoved at *
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, hq, ← Path.Homotopic.Quotient.trans_assoc, hp,
    Path.Homotopic.Quotient.trans_assoc]

theorem IsMoved.symm (hp : IsMoved h d d' p) : IsMoved h d' d p.symm := by
  unfold IsMoved at *
  have e : d = ((Path.Homotopic.Quotient.mk p).trans d').trans
      (Path.Homotopic.Quotient.mk (p.map h.continuous)).symm := by
    rw [hp, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [e, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]
  rfl

theorem IsMoved.congr {p' : Path a b} (hp : IsMoved h d d' p) (e : p.Homotopic p') :
    IsMoved h d d' p' := by
  unfold IsMoved at *
  rw [← Path.Homotopic.Quotient.eq.2 e, hp, Path.Homotopic.Quotient.eq.2 (e.map h)]

theorem IsMoved.of_trans (hp : IsMoved h d d' p) (hq : IsMoved h d d'' (p.trans q)) :
    IsMoved h d' d'' q :=
  (hp.symm.trans hq).congr (Path.Homotopic.Quotient.eq.1 (by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]))

/-- The class at one end of a path gives that at the other. -/
theorem exists_isMoved (h : C(S, S)) (d : Path.Homotopic.Quotient a (h a)) (p : Path a b) :
    ∃ d', IsMoved h d d' p :=
  ⟨((Path.Homotopic.Quotient.mk p).symm.trans d).trans
    (Path.Homotopic.Quotient.mk (p.map h.continuous)), by
    rw [IsMoved, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]⟩

end IsMoved

/-- **Tracks are known from the corners** of the triangles of a closed pattern. -/
theorem exists_isTrack [T2Space S]
    (hS : ∀ q : S, ∃ B, IsOpen B ∧ q ∈ B ∧ IsSimplyConnected B) {n : ℕ}
    {tri : Fin n → C(stdSimplex ℝ (Fin 3), S)} {positive : Fin n → Bool}
    {mate : Fin n × Fin 3 → Fin n × Fin 3} (H : IsClosedPattern tri positive mate)
    (h : C(S, S)) (δ : ∀ q, Path.Homotopic.Quotient q (h q))
    (hδ : ∀ i l l', ∃ p : Path (tri i (stdSimplex.vertex l)) (tri i (stdSimplex.vertex l')),
      (∃ p₀ : Path (stdSimplex.vertex l : stdSimplex ℝ (Fin 3)) (stdSimplex.vertex l'),
        p = p₀.map (tri i).continuous) ∧
      (Path.Homotopic.Quotient.mk p).trans (δ _) =
        (δ _).trans (Path.Homotopic.Quotient.mk (p.map h.continuous))) :
    ∃ δ', IsTrack h δ' ∧
      ∀ i l, δ' (tri i (stdSimplex.vertex l)) = δ (tri i (stdSimplex.vertex l)) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  -- `C z q d`: the class `d` at `q` is that of the corners of the triangle, carried to `z`
  let C : Fin n × stdSimplex ℝ (Fin 3) → ∀ q, Path.Homotopic.Quotient q (h q) → Prop :=
    fun z q d => ∀ l (p : Path (stdSimplex.vertex l) z.2)
      (γ : Path (tri z.1 (stdSimplex.vertex l)) q), (∀ t, γ t = tri z.1 (p t)) →
        IsMoved h (δ _) d γ
  have one : ∀ z q d, tri z.1 z.2 = q → ∀ l (p : Path (stdSimplex.vertex l) z.2)
      (γ : Path (tri z.1 (stdSimplex.vertex l)) q), (∀ t, γ t = tri z.1 (p t)) →
      IsMoved h (δ _) d γ → C z q d := by
    rintro z _ d rfl l p γ hγ hd l' p' γ' hγ'
    obtain rfl : γ = p.map (tri z.1).continuous := by ext t; exact hγ t
    obtain rfl : γ' = p'.map (tri z.1).continuous := by ext t; exact hγ' t
    obtain ⟨_, ⟨p₀, rfl⟩, hp₀⟩ := hδ z.1 l' l
    have h₁ : IsMoved h (δ _) d ((p₀.map (tri z.1).continuous).trans _) := IsMoved.trans hp₀ hd
    refine h₁.congr ?_
    rw [← Path.map_trans]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map _
  have start : ∀ {a a' q} (d : Path.Homotopic.Quotient q (h q)) (γ : Path a q) (γ' : Path a' q),
      (∀ t, γ t = γ' t) → (IsMoved h (δ a) d γ ↔ IsMoved h (δ a') d γ') := by
    intro a a' q d γ γ' e
    obtain rfl : a = a' := by simpa using e 0
    obtain rfl : γ = γ' := by ext t; exact e t
    rfl
  have step : ∀ z z', EqvGen (EdgeStep mate) z z' → tri z.1 z.2 = tri z'.1 z'.2 ∧
      ∀ q d, tri z.1 z.2 = q → (C z q d ↔ C z' q d) := by
    intro z z' hz
    induction hz with
    | rel z z' hz =>
      obtain ⟨i, x⟩ := z
      obtain ⟨k, q₀, hx, rfl⟩ := hz
      obtain rfl : x = _ := hx
      refine ⟨H.tri_edge (i, k) q₀, ?_⟩
      rintro _ d rfl
      let ρ : Path (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) q₀ :=
        PathConnectedSpace.somePath _ _
      have hρ : ∀ m : Fin 3, ∃ p : Path (stdSimplex.vertex (m.succAbove 0) : stdSimplex ℝ (Fin 3))
          (stdSimplex.map m.succAbove q₀), ∀ t, p t = stdSimplex.map m.succAbove (ρ t) := fun m =>
        ⟨(ρ.map (stdSimplex.continuous_map _)).cast (stdSimplex.map_vertex _ _).symm rfl,
          fun t => rfl⟩
      obtain ⟨p, hp⟩ := hρ k
      obtain ⟨p', hp'⟩ := hρ (mate (i, k)).2
      let γ := p.map (tri i).continuous
      let γ' := (p'.map (tri (mate (i, k)).1).continuous).cast rfl (H.tri_edge (i, k) q₀)
      have e₁ : C (i, _) _ d ↔ IsMoved h (δ _) d γ :=
        ⟨fun hC => hC _ p γ fun _ => rfl, one (i, _) _ d rfl _ p γ fun _ => rfl⟩
      have e₂ : C ((mate (i, k)).1, _) _ d ↔ IsMoved h (δ _) d γ' :=
        ⟨fun hC => hC _ p' γ' fun _ => rfl,
          one ((mate (i, k)).1, _) _ d (H.tri_edge (i, k) q₀).symm _ p' γ' fun _ => rfl⟩
      refine e₁.trans ((start d γ γ' fun t => ?_).trans e₂.symm)
      show tri i (p t) = tri (mate (i, k)).1 (p' t)
      rw [hp, hp']
      exact H.tri_edge (i, k) (ρ t)
    | refl z => exact ⟨rfl, fun _ _ _ => Iff.rfl⟩
    | symm z z' _ ih => exact ⟨ih.1.symm, fun q d e => (ih.2 q d (ih.1.trans e)).symm⟩
    | trans z z' z'' _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun q d e => (ih.2 q d e).trans (ih'.2 q d (ih.1.symm.trans e))⟩
  have ex : ∀ q, ∃ d, ∀ z, tri z.1 z.2 = q → C z q d := by
    intro q
    obtain ⟨i, x, rfl⟩ := H.surjective q
    let p : Path (stdSimplex.vertex 0) x := PathConnectedSpace.somePath _ _
    obtain ⟨d, hd⟩ := exists_isMoved h (δ _) (p.map (tri i).continuous)
    exact ⟨d, fun z hz => ((step (i, x) z (H.glued (i, x) z hz.symm)).2 _ d rfl).1
      (one (i, x) _ d rfl 0 p _ (fun _ => rfl) hd)⟩
  choose δ' hδ' using ex
  have inner : ∀ i {x y} (π : Path x y),
      IsMoved h (δ' (tri i x)) (δ' (tri i y)) (π.map (tri i).continuous) := by
    intro i x y π
    let p : Path (stdSimplex.vertex 0) x := PathConnectedSpace.somePath _ _
    have h₁ := hδ' _ (i, x) rfl 0 p (p.map (tri i).continuous) fun _ => rfl
    have h₂ := hδ' _ (i, y) rfl 0 (p.trans π) ((p.trans π).map (tri i).continuous) fun _ => rfl
    rw [Path.map_trans] at h₂
    exact h₁.of_trans h₂
  refine ⟨δ', ?_, fun i l => ?_⟩
  · have hF : Continuous fun z : Σ _ : Fin n, stdSimplex ℝ (Fin 3) => tri z.1 z.2 :=
      continuous_sigma fun i => (tri i).continuous
    have : LocallyPathConnectedSpace S := (hF.isClosedMap.isQuotientMap hF fun q => by
      obtain ⟨i, x, e⟩ := H.surjective q
      exact ⟨⟨i, x⟩, e⟩).locallyPathConnectedSpace
    have castEnd : ∀ {a b b'} (e : b' = b) (p : Path a b), IsMoved h (δ' a) (δ' b) p →
        IsMoved h (δ' a) (δ' b') (p.cast rfl e) := by
      rintro a b _ rfl p hp
      exact hp
    refine fun a b p => FloerTheory.AbsoluteGrading.forall_path_of_cover dense_univ
      (fun a b p => IsMoved h (δ' a) (δ' b) p) (fun _ _ _ _ e hp => hp.congr e)
      (fun _ _ _ _ _ _ _ _ hp hq => hp.trans hq) (fun q => ?_) p (mem_univ _) (mem_univ _)
    obtain ⟨B, hB, hqB, hBs⟩ := hS q
    choose O hO hqO hOj using fun i => exists_isOpen_joinedIn (tri i) hB hqB
    refine ⟨B ∩ ⋂ i, O i, hB.inter (isOpen_iInter_of_finite hO), ⟨hqB, mem_iInter.2 hqO⟩, ?_⟩
    intro a b γ hγ _ _
    have hend : ∀ a ∈ ⋂ i, O i, ∃ γ : Path a q, (∀ t, γ t ∈ B) ∧ IsMoved h (δ' a) (δ' q) γ := by
      intro a ha
      obtain ⟨i, x, rfl⟩ := H.surjective a
      obtain ⟨r, hr, J⟩ := hOj i x (mem_iInter.1 ha i)
      exact ⟨(J.somePath.map (tri i).continuous).cast rfl hr.symm, J.somePath_mem,
        castEnd hr.symm _ (inner i J.somePath)⟩
    obtain ⟨p, hp, hp'⟩ := hend a (by simpa using (hγ (mem_range_self 0)).2)
    obtain ⟨p', hq, hq'⟩ := hend b (by simpa using (hγ (mem_range_self 1)).2)
    refine (hp'.trans hq'.symm).congr (Topology.homotopic_of_isSimplyConnected hBs _ _ (fun t => ?_)
      fun t => (hγ (mem_range_self t)).1)
    rw [Path.trans_apply]
    split
    exacts [hp _, hq _]
  · have e : (Path.Homotopic.Quotient.mk (Path.refl _)).trans (δ' _) =
        (δ _).trans (Path.Homotopic.Quotient.mk (Path.refl _)) :=
      hδ' _ (i, stdSimplex.vertex l) rfl l (Path.refl _) (Path.refl _) fun _ => rfl
    simpa using e

end FurtherTheorems.GraphHQFT

end

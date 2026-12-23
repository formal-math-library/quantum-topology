import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Links2.Proofs.Diagram.Erasure
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Normalise
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps

/-!
# First Reidemeister moves with ordered crossings

The proofs about Khovanov homology describe a first Reidemeister move between oriented diagrams by
the data `Canon.LinkHomology.ReidemeisterOneData D D'`: the crossings of `D'` are those of `D`, in
their order and with their signs, followed by the crossing of the curl.  Officially a curl is added
by `Diagram.PD.AddsCurl`, whatever the numbering of the crossings.  The data exist exactly when,
after a renumbering of its crossings, `D'` is officially `D` with a curl added and with the
directions of the strands kept; the sign of the curl is the sign of its crossing.

## Main results

* `Published2.Links.FirstMove.exists_data_iff`: the data and the addition of a curl that carries the
  directions.
* `Published2.Links.FirstMove.addsCurl_iff`: the data and `Diagram.PD.AddsCurl`.
-/

namespace Published2.Links.FirstMove

open _root_.Diagram PD
open Published2.Links.Diagram
open Canon (LinkDiagram UnorientedDiagram)
open Canon.LinkHomology (ReidemeisterOneData)

variable {D D' : LinkDiagram}

/-- The loop of a curl starts at an even slot exactly when the crossing is positive. -/
theorem isOver_of_isKink {c : Fin D.numCrossings} {s : Fin 4} (h : D.IsKink c s) :
    decide (s = 1 ∨ s = 3) = !D.isPositive c := by
  have h1 := D.edge_outgoing (c, s)
  rw [show D.edge (c, s) = (c, s + 1) from h] at h1
  have key : ∀ (p : Bool) (s : Fin 4), ![false, p, true, !p] (s + 1) = !(![false, p, true, !p] s) →
    decide (s = 1 ∨ s = 3) = !p := by decide
  exact key _ _ h1

/-- If a crossing of one oriented code is matched with a crossing of another so that the upper
strands and the directions agree, then the slots are matched without a turn and the signs agree. -/
theorem eq_zero_of_out_eq : ∀ (p q : Bool) (r : Fin 4),
    (∀ i : Fin 4, ![false, q, true, !q] (i + r) = ![false, p, true, !p] i) →
    (∀ i : Fin 4, decide (i + r = 1 ∨ i + r = 3) = decide (i = 1 ∨ i = 3)) → r = 0 ∧ p = q := by
  decide

/-- Once the crossings are numbered so that the curl comes last, a kink and its erasure are the data
of a first move. -/
theorem exists_data_of_isErasure {a : Fin D'.numCrossings} {s : Fin 4}
    {f : Fin D.numCrossings → Fin D'.numCrossings} (hk : D'.IsKink a s)
    (he : D'.IsErasure {a} D.toUnorientedDiagram f)
    (hs : ∀ c, D.isPositive c = D'.isPositive (f c)) :
    ∃ E' : LinkDiagram, E'.IsIso D' ∧ ∃ M : ReidemeisterOneData D E',
      E'.isPositive M.crossing = D'.isPositive a := by
  classical
  have hcard : D.numCrossings + 1 = D'.numCrossings := he.numCrossings_add
  have hsurj : Function.Surjective (Fin.snoc f a : Fin (D.numCrossings + 1) → _) := by
    intro x
    by_cases hx : x ∈ ({a} : Finset _)
    · exact ⟨Fin.last _, by simp [Finset.mem_singleton.1 hx]⟩
    · obtain ⟨y, rfl⟩ := (he.mem_range x).2 hx
      exact ⟨y.castSucc, by simp⟩
  let σ : Fin D'.numCrossings ≃ Fin (D.numCrossings + 1) := (Equiv.ofBijective _
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hcard]⟩)).symm
  have hold : ∀ y, σ (f y) = y.castSucc := fun y => σ.symm.injective (by simp [σ])
  have hnew : σ a = Fin.last _ := σ.symm.injective (by simp [σ])
  have key : ∀ (b : Fin (D.numCrossings + 1)) (g : Fin D.numCrossings → Fin (D.numCrossings + 1)),
      σ a = b → σ ∘ f = g → (D'.renumber σ).IsKink b s ∧
        (D'.renumber σ).IsErasure {b} D.toUnorientedDiagram g := by
    rintro _ _ rfl rfl
    refine ⟨(LinkDiagram.renumber_edge σ (a, s)).trans (by
      rw [show D'.edge (a, s) = (a, s + 1) from hk]; rfl), ?_⟩
    have hm : ({a} : Finset _).map σ.toEmbedding = {σ a} := Finset.map_singleton _ _
    exact hm ▸ LinkDiagram.isErasure_renumber σ he
  obtain ⟨hk', he'⟩ := key (Fin.last _) Fin.castSucc hnew (funext hold)
  refine ⟨D'.renumber σ, LinkDiagram.isIso_renumber σ |>.symm, ⟨rfl, s, hk', he', fun c => ?_⟩, ?_⟩
  · show D.isPositive c = D'.isPositive (σ.symm c.castSucc)
    rw [← hold, σ.symm_apply_apply]
    exact hs c
  · show D'.isPositive (σ.symm (Fin.last _)) = D'.isPositive a
    rw [← hnew, σ.symm_apply_apply]

/-- Isomorphic oriented codes are renumberings of each other. -/
theorem exists_eq_renumber {E : LinkDiagram} (h : E.IsIso D) :
    ∃ (n : ℕ) (σ : Fin E.numCrossings ≃ Fin n), D = E.renumber σ := by
  obtain ⟨⟨n, k, edge, h1, h2⟩, pos, h3⟩ := D
  obtain ⟨hl, (σ : Fin E.numCrossings ≃ Fin n), hp, he⟩ := h
  refine ⟨n, σ, ?_⟩
  obtain rfl : E.numFreeCircles = k := hl
  obtain rfl : pos = fun c => E.isPositive (σ.symm c) :=
    funext fun c => by simpa using hp (σ.symm c)
  obtain rfl : edge = (E.renumber σ).edge := Equiv.ext fun x => by
    obtain ⟨y, rfl⟩ := (σ.prodCongr (Equiv.refl (Fin 4))).surjective x
    exact ((LinkDiagram.renumber_edge σ y).trans (he y)).symm
  rfl

/-- **First moves with ordered crossings.** For planar oriented diagrams, `D'` has a renumbering
with the data of a first move from `D` exactly when `D'` is officially `D` with a curl added, the
directions of the strands being kept. The sign of the curl is that of its crossing. -/
theorem exists_data_iff (hD : D.IsPlanar) (hD' : D'.IsPlanar) (positive : Bool) :
    (∃ E' : LinkDiagram, E'.IsIso D' ∧ ∃ M : ReidemeisterOneData D E',
      E'.isPositive M.crossing = positive) ↔
    ∃ d : (ofUnoriented D'.toUnorientedDiagram hD').Dart,
      (ofUnoriented D'.toUnorientedDiagram hD').edge d =
        (ofUnoriented D'.toUnorientedDiagram hD').rot d ∧
      (ofUnoriented D'.toUnorientedDiagram hD').isOver d = !positive ∧
      (ofUnoriented D'.toUnorientedDiagram hD').ErasesCarrying [d.1]
        (ofUnoriented D.toUnorientedDiagram hD) (ofLinkOrientation D' hD').out
        (ofLinkOrientation D hD).out := by
  constructor
  · rintro ⟨E', hE', M, rfl⟩
    obtain ⟨n, σ, rfl⟩ := exists_eq_renumber hE'
    have hk : (E'.renumber σ).IsKink (σ M.crossing) M.s :=
      (LinkDiagram.renumber_edge σ (M.crossing, M.s)).trans (by
        rw [show E'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) from M.isKink]; rfl)
    have hm : ({M.crossing} : Finset _).map σ.toEmbedding = {σ M.crossing} :=
      Finset.map_singleton _ _
    have he : (E'.renumber σ).IsErasure {σ M.crossing} D.toUnorientedDiagram (σ ∘ M.old) :=
      hm ▸ LinkDiagram.isErasure_renumber σ M.isErasure
    have hs : ∀ c, (E'.renumber σ).isPositive (σ c) = E'.isPositive c := fun c =>
      congrArg E'.isPositive (σ.symm_apply_apply c)
    refine ⟨(σ M.crossing, M.s), hk, ?_, σ ∘ M.old, fun _ => 0,
      (erasesVia_zero_iff hD' hD (List.nodup_singleton _)).2 he, fun x i => ?_⟩
    · rw [isOver_ofUnoriented]
      exact (isOver_of_isKink hk).trans (congrArg not (hs _))
    · rw [add_zero]
      exact congrArg (fun p => (![false, p, true, !p] : Fin 4 → Bool) i)
        ((hs _).trans (M.isPositive_eq x).symm)
  · rintro ⟨⟨a, s⟩, hk, ho, f, r, he, hout⟩
    have hr : ∀ x, r x = 0 ∧ D.isPositive x = D'.isPositive (f x) := fun x =>
      eq_zero_of_out_eq _ _ _ (hout x) fun i => by
        have h := he.2.2.2.2 x i
        rwa [isOver_ofUnoriented, isOver_ofUnoriented] at h
    obtain rfl : r = fun _ => 0 := funext fun x => (hr x).1
    obtain ⟨E', hE', M, hM⟩ := exists_data_of_isErasure hk
      ((erasesVia_zero_iff hD' hD (List.nodup_singleton a)).1 he) fun x => (hr x).2
    refine ⟨E', hE', M, hM.trans ?_⟩
    have h := (isOver_of_isKink hk).symm.trans ((isOver_ofUnoriented _ hD' (a, s)).symm.trans ho)
    simpa using h

/-- **First moves with ordered crossings and curls.** For a planar unoriented diagram `K` and a
planar oriented diagram `D'`, officially `D'` is `K` with a curl added exactly when some orientation
of `K` and some renumbering of `D'` have the data of a first move. -/
theorem addsCurl_iff {K : UnorientedDiagram} (hK : K.IsPlanar) (hD' : D'.IsPlanar)
    (positive : Bool) :
    AddsCurl positive (ofUnoriented K hK) (ofUnoriented D'.toUnorientedDiagram hD') ↔
      ∃ D E' : LinkDiagram, D.toUnorientedDiagram.IsIso K ∧ E'.IsIso D' ∧
        ∃ M : ReidemeisterOneData D E', E'.isPositive M.crossing = positive := by
  constructor
  · rintro ⟨⟨a, s⟩, hk, ho, he⟩
    obtain ⟨K₁, f, hK₁, he⟩ := (erases_iff hD' hK (List.nodup_singleton a)).1 he
    -- the strands of the smaller diagram keep their directions
    let D : LinkDiagram :=
      { K₁ with
        isPositive := fun c => D'.isPositive (f c)
        edge_outgoing := fun x => by
          have h := (ofLinkOrientation D' hD').out_straightened [a] (Prod.map f id x)
          rw [straightened_of_isErasure hD' he x] at h
          exact h }
    obtain ⟨E', hE', M, hM⟩ := exists_data_of_isErasure (D := D) hk he fun _ => rfl
    refine ⟨D, E', hK₁, hE', M, hM.trans ?_⟩
    have h := (isOver_of_isKink hk).symm.trans ((isOver_ofUnoriented _ hD' (a, s)).symm.trans ho)
    simpa using h
  · rintro ⟨D, E', hD, hE', hM⟩
    have hDp : D.IsPlanar := hD.isPlanar_iff.2 hK
    obtain ⟨d, hk, ho, f, r, he, -⟩ := (exists_data_iff hDp hD' positive).1 ⟨E', hE', hM⟩
    obtain ⟨e, q, hq⟩ := (iso_iff _ _).1 (hD.iso_ofUnoriented hDp hK)
    exact ⟨d, hk, ho, _, _, ErasesVia.comp_isIsoVia he hq⟩

end Published2.Links.FirstMove

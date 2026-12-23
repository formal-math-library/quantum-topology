/-
Every list of cells presents a surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Model
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Places

/-!
# The surface of a list

Every list that satisfies the conditions on lists of cells presents a surface: its discs and annuli
are standard ones, with the slots of each word at equal distances on the outer circle.

## Main results

* `FurtherNotions.SurfaceStrata.exists_surface_presents`: the surface.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Filter Function Set Topology

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {l : CellList α β}

/-- The items of a disc or an annulus describe a component with its special points and branes. -/
theorem Shape.ListedBy.describes {S : BorderedNodalSurface α β} {slot : Special S → ℕ}
    {brane : Fin S.holes → Circle → L} {i : Fin S.holes} {C : Shape β} {g : CellList α β}
    (hC : C.ListedBy g) {r : Fin C.word.length → Special S}
    (hr : ∀ j, place S (r j) = (i, C.point j)) (hr' : ∀ s, (place S s).1 = i → s ∈ range r)
    (hs : ∀ j, slot (r j) = C.word[(j : ℕ)].1) (hb : brane i = C.brane)
    (hdisc : C.annulus = none → BoundsDisc S.coords i)
    (hann : ∀ o, C.annulus = some (some o) → IsCutEnd S o i 1)
    (hexc : C.annulus = some none → S.IsExceptionalAnnulus i ∧ ∃ j ≠ i,
      S.coords.point j ∈ connectedComponent (S.coords.point i) ∧ brane j 1 = C.inner) :
    Describes S slot brane i g := by
  have hrim : IsRim S i 1 (List.ofFn r) := by
    refine ⟨List.pairwise_ofFn.2 fun j k hjk => ?_, fun s => ?_⟩
    · rw [hr, hr]
      exact angleDiff_point_lt hjk k.2
    · rw [List.mem_ofFn]
      refine ⟨?_, hr' s⟩
      rintro ⟨j, rfl⟩
      rw [hr]
  have hw : (List.ofFn r).map (letter S slot brane) = letters C.word := by
    rw [List.map_ofFn]
    refine .trans (congrArg List.ofFn (funext fun j => ?_))
      ((List.map_ofFn ..).symm.trans (congrArg _ List.ofFn_getElem))
    exact Prod.ext (hs j) (congrArg some (by rw [hr, hb, brane_point j.2]))
  have hone (h : C.marked = false) : brane i 1 = C.outer := hb ▸ hC.brane_one h
  cases hC with
  | freeDisc b =>
    obtain rfl : brane i 1 = b := hone rfl
    exact .freeDisc (hdisc rfl) hrim
  | disc p w =>
    have hcons := List.ofFn_succ (f := r)
    rw [← hw, hcons]
    exact .disc (hdisc rfl) (hcons ▸ hrim)
  | annulus o p w =>
    have hcons := List.ofFn_succ (f := r)
    rw [← hw, hcons]
    exact .annulus (hann o rfl) (hcons ▸ hrim) ((congrArg Prod.snd (hr 0)).trans (point_zero rfl))
  | @freeAnnulus _ b _ _ _ _ h hx =>
    obtain rfl : brane i 1 = b := hone rfl
    rw [← hw]
    refine .freeAnnulus (hann _ rfl) hrim (fun ⟨s, hs⟩ => ?_) hx
    obtain ⟨j, rfl⟩ := hr' s (congrArg Prod.fst hs)
    exact point_ne_one rfl j.2 (congrArg Prod.snd ((hr j).symm.trans hs))
  | @exceptional b _ _ _ _ hx =>
    obtain ⟨h, j, hj, hj', rfl⟩ := hexc rfl
    obtain rfl : brane i 1 = b := hone rfl
    exact .exceptional h hj hj' hx

/-- **Every list of cells presents a surface.** -/
theorem exists_surface_presents (hα : α.numClosed = 0) (h : l.IsSurface) :
    ∃ S : BorderedNodalSurface α β, Presents S l := by
  obtain ⟨D⟩ := exists_sorting hα h
  obtain ⟨e, he⟩ := D.exists_equiv h.toIsNodal
  choose ann hann hann' using D.existsUnique_annulus h.toIsNodal
  -- the places of the special points
  let P (q : Σ k, Fin (D.shape k).word.length) : Fin D.pieces × Circle :=
    (q.1, (D.shape q.1).point q.2)
  have hP : Injective P := by
    rintro ⟨k, i⟩ ⟨k', j⟩ h
    obtain rfl : k = k' := congrArg Prod.fst h
    have := congrArg (Circle.angleDiff 1) (congrArg Prod.snd h)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd this (Shape.angleDiff_point_lt hij j.2).ne
    · rfl
    · exact absurd this (Shape.angleDiff_point_lt hij i.2).ne'
  have hlabel (k ζ) (hζ : (k, ζ) ∉ range fun s => P (e s)) :
      ∀ᶠ η in 𝓝 ζ, (D.shape k).brane η = (D.shape k).brane ζ :=
    Shape.eventually_brane fun j hj hjζ => hζ ⟨e.symm ⟨k, j, hj⟩, by simp [P, hjζ]⟩
  -- the branes on their two sides
  have hg (k) (x) (hx : x ∈ D.items k) : x ∈ l := D.mem_iff.2 (.inl ⟨k, hx⟩)
  have hlab (s) := he s ▸ (D.listedBy (e s).1).labels h.toIsNodal (hg _) (e s).2.2
  have hbefore (s) {b} (hb : l.labelBefore (D.slot s) = some b) :
      Before (D.shape (P (e s)).1).brane (P (e s)).2 b :=
    (D.listedBy _).before h.toIsNodal (hg _) (e s).2.2 (by rwa [he])
  have hafter (s) {b} (hb : l.labelAfter (D.slot s) = some b) :
      After (D.shape (P (e s)).1).brane (P (e s)).2 b :=
    (D.listedBy _).after h.toIsNodal (hg _) (e s).2.2 (by rwa [he])
  have hin (o) := (h.toIsNodal.openIn_labels _ _ (D.mem_iff.2 (.inr (.inr (.inl ⟨o, rfl⟩))))).imp
    (hbefore (.inl o)) (hafter (.inl o))
  have hout (o) := (h.toIsNodal.openOut_labels _ _ (D.mem_iff.2 (.inr (.inr (.inr ⟨o, rfl⟩))))).imp
    (hbefore (.inr (.inl o))) (hafter (.inr (.inl o)))
  have hnode (k u) : ∃ b,
      Before (D.shape (P (e (.inr (.inr (k, u))))).1).brane (P (e (.inr (.inr (k, u))))).2 b ∧
      After (D.shape (P (e (.inr (.inr (k, !u))))).1).brane (P (e (.inr (.inr (k, !u))))).2 b := by
    have := h.toIsNodal.edge_labels _ _ (D.mem_iff.2 (.inr (.inl ⟨k, rfl⟩)))
    have hu : l.labelAfter (D.slot (.inr (.inr (k, !u)))) =
        l.labelBefore (D.slot (.inr (.inr (k, u)))) := by
      cases u
      exacts [this.1, this.2]
    exact ⟨_, hbefore _ (hu.symm.trans (hlab _).1), hafter _ (hlab _).1⟩
  -- exceptional annuli have no special points, and discs with nodes have three
  have hB (k) (hk : (D.shape k).annulus ≠ none) (hk' : ∀ o, ann o ≠ k) (s) : (P (e s)).1 ≠ k := by
    rintro rfl
    obtain ⟨_ | o, ho⟩ := Option.ne_none_iff_exists'.1 hk
    · have key {C : Shape β} {g : CellList α β} (h : C.ListedBy g) (hC : C.annulus = some none) :
          C.word = [] := by
        cases h <;> simp at hC ⊢
      exact absurd (List.length_eq_zero_iff.2 (key (D.listedBy _) ho)) (e s).2.pos.ne'
    · exact hk' o (hann' o _ ho).symm
  have hstable (k) (hk : (D.shape k).annulus = none) (hp : ∃ p, (P (e (.inr (.inr p)))).1 = k) :
      3 ≤ Nat.card {s // (P (e s)).1 = k} := by
    rw [Nat.card_congr ((e.subtypeEquiv (q := fun q => q.1 = k) fun s => Iff.rfl).trans
      (Equiv.sigmaSubtype k)), Nat.card_eq_fintype_card, Fintype.card_fin]
    obtain ⟨⟨i, u⟩, rfl⟩ := hp
    have : D.slot (.inr (.inr (i, u))) ∈ (D.shape (e (.inr (.inr (i, u)))).1).word.map Prod.fst :=
      he _ ▸ List.mem_map_of_mem (List.getElem_mem _)
    refine D.three_le _ hk i ?_
    cases u
    exacts [.inr this, .inl this]
  obtain ⟨S, hole, τ, hplace, houter, hinner, hcomp, hclosed, hdisc, hexc⟩ :=
    exists_surface hα (B := {k | (D.shape k).annulus ≠ none}) (pos := fun s => P (e s))
      (outer := fun k => (D.shape k).brane) (inner := fun k => (D.shape k).inner)
      ⟨fun o => ⟨ann o, by simp [hann]⟩, fun o o' ho => by
        have := hann o
        simp only [Subtype.mk.injEq] at ho
        rw [ho, hann] at this
        simpa [eq_comm] using this⟩
      (hP.comp e.injective) hlabel hin hout hnode
      (fun k hk => hB k k.2 fun o ho => hk ⟨o, Subtype.ext ho⟩) fun k hk => hstable k (not_not.1 hk)
  let σ : (Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin D.nodes × Bool) ≃ Special S :=
    .sumCongr (.refl _) (.sumCongr (.refl _) (.prodCongr τ (.refl _)))
  replace hplace (s) : place S (σ s) = (hole (.inl (P (e s)).1), (P (e s)).2) := hplace s
  let brane (i : Fin S.holes) (ζ : Circle) : L :=
    Sum.elim (fun k => (D.shape k).brane ζ) (fun k : {k | (D.shape k).annulus ≠ none} =>
      (D.shape k).inner) (hole.symm i)
  have hdescribes (k) : Describes S (D.slot ∘ σ.symm) brane (hole (.inl k)) (D.items k) := by
    refine (D.listedBy k).describes (r := fun j => σ (e.symm ⟨k, j⟩)) (fun j => ?_) (fun s hs => ?_)
      (fun j => ?_) (by simp [brane]) (fun h => hdisc k fun h' => h' h)
      (fun o ho => hann' o k ho ▸ (hclosed o).2) fun hk => ?_
    · rw [hplace, e.apply_symm_apply]
    · obtain ⟨q, rfl⟩ := (e.symm.trans σ).surjective s
      obtain rfl : q.1 = k := by simpa [hplace] using hs
      exact ⟨q.2, rfl⟩
    · rw [comp_apply, σ.symm_apply_apply, ← he]
      exact congrArg (fun q => (D.shape q.1).word[(q.2 : ℕ)].1) (e.apply_symm_apply ⟨k, j⟩)
    · obtain ⟨h1, h2⟩ := hexc ⟨k, by simp [hk]⟩ (by
        rintro ⟨o, ho⟩
        have := hann o
        rw [show ann o = k from congrArg Subtype.val ho, hk] at this
        simp at this)
      exact ⟨h1, _, by simp, h2, by simp [brane]⟩
  refine ⟨S, ⟨{
    slot := D.slot ∘ σ.symm
    brane := brane
    hole := Finset.univ.map (.trans .inl hole.toEmbedding)
    items := fun i => Sum.elim D.items (fun _ => []) (hole.symm i)
    edge := fun i => .edge (D.edge (τ.symm i)).1 (D.edge (τ.symm i)).2
    nodup := h.nodup_slots
    after := fun i _ ζ => ?_
    existsUnique_hole := fun x => ?_
    describes := fun i hi => ?_
    joins := fun k => .inl rfl
    eq_sum := ?_ }⟩⟩
  · obtain ⟨k | k, rfl⟩ := hole.surjective i
    · simp only [houter, brane, Equiv.symm_apply_apply]
      exact after_arcLetter ζ
    · exact .of_forall fun t => (hinner k _).trans (by simp [brane])
  · obtain ⟨k, hk, hk'⟩ := hcomp x
    exact ⟨hole (.inl k), ⟨Finset.mem_map_of_mem _ (Finset.mem_univ k), hk⟩, fun i ⟨hi, hi'⟩ => by
      obtain ⟨k', -, rfl⟩ := Finset.mem_map.1 hi
      exact congrArg (fun k => hole (.inl k)) (hk' k' hi')⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
    simpa using hdescribes k
  · rw [D.eq_sum, Finset.sum_map, ← Equiv.sum_comp τ.symm]
    simp [σ, Sorting.slot]

end FurtherNotions.SurfaceStrata

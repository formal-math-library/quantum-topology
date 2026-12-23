import Canon.Lemmas.Links2.Proofs.Diagram.Erasure

/-!
# The first and second Reidemeister moves of codes

In the proofs a move takes a kink, two opposite kinks or a bigon out of a code,
`Canon.UnorientedDiagram.IsReidemeisterOne`, `IsFramedReidemeisterOne` and `IsReidemeisterTwo`, and
the crossings that stay keep their slots. Officially the same pieces are added to a code, up to a
relabelling, by `Diagram.PD.AddsCurl`, `AddsTwoCurls` and `AddsBigon`. For planar codes the moves
agree.

## Main results

* `Published2.Links.Diagram.addsCurl_iff`: kinks of either sign.
* `Published2.Links.Diagram.exists_addsCurl_iff`: the first move.
* `Published2.Links.Diagram.addsTwoCurls_iff`: the framed first move.
* `Published2.Links.Diagram.addsBigon_iff`: the second move.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (UnorientedDiagram)

variable {L K : UnorientedDiagram} (hL : L.IsPlanar) (hK : K.IsPlanar)

/-- The slots of the over strand are the odd ones. -/
theorem isOver_eq_iff_mod_two (x : Fin L.numCrossings × Fin 4) (b : Bool) :
    (ofUnoriented L hL).isOver x = b ↔ (x.2 : ℕ) % 2 = b.toNat := by
  have key : ∀ (i : Fin 4) (b : Bool),
      decide (i = 1 ∨ i = 3) = b ↔ (i : ℕ) % 2 = b.toNat := by decide
  exact (Iff.of_eq (congrArg (· = b) (isOver_ofUnoriented L hL x))).trans (key x.2 b)

/-- **Curls.** The labelled code of `L` is that of `K` with a curl of the given sign added exactly
when taking a kink out of `L`, at an even slot for a positive curl and at an odd one for a negative
curl, gives a code isomorphic to `K`. -/
theorem addsCurl_iff (positive : Bool) :
    AddsCurl positive (ofUnoriented K hK) (ofUnoriented L hL) ↔
      ∃ (K₁ : UnorientedDiagram) (c : Fin L.numCrossings) (s : Fin 4)
        (e : Fin K₁.numCrossings → Fin L.numCrossings), K₁.IsIso K ∧ L.IsKink c s ∧
        (s : ℕ) % 2 = (!positive).toNat ∧ L.IsErasure {c} K₁ e := by
  constructor
  · rintro ⟨⟨c, s⟩, hk, ho, he⟩
    obtain ⟨K₁, f, hK₁, he⟩ := (erases_iff hL hK (List.nodup_singleton c)).1 he
    exact ⟨K₁, c, s, f, hK₁, hk, (isOver_eq_iff_mod_two hL (c, s) _).1 ho, he⟩
  · rintro ⟨K₁, c, s, f, hK₁, hk, ho, he⟩
    exact ⟨(c, s), hk, (isOver_eq_iff_mod_two hL (c, s) _).2 ho,
      (erases_iff hL hK (List.nodup_singleton c)).2 ⟨K₁, f, hK₁, he⟩⟩

/-- **The first Reidemeister move.** The labelled code of `L` is that of `K` with some curl added
exactly when `L` with one kink taken out is isomorphic to `K`. -/
theorem exists_addsCurl_iff :
    (∃ positive, AddsCurl positive (ofUnoriented K hK) (ofUnoriented L hL)) ↔
      ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L.IsReidemeisterOne K₁ := by
  simp only [addsCurl_iff]
  constructor
  · rintro ⟨_, K₁, c, s, e, h, hk, -, he⟩
    exact ⟨K₁, h, c, s, e, hk, he⟩
  · rintro ⟨K₁, h, c, s, e, hk, he⟩
    have key : ∀ s : Fin 4, (s : ℕ) % 2 = (!decide ((s : ℕ) % 2 = 0)).toNat := by decide
    exact ⟨_, K₁, c, s, e, h, hk, key s, he⟩

/-- Two slots lie on different strands exactly when their parities differ. -/
private theorem isOver_ne_iff (x y : Fin L.numCrossings × Fin 4) :
    (ofUnoriented L hL).isOver x ≠ (ofUnoriented L hL).isOver y ↔
      (x.2 : ℕ) % 2 ≠ (y.2 : ℕ) % 2 := by
  have key : ∀ i j : Fin 4, decide (i = 1 ∨ i = 3) ≠ decide (j = 1 ∨ j = 3) ↔
    (i : ℕ) % 2 ≠ (j : ℕ) % 2 := by decide
  exact (Iff.of_eq (congrArg₂ (· ≠ ·) (isOver_ofUnoriented L hL x)
    (isOver_ofUnoriented L hL y))).trans (key x.2 y.2)

/-- Erasing two different crossings, up to an isomorphism of the smaller code. -/
private theorem erases_pair_iff {c d : Fin L.numCrossings} (h : c ≠ d) :
    (ofUnoriented L hL).Erases [c, d] (ofUnoriented K hK) ↔
      ∃ (K₁ : UnorientedDiagram) (f : Fin K₁.numCrossings → Fin L.numCrossings),
        K₁.IsIso K ∧ L.IsErasure {c, d} K₁ f := by
  have := erases_iff hL hK (cs := [c, d]) (by simpa using h)
  rwa [show ([c, d] : List (Fin L.numCrossings)).toFinset = {c, d} by simp] at this

/-- **The framed first move.** The labelled code of `L` is that of `K` with two opposite curls added
one after the other exactly when `L` with two such kinks taken out is isomorphic to `K`. -/
theorem addsTwoCurls_iff :
    AddsTwoCurls (ofUnoriented K hK) (ofUnoriented L hL) ↔
      ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L.IsFramedReidemeisterOne K₁ := by
  have hedge : ∀ (c d : Fin L.numCrossings) (s t : Fin 4),
      L.edge (c, s + 1 + 2) = (d, t + 2) ↔ L.edge (c, s + 3) = (d, t + 2) := fun c d s t => by
    rw [add_assoc]
    rfl
  constructor
  · rintro ⟨⟨c, s⟩, ⟨d, t⟩, hne, hk, hk', hcd, ho, he⟩
    obtain ⟨K₁, f, hK₁, he⟩ := (erases_pair_iff hL hK hne).1 he
    exact ⟨K₁, hK₁, c, d, s, t, f, hne, hk, hk', (hedge c d s t).1 hcd,
      (isOver_ne_iff hL _ _).1 ho, he⟩
  · rintro ⟨K₁, hK₁, c, d, s, t, f, hne, hk, hk', hcd, ho, he⟩
    exact ⟨(c, s), (d, t), hne, hk, hk', (hedge c d s t).2 hcd,
      (isOver_ne_iff hL (c, s) (d, t)).2 ho, (erases_pair_iff hL hK hne).2 ⟨K₁, f, hK₁, he⟩⟩

/-- **The second Reidemeister move.** The labelled code of `L` is that of `K` with a bigon added
exactly when `L` with one removable bigon taken out is isomorphic to `K`. -/
theorem addsBigon_iff :
    AddsBigon (ofUnoriented K hK) (ofUnoriented L hL) ↔
      ∃ K₁ : UnorientedDiagram, K₁.IsIso K ∧ L.IsReidemeisterTwo K₁ := by
  have hpar : ∀ s t : Fin 4, ((s : ℕ) % 2 ≠ (t : ℕ) % 2 ↔ ((s + 1 : Fin 4) : ℕ) % 2 = (t : ℕ) % 2) ∧
      s + 1 + 3 = s ∧ s + 3 + 1 = s := by decide
  constructor
  · rintro ⟨⟨c, s⟩, ⟨d, t⟩, hne, hcd, hdc, ho, he⟩
    obtain ⟨K₁, f, hK₁, he⟩ := (erases_pair_iff hL hK hne).1 he
    let i : Fin 4 := s
    refine ⟨K₁, hK₁, c, d, i + 1, t, f, ⟨hne, hcd, ?_,
      (hpar s t).1.1 ((isOver_ne_iff hL _ _).1 ho)⟩, he⟩
    exact (congrArg (fun i : Fin 4 => L.edge (c, i)) (hpar s t).2.1).trans
      ((congrArg L.edge hdc.symm).trans (L.edge_edge _))
  · rintro ⟨K₁, hK₁, c, d, s, t, f, ⟨hne, hcd, hdc, ho⟩, he⟩
    let x : Fin L.numCrossings × Fin 4 := (c, s + 3)
    let y : Fin L.numCrossings × Fin 4 := (d, t)
    have hs : s + 3 + 1 = s := (hpar s t).2.2
    refine ⟨x, y, hne, (congrArg (fun i => L.edge (c, i)) hs).trans hcd,
      (congrArg L.edge hdc.symm).trans (L.edge_edge _), (isOver_ne_iff hL x y).2 ?_,
      (erases_pair_iff hL hK hne).2 ⟨K₁, f, hK₁, he⟩⟩
    exact (hpar (s + 3) t).1.2 (hs.symm ▸ ho)

end Published2.Links.Diagram

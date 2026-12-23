import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.SmoothedFlip
import Canon.Lemmas.Links2.Proofs.Diagram.Relabelling

/-!
# Oriented moves of relabelled codes

The oriented Reidemeister moves of labelled codes `Diagram.PD` do not depend on the names of the
crossings and of the darts.

## Main results

* `IsOrientedMove.of_isoCarrying`: a move of a given oriented form may be applied to relabelled
  codes.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

section Carry

variable {P P₁ Q Q₁ : PD} {e : P.Crossing ≃ P₁.Crossing} {q : P.Crossing → ZMod 4}
  {e' : Q.Crossing ≃ Q₁.Crossing} {q' : Q.Crossing → ZMod 4} {dir : P.Dart → Bool}
  {dir₁ : P₁.Dart → Bool} {dir' : Q.Dart → Bool} {dir₁' : Q₁.Dart → Bool}

/-- The erasure of crossings of an oriented code is carried along by relabellings. -/
theorem ErasesCarrying.of_isIsoVia {cs : List Q.Crossing} (h : Q.ErasesCarrying cs P dir' dir)
    (he : P.IsIsoVia P₁ e q) (hd : ∀ d, dir₁ (he.dartEquiv d) = dir d)
    (he' : Q.IsIsoVia Q₁ e' q') (hd' : ∀ d, dir₁' (he'.dartEquiv d) = dir' d) :
    Q₁.ErasesCarrying (cs.map e') P₁ dir₁' dir₁ := by
  obtain ⟨f, r, h, hdir⟩ := h
  refine ⟨_, _, ErasesVia.comp_isIsoVia (ErasesVia.of_isIsoVia h he') he, fun y i => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨i, rfl⟩ : ∃ j, i = j + q x := ⟨i - q x, (sub_add_cancel i _).symm⟩
  have h1 := hd' (f x, i + r x)
  rw [hdir, ← hd (x, i)] at h1
  simp only [IsIsoVia.dartEquiv_apply] at h1
  simp only [Function.comp_apply, e.symm_apply_apply, ← h1]
  exact congrArg dir₁' (Prod.ext rfl (by ring))

/-- The flip of a triangle of an oriented code is carried along by relabellings. -/
theorem FlipsAtCarrying.of_isIsoVia {a b c : P.Dart} (h : P.FlipsAtCarrying a b c Q dir dir')
    (he : P.IsIsoVia P₁ e q) (hd : ∀ d, dir₁ (he.dartEquiv d) = dir d)
    (he' : Q.IsIsoVia Q₁ e' q') (hd' : ∀ d, dir₁' (he'.dartEquiv d) = dir' d) :
    P₁.FlipsAtCarrying (he.dartEquiv a) (he.dartEquiv b) (he.dartEquiv c) Q₁ dir₁ dir₁' := by
  obtain ⟨hloops, e₀, r₀, hedge, hover, hdir⟩ := h
  have hflip : ∀ d, P₁.flipEdge (he.dartEquiv a) (he.dartEquiv b) (he.dartEquiv c)
      (he.dartEquiv d) = he.dartEquiv (P.flipEdge a b c d) := fun d => by
    have hT := LinkPoly.Descent.apply_trianglePerm he.dartEquiv.injective
      (fun d => (he.rot_dartEquiv d).symm) (fun d => (he.opp_dartEquiv d).symm) a b c
    have hT' : (P₁.trianglePerm (he.dartEquiv a) (he.dartEquiv b) (he.dartEquiv c)).symm
        (he.dartEquiv d) = he.dartEquiv ((P.trianglePerm a b c).symm d) := by
      rw [Equiv.symm_apply_eq, ← hT, Equiv.apply_symm_apply]
    rw [flipEdge, hT', he.edge_dartEquiv, ← hT, flipEdge]
  let E : P₁.Crossing ≃ Q₁.Crossing := e.symm.trans (e₀.trans e')
  let R : P₁.Crossing → ZMod 4 := fun y =>
    r₀ (e.symm y) + q' (e₀ (e.symm y)) - q (e.symm y)
  have hE : ∀ d : P.Dart, ((E (he.dartEquiv d).1, (he.dartEquiv d).2 + R (he.dartEquiv d).1) :
      Q₁.Dart) = he'.dartEquiv (e₀ d.1, d.2 + r₀ d.1) := fun d => by
    simp only [E, R, IsIsoVia.dartEquiv_apply, Equiv.trans_apply, e.symm_apply_apply]
    exact Prod.ext rfl (by ring)
  refine ⟨(he.loops_eq.symm.trans hloops).trans he'.loops_eq, E, R, fun y j => ?_, fun y j => ?_,
    fun y j => ?_⟩ <;> obtain ⟨d, hd₁⟩ := he.dartEquiv.surjective (y, j)
  · have h := congrArg Q₁.edge (hE d)
    rw [he'.edge_dartEquiv, hedge, ← hE, ← hflip, hd₁] at h
    exact h
  · have h := congrArg Q₁.isOver (hE d)
    rw [he'.isOver_dartEquiv, hover, ← he.isOver_dartEquiv, hd₁] at h
    exact h
  · have h := congrArg dir₁' (hE d)
    rw [hd', hdir, ← hd, hd₁] at h
    exact h

end Carry

/-- **Oriented moves do not depend on the labels.** If two oriented codes differ by a move of an
oriented form, then so do their relabellings that respect the directions. -/
theorem IsOrientedMove.of_isoCarrying {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X X₁ Y Y₁ : Σ P : PD, P.Orientation} (h : IsOrientedMove τ X Y)
    (hX : IsoCarrying X.1 X₁.1 X.2.out X₁.2.out) (hY : IsoCarrying Y.1 Y₁.1 Y.2.out Y₁.2.out) :
    IsOrientedMove τ X₁ Y₁ := by
  obtain ⟨hl, e, q, h1, h2, h3⟩ := hX
  obtain ⟨hl', e', q', h1', h2', h3'⟩ := hY
  have he : X.1.IsIsoVia X₁.1 e q := ⟨hl, h1, h2⟩
  have he' : Y.1.IsIsoVia Y₁.1 e' q' := ⟨hl', h1', h2'⟩
  have hd : ∀ d, X₁.2.out (he.dartEquiv d) = X.2.out d := fun d => h3 d.1 d.2
  have hd' : ∀ d, Y₁.2.out (he'.dartEquiv d) = Y.2.out d := fun d => h3' d.1 d.2
  have hs : ∀ c, X₁.1.sign X₁.2 (e c) = X.1.sign X.2 c := sign_eq_of_relabel e q h2 h3
  have hs' : ∀ c, Y₁.1.sign Y₁.2 (e' c) = Y.1.sign Y.2 c := sign_eq_of_relabel e' q' h2' h3'
  have hite : ∀ (b : Prop) [Decidable b] (x y : Y.1.Dart), (if b then he'.dartEquiv x else
      he'.dartEquiv y) = he'.dartEquiv (if b then x else y) := fun b _ x y =>
    (apply_ite he'.dartEquiv b x y).symm
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, hk, hc, ho, hE⟩ := h
    refine ⟨he'.dartEquiv d, ?_, (hd' d).trans hc, ?_,
      ErasesCarrying.of_isIsoVia hE he hd he' hd'⟩
    · rw [he'.edge_dartEquiv, hk, he'.rot_dartEquiv]
    · rw [hd', he'.rot_dartEquiv, hite, he'.isOver_dartEquiv, ho]
  · obtain ⟨⟨a, b, hne, hab, hba, ha, hb, hp, hf, hE⟩, -⟩ := h
    refine ⟨⟨he'.dartEquiv a, he'.dartEquiv b, e'.injective.ne hne, ?_, ?_, ?_, ?_, ?_, ?_,
      ErasesCarrying.of_isIsoVia hE he hd he' hd'⟩, sameGenus _ _⟩
    · rw [he'.rot_dartEquiv, he'.edge_dartEquiv, hab]
    · rw [he'.rot_dartEquiv, he'.edge_dartEquiv, hba]
    · rw [he'.isOver_dartEquiv, ha]
    · rw [he'.isOver_dartEquiv, hb]
    · rw [hd', hd']
      exact hp
    · have h := hs' (if Y.2.out a then a.1 else b.1)
      rw [apply_ite e', ← hd' a] at h
      exact hf.trans (Iff.of_eq (congrArg (· = 1) (hd' a ▸ h.symm)))
  · obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb, hF⟩ := h
    refine ⟨he.dartEquiv a, he.dartEquiv b, he.dartEquiv c, e.injective.ne hab, e.injective.ne hbc,
      e.injective.ne hac, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      FlipsAtCarrying.of_isIsoVia hF he hd he' hd'⟩
    · rw [he.rot_dartEquiv, he.edge_dartEquiv, h₁]
    · rw [he.rot_dartEquiv, he.edge_dartEquiv, h₂]
    · rw [he.rot_dartEquiv, he.edge_dartEquiv, h₃]
    · rw [he.isOver_dartEquiv, ha]
    · rw [he.isOver_dartEquiv, hc]
    · have h := hs (if X.1.isOver b then a.1 else c.1)
      rw [apply_ite e, ← he.isOver_dartEquiv b] at h
      exact htm.trans (Iff.of_eq (congrArg (· = 1) (he.isOver_dartEquiv b ▸ h.symm)))
    · have h := hs (if X.1.isOver b then c.1 else a.1)
      rw [apply_ite e, ← he.isOver_dartEquiv b] at h
      exact htb.trans (Iff.of_eq (congrArg (· = 1) (he.isOver_dartEquiv b ▸ h.symm)))
    · exact hmb.trans (Iff.of_eq (congrArg (· = 1) (hs b.1).symm))

end Published2.Links.Diagram

/-
The marks of a stage that carry strands, and what happens at them.
-/
import Canon.Lemmas.FoamCategories.Comparison.LinkFactor
import Canon.Lemmas.FoamCategories.Comparison.StagePieces
import Canon.Lemmas.FoamCategories.Comparison.UnionAlphabet

/-!
# The marks of a stage that carry strands

Some marks of a stage carry a strand, the others the label `n`.  In a layer a strand goes straight
up, or two strands of opposite directions are born at or die into a label `n`, or two cross.

* `FoamCat.SomeMark`, `FoamCat.markStrand`: the marks with strands.
* `FoamCat.TokenLayer.straightEnds`, `FoamCat.TokenLayer.splitEnds`,
  `FoamCat.TokenLayer.mergeEnds`, `FoamCat.TokenLayer.crossEnds`: what happens in a layer.
* `FoamCat.stageMarkPairs`, `FoamCat.pairArcs`, `FoamCat.stageCorners`: the same on marks.
* `FoamCat.splitLink`, `FoamCat.mergeLink`: the links of turns whose label `n` is cut.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

variable {n : ℕ}

namespace TokenLayer

/-- The straight strands of a layer: the top and the bottom of each. -/
def straightEnds (l : TokenLayer n) : List (End l × End l) :=
  ((List.finRange l.1.length).filter fun i => l.1[i].isSome).map
      (fun i => (pieceEnd l (.inl i) (0 : Fin 2), pieceEnd l (.inl i) (1 : Fin 2))) ++
    ((List.finRange l.2.2.length).filter fun i => l.2.2[i].isSome).map
      fun i => (pieceEnd l (.inr (.inl i)) (0 : Fin 2), pieceEnd l (.inr (.inl i)) (1 : Fin 2))

/-- The number of straight labels `n` of a layer. -/
def straightNones (l : TokenLayer n) : ℕ :=
  l.1.count none + l.2.2.count none

/-- The strands born in a layer: the forward and the backward one. -/
def splitEnds : ∀ l : TokenLayer n, List (End l × End l)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inr (.inl z)), q) =>
    let e := coreEnd (p, .inr (.inr (.inl z)), q)
    if z.forward then [(e (0 : Fin 3), e (1 : Fin 3))] else [(e (1 : Fin 3), e (0 : Fin 3))]
  | (_, .inr (.inl _), _) => []
  | (_, .inr (.inr (.inr _)), _) => []

/-- The strands that die in a layer: the forward and the backward one. -/
def mergeEnds : ∀ l : TokenLayer n, List (End l × End l)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl z), q) =>
    let e := coreEnd (p, .inr (.inl z), q)
    if z.forward then [(e (1 : Fin 3), e (0 : Fin 3))] else [(e (0 : Fin 3), e (1 : Fin 3))]
  | (_, .inr (.inr (.inl _)), _) => []
  | (_, .inr (.inr (.inr _)), _) => []

/-- The crossing of a layer: its strands, its sign and its four corners. -/
def crossEnds : ∀ l : TokenLayer n, List (ℕ × ℕ × Bool × (Fin 4 → End l))
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inr (.inr (x, y, over))), q) =>
    [(y.colour, x.colour, decide (strandCrossingSign x y over = 1),
      coreEnd (p, .inr (.inr (.inr (x, y, over))), q))]
  | (_, .inr (.inl _), _) => []
  | (_, .inr (.inr (.inl _)), _) => []

/-- The ends of a straight strand have its token. -/
theorem endToken_straightEnds {l : TokenLayer n} {p : End l × End l} (hp : p ∈ straightEnds l) :
    ∃ z, endToken l p.1 = some z ∧ endToken l p.2 = some z := by
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp <;>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 hi).2 <;>
    refine ⟨z, Eq.trans ?_ hz, Eq.trans ?_ hz⟩
  all_goals simp [pieceEnd, endToken, dom, cod, List.getElem_append, Nat.add_assoc]

/-- The strands born in a layer have opposite directions. -/
theorem endToken_splitEnds {l : TokenLayer n} {p : End l × End l} (hp : p ∈ splitEnds l) :
    ∃ z, z.forward = true ∧ endToken l p.1 = some z ∧ endToken l p.2 = some z.reverse := by
  obtain ⟨a, f | z | z | c, b⟩ := l
  · exact f.elim
  · simp [splitEnds] at hp
  · cases hz : z.forward <;> simp [splitEnds, hz] at hp <;> subst hp
    · exact ⟨z.reverse, by simp [hz], by simp [coreEnd, endToken, cod, tokensOut],
        by simp [coreEnd, endToken, cod, tokensOut]⟩
    · exact ⟨z, hz, by simp [coreEnd, endToken, cod, tokensOut],
        by simp [coreEnd, endToken, cod, tokensOut]⟩
  · simp [splitEnds] at hp

/-- The strands that die in a layer have opposite directions. -/
theorem endToken_mergeEnds {l : TokenLayer n} {p : End l × End l} (hp : p ∈ mergeEnds l) :
    ∃ z, z.forward = true ∧ endToken l p.1 = some z ∧ endToken l p.2 = some z.reverse := by
  obtain ⟨a, f | z | z | c, b⟩ := l
  · exact f.elim
  · cases hz : z.forward <;> simp [mergeEnds, hz] at hp <;> subst hp
    · exact ⟨z.reverse, by simp [hz], by simp [coreEnd, endToken, dom, tokensIn],
        by simp [coreEnd, endToken, dom, tokensIn]⟩
    · exact ⟨z, hz, by simp [coreEnd, endToken, dom, tokensIn],
        by simp [coreEnd, endToken, dom, tokensIn]⟩
  · simp [mergeEnds] at hp
  · simp [mergeEnds] at hp

end TokenLayer

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}

/-- The token at a mark. -/
def markToken (x : StageMark u ls) : Option (Strand n) :=
  (tokensAt u ls x.1)[x.2]

variable (u ls) in
/-- The marks that carry strands. -/
abbrev SomeMark : Type :=
  {x : StageMark u ls // (markToken x).isSome}

/-- The strand at a mark. -/
def markStrand (x : SomeMark u ls) : Strand n :=
  (markToken x.1).get x.2

/-- The token at a mark with a strand. -/
theorem markToken_eq (x : SomeMark u ls) : markToken x.1 = some (markStrand x) :=
  (Option.some_get x.2).symm

variable (h : IsTokenPath u ls v)

/-- The token at the mark of a place. -/
theorem markToken_layerMark (i : Fin ls.length) (e : TokenLayer.End ls[(i : ℕ)]) :
    markToken (layerMark h i e) = TokenLayer.endToken _ e :=
  getElem_layerMark h i e

/-- Pairs of places of the layers as pairs of marks with strands. -/
def stageMarkPairs (f : ∀ l : TokenLayer n, List (TokenLayer.End l × TokenLayer.End l)) :
    List (SomeMark u ls × SomeMark u ls) :=
  ((List.finRange ls.length).flatMap fun i : Fin ls.length =>
    (f ls[(i : ℕ)]).map fun a => (layerMark h i a.1, layerMark h i a.2)).filterMap fun p =>
      if hp : (markToken p.1).isSome ∧ (markToken p.2).isSome then
        some (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) else none

/-- The pairs of marks of one colour as arcs. -/
def pairArcs {M : Type} (g : M → ℕ) (L : List (M × M)) : List (Arc g) :=
  L.filterMap fun p => if hp : g p.1 = g p.2 then some ⟨p, hp⟩ else none

/-- The crossings on the marks with strands. -/
def stageCorners (g : SomeMark u ls → ℕ) : List (Corners g) :=
  ((List.finRange ls.length).flatMap fun i : Fin ls.length =>
    (TokenLayer.crossEnds ls[(i : ℕ)]).map fun C =>
      (C.1, C.2.1, C.2.2.1, fun j => layerMark h i (C.2.2.2 j))).filterMap fun C =>
    if hC : ∀ j, (markToken (C.2.2.2 j)).isSome then
      if hg : ∀ j, g ⟨C.2.2.2 j, hC j⟩ = cornerColour C.1 C.2.1 j then
        some ⟨C.1, C.2.1, C.2.2.1, fun j => ⟨C.2.2.2 j, hC j⟩, hg⟩ else none
    else none

variable (k : Type) [CommRing k] {M : Type} (g : M → ℕ)

/-- The alphabet of a mark. -/
def markAlphabet (x : M) (i : Fin (g x)) : MvPolynomial (Σ x, Fin (g x)) k :=
  X ⟨x, i⟩

variable (n)

/-- The link of a birth whose label `n` is at `0`. -/
def splitLink (p : M × M) : Factor k (Σ x, Fin (g x)) :=
  Factor.link n (-((g p.1 * g p.2 : ℕ) : ℤ))
    (unionAlphabet n (markAlphabet k g p.1) (markAlphabet k g p.2)) 0

/-- The link of a death whose label `n` is at `0`. -/
def mergeLink (p : M × M) : Factor k (Σ x, Fin (g x)) :=
  Factor.link n 0 0 (unionAlphabet n (markAlphabet k g p.1) (markAlphabet k g p.2))

end FoamCat

end

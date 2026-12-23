import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.States
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedCDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedFDead
import Canon.Published2.PrincipalGraphPair.Weeds

/-!
# The weeds `C` and `F` as states

The proofs write a weed as the depths behind a chain of any length. With the chain of three edges of
the sources they are the states of the official weeds, so the pairs with these states are the ones
isomorphic to the weeds.

## Main results

* `Published2.Links.SmallIndexSubfactors.hasState_weedC_iff`: the weed `C`; the proofs exchange its
  two graphs.
* `Published2.Links.SmallIndexSubfactors.hasState_weedF_iff`: the weed `F`.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph _root_.Subfactor.Gap
open _root_.SmallIndexSubfactors _root_.SmallIndexSubfactors.Enumeration

variable {V W : Type} {G : WGraph V} {G' : WGraph W}

/-- The matching of the depths of two weighted graphs given by tables: the involutions `σ`, `σ'` of
the two graphs and the duals `a`, `b` of the odd vertices in the other graph. -/
def tableMatching (σ : V → V) (σ' : W → W) (a : V → W) (b : W → V)
    (hσ : ∀ v, G.depth (σ v) = G.depth v ∧ σ (σ v) = v)
    (hσ' : ∀ w, G'.depth (σ' w) = G'.depth w ∧ σ' (σ' w) = w)
    (ha : ∀ v, Odd (G.depth v) → G'.depth (a v) = G.depth v ∧ b (a v) = v)
    (hb : ∀ w, Odd (G'.depth w) → G.depth (b w) = G'.depth w ∧ a (b w) = w) :
    DepthMatching G G' where
  left _ v := ⟨σ v, (hσ v).1.trans v.2⟩
  left_left _ v := Subtype.ext (hσ v).2
  right _ w := ⟨σ' w, (hσ' w).1.trans w.2⟩
  right_right _ w := Subtype.ext (hσ' w).2
  across _ hn :=
    { toFun := fun v => ⟨a v, (ha v (v.2.symm ▸ hn)).1.trans v.2⟩
      invFun := fun w => ⟨b w, (hb w (w.2.symm ▸ hn)).1.trans w.2⟩
      left_inv := fun v => Subtype.ext (ha v (v.2.symm ▸ hn)).2
      right_inv := fun w => Subtype.ext (hb w (w.2.symm ▸ hn)).2 }

/-- The description of an even depth, with any decision procedure for equality of vertices. -/
theorem describesLevel_even [DecidableEq V] [DecidableEq W] {D : DepthMatching G G'} {n : ℕ}
    {prev next : List V} {prev' next' : List W} {l r : List (List ℕ ⊕ List ℕ × List ℕ)}
    (hn : Even (n + 1)) (os : List {v // G.depth v = n + 1}) (os' : List {v // G'.depth v = n + 1})
    (h₁ : next = (os.flatMap (orbitList (D.left (n + 1)))).map Subtype.val)
    (h₂ : next' = (os'.flatMap (orbitList (D.right (n + 1)))).map Subtype.val)
    (h₃ : l = os.map (orbitUnit (D.left (n + 1)) fun v => levelRow G prev v.1))
    (h₄ : r = os'.map (orbitUnit (D.right (n + 1)) fun v => levelRow G' prev' v.1)) :
    DescribesLevel D n prev prev' next next' (.even l r) := by
  refine ⟨hn, os, os', ?_, ?_, ?_, ?_⟩
  · convert h₁
  · convert h₂
  · convert h₃
  · convert h₄

/-! ### The weed `C` -/

/-- The second graph of the weed `C` with its depths. -/
def weedCLeft : WGraph (Fin 13) where
  depth := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7]
  adj := PrincipalGraphPair.weedCDual.adj
  wt := 1
  base := 0

/-- The first graph of the weed `C` with its depths. -/
def weedCRight : WGraph (Fin 11) where
  depth := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 7, 7]
  adj := PrincipalGraphPair.weedCPrincipal.adj
  wt := 1
  base := 0

/-- The duality of the weed `C` as a matching. -/
def weedCMatching : DepthMatching weedCLeft weedCRight :=
  tableMatching ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12] id
    ![0, 1, 0, 3, 0, 0, 6, 7, 0, 0, 0, 9, 10] ![0, 1, 0, 3, 0, 0, 6, 7, 0, 11, 12]
    (by decide) (by decide) (by decide) (by decide)

/-- The official weed `C`, with its graphs exchanged, is the state of the proofs behind a chain of
three edges. -/
theorem hasState_weedC : HasState PrincipalGraphPair.weedC.swap (chainState 3 ++ weedCTail) := by
  have hl : IsLevel PrincipalGraphPair.weedCDual weedCLeft.depth := ⟨rfl, by decide, by decide⟩
  have hr : IsLevel PrincipalGraphPair.weedCPrincipal weedCRight.depth :=
    ⟨rfl, by decide, by decide⟩
  refine ⟨weedCLeft, weedCRight, weedCMatching,
    fun i => [[0], [1], [2], [3], [4, 5], [6, 7], [8, 10, 9], [11, 12]].getD i [],
    fun i => [[0], [1], [2], [3], [4, 5], [6, 7], [8], [9, 10]].getD i [],
    ⟨hl.depth_eq, hr.depth_eq, rfl, rfl, ?_, ?_, ?_, ?_⟩,
    ⟨Even.zero, rfl, rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, by decide, by decide⟩
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · have : i < 8 := Nat.lt_succ_of_le hi
    interval_cases i <;> exact ⟨by decide, by decide⟩
  · have : i < 8 := Nat.lt_succ_of_le hi
    interval_cases i <;> exact ⟨by decide, by decide⟩
  · have : i < 7 := hi
    interval_cases i
    · exact ⟨by decide, [⟨1, rfl⟩], rfl, rfl, by decide⟩
    · exact describesLevel_even (by decide) [⟨2, rfl⟩] [⟨2, rfl⟩] rfl rfl (by decide) (by decide)
    · exact ⟨by decide, [⟨3, rfl⟩], rfl, rfl, by decide⟩
    · exact describesLevel_even (by decide) [⟨4, rfl⟩, ⟨5, rfl⟩] [⟨4, rfl⟩, ⟨5, rfl⟩] rfl rfl
        (by decide) (by decide)
    · exact ⟨by decide, [⟨6, rfl⟩, ⟨7, rfl⟩], rfl, rfl, by decide⟩
    · exact describesLevel_even (by decide) [⟨8, rfl⟩, ⟨10, rfl⟩] [⟨8, rfl⟩] rfl rfl
        (by decide) (by decide)
    · exact ⟨by decide, [⟨11, rfl⟩, ⟨12, rfl⟩], rfl, rfl, by decide⟩

/-- **The weed `C`.**  The pairs of principal graphs that the proofs write as the weed `C` behind a
chain of three edges are those isomorphic to the official weed `C` with its graphs exchanged. -/
theorem hasState_weedC_iff {P : PrincipalGraphPair V W} :
    HasState P (chainState 3 ++ weedCTail) ↔ IsIsomorphic PrincipalGraphPair.weedC.swap P :=
  hasState_iff_isIsomorphic hasState_weedC

/-! ### The weed `F` -/

/-- The first graph of the weed `F` with its depths. -/
def weedFLeft : WGraph (Fin 15) where
  depth := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7]
  adj := PrincipalGraphPair.weedFPrincipal.adj
  wt := 1
  base := 0

/-- The second graph of the weed `F` with its depths. -/
def weedFRight : WGraph (Fin 13) where
  depth := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7]
  adj := PrincipalGraphPair.weedFDual.adj
  wt := 1
  base := 0

/-- The duality of the weed `F` as a matching. -/
def weedFMatching : DepthMatching weedFLeft weedFRight :=
  tableMatching ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14] id
    ![0, 1, 0, 3, 0, 0, 6, 7, 0, 0, 0, 0, 10, 11, 12] ![0, 1, 0, 3, 0, 0, 6, 7, 0, 0, 12, 13, 14]
    (by decide) (by decide) (by decide) (by decide)

/-- The official weed `F` is the state of the proofs behind a chain of three edges. -/
theorem hasState_weedF : HasState PrincipalGraphPair.weedF (chainState 3 ++ weedFTail) := by
  have hl : IsLevel PrincipalGraphPair.weedFPrincipal weedFLeft.depth :=
    ⟨rfl, by decide, by decide⟩
  have hr : IsLevel PrincipalGraphPair.weedFDual weedFRight.depth := ⟨rfl, by decide, by decide⟩
  refine ⟨weedFLeft, weedFRight, weedFMatching,
    fun i => [[0], [1], [2], [3], [4, 5], [6, 7], [8, 9, 10, 11], [12, 13, 14]].getD i [],
    fun i => [[0], [1], [2], [3], [4, 5], [6, 7], [8, 9], [10, 11, 12]].getD i [],
    ⟨hl.depth_eq, hr.depth_eq, rfl, rfl, ?_, ?_, ?_, ?_⟩,
    ⟨Even.zero, rfl, rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, by decide, by decide⟩
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · rintro _ hn ⟨v, rfl⟩
    revert v
    decide
  · have : i < 8 := Nat.lt_succ_of_le hi
    interval_cases i <;> exact ⟨by decide, by decide⟩
  · have : i < 8 := Nat.lt_succ_of_le hi
    interval_cases i <;> exact ⟨by decide, by decide⟩
  · have : i < 7 := hi
    interval_cases i
    · exact ⟨by decide, [⟨1, rfl⟩], rfl, rfl, by decide⟩
    · exact describesLevel_even (by decide) [⟨2, rfl⟩] [⟨2, rfl⟩] rfl rfl (by decide) (by decide)
    · exact ⟨by decide, [⟨3, rfl⟩], rfl, rfl, by decide⟩
    · exact describesLevel_even (by decide) [⟨4, rfl⟩, ⟨5, rfl⟩] [⟨4, rfl⟩, ⟨5, rfl⟩] rfl rfl
        (by decide) (by decide)
    · exact ⟨by decide, [⟨6, rfl⟩, ⟨7, rfl⟩], rfl, rfl, by decide⟩
    · exact describesLevel_even (by decide) [⟨8, rfl⟩, ⟨9, rfl⟩, ⟨11, rfl⟩] [⟨8, rfl⟩, ⟨9, rfl⟩]
        rfl rfl (by decide) (by decide)
    · exact ⟨by decide, [⟨12, rfl⟩, ⟨13, rfl⟩, ⟨14, rfl⟩], rfl, rfl, by decide⟩

/-- **The weed `F`.**  The pairs of principal graphs that the proofs write as the weed `F` behind a
chain of three edges are those isomorphic to the official weed `F`. -/
theorem hasState_weedF_iff {P : PrincipalGraphPair V W} :
    HasState P (chainState 3 ++ weedFTail) ↔ IsIsomorphic PrincipalGraphPair.weedF P :=
  hasState_iff_isIsomorphic hasState_weedF

end Published2.Links.SmallIndexSubfactors

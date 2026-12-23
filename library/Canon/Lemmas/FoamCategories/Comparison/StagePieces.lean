/-
The pieces of a stage at a tuple of states.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedWebs
import Canon.Lemmas.FoamCategories.Comparison.StageWords
import Canon.Lemmas.FoamCategories.Comparison.VertexWeb
import Canon.Lemmas.FoamCategories.Comparison.WebFactorization

/-!
# The pieces of a stage

At a tuple of states a sequence of layers of tokens is glued from small webs: an arc for every
token that stays, a vertex for a cup or a cap and the web of the state for a crossing.  The marks
are the tokens of the regions between the layers; those of the first and last region are the ends.

* `FoamCat.TokenLayer.pieceWeb`, `FoamCat.TokenLayer.pieceEnd`: the pieces of one layer.
* `FoamCat.stagePieces`, `FoamCat.stageMarks`: the pieces of a sequence and their marks.
* `FoamCat.isGluing_stagePieces`: **they are a gluing on the two ends**.
-/

noncomputable section

namespace FoamCat

open Diagram.Layered

variable {n : ℕ}

/-- The tokens below the layer `i` of a sequence that starts at `u`. -/
def tokensAt : List (Option (Strand n)) → List (TokenLayer n) → ℕ → List (Option (Strand n))
  | u, _, 0 => u
  | _, [], _ + 1 => []
  | _, l :: ls, i + 1 => tokensAt (TokenLayer.cod l) ls i

/-- The tokens above a layer are those that leave it. -/
theorem tokensAt_succ : ∀ (u : List (Option (Strand n))) (ls : List (TokenLayer n)) (i : ℕ)
    (h : i < ls.length), tokensAt u ls (i + 1) = TokenLayer.cod ls[i]
  | _, _ :: _, 0, _ => by rw [tokensAt, tokensAt, List.getElem_cons_zero]
  | _, l :: ls, i + 1, h => by
    rw [tokensAt, List.getElem_cons_succ]
    exact tokensAt_succ _ ls i (Nat.lt_of_succ_lt_succ h)

/-- The tokens below a layer are those that enter it. -/
theorem tokensAt_eq_dom : ∀ {u v : List (Option (Strand n))} {ls : List (TokenLayer n)},
    IsTokenPath u ls v → ∀ (i : ℕ) (h : i < ls.length), tokensAt u ls i = TokenLayer.dom ls[i]
  | _, _, _ :: _, hp, 0, _ => by rw [tokensAt, List.getElem_cons_zero]; exact hp.1
  | _, _, l :: ls, hp, i + 1, h => by
    rw [tokensAt, List.getElem_cons_succ]
    exact tokensAt_eq_dom hp.2 i (Nat.lt_of_succ_lt_succ h)

/-- The tokens above the last layer. -/
theorem tokensAt_length : ∀ {u v : List (Option (Strand n))} {ls : List (TokenLayer n)},
    IsTokenPath u ls v → tokensAt u ls ls.length = v
  | _, _, [], hp => hp
  | _, _, _ :: _, hp => (tokensAt_length hp.2 :)

namespace TokenLayer

/-- The pieces of a layer: its tokens that stay, on the two sides, and its middle. -/
abbrev Index (l : TokenLayer n) : Type :=
  Fin l.1.length ⊕ Fin l.2.2.length ⊕ Unit

/-- The places at the bottom and at the top of a layer. -/
abbrev End (l : TokenLayer n) : Type :=
  Fin (dom l).length ⊕ Fin (cod l).length

/-- The token at a place. -/
def endToken (l : TokenLayer n) : End l → Option (Strand n) :=
  Sum.elim (fun i => (dom l)[i]) fun i => (cod l)[i]

/-- The number of segments at the border of the middle of a layer. -/
def coreEnds : TokenLayer n → ℕ
  | (_, .inl f, _) => f.elim
  | (_, .inr (.inl _), _) => 3
  | (_, .inr (.inr (.inl _)), _) => 3
  | (_, .inr (.inr (.inr _)), _) => 4

/-- The colours at the border of the middle of a layer.  At a crossing they are the colours of its
strands, which are the labels of its tokens only if both strands run forwards; the pieces are glued
in this case alone, see `tokenLabel_pieceEnd`. -/
def coreColour : ∀ l : TokenLayer n, Fin (coreEnds l) → ℕ
  | (_, .inl f, _) => f.elim
  | (_, .inr (.inl z), _) => ![z.reverse.label, z.label, z.reverse.label + z.label]
  | (_, .inr (.inr (.inl z)), _) => ![z.label, z.reverse.label, z.label + z.reverse.label]
  | (_, .inr (.inr (.inr (x, y, _))), _) => cornerColour y.colour x.colour

/-- The web of the middle of a layer at a state. -/
def coreWeb : ∀ l : TokenLayer n, State l → MarkedWeb (Fin (coreEnds l)) (coreColour l)
  | (_, .inl f, _), _ => f.elim
  | (_, .inr (.inl z), _), _ => vertexWeb z.reverse.label z.label false
  | (_, .inr (.inr (.inl z)), _), _ => vertexWeb z.label z.reverse.label true
  | (_, .inr (.inr (.inr (x, y, _))), _), t => crossingWeb y.colour x.colour t

/-- The places of the border of the middle of a layer. -/
def coreEnd : ∀ l : TokenLayer n, Fin (coreEnds l) → End l
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl _), _) =>
    ![.inl ⟨p.length, by simp [dom, tokensIn]⟩, .inl ⟨p.length + 1, by simp [dom, tokensIn]⟩,
      .inr ⟨p.length, by simp [cod, tokensOut]⟩]
  | (p, .inr (.inr (.inl _)), _) =>
    ![.inr ⟨p.length, by simp [cod, tokensOut]⟩, .inr ⟨p.length + 1, by simp [cod, tokensOut]⟩,
      .inl ⟨p.length, by simp [dom, tokensIn]⟩]
  | (p, .inr (.inr (.inr (_, _, _))), _) =>
    ![.inl ⟨p.length + 1, by simp [dom, tokensIn]⟩, .inl ⟨p.length, by simp [dom, tokensIn]⟩,
      .inr ⟨p.length + 1, by simp [cod, tokensOut]⟩, .inr ⟨p.length, by simp [cod, tokensOut]⟩]

/-- The number of segments at the border of a piece. -/
def pieceEnds (l : TokenLayer n) : Index l → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 2
  | .inr (.inr _) => coreEnds l

/-- The colours at the border of a piece. -/
def pieceColour (l : TokenLayer n) : ∀ j : Index l, Fin (pieceEnds l j) → ℕ
  | .inl i => fun _ => tokenLabel l.1[i]
  | .inr (.inl i) => fun _ => tokenLabel l.2.2[i]
  | .inr (.inr _) => coreColour l

/-- The web of a piece at a state: an arc, or the middle of the layer. -/
def pieceWeb (l : TokenLayer n) (t : State l) :
    ∀ j : Index l, MarkedWeb (Fin (pieceEnds l j)) (pieceColour l j)
  | .inl i => ColouredKR.arcWeb (tokenLabel l.1[i])
  | .inr (.inl i) => ColouredKR.arcWeb (tokenLabel l.2.2[i])
  | .inr (.inr _) => coreWeb l t

/-- The places of the border of a piece: an arc runs upwards. -/
def pieceEnd (l : TokenLayer n) : ∀ j : Index l, Fin (pieceEnds l j) → End l
  | .inl i => ![.inr ⟨i, by simp [cod]; omega⟩, .inl ⟨i, by simp [dom]; omega⟩]
  | .inr (.inl i) =>
    ![.inr ⟨l.1.length + (tokensOut l.2.1).length + i, by simp [cod]; omega⟩,
      .inl ⟨l.1.length + (tokensIn l.2.1).length + i, by simp [dom]; omega⟩]
  | .inr (.inr _) => coreEnd l

/-- The numbers of pieces of a layer are those of its tokens that stay and one. -/
def indexEquiv (l : TokenLayer n) : Fin (l.1.length + (l.2.2.length + 1)) ≃ Index l :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)))

/-- The labels of a strand and of its reverse add up to `n`. -/
theorem label_add_label_reverse (z : Strand n) : z.label + z.reverse.label = n := by
  have := z.colour_pos
  have := z.colour_lt
  cases h : z.forward <;> simp [Strand.label, h] <;> omega

/-- A segment at the border of a piece has the colour of its token. -/
theorem tokenLabel_pieceEnd (l : TokenLayer n) (t : State l) (ht : Fitting l t) :
    ∀ (j : Index l) (b : Fin (pieceEnds l j)),
      tokenLabel (endToken l (pieceEnd l j b)) = pieceColour l j b := by
  rintro (i | i | ⟨⟩) b
  · change Fin 2 at b
    fin_cases b <;> simp [pieceEnd, endToken, pieceColour, dom, cod]
  · change Fin 2 at b
    fin_cases b <;>
      simp [pieceEnd, endToken, pieceColour, dom, cod, List.getElem_append] <;>
      (rw [dif_neg (by omega), dif_neg (by omega)]; congr 2; omega)
  · obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    all_goals
      first | change Fin 3 at b | change Fin 4 at b
      fin_cases b <;>
      simp [pieceEnd, coreEnd, endToken, pieceColour, coreColour, dom, cod, tokensIn, tokensOut,
        tokenLabel, cornerColour, List.getElem_append] <;>
      first
      | rfl
      | exact (label_add_label_reverse z).symm
      | exact ((Nat.add_comm _ _).trans (label_add_label_reverse z)).symm
      | simp [Strand.label, ht.1, ht.2.1]

/-- Every place of a layer is at the border of one piece. -/
theorem bijective_pieceEnd (l : TokenLayer n) :
    Function.Bijective fun x : Σ j : Index l, Fin (pieceEnds l j) => pieceEnd l x.1 x.2 := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · intro e
    obtain ⟨p, pc, q⟩ := l
    rcases e with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases Nat.lt_or_ge a p.length with h₁ | h₁
      · exact ⟨⟨.inl ⟨a, h₁⟩, (1 : Fin 2)⟩, rfl⟩
      rcases Nat.lt_or_ge a (p.length + (tokensIn pc).length) with h₂ | h₂
      · rcases pc with f | z | z | ⟨x, y, over⟩
        · exact f.elim
        all_goals simp only [tokensIn, List.length_cons, List.length_nil] at h₂
        · obtain rfl | rfl : a = p.length ∨ a = p.length + 1 := by omega
          · exact ⟨⟨.inr (.inr ()), (0 : Fin 3)⟩, rfl⟩
          · exact ⟨⟨.inr (.inr ()), (1 : Fin 3)⟩, rfl⟩
        · obtain rfl : a = p.length := by omega
          exact ⟨⟨.inr (.inr ()), (2 : Fin 3)⟩, rfl⟩
        · obtain rfl | rfl : a = p.length ∨ a = p.length + 1 := by omega
          · exact ⟨⟨.inr (.inr ()), (1 : Fin 4)⟩, rfl⟩
          · exact ⟨⟨.inr (.inr ()), (0 : Fin 4)⟩, rfl⟩
      · simp only [dom, List.length_append] at ha
        refine ⟨⟨.inr (.inl ⟨a - (p.length + (tokensIn pc).length), ?_⟩), (1 : Fin 2)⟩,
          congrArg Sum.inl (Fin.ext ?_)⟩
        · show _ < q.length
          omega
        · show p.length + (tokensIn pc).length + (a - (p.length + (tokensIn pc).length)) = a
          omega
    · rcases Nat.lt_or_ge a p.length with h₁ | h₁
      · exact ⟨⟨.inl ⟨a, h₁⟩, (0 : Fin 2)⟩, rfl⟩
      rcases Nat.lt_or_ge a (p.length + (tokensOut pc).length) with h₂ | h₂
      · rcases pc with f | z | z | ⟨x, y, over⟩
        · exact f.elim
        all_goals simp only [tokensOut, List.length_cons, List.length_nil] at h₂
        · obtain rfl : a = p.length := by omega
          exact ⟨⟨.inr (.inr ()), (2 : Fin 3)⟩, rfl⟩
        · obtain rfl | rfl : a = p.length ∨ a = p.length + 1 := by omega
          · exact ⟨⟨.inr (.inr ()), (0 : Fin 3)⟩, rfl⟩
          · exact ⟨⟨.inr (.inr ()), (1 : Fin 3)⟩, rfl⟩
        · obtain rfl | rfl : a = p.length ∨ a = p.length + 1 := by omega
          · exact ⟨⟨.inr (.inr ()), (3 : Fin 4)⟩, rfl⟩
          · exact ⟨⟨.inr (.inr ()), (2 : Fin 4)⟩, rfl⟩
      · simp only [cod, List.length_append] at ha
        refine ⟨⟨.inr (.inl ⟨a - (p.length + (tokensOut pc).length), ?_⟩), (0 : Fin 2)⟩,
          congrArg Sum.inr (Fin.ext ?_)⟩
        · show _ < q.length
          omega
        · show p.length + (tokensOut pc).length + (a - (p.length + (tokensOut pc).length)) = a
          omega
  · obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    all_goals
      simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type]
      simp [pieceEnds, coreEnds, dom, cod, tokensIn, tokensOut]
      omega

/-- The border of an arc. -/
theorem inl_mem_arcWeb (c : ℕ) (b : Fin 2) :
    (Sum.inl b ∈ (List.ofFn (ColouredKR.arcWeb c).outs).flatten ↔ b = 0) ∧
      (Sum.inl b ∈ (List.ofFn (ColouredKR.arcWeb c).ins).flatten ↔ b = 1) := by
  show (Sum.inl b ∈ (List.ofFn (n := 1) fun _ => [(Sum.inl 0 : Fin 2 ⊕ Empty)]).flatten ↔ b = 0) ∧
    (Sum.inl b ∈ (List.ofFn (n := 1) fun _ => [(Sum.inl 1 : Fin 2 ⊕ Empty)]).flatten ↔ b = 1)
  simp

/-- The border of a vertex. -/
theorem inl_mem_vertexWeb (a c : ℕ) (split : Bool) (b : Fin 3) :
    (Sum.inl b ∈ (List.ofFn (vertexWeb a c split).outs).flatten ↔
        if split then b ≠ 2 else b = 2) ∧
      (Sum.inl b ∈ (List.ofFn (vertexWeb a c split).ins).flatten ↔
        if split then b = 2 else b ≠ 2) := by
  cases split <;> fin_cases b <;> simp

/-- The border of the web of a crossing. -/
theorem inl_mem_crossingWeb {a c : ℕ} (t : CrossingState a c) (b : Fin 4) :
    (Sum.inl b ∈ (List.ofFn (crossingWeb a c t).outs).flatten ↔ 2 ≤ b) ∧
      (Sum.inl b ∈ (List.ofFn (crossingWeb a c t).ins).flatten ↔ b < 2) := by
  show ((Sum.inl b : Fin 4 ⊕ Fin 4) ∈ (List.ofFn ![[Sum.inr 1], [Sum.inr 0, Sum.inr 2],
      [Sum.inl 2, Sum.inr 3], [Sum.inl 3]]).flatten ↔ 2 ≤ b) ∧
    ((Sum.inl b : Fin 4 ⊕ Fin 4) ∈ (List.ofFn ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1],
      [Sum.inr 3, Sum.inr 2]]).flatten ↔ b < 2)
  fin_cases b <;> simp [List.ofFn_succ]

/-- The segments that leave a piece at its border are those at the top of the layer, those that
enter it are those at the bottom. -/
theorem inl_mem_iff (l : TokenLayer n) (t : State l) :
    ∀ (j : Index l) (b : Fin (pieceEnds l j)),
      (Sum.inl b ∈ (List.ofFn (pieceWeb l t j).outs).flatten ↔ (pieceEnd l j b).isRight) ∧
        (Sum.inl b ∈ (List.ofFn (pieceWeb l t j).ins).flatten ↔ (pieceEnd l j b).isLeft) := by
  rintro (i | i | ⟨⟩) b
  · change Fin 2 at b
    refine (inl_mem_arcWeb _ b).imp (fun e => e.trans ?_) fun e => e.trans ?_ <;>
      fin_cases b <;> simp [pieceEnd]
  · change Fin 2 at b
    refine (inl_mem_arcWeb _ b).imp (fun e => e.trans ?_) fun e => e.trans ?_ <;>
      fin_cases b <;> simp [pieceEnd]
  · obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    · change Fin 3 at b
      refine (inl_mem_vertexWeb _ _ _ b).imp (fun e => e.trans ?_) fun e => e.trans ?_ <;>
        fin_cases b <;> simp [pieceEnd, coreEnd]
    · change Fin 3 at b
      refine (inl_mem_vertexWeb _ _ _ b).imp (fun e => e.trans ?_) fun e => e.trans ?_ <;>
        fin_cases b <;> simp [pieceEnd, coreEnd]
    · change Fin 4 at b
      refine (inl_mem_crossingWeb _ b).imp (fun e => e.trans ?_) fun e => e.trans ?_ <;>
        fin_cases b <;> simp [pieceEnd, coreEnd]

end TokenLayer

variable (u v : List (Option (Strand n))) (ls : List (TokenLayer n))

/-- The marks of a sequence of layers: the tokens of its regions. -/
abbrev StageMark : Type :=
  Σ r : Fin (ls.length + 1), Fin (tokensAt u ls r).length

/-- The ends of a sequence of layers: the tokens at its bottom and at its top. -/
abbrev StageEnd : Type :=
  Fin (u.map tokenLabel).length ⊕ Fin (v.map tokenLabel).length

/-- The marks between two layers. -/
abbrev InnerMark : Type :=
  Σ r : Fin (ls.length - 1), Fin (tokensAt u ls (r + 1)).length

/-- The colours of the marks between two layers. -/
def innerColour (s : InnerMark u ls) : ℕ :=
  tokenLabel (tokensAt u ls (s.1 + 1))[s.2]

/-- The pieces of a sequence of layers. -/
abbrev StagePieceIndex : Type :=
  Σ i : Fin ls.length, TokenLayer.Index ls[(i : ℕ)]

/-- The number of pieces. -/
abbrev pieceCount : ℕ :=
  ∑ i : Fin ls.length, (ls[(i : ℕ)].1.length + (ls[(i : ℕ)].2.2.length + 1))

/-- The pieces come layer by layer. -/
def stagePieceEquiv : Fin (pieceCount ls) ≃ StagePieceIndex ls :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun i => TokenLayer.indexEquiv ls[(i : ℕ)])

/-- The number of segments at the border of a numbered piece. -/
abbrev stagePieceEnds (j : Fin (pieceCount ls)) : ℕ :=
  TokenLayer.pieceEnds _ (stagePieceEquiv ls j).2

/-- The colours at the border of a numbered piece. -/
abbrev stagePieceColour (j : Fin (pieceCount ls)) : Fin (stagePieceEnds ls j) → ℕ :=
  TokenLayer.pieceColour _ (stagePieceEquiv ls j).2

/-- The pieces at a tuple of states. -/
abbrev stagePieces (τ : StageStates ls) (j : Fin (pieceCount ls)) :
    MarkedWeb (Fin (stagePieceEnds ls j)) (stagePieceColour ls j) :=
  TokenLayer.pieceWeb _ (τ (stagePieceEquiv ls j).1) (stagePieceEquiv ls j).2

variable {u v ls} (h : IsTokenPath u ls v)
include h

/-- The mark of a place of a layer. -/
def layerMark (i : Fin ls.length) : TokenLayer.End ls[(i : ℕ)] → StageMark u ls :=
  Sum.elim
    (fun a => ⟨i.castSucc, Fin.cast (congrArg List.length (tokensAt_eq_dom h i i.isLt)).symm a⟩)
    fun a => ⟨i.succ, Fin.cast (congrArg List.length (tokensAt_succ u ls i i.isLt)).symm a⟩

/-- The mark of an end or of a place between two layers. -/
def markPoint : StageEnd u v ⊕ InnerMark u ls → StageMark u ls
  | .inl (.inl a) => ⟨⟨0, Nat.succ_pos _⟩, Fin.cast (by simp [tokensAt]) a⟩
  | .inl (.inr a) => ⟨Fin.last _, Fin.cast (by simp [tokensAt_length h]) a⟩
  | .inr s => ⟨⟨s.1 + 1, by omega⟩, s.2⟩

variable (hL : 0 < ls.length)

include hL in
/-- Every mark is an end or lies between two layers, in one way. -/
theorem bijective_markPoint : Function.Bijective (markPoint h) := by
  constructor
  · rintro x y e
    have e₁ : ((markPoint h x).1 : ℕ) = (markPoint h y).1 := by rw [e]
    rcases x with (a | a) | ⟨r, a⟩ <;> rcases y with (a' | a') | ⟨r', a'⟩ <;>
      simp only [markPoint, Fin.val_last] at e₁
    all_goals first
      | omega
      | (simp only [markPoint, Sigma.mk.injEq, heq_eq_eq, Fin.cast_inj, true_and] at e; rw [e])
      | (obtain rfl : r = r' := Fin.ext (by omega)
         simp only [markPoint, Sigma.mk.injEq, heq_eq_eq, true_and] at e
         rw [e])
  · rintro ⟨r, a⟩
    by_cases h₀ : r = 0
    · subst h₀
      exact ⟨.inl (.inl (Fin.cast (by simp [tokensAt]) a)), rfl⟩
    by_cases hl : r = Fin.last _
    · subst hl
      exact ⟨.inl (.inr (Fin.cast (by simp [tokensAt_length h]) a)), rfl⟩
    obtain ⟨r, rfl⟩ : ∃ c : Fin (ls.length - 1), r = ⟨c + 1, by omega⟩ := by
      have h₁ : (r : ℕ) ≠ 0 := fun e => h₀ (Fin.ext e)
      have h₂ : (r : ℕ) ≠ ls.length := fun e => hl (Fin.ext e)
      exact ⟨⟨r - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    exact ⟨.inr ⟨r, a⟩, rfl⟩

/-- A mark as an end or a place between two layers. -/
def markEquiv : StageMark u ls ≃ StageEnd u v ⊕ InnerMark u ls :=
  (Equiv.ofBijective _ (bijective_markPoint h hL)).symm

/-- The marks of the pieces. -/
def stageMarks (j : Fin (pieceCount ls)) (b : Fin (stagePieceEnds ls j)) :
    StageEnd u v ⊕ InnerMark u ls :=
  markEquiv h hL (layerMark h (stagePieceEquiv ls j).1
    (TokenLayer.pieceEnd _ (stagePieceEquiv ls j).2 b))

/-- The colour of a mark is the label of its token. -/
theorem colour_markEquiv (x : StageMark u ls) :
    Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)
      (markEquiv h hL x) = tokenLabel (tokensAt u ls x.1)[x.2] := by
  obtain ⟨y, rfl⟩ := (bijective_markPoint h hL).2 x
  rw [markEquiv, Equiv.ofBijective_symm_apply_apply]
  rcases y with (a | a) | s
  · simp [markPoint, endColour, tokensAt]
  · simp [markPoint, endColour, tokensAt_length h]
  · rfl

omit hL in
/-- The token of the mark of a place. -/
theorem getElem_layerMark (i : Fin ls.length) (e : TokenLayer.End ls[(i : ℕ)]) :
    (tokensAt u ls (layerMark h i e).1)[(layerMark h i e).2] = TokenLayer.endToken _ e := by
  rcases e with a | a
  · simp [layerMark, TokenLayer.endToken, tokensAt_eq_dom h i i.isLt]
  · simp [layerMark, TokenLayer.endToken, tokensAt_succ u ls i i.isLt]

omit hL in
/-- Two places at the top, or at the bottom, of layers with one mark are one place. -/
theorem layerMark_injective {x y : Σ i : Fin ls.length, TokenLayer.End ls[(i : ℕ)]}
    (e : layerMark h x.1 x.2 = layerMark h y.1 y.2) (hs : x.2.isRight = y.2.isRight) : x = y := by
  obtain ⟨i, a | a⟩ := x <;> obtain ⟨i', a' | a'⟩ := y <;> simp at hs
  · simp only [layerMark, Sum.elim_inl, Sigma.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at e
    obtain rfl : i = i' := Fin.ext e.1
    simp only [heq_eq_eq, Fin.cast_inj, true_and] at e
    rw [e]
  · simp only [layerMark, Sum.elim_inr, Sigma.mk.injEq, Fin.ext_iff, Fin.val_succ] at e
    obtain rfl : i = i' := Fin.ext (by omega)
    simp only [heq_eq_eq, Fin.cast_inj, true_and] at e
    rw [e]

omit hL in
/-- A mark is above a layer unless it is at the bottom. -/
theorem exists_isRight_iff (x : StageMark u ls) :
    (∃ y : Σ i : Fin ls.length, TokenLayer.End ls[(i : ℕ)],
      y.2.isRight ∧ layerMark h y.1 y.2 = x) ↔ (x.1 : ℕ) ≠ 0 := by
  obtain ⟨r, a⟩ := x
  constructor
  · rintro ⟨⟨i, b | b⟩, hb, e⟩
    · simp at hb
    · simp [← (Sigma.mk.injEq ..).mp e |>.1]
  · intro hr
    obtain ⟨i, rfl⟩ : ∃ i : Fin ls.length, r = i.succ :=
      ⟨⟨r - 1, by dsimp only at hr; omega⟩, Fin.ext (by dsimp only at hr; simp; omega)⟩
    exact ⟨⟨i, .inr (Fin.cast (congrArg List.length (tokensAt_succ u ls i i.isLt)) a)⟩, rfl, rfl⟩

omit hL in
/-- A mark is below a layer unless it is at the top. -/
theorem exists_isLeft_iff (x : StageMark u ls) :
    (∃ y : Σ i : Fin ls.length, TokenLayer.End ls[(i : ℕ)],
      y.2.isLeft ∧ layerMark h y.1 y.2 = x) ↔ (x.1 : ℕ) ≠ ls.length := by
  obtain ⟨r, a⟩ := x
  constructor
  · rintro ⟨⟨i, b | b⟩, hb, e⟩
    · simp [← (Sigma.mk.injEq ..).mp e |>.1]
      omega
    · simp at hb
  · intro hr
    obtain ⟨i, rfl⟩ : ∃ i : Fin ls.length, r = i.castSucc :=
      ⟨⟨r, by simp at hr; omega⟩, rfl⟩
    exact ⟨⟨i, .inl (Fin.cast (congrArg List.length (tokensAt_eq_dom h i i.isLt)) a)⟩, rfl, rfl⟩

/-- **The pieces of a stage are a gluing on its two ends.** -/
theorem isGluing_stagePieces (τ : StageStates ls) (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) :
    IsGluing (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)
      (stagePieces ls τ) (stageMarks h hL) := by
  have hout : ∀ j (b : Fin (stagePieceEnds ls j)),
      (⟨j, b⟩ : Σ j, Fin (stagePieceEnds ls j)) ∈ leavingEnds (stagePieces ls τ) ↔
        (TokenLayer.pieceEnd _ (stagePieceEquiv ls j).2 b).isRight :=
    fun j b => (TokenLayer.inl_mem_iff _ _ _ b).1
  have hin : ∀ j (b : Fin (stagePieceEnds ls j)),
      (⟨j, b⟩ : Σ j, Fin (stagePieceEnds ls j)) ∈ enteringEnds (stagePieces ls τ) ↔
        (TokenLayer.pieceEnd _ (stagePieceEquiv ls j).2 b).isLeft :=
    fun j b => (TokenLayer.inl_mem_iff _ _ _ b).2
  let place : (Σ j, Fin (stagePieceEnds ls j)) → Σ i : Fin ls.length, TokenLayer.End ls[(i : ℕ)] :=
    fun x => ⟨(stagePieceEquiv ls x.1).1, TokenLayer.pieceEnd _ (stagePieceEquiv ls x.1).2 x.2⟩
  have hbij : Function.Bijective place := by
    let e₁ : (Σ j, Fin (stagePieceEnds ls j)) ≃
        Σ x : StagePieceIndex ls, Fin (TokenLayer.pieceEnds _ x.2) :=
      Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex ls => Fin (TokenLayer.pieceEnds _ x.2))
        (stagePieceEquiv ls)
    exact (e₁.trans ((Equiv.sigmaAssoc fun (i : Fin ls.length) (j : TokenLayer.Index ls[(i : ℕ)]) =>
      Fin (TokenLayer.pieceEnds _ j)).trans (Equiv.sigmaCongrRight fun i =>
        Equiv.ofBijective _ (TokenLayer.bijective_pieceEnd ls[(i : ℕ)])))).bijective
  have hset : ∀ (x : StageEnd u v ⊕ InnerMark u ls),
      ((∃ y ∈ leavingEnds (stagePieces ls τ), stageMarks h hL y.1 y.2 = x) ↔
        (((markEquiv h hL).symm x).1 : ℕ) ≠ 0) ∧
      ((∃ y ∈ enteringEnds (stagePieces ls τ), stageMarks h hL y.1 y.2 = x) ↔
        (((markEquiv h hL).symm x).1 : ℕ) ≠ ls.length) := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [← exists_isRight_iff h]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨place y, (hout _ _).1 hy, (Equiv.symm_apply_apply _ _).symm⟩
      · rintro ⟨z, hz, e⟩
        obtain ⟨y, rfl⟩ := hbij.2 z
        exact ⟨y, (hout _ _).2 hz, (Equiv.eq_symm_apply _).1 e⟩
    · rw [← exists_isLeft_iff h]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨place y, (hin _ _).1 hy, (Equiv.symm_apply_apply _ _).symm⟩
      · rintro ⟨z, hz, e⟩
        obtain ⟨y, rfl⟩ := hbij.2 z
        exact ⟨y, (hin _ _).2 hz, (Equiv.eq_symm_apply _).1 e⟩
  have hinl : ∀ a, ((markEquiv h hL).symm (.inl (.inl a))).1 = 0 := fun a => rfl
  have hinr : ∀ a, ((markEquiv h hL).symm (.inl (.inr a))).1 = Fin.last _ := fun a => rfl
  have hmid : ∀ s : InnerMark u ls, (((markEquiv h hL).symm (.inr s)).1 : ℕ) = s.1 + 1 :=
    fun s => rfl
  refine ⟨fun j b => ?_, ?_, ?_, fun s => ?_, fun e => ?_⟩
  · rw [stageMarks, colour_markEquiv, getElem_layerMark]
    exact TokenLayer.tokenLabel_pieceEnd _ _ (hτ _) _ b
  · rintro ⟨j, b⟩ hx ⟨j', b'⟩ hy e
    exact hbij.1 (layerMark_injective h ((markEquiv h hL).injective e)
      (((hout _ _).1 hx).trans ((hout _ _).1 hy).symm))
  · rintro ⟨j, b⟩ hx ⟨j', b'⟩ hy e
    refine hbij.1 (layerMark_injective h ((markEquiv h hL).injective e) ?_)
    have h₁ := (hin _ _).1 hx
    have h₂ := (hin _ _).1 hy
    show (TokenLayer.pieceEnd _ _ b).isRight = (TokenLayer.pieceEnd _ _ b').isRight
    rw [Sum.isRight_eq_false.2 h₁, Sum.isRight_eq_false.2 h₂]
  · exact ⟨(hset _).1.2 (by rw [hmid]; omega), (hset _).2.2 (by rw [hmid]; omega)⟩
  · rw [(hset _).1, (hset _).2]
    rcases e with a | a
    · simp [hinl, hL.ne]
    · simp [hinr, hL.ne']

end FoamCat

end

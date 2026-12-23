/-
The glued web of a stage is swept by the word of the stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.StagePieces
import Canon.Lemmas.FoamCategories.Comparison.SweepWeb

/-!
# The sweep of a stage

The web glued from the pieces of a stage is passed layer by layer: at a layer first its middle,
whose word is that of the layer, then the arcs of the tokens that stay.  So it is the web of the
word of the stage up to marks.

* `FoamCat.exists_stageSweep`: the sweep.
* `FoamCat.nonempty_segmentEquiv_stage`: **the glued web is the web of the word of the stage.**
-/

noncomputable section

namespace FoamCat

open PresentedBicategory

variable {n : ℕ}

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {G : MarkedWeb B col}

/-- The live segments of a concatenation. -/
theorem live_append (A A' : List (B ⊕ G.Inner)) : G.live (A ++ A') = G.live A ++ G.live A' :=
  List.filter_append A A'

/-- The live segments of a pair. -/
theorem live_pair (a b : B ⊕ G.Inner) : G.live [a, b] = G.live [a] ++ G.live [b] :=
  live_append [a] [b]

/-- The live segments in another order. -/
theorem live_perm {A A' : List (B ⊕ G.Inner)} (h : A.Perm A') : (G.live A).Perm (G.live A') :=
  h.filter _

/-- A segment of positive colour is live. -/
theorem live_singleton {s : B ⊕ G.Inner} (hs : G.colour s ≠ 0) : G.live [s] = [s] := by
  simp [live, hs]

/-- A segment of colour zero is not live. -/
theorem live_singleton_zero {s : B ⊕ G.Inner} (hs : G.colour s = 0) : G.live [s] = [] := by
  simp [live, hs]

namespace Sweep

variable {Λ₀ P S : List (B ⊕ G.Inner)} {vs : List (Fin G.numVertices)} {w : List WebStep}
  {v : Fin G.numVertices} {a b c : B ⊕ G.Inner} {L : List ℕ}

/-- A sweep passes a vertex that joins two segments, of which one may have colour zero. -/
theorem mergeLive (h : G.Sweep Λ₀ vs w (P ++ G.live [a, b] ++ S)) (ho : G.outs v = [c])
    (hc : G.colour c ≠ 0) (hi : (G.ins v).Perm [a, b]) (hL : (eraseZeros L).length = P.length) :
    G.Sweep Λ₀ (v :: vs) (mergeWord L (G.colour a) (G.colour b) ++ w) (P ++ c :: S) := by
  have ho' : G.live (G.outs v) = [c] := ho ▸ live_singleton hc
  have hi' := live_perm hi
  rw [List.append_assoc] at h
  by_cases ha : G.colour a = 0
  · by_cases hb : G.colour b = 0
    · have e := sum_live_colour_eq (G := G) v
      rw [ho', (hi'.map _).sum_eq] at e
      simp [live, ha, hb, hc] at e
    · have e : G.live [a, b] = [b] := by simp [live, ha, hb]
      rw [e] at h hi'
      rw [mergeWord, if_pos (Or.inl ha)]
      exact h.straight ho' (List.perm_singleton.1 hi')
  · by_cases hb : G.colour b = 0
    · have e : G.live [a, b] = [a] := by simp [live, ha, hb]
      rw [e] at h hi'
      rw [mergeWord, if_pos (Or.inr hb)]
      exact h.straight ho' (List.perm_singleton.1 hi')
    · have e : G.live [a, b] = [a, b] := by simp [live, ha, hb]
      rw [e] at h hi'
      rw [mergeWord, if_neg (not_or.2 ⟨ha, hb⟩), hL]
      exact h.merge ho' hi'

/-- A sweep passes a vertex that divides a segment in two, of which one may have colour zero. -/
theorem splitLive (h : G.Sweep Λ₀ vs w (P ++ c :: S)) (ho : (G.outs v).Perm [a, b])
    (hc : G.colour c ≠ 0) (hi : G.ins v = [c]) (hL : (eraseZeros L).length = P.length) :
    G.Sweep Λ₀ (v :: vs) (splitWord L (G.colour a) (G.colour b) ++ w)
      (P ++ G.live [a, b] ++ S) := by
  have hi' : G.live (G.ins v) = [c] := hi ▸ live_singleton hc
  have ho' := live_perm ho
  rw [List.append_assoc]
  by_cases ha : G.colour a = 0
  · by_cases hb : G.colour b = 0
    · have e := sum_live_colour_eq (G := G) v
      rw [hi', (ho'.map _).sum_eq] at e
      simp [live, ha, hb] at e
      exact absurd e.symm hc
    · have e : G.live [a, b] = [b] := by simp [live, ha, hb]
      rw [e] at ho' ⊢
      rw [splitWord, if_pos (Or.inl ha)]
      exact h.straight (List.perm_singleton.1 ho') hi'
  · by_cases hb : G.colour b = 0
    · have e : G.live [a, b] = [a] := by simp [live, ha, hb]
      rw [e] at ho' ⊢
      rw [splitWord, if_pos (Or.inr hb)]
      exact h.straight (List.perm_singleton.1 ho') hi'
    · have e : G.live [a, b] = [a, b] := by simp [live, ha, hb]
      rw [e] at ho' ⊢
      rw [splitWord, if_neg (not_or.2 ⟨ha, hb⟩), hL]
      exact h.split ho' hi'

/-- A sweep passes marks, one after the other. -/
theorem straights {ι : Type*} {fo fi : ι → B ⊕ G.Inner} {f : ι → Fin G.numVertices} :
    ∀ (J : List ι), (∀ j ∈ J, G.live (G.outs (f j)) = [fo j] ∧ G.live (G.ins (f j)) = [fi j]) →
      ∀ {P : List (B ⊕ G.Inner)} {vs : List (Fin G.numVertices)},
      G.Sweep Λ₀ vs w (P ++ J.map fi ++ S) →
      G.Sweep Λ₀ ((J.map f).reverse ++ vs) w (P ++ J.map fo ++ S)
  | [], _, _, _, h => h
  | j :: J, hJ, P, vs, h => by
    rw [List.map_cons, List.append_assoc, List.cons_append] at h
    have h' := h.straight (hJ j List.mem_cons_self).1 (hJ j List.mem_cons_self).2
    rw [List.append_cons P, ← List.append_assoc (P ++ [fo j])] at h'
    have h'' := straights J (fun i hi => hJ i (List.mem_cons_of_mem _ hi)) h'
    simpa [List.append_assoc] using h''

/-- A sweep passes the four vertices of the resolution of a crossing by the two rungs. -/
theorem crossing {c₀ c₁ c₂ c₃ s₀ s₁ s₂ s₃ : B ⊕ G.Inner} {v₀ v₁ v₂ v₃ : Fin G.numVertices}
    (h : G.Sweep Λ₀ vs w (P ++ [c₁, c₀] ++ S))
    (hc₀ : G.colour c₀ ≠ 0) (hc₁ : G.colour c₁ ≠ 0) (hc₂ : G.colour c₂ ≠ 0)
    (hc₃ : G.colour c₃ ≠ 0) (hs₁ : G.colour s₁ ≠ 0)
    (ho₀ : G.outs v₀ = [s₁]) (hi₀ : G.ins v₀ = [c₀, s₀])
    (ho₁ : G.outs v₁ = [s₀, s₂]) (hi₁ : G.ins v₁ = [c₁])
    (ho₂ : G.outs v₂ = [c₂, s₃]) (hi₂ : G.ins v₂ = [s₁])
    (ho₃ : G.outs v₃ = [c₃]) (hi₃ : G.ins v₃ = [s₃, s₂])
    (hL : (eraseZeros L).length = P.length) :
    G.Sweep Λ₀ (v₃ :: v₂ :: v₀ :: v₁ :: vs)
      (eRung L (G.colour s₂) (G.colour c₂) (G.colour s₃) ++
        fRung L (G.colour s₂) (G.colour c₀) (G.colour s₀) ++ w) (P ++ [c₃, c₂] ++ S) := by
  have hL' : (eraseZeros (L ++ [G.colour s₂])).length = (P ++ G.live [s₂]).length := by
    rw [eraseZeros_append, List.length_append, List.length_append, hL]
    refine congrArg _ ?_
    by_cases e : G.colour s₂ = 0 <;> simp [eraseZeros, live, e]
  have h₁ : G.Sweep Λ₀ (v₁ :: vs) (splitWord L (G.colour s₂) (G.colour s₀) ++ w)
      (P ++ G.live [s₂, s₀] ++ c₀ :: S) :=
    (show G.Sweep Λ₀ vs w (P ++ c₁ :: c₀ :: S) by simpa using h).splitLive
      (ho₁ ▸ List.Perm.swap s₂ s₀ []) hc₁ hi₁ hL
  rw [show P ++ G.live [s₂, s₀] ++ c₀ :: S = (P ++ G.live [s₂]) ++ G.live [s₀, c₀] ++ S by
    rw [live_pair s₂, live_pair s₀, live_singleton hc₀]
    simp] at h₁
  have h₂ := h₁.mergeLive ho₀ hs₁ (hi₀ ▸ List.Perm.swap s₀ c₀ []) hL'
  have h₃ := h₂.splitLive (a := s₃) (b := c₂) (ho₂ ▸ List.Perm.swap s₃ c₂ []) hs₁ hi₂ hL'
  rw [show (P ++ G.live [s₂]) ++ G.live [s₃, c₂] ++ S = P ++ G.live [s₂, s₃] ++ c₂ :: S by
    rw [live_pair s₃, live_pair s₂, live_singleton hc₂]
    simp] at h₃
  have h₄ := h₃.mergeLive ho₃ hc₃ (hi₃ ▸ List.Perm.swap s₂ s₃ []) hL
  simpa [eRung, fRung, List.append_assoc] using h₄

end Sweep

end MarkedWeb

/-- A list on `a + b + c` places in three parts. -/
theorem ofFn_eq_append {α : Type*} {a b c m : ℕ} (e : m = a + b + c) (f : Fin m → α) :
    List.ofFn f = (List.ofFn fun i : Fin a => f ⟨i, by omega⟩) ++
      (List.ofFn fun i : Fin b => f ⟨a + i, by omega⟩) ++
      List.ofFn fun i : Fin c => f ⟨a + b + i, by omega⟩ := by
  subst e
  rw [List.ofFn_add, List.ofFn_add]
  rfl

/-- The words of the layers make the word of the stage. -/
theorem stageWord_eq_flatten : ∀ (ls : List (TokenLayer n)) (τ : StageStates ls),
    stageWord ls τ =
      (List.ofFn fun i : Fin ls.length => TokenLayer.word _ (τ i)).reverse.flatten
  | [], _ => rfl
  | l :: ls, τ => by
    rw [stageWord, stageWord_eq_flatten ls]
    simp [List.ofFn_succ, List.getElem_cons_succ]
    rfl

section Layer

variable {B : Type} {col : B → ℕ} {G : MarkedWeb B col} {l : TokenLayer n} {t : TokenLayer.State l}

/-- The middle of a layer is passed by the word of the layer. -/
theorem exists_middleSweep (hn : 0 < n) (ht : TokenLayer.Fitting l t)
    (dm : TokenLayer.End l → B ⊕ G.Inner)
    (f : Fin (TokenLayer.coreWeb l t).numVertices → Fin G.numVertices)
    (inn : (TokenLayer.coreWeb l t).Inner → G.Inner)
    (hcol : ∀ e, G.colour (dm e) = tokenLabel (TokenLayer.endToken l e))
    (hinn : ∀ s, G.colour (Sum.inr (inn s)) = (TokenLayer.coreWeb l t).colInner s)
    (ho : ∀ a, G.outs (f a) = ((TokenLayer.coreWeb l t).outs a).map
      (Sum.elim (fun b => dm (TokenLayer.coreEnd l b)) fun s => Sum.inr (inn s)))
    (hi : ∀ a, G.ins (f a) = ((TokenLayer.coreWeb l t).ins a).map
      (Sum.elim (fun b => dm (TokenLayer.coreEnd l b)) fun s => Sum.inr (inn s)))
    {P S : List (B ⊕ G.Inner)} (hP : P.length = l.1.length) :
    ∃ vs : List (Fin (TokenLayer.coreWeb l t).numVertices),
      G.Sweep (P ++ (List.ofFn fun a : Fin (TokenLayer.tokensIn l.2.1).length =>
          dm (.inl ⟨l.1.length + a, by simp [TokenLayer.dom]; omega⟩)) ++ S)
        (vs.map f) (TokenLayer.word l t)
        (P ++ (List.ofFn fun a : Fin (TokenLayer.tokensOut l.2.1).length =>
          dm (.inr ⟨l.1.length + a, by simp [TokenLayer.cod]; omega⟩)) ++ S) ∧
      vs.Nodup ∧ ∀ a, a ∈ vs := by
  have hpos : ∀ e, G.colour (dm e) ≠ 0 := fun e => by
    have hm := eraseZeros_map_tokenLabel hn [TokenLayer.endToken l e]
    intro h0
    rw [hcol] at h0
    simp [eraseZeros, h0] at hm
  have hL : (eraseZeros (l.1.map tokenLabel)).length = P.length := by
    rw [eraseZeros_map_tokenLabel hn, List.length_map, hP]
  obtain ⟨p, g | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact g.elim
  · refine ⟨[(0 : Fin 1)], ?_, List.nodup_singleton _, fun a => ?_⟩
    · have hs : ∀ A A' : B ⊕ G.Inner, G.colour A ≠ 0 → G.colour A' ≠ 0 → ∀ C, G.colour C ≠ 0 →
          G.outs (f (0 : Fin 1)) = [C] → G.ins (f (0 : Fin 1)) = [A, A'] →
          G.Sweep (P ++ [A, A'] ++ S) [f (0 : Fin 1)] [.merge p.length] (P ++ [C] ++ S) := by
        intro A A' hA hA' C hC hoC hiA
        have hm := (MarkedWeb.Sweep.nil (P ++ G.live [A, A'] ++ S)).mergeLive hoC hC
          (List.Perm.of_eq hiA) hL
        rw [mergeWord, if_neg (not_or.2 ⟨hA, hA'⟩), hL, hP] at hm
        simpa [MarkedWeb.live, hA, hA'] using hm
      exact hs _ _ (hpos _) (hpos _) _ (hpos _) (ho (0 : Fin 1)) (hi (0 : Fin 1))
    · exact List.mem_singleton.2 (Subsingleton.elim (α := Fin 1) a 0)
  · refine ⟨[(0 : Fin 1)], ?_, List.nodup_singleton _, fun a => ?_⟩
    · have hs : ∀ A A' : B ⊕ G.Inner, G.colour A = z.label → G.colour A' ≠ 0 → G.colour A ≠ 0 →
          ∀ C, G.colour C ≠ 0 →
          G.outs (f (0 : Fin 1)) = [A, A'] → G.ins (f (0 : Fin 1)) = [C] →
          G.Sweep (P ++ [C] ++ S) [f (0 : Fin 1)] [.split p.length z.label]
            (P ++ [A, A'] ++ S) := by
        intro A A' hz hA' hA C hC hoA hiC
        have hm := (show G.Sweep (P ++ [C] ++ S) [] [] (P ++ C :: S) by
          simpa using MarkedWeb.Sweep.nil (P ++ [C] ++ S)).splitLive
          (List.Perm.of_eq hoA) hC hiC hL
        rw [splitWord, if_neg (not_or.2 ⟨hA, hA'⟩), hL, hP, hz,
          show G.live [A, A'] = [A, A'] by simp [MarkedWeb.live, hA, hA']] at hm
        simpa using hm
      exact hs _ _ ((hcol _).trans (by simp [TokenLayer.endToken, TokenLayer.cod,
        TokenLayer.tokensOut, tokenLabel])) (hpos _) (hpos _) _ (hpos _)
        (ho (0 : Fin 1)) (hi (0 : Fin 1))
    · exact List.mem_singleton.2 (Subsingleton.elim (α := Fin 1) a 0)
  · obtain ⟨hx, hy, htn⟩ := ht
    let inn' : Fin 4 → G.Inner := inn
    have hinn' : ∀ s : Fin 4, G.colour (Sum.inr (inn' s)) =
        ![(t.1 : ℕ), y.colour + t.1, x.colour - t.1, y.colour + t.1 - x.colour] s := hinn
    refine ⟨[(3 : Fin 4), (2 : Fin 4), (0 : Fin 4), (1 : Fin 4)], ?_, (by decide :
      [(3 : Fin 4), (2 : Fin 4), (0 : Fin 4), (1 : Fin 4)].Nodup), ?_⟩
    · have hs := (MarkedWeb.Sweep.nil
          (P ++ [dm (TokenLayer.coreEnd _ (1 : Fin 4)), dm (TokenLayer.coreEnd _ (0 : Fin 4))] ++
            S)).crossing
        (c₀ := dm (TokenLayer.coreEnd _ (0 : Fin 4))) (c₁ := dm (TokenLayer.coreEnd _ (1 : Fin 4)))
        (c₂ := dm (TokenLayer.coreEnd _ (2 : Fin 4))) (c₃ := dm (TokenLayer.coreEnd _ (3 : Fin 4)))
        (s₀ := Sum.inr (inn' (0 : Fin 4))) (s₁ := Sum.inr (inn' (1 : Fin 4)))
        (s₂ := Sum.inr (inn' (2 : Fin 4))) (s₃ := Sum.inr (inn' (3 : Fin 4)))
        (hpos _) (hpos _) (hpos _) (hpos _)
        (by rw [hinn']; show y.colour + t.1 ≠ 0; have := y.colour_pos; omega)
        (ho (0 : Fin 4)) (hi (0 : Fin 4)) (ho (1 : Fin 4)) (hi (1 : Fin 4))
        (ho (2 : Fin 4)) (hi (2 : Fin 4)) (ho (3 : Fin 4)) (hi (3 : Fin 4)) hL
      rw [hinn', hinn', hinn', hcol, hcol, List.append_nil] at hs
      simp only [TokenLayer.endToken, TokenLayer.coreEnd, TokenLayer.dom, TokenLayer.cod,
        TokenLayer.tokensIn, TokenLayer.tokensOut] at hs
      simp [tokenLabel, Strand.label, hx, hy] at hs
      simp [TokenLayer.word]
      exact hs
    · intro a
      have key : ∀ a : Fin 4, a ∈ [(3 : Fin 4), 2, 0, 1] := by decide
      exact key a

/-- **A layer is passed by its word**, through all the vertices of its pieces. -/
theorem exists_layerSweep (hn : 0 < n) (ht : TokenLayer.Fitting l t)
    (dm : TokenLayer.End l → B ⊕ G.Inner)
    (f : ∀ j, Fin (TokenLayer.pieceWeb l t j).numVertices → Fin G.numVertices)
    (inn : ∀ j, (TokenLayer.pieceWeb l t j).Inner → G.Inner)
    (hcol : ∀ e, G.colour (dm e) = tokenLabel (TokenLayer.endToken l e))
    (hinn : ∀ j s, G.colour (Sum.inr (inn j s)) = (TokenLayer.pieceWeb l t j).colInner s)
    (ho : ∀ j a, G.outs (f j a) = ((TokenLayer.pieceWeb l t j).outs a).map
      (Sum.elim (fun b => dm (TokenLayer.pieceEnd l j b)) fun s => Sum.inr (inn j s)))
    (hi : ∀ j a, G.ins (f j a) = ((TokenLayer.pieceWeb l t j).ins a).map
      (Sum.elim (fun b => dm (TokenLayer.pieceEnd l j b)) fun s => Sum.inr (inn j s))) :
    ∃ vs : List (Σ j, Fin (TokenLayer.pieceWeb l t j).numVertices),
      G.Sweep (List.ofFn fun a => dm (.inl a)) (vs.map fun x => f x.1 x.2) (TokenLayer.word l t)
        (List.ofFn fun a => dm (.inr a)) ∧
      vs.Nodup ∧ ∀ x, x ∈ vs := by
  have hdom : (TokenLayer.dom l).length =
      l.1.length + (TokenLayer.tokensIn l.2.1).length + l.2.2.length := by
    simp [TokenLayer.dom, Nat.add_assoc]
  have hcod : (TokenLayer.cod l).length =
      l.1.length + (TokenLayer.tokensOut l.2.1).length + l.2.2.length := by
    simp [TokenLayer.cod, Nat.add_assoc]
  obtain ⟨vs, hs, hnd, hmem⟩ := exists_middleSweep hn ht dm (f (.inr (.inr ())))
    (inn (.inr (.inr ()))) hcol (hinn (.inr (.inr ()))) (ho (.inr (.inr ())))
    (hi (.inr (.inr ())))
    (P := List.ofFn fun a : Fin l.1.length => dm (.inl ⟨a, by omega⟩))
    (S := List.ofFn fun a : Fin l.2.2.length =>
      dm (.inl ⟨l.1.length + (TokenLayer.tokensIn l.2.1).length + a, by omega⟩))
    (List.length_ofFn)
  have hpos : ∀ e, G.colour (dm e) ≠ 0 := fun e => by
    have hm := eraseZeros_map_tokenLabel hn [TokenLayer.endToken l e]
    intro h0
    rw [hcol] at h0
    simp [eraseZeros, h0] at hm
  have hp := MarkedWeb.Sweep.straights (P := []) (List.finRange l.1.length)
    (fo := fun a : Fin _ => dm (.inr ⟨a, by omega⟩))
    (fi := fun a : Fin _ => dm (.inl ⟨a, by omega⟩))
    (f := fun a => f (.inl a) (0 : Fin 1)) (fun a _ => ⟨?_, ?_⟩) (w := TokenLayer.word l t)
    (Λ₀ := List.ofFn fun a => dm (.inl a))
    (vs := vs.map (f (.inr (.inr ()))))
    (S := (List.ofFn fun a : Fin (TokenLayer.tokensOut l.2.1).length =>
        dm (.inr ⟨l.1.length + a, by omega⟩)) ++ List.ofFn fun a : Fin l.2.2.length =>
      dm (.inl ⟨l.1.length + (TokenLayer.tokensIn l.2.1).length + a, by omega⟩)) ?_
  · have hq := MarkedWeb.Sweep.straights (List.finRange l.2.2.length)
      (fo := fun a : Fin _ =>
        dm (.inr ⟨l.1.length + (TokenLayer.tokensOut l.2.1).length + a, by omega⟩))
      (fi := fun a : Fin _ =>
        dm (.inl ⟨l.1.length + (TokenLayer.tokensIn l.2.1).length + a, by omega⟩))
      (f := fun a => f (.inr (.inl a)) (0 : Fin 1)) (fun a _ => ⟨?_, ?_⟩)
      (Λ₀ := List.ofFn fun a => dm (.inl a)) (w := TokenLayer.word l t)
      (P := (List.finRange l.1.length).map (fun a : Fin _ => dm (.inr ⟨a, by omega⟩)) ++
        List.ofFn fun a : Fin (TokenLayer.tokensOut l.2.1).length =>
          dm (.inr ⟨l.1.length + a, by omega⟩)) (S := [])
      (vs := ((List.finRange l.1.length).map fun a => f (.inl a) (0 : Fin 1)).reverse ++
        vs.map (f (.inr (.inr ())))) ?_
    · refine ⟨((List.finRange l.2.2.length).map fun a =>
          (⟨.inr (.inl a), (0 : Fin 1)⟩ : Σ j, Fin (TokenLayer.pieceWeb l t j).numVertices)).reverse
        ++ (((List.finRange l.1.length).map fun a => ⟨.inl a, (0 : Fin 1)⟩).reverse ++
          vs.map fun a => ⟨.inr (.inr ()), a⟩), ?_, ?_, ?_⟩
      · have hq' : G.Sweep (List.ofFn fun a => dm (.inl a))
            (((List.finRange l.2.2.length).map fun a => f (.inr (.inl a)) (0 : Fin 1)).reverse ++
              (((List.finRange l.1.length).map fun a => f (.inl a) (0 : Fin 1)).reverse ++
                vs.map (f (.inr (.inr ()))))) (TokenLayer.word l t)
            (List.ofFn fun a => dm (.inr a)) := by
          rw [ofFn_eq_append hcod fun a => dm (.inr a)]
          simpa [List.ofFn_eq_map] using hq
        simp only [List.map_append, List.map_reverse, List.map_map, Function.comp_def]
        exact hq'
      · simp only [List.nodup_append, List.nodup_reverse, List.mem_append, List.mem_reverse,
          List.mem_map]
        refine ⟨(List.nodup_finRange _).map fun a a' e => ?_,
          ⟨(List.nodup_finRange _).map fun a a' e => ?_,
            hnd.map fun a a' e => ?_, ?_⟩, ?_⟩
        · simpa using (Sigma.mk.inj_iff.1 e).1
        · simpa using (Sigma.mk.inj_iff.1 e).1
        · exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
        · rintro _ ⟨a, -, rfl⟩ _ ⟨a', -, rfl⟩ e
          cases congrArg Sigma.fst e
        · rintro _ ⟨a, -, rfl⟩ _ (⟨a', -, rfl⟩ | ⟨a', -, rfl⟩) e <;>
            cases congrArg Sigma.fst e
      · rintro ⟨a | a | ⟨⟩, b⟩
        · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.2
            (List.mem_map.2 ⟨a, List.mem_finRange _, ?_⟩)))
          rw [Subsingleton.elim (α := Fin 1) b 0]
        · refine List.mem_append_left _ (List.mem_reverse.2
            (List.mem_map.2 ⟨a, List.mem_finRange _, ?_⟩))
          rw [Subsingleton.elim (α := Fin 1) b 0]
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (hmem b)))
    · exact (congrArg G.live (ho (.inr (.inl a)) (0 : Fin 1))).trans
        (MarkedWeb.live_singleton (hpos _))
    · exact (congrArg G.live (hi (.inr (.inl a)) (0 : Fin 1))).trans
        (MarkedWeb.live_singleton (hpos _))
    · simpa [List.ofFn_eq_map, List.append_assoc] using hp
  · exact (congrArg G.live (ho (.inl a) (0 : Fin 1))).trans
      (MarkedWeb.live_singleton (hpos _))
  · exact (congrArg G.live (hi (.inl a) (0 : Fin 1))).trans
      (MarkedWeb.live_singleton (hpos _))
  · rw [ofFn_eq_append hdom fun a => dm (.inl a)]
    simp only [List.ofFn_eq_map, List.append_assoc, List.nil_append] at hs ⊢
    exact hs

end Layer

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)} (h : IsTokenPath u ls v)
  (hL : 0 < ls.length) (τ : StageStates ls) (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- The web of a stage. -/
abbrev stageWeb : MarkedWeb (StageEnd u v) (endColour (u.map tokenLabel) (v.map tokenLabel)) :=
  (isGluing_stagePieces h hL τ hτ).web

/-- The segment of a mark in the web of a stage. -/
def markSegment (x : StageMark u ls) : StageEnd u v ⊕ (stageWeb h hL τ hτ).Inner :=
  Sum.map id Sum.inl (markEquiv h hL x)

/-- The segments of a region in the web of a stage. -/
def markRow (r : Fin (ls.length + 1)) : List (StageEnd u v ⊕ (stageWeb h hL τ hτ).Inner) :=
  List.ofFn fun a => markSegment h hL τ hτ ⟨r, a⟩

/-- The piece of a vertex. -/
def pieceOf (x : Fin (stageWeb h hL τ hτ).numVertices) : StagePieceIndex ls :=
  stagePieceEquiv ls (finSigmaFinEquiv.symm x).1

/-- The colour of a mark in the web of a stage. -/
theorem colour_markSegment (x : StageMark u ls) :
    (stageWeb h hL τ hτ).colour (markSegment h hL τ hτ x) =
      tokenLabel (tokensAt u ls x.1)[x.2] := by
  rw [← colour_markEquiv h hL x]
  rcases e : markEquiv h hL x with s | s <;>
    simp only [markSegment, e, MarkedWeb.colour] <;> rfl

include hτ in
/-- The segments and vertices of one piece in the web of a stage. -/
theorem exists_stagePiece (x : StagePieceIndex ls) :
    ∃ (f : Fin (TokenLayer.pieceWeb _ (τ x.1) x.2).numVertices →
        Fin (stageWeb h hL τ hτ).numVertices)
      (inn : (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner → (stageWeb h hL τ hτ).Inner),
      Function.Injective f ∧ (∀ y, pieceOf h hL τ hτ y = x ↔ ∃ a, f a = y) ∧
      (∀ a, (stageWeb h hL τ hτ).outs (f a) = ((TokenLayer.pieceWeb _ (τ x.1) x.2).outs a).map
        (Sum.elim (fun b => markSegment h hL τ hτ (layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b)))
          fun s => Sum.inr (inn s))) ∧
      (∀ a, (stageWeb h hL τ hτ).ins (f a) = ((TokenLayer.pieceWeb _ (τ x.1) x.2).ins a).map
        (Sum.elim (fun b => markSegment h hL τ hτ (layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b)))
          fun s => Sum.inr (inn s))) ∧
      ∀ s, (stageWeb h hL τ hτ).colour (Sum.inr (inn s)) =
        (TokenLayer.pieceWeb _ (τ x.1) x.2).colInner s := by
  obtain ⟨j, rfl⟩ := (stagePieceEquiv ls).surjective x
  have hG := isGluing_stagePieces h hL τ hτ
  refine ⟨hG.vertex j, fun s => Sum.inr ⟨j, s⟩, fun a b e => ?_, fun y => ?_,
    fun a => hG.outs_vertex j a, fun a => hG.ins_vertex j a, fun s => rfl⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective e)).2
  · obtain ⟨⟨j', b⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [pieceOf, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨b, rfl⟩
    · rintro ⟨a, e⟩
      exact (congrArg Sigma.fst (finSigmaFinEquiv.injective e)).symm

include hτ in
/-- A layer of a stage is passed by its word, through the vertices of its pieces. -/
theorem exists_stageLayerSweep (hn : 0 < n) (i : Fin ls.length) :
    ∃ vs, (stageWeb h hL τ hτ).Sweep (markRow h hL τ hτ i.castSucc) vs
        (TokenLayer.word _ (τ i)) (markRow h hL τ hτ i.succ) ∧
      vs.Nodup ∧ ∀ y, y ∈ vs ↔ (pieceOf h hL τ hτ y).1 = i := by
  choose f inn hf hrange ho hi hinn using fun j => exists_stagePiece h hL τ hτ ⟨i, j⟩
  obtain ⟨vs, hs, hnd, hmem⟩ := exists_layerSweep hn (hτ i)
    (fun e => markSegment h hL τ hτ (layerMark h i e)) f inn
    (fun e => by rw [colour_markSegment, getElem_layerMark]) hinn ho hi
  refine ⟨vs.map fun x => f x.1 x.2, ?_, hnd.map_on fun x _ y _ e => ?_, fun y => ?_⟩
  · have hb : markRow h hL τ hτ i.castSucc =
        List.ofFn fun a => markSegment h hL τ hτ (layerMark h i (.inl a)) := by
      rw [markRow, List.ofFn_congr (congrArg List.length (tokensAt_eq_dom h i i.isLt))]
      rfl
    have ht : markRow h hL τ hτ i.succ =
        List.ofFn fun a => markSegment h hL τ hτ (layerMark h i (.inr a)) := by
      rw [markRow, List.ofFn_congr (congrArg List.length (tokensAt_succ u ls i i.isLt))]
      rfl
    rw [hb, ht]
    exact hs
  · obtain ⟨j, a⟩ := x
    obtain ⟨j', a'⟩ := y
    have hj := ((hrange j' (f j a)).2 ⟨a', e.symm⟩).symm.trans ((hrange j (f j a)).2 ⟨a, rfl⟩)
    obtain rfl : j' = j := eq_of_heq (Sigma.mk.inj_iff.1 hj).2
    exact congrArg (Sigma.mk j') (hf j' e)
  · rw [List.mem_map]
    constructor
    · rintro ⟨⟨j, a⟩, -, rfl⟩
      rw [(hrange j (f j a)).2 ⟨a, rfl⟩]
    · intro hy
      obtain ⟨j, hj⟩ : ∃ j, pieceOf h hL τ hτ y = ⟨i, j⟩ := by
        revert hy
        generalize pieceOf h hL τ hτ y = x
        rintro rfl
        exact ⟨x.2, rfl⟩
      obtain ⟨a, ha⟩ := (hrange j y).1 hj
      exact ⟨⟨j, a⟩, hmem _, ha⟩

include hτ in
/-- **A stage is passed by its word**, from the sources to the targets through all vertices. -/
theorem exists_stageSweep (hn : 0 < n) :
    ∃ vs, (stageWeb h hL τ hτ).Sweep
        ((List.finRange (u.map tokenLabel).length).map fun i => Sum.inl (Sum.inl i)) vs
        (stageWord ls τ)
        ((List.finRange (v.map tokenLabel).length).map fun i => Sum.inl (Sum.inr i)) ∧
      vs.Nodup ∧ ∀ y, y ∈ vs := by
  have key : ∀ (r : ℕ) (hr : r ≤ ls.length), ∃ vs,
      (stageWeb h hL τ hτ).Sweep (markRow h hL τ hτ 0) vs
        ((List.ofFn fun i : Fin ls.length => TokenLayer.word _ (τ i)).take r).reverse.flatten
        (markRow h hL τ hτ ⟨r, Nat.lt_succ_of_le hr⟩) ∧
      vs.Nodup ∧ ∀ y, y ∈ vs ↔ ((pieceOf h hL τ hτ y).1 : ℕ) < r := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨[], .nil _, List.nodup_nil, fun y => by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨vs, hs, hnd, hmem⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨vs', hs', hnd', hmem'⟩ := exists_stageLayerSweep h hL τ hτ hn ⟨r, hr⟩
      refine ⟨vs' ++ vs, ?_, List.nodup_append.2 ⟨hnd', hnd, fun a ha b hb e => ?_⟩, fun y => ?_⟩
      · rw [List.take_add_one, List.getElem?_ofFn, dif_pos (show r < ls.length from hr)]
        simpa using hs.trans hs'
      · have h₁ := congrArg Fin.val ((hmem' a).1 ha)
        have h₂ := (hmem b).1 hb
        rw [e] at h₁
        simp at h₁
        omega
      · rw [List.mem_append, hmem', hmem, Fin.ext_iff]
        show _ = r ∨ _ ↔ _
        omega
  obtain ⟨vs, hs, hnd, hmem⟩ := key ls.length le_rfl
  refine ⟨vs, ?_, hnd, fun y => (hmem y).2 (pieceOf h hL τ hτ y).1.isLt⟩
  rw [List.take_of_length_le (le_of_eq (List.length_ofFn)), ← stageWord_eq_flatten] at hs
  have hsrc : markRow h hL τ hτ 0 =
      (List.finRange (u.map tokenLabel).length).map fun i => Sum.inl (Sum.inl i) := by
    rw [markRow]
    refine (List.ofFn_congr (n := (u.map tokenLabel).length) (by simp [tokensAt]) _).trans ?_
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun a _ => ?_
    have e : markEquiv h hL ⟨0, Fin.cast (by simp [tokensAt]) a⟩ = Sum.inl (Sum.inl a) :=
      (Equiv.eq_symm_apply _).1 rfl
    exact congrArg (Sum.map id Sum.inl) e
  have htgt : markRow h hL τ hτ (Fin.last ls.length) =
      (List.finRange (v.map tokenLabel).length).map fun i => Sum.inl (Sum.inr i) := by
    rw [markRow, List.ofFn_congr (show (tokensAt u ls (Fin.last ls.length : ℕ)).length =
      (v.map tokenLabel).length by simp [tokensAt_length h]), List.ofFn_eq_map]
    refine List.map_congr_left fun a _ => ?_
    have e : markEquiv h hL ⟨Fin.last _, Fin.cast (by simp [tokensAt_length h]) a⟩ =
        Sum.inl (Sum.inr a) :=
      (Equiv.eq_symm_apply _).1 rfl
    exact congrArg (Sum.map id Sum.inl) e
  rw [← hsrc, ← htgt]
  exact hs

include hτ in
/-- **The glued web of a stage is the web of its word up to marks.** -/
theorem nonempty_segmentEquiv_stage (hn : 0 < n) {M : ℕ}
    (hw : wordAct (webAct M) (stageWord ls τ) (some (u.map tokenLabel)) =
      some (v.map tokenLabel)) :
    Nonempty (MarkedWeb.SegmentEquiv (wordWeb hw) (stageWeb h hL τ hτ)) := by
  obtain ⟨vs, hs, hnd, hmem⟩ := exists_stageSweep h hL τ hτ hn
  have hu : 0 < (u.map tokenLabel).length := by
    have e : u = TokenLayer.dom ls[0] := by
      rw [← tokensAt_eq_dom h 0 hL, tokensAt]
    rw [List.length_map, e]
    rcases hl : ls[0] with ⟨p, g | z | z | ⟨x, y, over⟩, q⟩
    · exact g.elim
    all_goals simp [TokenLayer.dom, TokenLayer.tokensIn]
  have hne : ∀ c ∈ u.map tokenLabel, c ≠ 0 := fun c hc => by
    rw [← eraseZeros_map_tokenLabel hn] at hc
    simpa [eraseZeros] using (List.mem_filter.1 hc).2
  have hsrc : ∀ s ∈ ((List.finRange (u.map tokenLabel).length).map fun i => Sum.inl (Sum.inl i) :
      List (StageEnd u v ⊕ (stageWeb h hL τ hτ).Inner)),
      ∀ y, s ∉ (stageWeb h hL τ hτ).outs y := by
    intro s hs y
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
    intro hy
    refine ((stageWeb h hL τ hτ).boundary_mem (Sum.inl a)).1
      (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨y, rfl⟩, hy⟩) ?_
    obtain ⟨⟨j, b⟩, hb⟩ := (TokenLayer.bijective_pieceEnd ls[(0 : ℕ)]).2
      (.inl ⟨a, lt_of_lt_of_eq a.isLt
        (by rw [List.length_map, ← tokensAt_eq_dom h 0 hL, tokensAt])⟩)
    obtain ⟨f, inn, -, -, -, hi, -⟩ := exists_stagePiece h hL τ hτ ⟨⟨0, hL⟩, j⟩
    obtain ⟨L, hL', hbL⟩ := List.mem_flatten.1
      ((TokenLayer.inl_mem_iff ls[(0 : ℕ)] (τ ⟨0, hL⟩) j b).2.2
        (by dsimp only at hb; rw [hb]; rfl))
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hL'
    refine List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨f c, rfl⟩, ?_⟩
    rw [hi c]
    refine List.mem_map.2 ⟨Sum.inl b, hbL, ?_⟩
    have e : markEquiv h hL (layerMark h ⟨0, hL⟩ (TokenLayer.pieceEnd _ j b)) =
        Sum.inl (Sum.inl a) := by
      dsimp only at hb ⊢
      rw [hb]
      exact (Equiv.eq_symm_apply _).1 rfl
    exact congrArg (Sum.map id Sum.inl) e
  obtain ⟨levels, R, hm⟩ := hs.exists_sweepMaps (n := M) (l := u.map tokenLabel)
    (Sum.inl (Sum.inl ⟨0, hu⟩)) hnd
    ((List.nodup_finRange _).map (Sum.inl_injective.comp Sum.inl_injective)) hsrc
    (fun s hs => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
      exact hne _ (List.getElem_mem _))
    (List.ext_getElem (by simp) fun a ha _ => by simp [MarkedWeb.colour, endColour])
    (by simp [hw])
  exact ⟨MarkedWeb.SweepMaps.segmentEquiv hw hm hmem⟩

end FoamCat

end

/-
The arcs beside the layers if two parallels turn back.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CrossingExits
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PictureReading
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedPicture

/-!
# Arcs of parallels that turn back

A drawn link runs along parallels of a plane diagram, but two of them turn back right after a
crossing.  There the arcs on them before the turn are others than behind it.

## Main definitions

* `FoamCat.turnPlace`: the parameters of the strands on one side of the turn.

## Main results

* `FoamCat.IsTurnedPicture.layerReads`: the arcs beside a layer.
-/

noncomputable section

open Diagram Diagram.Layered Set KhRTwo

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ}

/-- The parameters of the strands, where the strand at the place `P₁` is taken before the turn if
`b` holds. -/
def turnPlace (S : StrandParameters T D δ) (P₁ : ℕ × ℕ) (b : Bool) (P : ℕ × ℕ) : ℝ :=
  if P = P₁ ∧ b then S.place P - δ / 2 else S.place P

namespace IsTurnedPicture

variable {Z : Canon.DrawnDiagram} {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ}
  {S : StrandParameters T D δ} {i₀ : Fin r} {g : ℕ} {P₁ : ℕ × ℕ}
  (h : IsTurnedPicture Z D z ε δ m lev i₀ g (S.place P₁))
  (hP₁ : ∀ j a b, D.IsCrossingParam i₀ j a b → ∃ a', IsExit S i₀ a' P₁)
include h hP₁

/-- The turn is right after a crossing. -/
theorem exists_of_mem_turnGap {i i' : Fin r} {a b u : ℝ} (hab : D.IsCrossingParam i i' a b) {n : ℕ}
    (hu : u ∈ turnGap i₀ g (S.place P₁) δ i n) :
    ∃ i' c d, i = i₀ ∧ D.IsCrossingParam i i' c d ∧ c + δ < u ∧ u < c + 3 / 2 * δ ∧
      ∃ a', IsExit S i₀ a' P₁ ∧ SameParam i i₀ c a' := by
  obtain ⟨rfl, -, k, hk⟩ := hu
  obtain ⟨a', ha'⟩ := hP₁ _ _ _ hab
  obtain ⟨⟨i', d, hd⟩, t, ht⟩ := ha'.isCrossingParam
  have ht' : S.place P₁ = a' + 3 / 2 * δ + t * (2 * Real.pi) := ht
  have hp : SameParam i i (a' + (t - k : ℤ) * (2 * Real.pi)) a' := ⟨rfl, t - k, by push_cast; ring⟩
  refine ⟨i', _, d, rfl, hd.of_sameParam hp, ?_, ?_, a', ha', hp⟩
  · push_cast
    linarith [hk.1]
  · push_cast
    linarith [hk.2]

/-- The turn is not on the way from a place to the next crossing. -/
theorem notMem_turnGap_before {j s : ℕ} {i i' : Fin r} {up : Bool}
    (hs : (levelWord [] T.layers j)[s]? = some (some i, up)) {a b : ℝ}
    (hab : D.IsCrossingParam i i' a b) {k : ℤ}
    (hc : IsClear D δ i (S.place (j, s) + k * (2 * Real.pi)) (a - δ)) {u : ℝ}
    (hu : u ∈ Icc (S.place (j, s) + k * (2 * Real.pi)) (a - δ)) (n : ℕ) :
    u ∉ turnGap i₀ g (S.place P₁) δ i n := by
  intro hG
  obtain ⟨i₁, c, d, -, hcd, h1, h2, -⟩ := h.exists_of_mem_turnGap hP₁ hab hG
  have hδ := h.grid.δ_pos
  have hp : SameParam i i (c - k * (2 * Real.pi)) c := ⟨rfl, -k, by push_cast; ring⟩
  rcases S.clear j s i up hs _ _ _ (hcd.of_sameParam hp) with h3 | h3
  · have := hc c ⟨by linarith, by linarith [hu.2]⟩ _ _ _ hcd
    rw [sub_self, abs_zero] at this
    linarith
  · linarith [hu.1]

/-- The turn is right after a crossing only at its own place. -/
theorem notMem_turnGap_after {i : Fin r} {a : ℝ} {P : ℕ × ℕ} (hP : IsExit S i a P)
    (hne : ¬(i = i₀ ∧ P = P₁)) {u : ℝ} (hu : u ∈ Icc (a + δ) (a + 3 / 2 * δ)) (n : ℕ) :
    u ∉ turnGap i₀ g (S.place P₁) δ i n := by
  intro hG
  obtain ⟨⟨i', b, hab⟩, -⟩ := hP.isCrossingParam
  obtain ⟨i₁, c, d, rfl, hcd, h1, h2, a', ha', hp⟩ := h.exists_of_mem_turnGap hP₁ hab hG
  have hδ := h.grid.δ_pos
  obtain rfl : a = c := by
    by_contra hac
    have h3 := h.grid.separated _ _ _ _ _ _ _ hab hcd hac
    have h4 : |a - c| < δ := abs_lt.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    linarith
  exact hne ⟨rfl, hP.eq ha' hp⟩

variable [Nonempty (CodeArc Z.diagram)]

omit hP₁ in
/-- A component without crossings has the same arcs before and behind the turn. -/
theorem parallelArc_eq_of_forall_not (hno : ∀ j a b, ¬D.IsCrossingParam i₀ j a b) {n : ℕ}
    (hn : n < m i₀) :
    parallelArc Z D z lev i₀ (S.place P₁ - δ / 2) n = parallelArc Z D z lev i₀ (S.place P₁) n := by
  have h1 := h.parallelArc_add_int_mul i₀ (S.place P₁ - δ / 2) n 1
  rw [← h1, Int.cast_one, one_mul]
  exact (h.parallelArc_eq hn (by linarith [h.δ_lt]) (fun u hu => notMem_turnGap hu)
    fun u _ j a b hab => absurd hab (hno j a b)).symm

variable {up : Bool} (hup : (levelWord [] T.layers P₁.1)[P₁.2]? = some (some i₀, up))
include hup

/-- Where no crossing is left in the layer `j` the arcs are those at the place. -/
theorem parallelArc_turnPlace {j s : ℕ} {c : Bool} {i : Fin r} {b : Bool}
    (hP : (levelWord [] T.layers (j + c.toNat))[s]? = some (some i, b)) {l : TangleLayer r}
    (hl : T.layers[j]? = some l) (hno : ∀ x y o, l.2.1 = .inr (.inr (.inr (x, y, o))) →
      s ≠ l.1.length ∧ s ≠ l.1.length + 1) {n : ℕ} (hn : n < m i) :
    parallelArc Z D z lev i (turnPlace S P₁ (c == up) (j + c.toNat, s)) n =
      parallelArc Z D z lev i (S.place (j + c.toNat, s)) n := by
  unfold turnPlace
  split_ifs with hc
  · obtain ⟨rfl, hc⟩ := hc
    obtain rfl : c = up := by simpa using hc
    obtain ⟨hi, rfl⟩ : i = i₀ ∧ b = c := by simpa using hP.symm.trans hup
    subst hi
    refine h.parallelArc_eq_of_forall_not (fun j' a d hab => ?_) hn
    obtain ⟨a', ha'⟩ := hP₁ j' a d hab
    obtain ⟨x, y, o, hx, h1 | h1⟩ := ha'.exists_cross hP hl
    exacts [(hno x y o hx).1 h1, (hno x y o hx).2 h1]
  · rfl

/-- The arcs where a strand leaves a crossing. -/
theorem parallelArc_exit {i : Fin r} {a : ℝ} {b : Bool} {P : ℕ × ℕ}
    (hP : (levelWord [] T.layers P.1)[P.2]? = some (some i, b)) (he : IsExit S i a P) {n : ℕ}
    (hn : n < m i) : parallelArc Z D z lev i (turnPlace S P₁ (b == up) P) n =
      parallelArc Z D z lev i (a + δ) n := by
  obtain ⟨⟨i', d, hd⟩, hb⟩ := he.isCrossingParam
  unfold turnPlace
  split_ifs with hc
  · obtain ⟨k, hk⟩ := hb
    have hk' : S.place P = a + 3 / 2 * δ + k * (2 * Real.pi) := hk
    rw [hk', ← h.parallelArc_add_int_mul i (a + δ) n k]
    congr 1
    ring
  · refine h.parallelArc_eq_of_isBeside hd hb hn fun u hu =>
      h.notMem_turnGap_after hP₁ he (fun hne => hc ?_) hu n
    obtain ⟨rfl, rfl⟩ := hne
    obtain rfl : b = up := by simpa using congrArg (Option.map Prod.snd) (hP.symm.trans hup)
    simp

/-- The arcs where a strand comes to a crossing. -/
theorem parallelArc_entrance {i i' : Fin r} {a d : ℝ} {b : Bool} {P : ℕ × ℕ}
    (hP : (levelWord [] T.layers P.1)[P.2]? = some (some i, b)) (hd : D.IsCrossingParam i i' a d)
    (hb : IsBeside D δ i a (S.place P) false) {n : ℕ} (hn : n < m i) :
    parallelArc Z D z lev i (turnPlace S P₁ (b != up) P) n = parallelArc Z D z lev i (a - δ) n := by
  unfold turnPlace
  split_ifs with hc
  · obtain ⟨rfl, hc⟩ := hc
    obtain rfl : b = up := by simpa using congrArg (Option.map Prod.snd) (hP.symm.trans hup)
    simp at hc
  · exact h.parallelArc_eq_of_isBeside hd hb hn fun k u hu hcl =>
      h.notMem_turnGap_before hP₁ hP hd hcl hu n

/-- **The arcs beside a layer**, if those on the strands at the turn are taken on the side of the
layer. -/
theorem layerReads {slot : Fin Z.diagram.numCrossings → Fin 4}
    (hslot : ∀ c, IsMeetingSlot S Z z m lev c (slot c)) {j : ℕ} {l : TangleLayer r}
    (hl : T.layers[j]? = some l) :
    LayerReads Z.diagram l
      (levelArcs Z D z m lev (levelWord [] T.layers j) fun s => turnPlace S P₁ (!up) (j, s))
      (levelArcs Z D z m lev (levelWord [] T.layers (j + 1)) fun s => turnPlace S P₁ up (j + 1, s))
      (meetingAt S Z m lev j) slot := by
  obtain ⟨p, e, q⟩ := l
  have e1 : levelWord [] T.layers j = p ++ e.dom TangleStrand.reverse PEmpty.elim ++ q :=
    (levelWord_eq T.isPath).1 j _ hl
  have e2 : levelWord [] T.layers (j + 1) = p ++ e.cod TangleStrand.reverse PEmpty.elim ++ q := by
    rw [levelWord, hl]
    rfl
  have hbot : ∀ {s : ℕ} {i : Fin r} {b : Bool}, (levelWord [] T.layers j)[s]? = some (some i, b) →
      (∀ x y o, e = .inr (.inr (.inr (x, y, o))) → s ≠ p.length ∧ s ≠ p.length + 1) →
        ∀ n < m i, parallelArc Z D z lev i (turnPlace S P₁ (!up) (j, s)) n =
          parallelArc Z D z lev i (S.place (j, s)) n := fun {s i b} hs hno n hn => by
    simpa using h.parallelArc_turnPlace hP₁ hup (c := false) hs hl hno hn
  have htop : ∀ {s : ℕ} {i : Fin r} {b : Bool},
      (levelWord [] T.layers (j + 1))[s]? = some (some i, b) →
      (∀ x y o, e = .inr (.inr (.inr (x, y, o))) → s ≠ p.length ∧ s ≠ p.length + 1) →
        ∀ n < m i, parallelArc Z D z lev i (turnPlace S P₁ up (j + 1, s)) n =
          parallelArc Z D z lev i (S.place (j + 1, s)) n := fun {s i b} hs hno n hn => by
    simpa using h.parallelArc_turnPlace hP₁ hup (c := true) hs hl hno hn
  have h1 : ∀ {A B C : List (TangleStrand r)} {s : ℕ} {y : TangleStrand r}, A[s]? = some y →
      (A ++ B ++ C)[s]? = some y := fun {A B C s y} hs => by
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1, hs]
  have h2 : ∀ {A B C : List (TangleStrand r)} {s : ℕ} {y : TangleStrand r}, C[s]? = some y →
      (A ++ B ++ C)[A.length + B.length + s]? = some y := fun {A B C s y} hs => by
    rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left, hs]
  have h3 : ∀ {A C : List (TangleStrand r)} {a b : TangleStrand r},
      (A ++ [a, b] ++ C)[A.length]? = some a ∧ (A ++ [a, b] ++ C)[A.length + 1]? = some b := by
    intro A C a b
    simp
  have key := h.toIsParallelPicture.layerReads S hslot hl
    (u := fun s => turnPlace S P₁ (!up) (j, s)) (v := fun s => turnPlace S P₁ up (j + 1, s))
    (fun s i b hs n hn => by
      have hlt : s < p.length := (List.getElem?_eq_some_iff.1 hs).1
      dsimp only at hs ⊢
      rw [hbot (by rw [e1]; exact h1 hs) (fun _ _ _ _ => ⟨by omega, by omega⟩) n hn,
        htop (by rw [e2]; exact h1 hs) (fun _ _ _ _ => ⟨by omega, by omega⟩) n hn,
        S.left j _ _ _ hl s hlt])
    (fun s i b hs n hn => by
      dsimp only at hs ⊢
      rw [hbot (by rw [e1]; exact h2 hs) (fun x y o he => by
          subst he
          simp only [Piece.dom, List.length_cons, List.length_nil]
          omega) n hn,
        htop (by rw [e2]; exact h2 hs) (fun x y o he => by
          subst he
          simp only [Piece.cod, List.length_cons, List.length_nil]
          omega) n hn,
        S.right j _ _ _ hl s (List.getElem?_eq_some_iff.1 hs).1])
    (fun i b hp n hn => by
      obtain rfl : e = _ := hp
      dsimp only
      rw [hbot (by rw [e1]; exact h3.1) (fun x y o he => by simp at he) n hn,
        hbot (by rw [e1]; exact h3.2) (fun x y o he => by simp at he) n hn, S.cap j _ _ _ hl])
    (fun i b hp n hn => by
      obtain rfl : e = _ := hp
      dsimp only
      rw [htop (by rw [e2]; exact h3.1) (fun x y o he => by simp at he) n hn,
        htop (by rw [e2]; exact h3.2) (fun x y o he => by simp at he) n hn, S.cup j _ _ _ hl])
    (fun i b i' b' o hp => by
      obtain rfl : e = _ := hp
      obtain ⟨k, k', hk, hk', hcr, -, -, b1, b2, b3, b4⟩ := S.crossing j _ _ _ _ _ hl
      obtain rfl : i = k := Option.some_injective _ hk
      obtain rfl : i' = k' := Option.some_injective _ hk'
      have s1 : (levelWord [] T.layers j)[p.length]? = some (some i, b) := by rw [e1]; exact h3.1
      have s2 : (levelWord [] T.layers j)[p.length + 1]? = some (some i', b') := by
        rw [e1]; exact h3.2
      have s3 : (levelWord [] T.layers (j + 1))[p.length]? = some (some i', b') := by
        rw [e2]; exact h3.1
      have s4 : (levelWord [] T.layers (j + 1))[p.length + 1]? = some (some i, b) := by
        rw [e2]; exact h3.2
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · have hx : IsExit S i (S.cross j).1 (if b then (j + 1, p.length + 1) else (j, p.length)) :=
          ⟨j, p, q, _, _, o, hl, .inl ⟨rfl, rfl, rfl⟩⟩
        cases b
        · have h4 := h.parallelArc_exit hP₁ hup (P := (j, p.length)) s1 hx hn
          have h5 := h.parallelArc_entrance hP₁ hup (P := (j + 1, p.length + 1)) s4 hcr b2 hn
          simpa [upSign, sub_eq_add_neg] using And.intro h4 h5
        · have h4 := h.parallelArc_exit hP₁ hup (P := (j + 1, p.length + 1)) s4 hx hn
          have h5 := h.parallelArc_entrance hP₁ hup (P := (j, p.length)) s1 hcr b1 hn
          simpa [upSign] using And.intro h5 h4
      · have hx : IsExit S i' (S.cross j).2 (if b' then (j + 1, p.length) else (j, p.length + 1)) :=
          ⟨j, p, q, _, _, o, hl, .inr ⟨rfl, rfl, rfl⟩⟩
        cases b'
        · have h4 := h.parallelArc_exit hP₁ hup (P := (j, p.length + 1)) s2 hx hn
          have h5 := h.parallelArc_entrance hP₁ hup (P := (j + 1, p.length)) s3 hcr.symm b4 hn
          simpa [upSign, sub_eq_add_neg] using And.intro h4 h5
        · have h4 := h.parallelArc_exit hP₁ hup (P := (j + 1, p.length)) s3 hx hn
          have h5 := h.parallelArc_entrance hP₁ hup (P := (j, p.length + 1)) s2 hcr.symm b3 hn
          simpa [upSign] using And.intro h5 h4)
  rwa [Layer.dom, Layer.cod, ← e1, ← e2] at key

end IsTurnedPicture

end FoamCat

end

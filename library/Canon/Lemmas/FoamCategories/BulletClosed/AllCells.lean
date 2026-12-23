/-
Every foam between webs on labels that fit is translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.PiecesDots
import Canon.Lemmas.FoamCategories.FoamCalculus.LocalPieces
import Canon.Lemmas.FoamCategories.BulletClosed.PiecesSeams
import Canon.Lemmas.FoamCategories.BulletClosed.PiecesSwaps

/-!
# All foams are translatable

Each generating foam on labels that fit is translatable, so every foam is.

* `FoamCat.translatableCell_gen`: the generators.
* `FoamCat.translatableCell_of_mem`: every foam.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The labels of a vertex that fits. -/
theorem Vertex.Fits.labels_pos {v : Vertex} (h : v.Fits n) : 0 ∉ v.labels := by
  cases v <;> simp only [Vertex.Fits] at h <;> simp [Vertex.labels] <;> omega

/-- The edges into a vertex that fits on labels that fit have sum at most `n`. -/
theorem Vertex.Fits.sum_le {v : Vertex} {A B : List ℕ} (hv : v.Fits n)
    (h : FitLabels n m (A ++ v.input ++ B)) : v.input.sum ≤ n := by
  cases v with
  | merge a b => simpa [Vertex.input] using hv.2.2
  | split a b => simpa [Vertex.input] using (h.1 (a + b) (by simp [Vertex.input])).2

/-- **The generating foams are translatable.** -/
theorem translatableCell_gen {g : FoamGen} {q : List ℕ}
    (h : FitLabels n m (g.left ++ g.piece.source ++ g.right))
    (hd : wordAct (webAct n) g.dom (some (g.left ++ g.piece.source ++ g.right)) = some q)
    (hc : wordAct (webAct n) g.cod (some (g.left ++ g.piece.source ++ g.right)) = some q) :
    TranslatableCell k n m (g.left ++ g.piece.source ++ g.right) q g.dom g.cod
      (FreeAlgebra.ι k ([], g, [])) := by
  obtain ⟨L, π, R⟩ := g
  have hL : eraseZeros L = L := FitLabels.eraseZeros_left (n := n) (m := m)
    (B := π.source ++ R) (by simpa using h)
  have hR : eraseZeros R = R :=
    List.filter_eq_self.2 fun a ha => by simpa using (h.1 a (by simp [ha])).1.ne'
  have key : 0 ∉ π.labels →
      (FreeAlgebra.ι k ([], (⟨L, π, R⟩ : FoamGen), []) : FoamCell k) = pieceCell k L π R :=
    fun h₀ => by rw [pieceCell, if_neg h₀, hL, hR]
  simp only [FoamGen.dom, FoamGen.cod] at h hd hc ⊢
  cases π with
  | dot a j =>
    have ha : 0 < a := (h.1 a (by simp [FoamPiece.source])).1
    rw [key (by simp [FoamPiece.labels]; omega)]
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, wordAct_nil,
      Option.some.injEq] at h hd ⊢
    subst hd
    exact translatableCell_dot h j
  | cup a b =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, wordAct_nil,
      Option.some.injEq, List.map_cons, WebStep.shift, Nat.add_zero] at h hd hc ⊢
    subst hd
    obtain ⟨hv, -⟩ := Vertex.fits_of_acts (v := .split a b) (A := L) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hc)
    rw [key (by simpa [FoamPiece.labels, Vertex.labels] using hv.labels_pos)]
    simpa [mergeWord, splitWord, hL, hv.1.ne', hv.2.ne'] using
      (translatableCell_cup_unzip (k := k) (h.of_split hv.1 hv.2) (h.1 (a + b) (by simp)).2).1
  | cap a b =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, wordAct_nil,
      Option.some.injEq, List.map_cons, WebStep.shift, Nat.add_zero] at h hd hc ⊢
    subst hc
    obtain ⟨hv, -⟩ := Vertex.fits_of_acts (v := .split a b) (A := L) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hd)
    rw [key (by simpa [FoamPiece.labels, Vertex.labels] using hv.labels_pos)]
    simpa [mergeWord, splitWord, hL, hv.1.ne', hv.2.ne'] using
      translatableCell_cap (k := k) (h.of_split hv.1 hv.2) (h.1 (a + b) (by simp)).2
  | zip a b =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, wordAct_nil,
      Option.some.injEq, List.map_cons, WebStep.shift, Nat.add_zero] at h hd hc ⊢
    subst hd
    obtain ⟨hv, -⟩ := Vertex.fits_of_acts (v := .merge a b) (A := L) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hc)
    rw [key (by simpa [FoamPiece.labels, Vertex.labels] using hv.labels_pos)]
    simpa [mergeWord, splitWord, hL, hv.1.ne', hv.2.1.ne'] using
      translatableCell_zip (k := k) h hv.2.2
  | unzip a b =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, wordAct_nil,
      Option.some.injEq, List.map_cons, WebStep.shift, Nat.add_zero] at h hd hc ⊢
    subst hc
    obtain ⟨hv, -⟩ := Vertex.fits_of_acts (v := .merge a b) (A := L) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hd)
    rw [key (by simpa [FoamPiece.labels, Vertex.labels] using hv.labels_pos)]
    simpa [mergeWord, splitWord, hL, hv.1.ne', hv.2.1.ne'] using
      (translatableCell_cup_unzip (k := k) h hv.2.2).2
  | assoc a b c =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, List.map_cons,
      WebStep.shift, Nat.add_zero] at h hd hc ⊢
    obtain ⟨hv, hu⟩ := Vertex.fits_of_acts (v := .split (a + b) c) (A := L) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hd)
    obtain ⟨hw, rfl⟩ := (Vertex.split a b).fits_of_act (A := L) (B := c :: R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hu)
    have h₁ : FitLabels n m (L ++ [a + b] ++ c :: R) := by simpa using h.of_split hv.1 hv.2
    have h₂ : FitLabels n m (L ++ [a, b, c] ++ R) := by simpa using h₁.of_split hw.1 hw.2
    obtain ⟨hw₁, hw₂⟩ := hw
    have hc₀ : 0 < c := hv.2
    rw [key (by simp [FoamPiece.labels]; omega)]
    have tu := (translatableCell_splitSeams (k := k) h₂ (h.1 (a + b + c) (by simp)).2).2
    simpa [splitLeft, splitRight, splitWord, hL, hw₁.ne', hw₂.ne', hc₀.ne', Vertex.edges_eq,
      eraseZeros_append, eraseZeros_cons] using tu
  | coassoc a b c =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_nil, List.map_cons,
      WebStep.shift, Nat.add_zero] at h hd hc ⊢
    obtain ⟨hv, hu⟩ := Vertex.fits_of_acts (v := .split a (b + c)) (A := L) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step, Nat.add_assoc] using hd)
    obtain ⟨hw, rfl⟩ := (Vertex.split b c).fits_of_act (A := L ++ [a]) (B := R)
      (by simpa [Vertex.edges_eq, Vertex.step] using hu)
    have h' : FitLabels n m (L ++ [a + (b + c)] ++ R) := by rwa [← add_assoc]
    have h₁ : FitLabels n m (L ++ [a] ++ [b + c] ++ R) := by simpa using h'.of_split hv.1 hv.2
    have h₂ : FitLabels n m (L ++ [a, b, c] ++ R) := by simpa using h₁.of_split hw.1 hw.2
    obtain ⟨hw₁, hw₂⟩ := hw
    have ha₀ : 0 < a := hv.1
    rw [key (by simp [FoamPiece.labels]; omega)]
    have td := (translatableCell_splitSeams (k := k) h₂ (h.1 (a + b + c) (by simp)).2).1
    simpa [splitLeft, splitRight, splitWord, hL, hw₁.ne', hw₂.ne', ha₀.ne', Vertex.edges_eq,
      eraseZeros_append, eraseZeros_cons] using td
  | interchange u M v =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_cons, List.map_nil,
      Vertex.shift_step, Nat.add_zero] at h hd hc ⊢
    obtain ⟨hv, hl⟩ := Vertex.fits_of_acts (v := v) (A := L ++ u.input ++ M) (B := R)
      (by simpa [Nat.add_assoc] using hd)
    obtain ⟨hu, rfl⟩ := u.fits_of_act (A := L) (B := M ++ v.output ++ R) (by simpa using hl)
    have hM : eraseZeros M = M :=
      List.filter_eq_self.2 fun a ha => by simpa using (h.1 a (by simp [ha])).1.ne'
    obtain ⟨td, -⟩ := swapCells (k := k) u v L M R (by simpa using h) hu.labels_pos
      hv.labels_pos (hu.sum_le (A := L) (B := M ++ v.input ++ R) (by simpa using h))
      (hv.sum_le (A := L ++ u.input ++ M) (B := R) (by simpa using h))
    rw [key (by simp [FoamPiece.labels, hu.labels_pos, hv.labels_pos])]
    obtain ⟨ui, uo⟩ := Vertex.eraseZeros_of_notMem hu.labels_pos
    simpa [Vertex.word_eq, hu.labels_pos, hv.labels_pos, hL, hM, swapDown, eraseZeros_append, ui,
      uo] using td
  | interchangeInv u M v =>
    simp only [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, List.map_cons, List.map_nil,
      Vertex.shift_step, Nat.add_zero] at h hd hc ⊢
    obtain ⟨hu, hl⟩ := Vertex.fits_of_acts (v := u) (A := L) (B := M ++ v.input ++ R)
      (by simpa using hd)
    obtain ⟨hv, rfl⟩ := v.fits_of_act (A := L ++ u.output ++ M) (B := R)
      (by simpa [Nat.add_assoc] using hl)
    have hM : eraseZeros M = M :=
      List.filter_eq_self.2 fun a ha => by simpa using (h.1 a (by simp [ha])).1.ne'
    obtain ⟨-, tu⟩ := swapCells (k := k) u v L M R (by simpa using h) hu.labels_pos
      hv.labels_pos (hu.sum_le (A := L) (B := M ++ v.input ++ R) (by simpa using h))
      (hv.sum_le (A := L ++ u.input ++ M) (B := R) (by simpa using h))
    rw [key (by simp [FoamPiece.labels, hu.labels_pos, hv.labels_pos])]
    obtain ⟨ui, uo⟩ := Vertex.eraseZeros_of_notMem hu.labels_pos
    simpa [Vertex.word_eq, hu.labels_pos, hv.labels_pos, hL, hM, swapUp, eraseZeros_append, ui,
      uo] using tu

/-- **Every foam between webs on labels that fit is translatable.** -/
theorem translatableCell_of_mem {s t : List ℕ} {x y : List WebStep} {ρ : FoamCell k}
    (h : FitLabels n m s) (hx : wordAct (webAct n) x (some s) = some t)
    (hy : wordAct (webAct n) y (some s) = some t) (hρ : ρ ∈ foamCells k n (some s) x y) :
    TranslatableCell k n m s t x y ρ := by
  induction hρ using Submodule.span_induction with
  | mem ρ hρ =>
    obtain ⟨d, hd, rfl⟩ := hρ
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using TranslatableCell.one (k := k) h hx
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      obtain ⟨h₁, h₂, rfl, h₄⟩ := hd
      simp only at h₁ h₂ h₄ ⊢
      simp only [wordAct_append] at hx
      have hg : g.reg = some (g.left ++ g.piece.source ++ g.right) := rfl
      rw [← h₁, hg] at hx
      obtain ⟨q, hq⟩ : ∃ q,
          wordAct (webAct n) g.dom (some (g.left ++ g.piece.source ++ g.right)) = some q := by
        cases e : wordAct (webAct n) g.dom (some (g.left ++ g.piece.source ++ g.right)) with
        | none => rw [e, wordAct_webAct_none] at hx; simp at hx
        | some q => exact ⟨q, rfl⟩
      rw [hq] at hx
      rw [hg, hq] at h₂
      have hv' : wordAct (webAct n) v (some s) = some (g.left ++ g.piece.source ++ g.right) := by
        rw [← h₁, hg]
      have e := (translatableCell_gen (k := k) (isWordLift_webLift (k := k) h hv').1 hq
        h₂.symm).whisk h hv' hx
      have e' := ih (x := u ++ g.cod ++ v)
        (by rw [wordAct_append, wordAct_append, hv', ← h₂, hx]) h₄
      simp only [List.map_cons, List.prod_cons]
      simp only [List.append_assoc] at e e' ⊢
      simpa [whisk_ι] using e.mul e'
  | zero => exact TranslatableCell.zero h hx hy
  | add _ _ _ _ e e' => exact e.add e'
  | smul c _ _ e => exact e.smul c

end FoamCat

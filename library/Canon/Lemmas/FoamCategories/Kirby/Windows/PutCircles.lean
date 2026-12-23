/-
Circles put into the word through a segment of a block.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.CircledWords
import Canon.Lemmas.FoamCategories.Kirby.States.SaddleWords
import Canon.Lemmas.FoamCategories.Kirby.Windows.Through

/-!
# Circles put into words

Small circles put into a planar word keep its diagram and add to its circles, also inside a
longer word.  So circles in the word through one segment of a block are circles in its normal
form.

## Main definitions

* `FoamCat.CirclesIn`: small circles put in, one by one.

## Main results

* `FoamCat.CirclesIn.hasSmoothing`: the diagram and the circles.
* `FoamCat.CirclesIn.orient`: turning the word around.
* `FoamCat.CirclesIn.exists_layerNormal`: circles in a block.
-/

open Diagram.Layered BarNatan

namespace FoamCat

open PlanarPiece

/-- The word `w` is `u` with `l` small circles put in, one after the other. -/
inductive CirclesIn (n : ℕ) (u : List PlanarPiece) : List PlanarPiece → ℕ → Prop
  | refl : CirclesIn n u u 0
  | insert {v x : List PlanarPiece} {j l : ℕ} : CirclesIn n u (v ++ x) l → j ≤ wordAfter n v →
      CirclesIn n u (v ++ [.cup j, .cap j] ++ x) (l + 1)

variable {n m M a l : ℕ} {u v w x A B : List PlanarPiece}

theorem wordAfter_circle {j b : ℕ} : wordAfter b [PlanarPiece.cup j, .cap j] = b := by
  simp [wordAfter, PlanarPiece.after]

namespace CirclesIn

/-- The word keeps room, strands and crossings. -/
theorem spec (h : CirclesIn n u w l) (hf : Fits n u) :
    Fits n w ∧ wordAfter n w = wordAfter n u ∧ wordCrossings w = wordCrossings u := by
  induction h with
  | refl => exact ⟨hf, rfl, rfl⟩
  | @insert v x j l _ hj ih =>
    obtain ⟨f, f', fc⟩ := ih
    obtain ⟨fv, fx⟩ := fits_append.1 f
    refine ⟨fits_append.2 ⟨fits_append.2 ⟨fv, ?_⟩, ?_⟩, ?_, ?_⟩
    · refine ⟨by simpa [place, ins] using hj, ?_, trivial⟩
      simp only [place, ins, PlanarPiece.after]
      omega
    · rwa [wordAfter_append, wordAfter_circle]
    · rw [wordAfter_append, wordAfter_append, wordAfter_circle, ← f', wordAfter_append]
    · rw [← fc]
      simp [PlanarPiece.crossings]

/-- **The diagram stays and every circle counts.** -/
theorem hasSmoothing {k : Type} [CommRing k] [Nontrivial k] {b c : ℕ}
    {D : TemperleyLiebB.Diagram n b} (h : CirclesIn n u w l) (hf : Fits n u)
    (hu : HasSmoothing k n u D c) : HasSmoothing k n w D (c + l) := by
  induction h with
  | refl => exact hu
  | @insert v x j l h hj ih =>
    obtain ⟨f, -, fc⟩ := h.spec hf
    obtain ⟨fv, fx⟩ := fits_append.1 f
    rw [hu.1, wordCrossings_append, Nat.add_eq_zero_iff] at fc
    obtain ⟨b₁, D₁, l₁, h₁⟩ : ∃ (b : ℕ) (D : TemperleyLiebB.Diagram n b) (l : ℕ),
        HasSmoothing k n v D l := exists_hasSmoothing_of_planar k fv fc.1
    rw [h₁.wordAfter_eq] at fx hj
    obtain ⟨b₂, D₂, l₂, h₂⟩ := exists_hasSmoothing_of_planar k fx fc.2
    obtain rfl : b₂ = b := by
      rw [← ih.wordAfter_eq, wordAfter_append, h₁.wordAfter_eq, h₂.wordAfter_eq]
    obtain ⟨rfl, e⟩ := ih.unique (h₁.append h₂)
    rw [← Nat.add_assoc, e]
    exact h₁.insert_circle h₂ hj

/-- Inside a longer word. -/
theorem context (h : CirclesIn n u w l) (hf : Fits n u)
    (hM : wordAfter M A = a + (n + m)) :
    CirclesIn M (A ++ u.map (PlanarPiece.move a) ++ B) (A ++ w.map (PlanarPiece.move a) ++ B)
      l := by
  induction h with
  | refl => exact .refl
  | @insert v x j l h hj ih =>
    obtain ⟨fv, -⟩ := fits_append.1 (h.spec hf).1
    have hv : wordAfter M (A ++ v.map (PlanarPiece.move a)) = a + (wordAfter n v + m) := by
      rw [wordAfter_append, hM, (fv.pad m).wordAfter_move, fv.wordAfter_pad]
    have e : A ++ (v ++ x).map (PlanarPiece.move a) ++ B =
        (A ++ v.map (PlanarPiece.move a)) ++ (x.map (PlanarPiece.move a) ++ B) := by simp
    rw [e] at ih
    have h' := ih.insert (j := a + j) (by rw [hv]; omega)
    simpa using h'

/-- **Turned around.** -/
theorem turn (h : CirclesIn n u w l) (hf : Fits n u) :
    CirclesIn (wordAfter n u) (turnWord n u) (turnWord n w) l := by
  induction h with
  | refl => exact .refl
  | @insert v x j l h hj ih =>
    obtain ⟨f, f', -⟩ := h.spec hf
    obtain ⟨fv, fx⟩ := fits_append.1 f
    obtain ⟨-, tx, -⟩ := fits_turnWord fx
    rw [show wordAfter (wordAfter n v) x = wordAfter n u by rw [← wordAfter_append, f']] at tx
    rw [turnWord_append] at ih
    have hcirc : ∀ b, j ≤ b → turnWord b [PlanarPiece.cup j, .cap j] =
        [PlanarPiece.cup (b - j), .cap (b - j)] := fun b hb => by
      simp only [turnWord, turnPiece, PlanarPiece.after, List.nil_append, List.cons_append]
      rw [show b + 2 - 2 - j = b - j by omega]
    rw [turnWord_append, turnWord_append, wordAfter_append, wordAfter_circle, hcirc _ hj,
      ← List.append_assoc]
    refine ih.insert ?_
    rw [tx]
    omega

/-- Through a segment. -/
theorem orient (h : CirclesIn n u w l) (hf : Fits n u) (fwd : Bool) :
    (orientWord fwd n w).1 = (orientWord fwd n u).1 ∧
      CirclesIn (orientWord fwd n u).1 (orientWord fwd n u).2 (orientWord fwd n w).2 l := by
  cases fwd
  · exact ⟨(h.spec hf).2.1, h.turn hf⟩
  · exact ⟨rfl, h⟩

end CirclesIn

variable {r : ℕ} {L : TangleLayer r} {T₁ T₃ : List (ℕ × List PlanarPiece)}

/-- **Circles in the word through one segment** are circles in the normal form of the block. -/
theorem CirclesIn.exists_layerNormal (h : CirclesIn n u w l)
    (hT : IsSide (T₁ ++ (n, u) :: T₃)) :
    normalBottom L (T₁ ++ (n, w) :: T₃) = normalBottom L (T₁ ++ (n, u) :: T₃) ∧
      normalCrossings L (T₁ ++ (n, w) :: T₃) = normalCrossings L (T₁ ++ (n, u) :: T₃) ∧
      CirclesIn (normalBottom L (T₁ ++ (n, u) :: T₃))
        (sideWord (normalPieces L (T₁ ++ (n, u) :: T₃)))
        (sideWord (normalPieces L (T₁ ++ (n, w) :: T₃))) l := by
  have hf : Fits n u := hT (n, u) (by simp)
  obtain ⟨fw, fw', -⟩ := h.spec hf
  have hcr : normalCrossings L (T₁ ++ (n, w) :: T₃) = normalCrossings L (T₁ ++ (n, u) :: T₃) := by
    rcases L with ⟨pw, (f | z | z | ⟨z, y, o⟩), qw⟩
    exacts [f.elim, rfl, rfl, by simp [normalCrossings, sideTops, fw']]
  obtain ⟨M₁, M₃, N, U, U', e, e', hU⟩ : ∃ M₁ M₃ N U U',
      normalPieces L (T₁ ++ (n, u) :: T₃) = M₁ ++ (N, U) :: M₃ ∧
      normalPieces L (T₁ ++ (n, w) :: T₃) = M₁ ++ (N, U') :: M₃ ∧ CirclesIn N U U' l := by
    rcases L with ⟨pw, (f | z | z | ⟨z, y, o⟩), qw⟩
    · exact f.elim
    · obtain ⟨M₁, M₃, y, y', e, e', ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := modify_split (fun z =>
        (z.1 + wordAfter z.1 z.2, z.2 ++ nestedCaps (wordAfter z.1 z.2))) T₁ pw.length T₃
        (n, u) (n, w)
      · exact ⟨M₁, M₃, n, u, w, e, e', h⟩
      · rw [fw'] at e'
        refine ⟨M₁, M₃, _, _, _, e, e', ?_⟩
        simpa using h.context (M := n + wordAfter n u) (A := []) (a := 0) (m := wordAfter n u)
          (B := nestedCaps (wordAfter n u)) hf (by simp [wordAfter])
    · obtain ⟨M₁, M₃, y, y', e, e', ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := modify_split (fun z =>
        (0, nestedCups z.1 ++ z.2)) T₁ pw.length T₃ (n, u) (n, w)
      · exact ⟨M₁, M₃, n, u, w, e, e', h⟩
      · refine ⟨M₁, M₃, _, _, _, e, e', ?_⟩
        obtain ⟨-, c'⟩ := fits_nestedCups n
        simpa using h.context (M := 0) (A := nestedCups n) (a := 0) (m := n) (B := []) hf
          (by rw [c', Nat.two_mul, Nat.zero_add])
    · exact ⟨T₁, T₃, n, u, w, rfl, rfl, h⟩
  have hS := isSide_normalPieces (l := L) hT
  rw [e] at hS
  obtain ⟨hM₁, hM₃⟩ := IsSide.append_iff.1 hS
  have fU : Fits N U := hM₃ (N, U) List.mem_cons_self
  obtain ⟨f₁, f₁'⟩ := fits_sideWord hM₁
  have hb : normalBottom L (T₁ ++ (n, w) :: T₃) = normalBottom L (T₁ ++ (n, u) :: T₃) := by
    simp [normalBottom, e, e']
  refine ⟨hb, hcr, ?_⟩
  simp only [normalBottom, e, e', sideWord_append, sideWord, List.map_append,
    (hU.spec fU).2.1, ← List.append_assoc]
  simp only [sideBottoms, List.map_cons, List.sum_append, List.sum_cons]
    at f₁ f₁' ⊢
  exact hU.context (m := (M₃.map Prod.fst).sum) fU
    (by rw [f₁.wordAfter_pad, f₁'])

end FoamCat

/-
Exchanges of vertices some of whose edges may be erased.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.SlideWords

/-!
# Exchanges of vertices some of whose edges may be erased

* `FoamCat.Vertex.word`: the web of one vertex, empty when an edge is erased.
* `FoamCat.pieceCell_interchange_mem`, `FoamCat.pieceCell_interchange_mul`: the exchange of two
  vertices and its inverse, with labels `0` allowed.
* `FoamCat.slideWords_vertexWord`: it is the slide of one vertex web past the other.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The web with the vertex `v` to the right of the labels `L`: no vertex if an edge is erased. -/
def Vertex.word : Vertex → List ℕ → List WebStep
  | .merge a b, L => mergeWord L a b
  | .split a b, L => splitWord L a b

/-- The two labels of a vertex are non-zero or the web of the vertex is empty. -/
theorem Vertex.word_eq (v : Vertex) (L : List ℕ) :
    v.word L = if 0 ∈ v.labels then [] else [v.step (eraseZeros L).length] := by
  cases v with
  | merge a b =>
    simp [Vertex.word, mergeWord, Vertex.labels, Vertex.step, eq_comm]
  | split a b =>
    simp [Vertex.word, splitWord, Vertex.labels, Vertex.step, eq_comm]

/-- A vertex some of whose edges may be erased has labels at most `n` above it. -/
def Vertex.WeakFits (n : ℕ) : Vertex → Prop
  | .merge a b => a + b ≤ n
  | .split _ _ => True

/-- A vertex with non-zero labels at most `n` fits. -/
theorem Vertex.WeakFits.fits {v : Vertex} (h : v.WeakFits n) (h₀ : 0 ∉ v.labels) : v.Fits n := by
  cases v with
  | merge a b => simp [Vertex.labels] at h₀; exact ⟨by omega, by omega, h⟩
  | split a b => simp [Vertex.labels] at h₀; exact ⟨by omega, by omega⟩

/-- With an erased edge a vertex joins equal sequences. -/
theorem Vertex.eraseZeros_output {v : Vertex} (h : 0 ∈ v.labels) :
    eraseZeros v.output = eraseZeros v.input := by
  cases v with
  | merge a b =>
    simp [Vertex.labels, eq_comm] at h
    rcases h with rfl | rfl
    · simp [Vertex.input, Vertex.output]
    · by_cases hab : a = 0 <;> simp [Vertex.input, Vertex.output, hab, eraseZeros_cons]
  | split a b =>
    simp [Vertex.labels, eq_comm] at h
    rcases h with rfl | rfl
    · simp [Vertex.input, Vertex.output]
    · by_cases hab : a = 0 <;> simp [Vertex.input, Vertex.output, hab, eraseZeros_cons]

/-- The sequences that a vertex with non-zero labels joins have no zeros. -/
theorem Vertex.eraseZeros_of_notMem {v : Vertex} (h : 0 ∉ v.labels) :
    eraseZeros v.input = v.input ∧ eraseZeros v.output = v.output := by
  cases v with
  | merge a b =>
    simp [Vertex.labels] at h
    simp [Vertex.input, Vertex.output, eraseZeros_cons, Ne.symm h.1, Ne.symm h.2]
  | split a b =>
    simp [Vertex.labels] at h
    simp [Vertex.input, Vertex.output, eraseZeros_cons, Ne.symm h.1, Ne.symm h.2]

/-- The action of a vertex web. -/
theorem Vertex.WeakFits.act {v : Vertex} (h : v.WeakFits n) (L R : List ℕ) :
    wordAct (webAct n) (v.word L) (some (eraseZeros (L ++ v.input ++ R))) =
      some (eraseZeros (L ++ v.output ++ R)) := by
  rw [Vertex.word_eq]
  split_ifs with h₀
  · simp [Vertex.eraseZeros_output h₀]
  · obtain ⟨hi, ho⟩ := Vertex.eraseZeros_of_notMem h₀
    simp only [eraseZeros_append, hi, ho, wordAct_cons, wordAct_nil]
    exact (h.fits h₀).act _ _

variable (L : List ℕ) (u : Vertex) (M : List ℕ) (v : Vertex) (R : List ℕ)

/-- The two orders of two vertices with no erased edge. -/
theorem pieceCell_interchange_eq_ι (hu : 0 ∉ u.labels) (hv : 0 ∉ v.labels) :
    pieceCell k L (.interchange u (eraseZeros M) v) R = FreeAlgebra.ι k (([] : List WebStep),
        (⟨eraseZeros L, .interchange u (eraseZeros M) v, eraseZeros R⟩ : FoamGen),
        ([] : List WebStep)) ∧
      pieceCell k L (.interchangeInv u (eraseZeros M) v) R =
        FreeAlgebra.ι k (([] : List WebStep),
          (⟨eraseZeros L, .interchangeInv u (eraseZeros M) v, eraseZeros R⟩ : FoamGen),
          ([] : List WebStep)) := by
  simp [pieceCell, FoamPiece.labels, hu, hv]

/-- An exchange with an erased edge is an identity foam. -/
theorem pieceCell_interchange_eq_one (h : 0 ∈ u.labels ∨ 0 ∈ v.labels) :
    pieceCell k L (.interchange u (eraseZeros M) v) R = 1 ∧
      pieceCell k L (.interchangeInv u (eraseZeros M) v) R = 1 := by
  simp [pieceCell, FoamPiece.labels, h]

/-- The exchange of two vertices goes between the two orders of their webs. -/
theorem pieceCell_interchange_mem (hu : u.WeakFits n) (hv : v.WeakFits n) :
    pieceCell k L (.interchange u (eraseZeros M) v) R ∈
        foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
          (u.word L ++ v.word (L ++ u.input ++ M)) (v.word (L ++ u.output ++ M) ++ u.word L) ∧
      pieceCell k L (.interchangeInv u (eraseZeros M) v) R ∈
        foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
          (v.word (L ++ u.output ++ M) ++ u.word L) (u.word L ++ v.word (L ++ u.input ++ M)) := by
  by_cases hu₀ : 0 ∈ u.labels
  · rw [(pieceCell_interchange_eq_one L u M v R (.inl hu₀)).1,
      (pieceCell_interchange_eq_one L u M v R (.inl hu₀)).2]
    constructor <;> refine one_mem_cells_of_eq _ ?_ <;>
      simp [Vertex.word_eq, hu₀, Vertex.eraseZeros_output hu₀]
  by_cases hv₀ : 0 ∈ v.labels
  · rw [(pieceCell_interchange_eq_one L u M v R (.inr hv₀)).1,
      (pieceCell_interchange_eq_one L u M v R (.inr hv₀)).2]
    constructor <;> refine one_mem_cells_of_eq _ ?_ <;> simp [Vertex.word_eq, hv₀]
  rw [(pieceCell_interchange_eq_ι L u M v R hu₀ hv₀).1,
    (pieceCell_interchange_eq_ι L u M v R hu₀ hv₀).2]
  obtain ⟨hi, ho⟩ := Vertex.eraseZeros_of_notMem hu₀
  obtain ⟨hi', -⟩ := Vertex.eraseZeros_of_notMem hv₀
  simpa [Vertex.word_eq, hu₀, hv₀, hi, ho, hi', Nat.add_assoc] using
    interchange_gen_mem (k := k) (eraseZeros L) (eraseZeros M) (eraseZeros R)
      (u.fits_iff.1 (hu.fits hu₀)) (v.fits_iff.1 (hv.fits hv₀))

/-- The two exchanges of two vertices are inverse. -/
theorem pieceCell_interchange_mul (hu : u.WeakFits n) (hv : v.WeakFits n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
        (u.word L ++ v.word (L ++ u.input ++ M)) (u.word L ++ v.word (L ++ u.input ++ M))
        (pieceCell k L (.interchange u (eraseZeros M) v) R *
          pieceCell k L (.interchangeInv u (eraseZeros M) v) R) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
        (v.word (L ++ u.output ++ M) ++ u.word L) (v.word (L ++ u.output ++ M) ++ u.word L)
        (pieceCell k L (.interchangeInv u (eraseZeros M) v) R *
          pieceCell k L (.interchange u (eraseZeros M) v) R) 1 := by
  by_cases h : 0 ∈ u.labels ∨ 0 ∈ v.labels
  · simp [(pieceCell_interchange_eq_one (k := k) L u M v R h).1,
      (pieceCell_interchange_eq_one (k := k) L u M v R h).2, FoamEq.refl]
  obtain ⟨hu₀, hv₀⟩ := not_or.1 h
  rw [(pieceCell_interchange_eq_ι L u M v R hu₀ hv₀).1,
    (pieceCell_interchange_eq_ι L u M v R hu₀ hv₀).2]
  obtain ⟨hi, ho⟩ := Vertex.eraseZeros_of_notMem hu₀
  obtain ⟨hi', -⟩ := Vertex.eraseZeros_of_notMem hv₀
  simpa [Vertex.word_eq, hu₀, hv₀, hi, ho, hi', Nat.add_assoc] using
    interchange_mul_interchangeInv (k := k) (eraseZeros L) (eraseZeros M) (eraseZeros R)
      (u.fits_iff.1 (hu.fits hu₀)) (v.fits_iff.1 (hv.fits hv₀))

/-- A vertex web does not change when it is moved. -/
theorem Vertex.map_shift_word (v : Vertex) {A : List ℕ} (hA : 0 ∉ A) (L : List ℕ) :
    (v.word L).map (WebStep.shift A.length) = v.word (A ++ L) := by
  simp only [Vertex.word_eq, eraseZeros_append, eraseZeros_eq_self hA]
  split_ifs <;> simp [Vertex.shift_step]

/-- Sheets around an exchange, as a slide of a vertex web past another one. -/
theorem slideWords_vertexWord :
    slideWords k n (eraseZeros L) (u.word []) (eraseZeros u.input) (eraseZeros M) (eraseZeros R)
        (v.word []) (eraseZeros v.input) =
      pieceCell k L (.interchange u (eraseZeros M) v) R := by
  by_cases hu₀ : 0 ∈ u.labels
  · simp [(pieceCell_interchange_eq_one (k := k) L u M v R (.inl hu₀)).1, Vertex.word_eq, hu₀,
      slideWords]
  by_cases hv₀ : 0 ∈ v.labels
  · rw [(pieceCell_interchange_eq_one (k := k) L u M v R (.inr hv₀)).1]
    simp [Vertex.word_eq, hu₀, hv₀, slideWords, slideLeftVertex]
  obtain ⟨hi, -⟩ := Vertex.eraseZeros_of_notMem hu₀
  obtain ⟨hi', -⟩ := Vertex.eraseZeros_of_notMem hv₀
  rw [(pieceCell_interchange_eq_ι L u M v R hu₀ hv₀).1, Vertex.word_eq, Vertex.word_eq,
    if_neg hu₀, if_neg hv₀, hi, hi']
  have hr : ∀ w : Vertex, stateAfter n [] w.input = w.input := fun _ => rfl
  have hx : ∀ w : Vertex, (w.step 0).vertex w.input = w := fun w => by
    simpa using w.vertex_step [] []
  simp [slideWords, slideLeftVertex, hr, hx]

end FoamCat

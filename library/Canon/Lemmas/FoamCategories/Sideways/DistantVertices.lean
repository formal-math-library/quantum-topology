/-
The mate of an exchange of two distant vertices.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces
import Canon.Lemmas.FoamCategories.Sideways.SquareMate

/-!
# The mate of an exchange of distant vertices

A vertex `v` with the reverse vertex `v'` is adjoint to it by a closing piece, a cap or an unzip.
When a further vertex stands beside them, the exchange of that vertex with `v` has as its mate
the exchange with `v'`: the closing piece slides past the vertex.

* `FoamCat.IsClosingPiece`: a piece that closes a vertex and its reverse.
* `FoamCat.isClosingPiece_cap`, `FoamCat.isClosingPiece_unzip`: caps and unzips.
* `FoamCat.isSquareMate_interchange_left`, `FoamCat.isSquareMate_interchange_right`: the mates,
  for a vertex on either side. Edges with the label `0` are allowed.
-/

universe u

open PresentedBicategory

namespace FoamCat

/-- The piece `π` closes the web of `v'` followed by `v` to the identity. -/
structure IsClosingPiece (π : FoamPiece) (v v' : Vertex) : Prop where
  /-- The web below. -/
  bottom_eq : π.bottom = [v.step 0, v'.step 0]
  /-- Nothing above. -/
  top_eq : π.top = []
  /-- The edges at the source. -/
  source_eq : π.source = v'.input
  /-- The edges in the middle. -/
  input_eq : v.input = v'.output
  /-- The edges at the target. -/
  output_eq : v.output = v'.input
  /-- The piece and the reverse vertex have the labels of the vertex. -/
  labels_eq : π.labels = v.labels ∧ v'.labels = v.labels

/-- A cap closes a merge. -/
theorem isClosingPiece_cap (a b : ℕ) :
    IsClosingPiece (.cap a b) (.merge a b) (.split a b) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An unzip closes a split. -/
theorem isClosingPiece_unzip (a b : ℕ) :
    IsClosingPiece (.unzip a b) (.split a b) (.merge a b) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {k : Type u} [CommRing k] {n : ℕ}

variable {u v v' : Vertex} {π : FoamPiece} (hπ : IsClosingPiece π v v') (L M R : List ℕ)
  (hu : u.WeakFits n) (hv : v.WeakFits n) (hv' : v'.WeakFits n)

include hπ hu hv hv'

/-- **The mate of an exchange with a vertex on the left.** -/
theorem isSquareMate_interchange_left :
    IsSquareMate k n (some (eraseZeros (L ++ u.input ++ M ++ v'.input ++ R)))
      (v.word (L ++ u.output ++ M)) (v'.word (L ++ u.input ++ M)) (u.word L) (u.word L)
      (pieceCell k (L ++ u.input ++ M) π R) (pieceCell k (L ++ u.output ++ M) π R)
      (pieceCell k L (.interchangeInv u (eraseZeros M) v) R)
      (pieceCell k L (.interchange u (eraseZeros M) v') R) := by
  by_cases hv₀ : 0 ∈ v.labels
  · rw [IsSquareMate, (pieceCell_interchange_eq_one (k := k) L u M v R (.inr hv₀)).2,
      (pieceCell_interchange_eq_one (k := k) L u M v' R (.inr (hπ.labels_eq.2 ▸ hv₀))).1]
    simp [pieceCell, hπ.labels_eq.1, hv₀, FoamEq.refl]
  by_cases hu₀ : 0 ∈ u.labels
  · rw [IsSquareMate, (pieceCell_interchange_eq_one (k := k) L u M v R (.inl hu₀)).2,
      (pieceCell_interchange_eq_one (k := k) L u M v' R (.inl hu₀)).1,
      pieceCell_congr (k := k) (L := L ++ u.output ++ M) (L' := L ++ u.input ++ M) π
        (by simp [Vertex.eraseZeros_output hu₀]) rfl]
    simp [u.word_eq, hu₀, FoamEq.refl]
  have hv₀' : 0 ∉ v'.labels := by rwa [hπ.labels_eq.2]
  have hπ₀ : 0 ∉ π.labels := by rwa [hπ.labels_eq.1]
  obtain ⟨hi, ho⟩ := Vertex.eraseZeros_of_notMem hu₀
  obtain ⟨hi', -⟩ := Vertex.eraseZeros_of_notMem hv₀'
  obtain ⟨hio, -⟩ := Vertex.eraseZeros_of_notMem hv₀
  have act' : wordAct (webAct n) [v'.step 0] (some v'.input) = some v.input :=
    hπ.input_eq ▸ v'.fits_iff.1 (hv'.fits hv₀')
  have act : wordAct (webAct n) [v.step 0, v'.step 0] (some v'.input) = some v'.input :=
    hπ.output_eq ▸ wordAct_append_of_eq act' (v.fits_iff.1 (hv.fits hv₀))
  -- the closing piece slides past the vertex
  have hs := slideLeftVertex_piece (k := k) (eraseZeros L) u (eraseZeros M) (eraseZeros R)
    (π := π) (p := v'.input) (hu.fits hu₀) (by rw [hπ.bottom_eq, hπ.source_eq]; exact act)
    (by rw [hπ.top_eq, hπ.source_eq]; rfl)
  have hb : slideLeftVertex k n (eraseZeros L) u (eraseZeros M) (eraseZeros R) π.bottom
      π.source = whisk k [] (v'.word (L ++ u.input ++ M))
        (pieceCell k L (.interchange u (eraseZeros M) v) R) *
      whisk k (v.word (L ++ u.output ++ M)) []
        (pieceCell k L (.interchange u (eraseZeros M) v') R) := by
    rw [hπ.bottom_eq, hπ.source_eq,
      show v.step 0 = v.step ([] : List ℕ).length from rfl,
      slideLeftVertex_cons (A := []) (B := []) _ u _ _ v (by simpa using act'),
      show v'.step 0 = v'.step ([] : List ℕ).length from rfl,
      slideLeftVertex_cons (A := []) (B := []) _ u _ _ v' (by simp)]
    simp [slideLeftVertex, v.word_eq, v'.word_eq, hv₀, hv₀', hi, ho,
      (pieceCell_interchange_eq_ι (k := k) L u M v R hu₀ hv₀).1,
      (pieceCell_interchange_eq_ι (k := k) L u M v' R hu₀ hv₀').1, whisk_ι, Vertex.shift_step,
      Nat.add_assoc]
  rw [hb] at hs
  have hs' : FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ v'.input ++ R)))
      (u.word L ++ v.word (L ++ u.input ++ M) ++ v'.word (L ++ u.input ++ M)) (u.word L)
      (whisk k (u.word L) [] (pieceCell k (L ++ u.input ++ M) π R))
      (whisk k [] (v'.word (L ++ u.input ++ M))
          (pieceCell k L (.interchange u (eraseZeros M) v) R) *
        whisk k (v.word (L ++ u.output ++ M)) []
          (pieceCell k L (.interchange u (eraseZeros M) v') R) *
        whisk k [] (u.word L) (pieceCell k (L ++ u.output ++ M) π R)) := by
    simpa [hπ.top_eq, hπ.bottom_eq, hπ.source_eq, slideLeftVertex, pieceCell, hπ₀, whisk_ι,
      Vertex.word_eq, hu₀, hv₀, hv₀', hi, ho, hi', hio, Vertex.shift_step, Nat.add_assoc,
      List.append_assoc] using hs
  have a := (pieceCell_interchange_mem (k := k) L u M v R hu hv).2
  have inv := (pieceCell_interchange_mul (k := k) L u M v R hu hv).2
  have hw := hv'.act (L ++ u.input ++ M) R
  rw [← hπ.input_eq] at hw
  have ma := whisk_mem (X := v.word (L ++ u.output ++ M) ++ u.word L ++
      v'.word (L ++ u.input ++ M))
    (Y := u.word L ++ v.word (L ++ u.input ++ M) ++ v'.word (L ++ u.input ++ M))
    [] (v'.word (L ++ u.input ++ M)) a hw (by simp) (by simp)
  have hm := whisk_mem (X := v.word (L ++ u.output ++ M) ++ u.word L ++
      v'.word (L ++ u.input ++ M))
    (Y := v.word (L ++ u.output ++ M) ++ v'.word (L ++ u.output ++ M) ++ u.word L)
    (v.word (L ++ u.output ++ M)) []
    (pieceCell_interchange_mem (k := k) L u M v' R hu hv').1 rfl (by simp) (by simp)
  have hi₂ := inv.whisk (X := v.word (L ++ u.output ++ M) ++ u.word L ++
      v'.word (L ++ u.input ++ M))
    (Y := v.word (L ++ u.output ++ M) ++ u.word L ++ v'.word (L ++ u.input ++ M))
    [] (v'.word (L ++ u.input ++ M)) hw (by simp) (by simp)
  rw [map_one, map_mul] at hi₂
  have hc : pieceCell k (L ++ u.output ++ M) π R ∈ foamCells k n
      (some (eraseZeros (L ++ u.output ++ M ++ v'.input ++ R)))
      (v.word (L ++ u.output ++ M) ++ v'.word (L ++ u.output ++ M)) [] := by
    have hp := pieceCell_mem (k := k) (n := n) (π := π) hπ₀
      (by rw [hπ.source_eq, ← hi']; simp [eraseZeros]) (t := v'.input)
      (by rw [hπ.bottom_eq, hπ.source_eq]; exact act) (by rw [hπ.top_eq, hπ.source_eq]; rfl)
      (L ++ u.output ++ M) R
    simpa [Vertex.word_eq, hv₀, hv₀', hi', hπ.bottom_eq, hπ.top_eq, hπ.source_eq,
      Vertex.shift_step] using hp
  have hu' : wordAct (webAct n) (u.word L)
      (some (eraseZeros (L ++ u.input ++ M ++ v'.input ++ R))) =
        some (eraseZeros (L ++ u.output ++ M ++ v'.input ++ R)) := by
    simpa [List.append_assoc] using hu.act L (M ++ v'.input ++ R)
  have e₁ := FoamEq.mul_left ma hs'
  have e₂ := hi₂.mul_right (mul_mem_cells hm (whisk_mem (Y := u.word L) [] (u.word L) hc
    hu' (by simp) (by simp)))
  simp only [mul_assoc, one_mul] at e₁ e₂
  exact (e₁.trans e₂).symm

/-- **The mate of an exchange with a vertex on the right.** -/
theorem isSquareMate_interchange_right :
    IsSquareMate k n (some (eraseZeros (L ++ v'.input ++ M ++ u.input ++ R)))
      (v.word L) (v'.word L) (u.word (L ++ v'.output ++ M)) (u.word (L ++ v'.input ++ M))
      (pieceCell k L π (M ++ u.input ++ R)) (pieceCell k L π (M ++ u.output ++ R))
      (pieceCell k L (.interchange v (eraseZeros M) u) R)
      (pieceCell k L (.interchangeInv v' (eraseZeros M) u) R) := by
  by_cases hv₀ : 0 ∈ v.labels
  · rw [IsSquareMate, (pieceCell_interchange_eq_one (k := k) L v M u R (.inl hv₀)).1,
      (pieceCell_interchange_eq_one (k := k) L v' M u R (.inl (hπ.labels_eq.2 ▸ hv₀))).2]
    have hv₀' : 0 ∈ v'.labels := hπ.labels_eq.2 ▸ hv₀
    simp [pieceCell, hπ.labels_eq.1, hv₀, hv₀', Vertex.word_eq, Vertex.eraseZeros_output hv₀',
      FoamEq.refl]
  by_cases hu₀ : 0 ∈ u.labels
  · rw [IsSquareMate, (pieceCell_interchange_eq_one (k := k) L v M u R (.inr hu₀)).1,
      (pieceCell_interchange_eq_one (k := k) L v' M u R (.inr hu₀)).2,
      pieceCell_congr (k := k) (R := M ++ u.output ++ R) (R' := M ++ u.input ++ R) π rfl
        (by simp [Vertex.eraseZeros_output hu₀])]
    simp [u.word_eq, hu₀, FoamEq.refl]
  have hv₀' : 0 ∉ v'.labels := by rwa [hπ.labels_eq.2]
  have hπ₀ : 0 ∉ π.labels := by rwa [hπ.labels_eq.1]
  obtain ⟨hi, ho⟩ := Vertex.eraseZeros_of_notMem hu₀
  obtain ⟨hi', ho'⟩ := Vertex.eraseZeros_of_notMem hv₀'
  obtain ⟨hio, hoo⟩ := Vertex.eraseZeros_of_notMem hv₀
  have act' : wordAct (webAct n) [v'.step 0] (some v'.input) = some v.input :=
    hπ.input_eq ▸ v'.fits_iff.1 (hv'.fits hv₀')
  have act : wordAct (webAct n) [v.step 0, v'.step 0] (some v'.input) = some v'.input :=
    hπ.output_eq ▸ wordAct_append_of_eq act' (v.fits_iff.1 (hv.fits hv₀))
  -- the closing piece slides past the vertex
  have hs := slideRightVertex_piece (k := k) (eraseZeros L) (eraseZeros M) u (eraseZeros R)
    (π := π) (p := v'.input) (hu.fits hu₀) (by rw [hπ.bottom_eq, hπ.source_eq]; exact act)
    (by rw [hπ.top_eq, hπ.source_eq]; rfl)
  have hb : slideRightVertex k n (eraseZeros L) (eraseZeros M) u (eraseZeros R) π.bottom
      π.source = whisk k [] (v'.word L) (pieceCell k L (.interchangeInv v (eraseZeros M) u) R) *
        whisk k (v.word L) [] (pieceCell k L (.interchangeInv v' (eraseZeros M) u) R) := by
    rw [hπ.bottom_eq, hπ.source_eq,
      show v.step 0 = v.step ([] : List ℕ).length from rfl,
      slideRightVertex_cons (A := []) (B := []) _ _ u _ v (by simpa using act'),
      show v'.step 0 = v'.step ([] : List ℕ).length from rfl,
      slideRightVertex_cons (A := []) (B := []) _ _ u _ v' (by simp)]
    simp [slideRightVertex, v.word_eq, v'.word_eq, hv₀, hv₀',
      (pieceCell_interchange_eq_ι (k := k) L v M u R hv₀ hu₀).2,
      (pieceCell_interchange_eq_ι (k := k) L v' M u R hv₀' hu₀).2, whisk_ι, Vertex.shift_step]
  rw [hb] at hs
  have hs' : FoamEq k n (some (eraseZeros (L ++ v'.input ++ M ++ u.input ++ R)))
      (u.word (L ++ v.output ++ M) ++ v.word L ++ v'.word L) (u.word (L ++ v'.input ++ M))
      (whisk k (u.word (L ++ v'.input ++ M)) [] (pieceCell k L π (M ++ u.input ++ R)))
      (whisk k [] (v'.word L) (pieceCell k L (.interchangeInv v (eraseZeros M) u) R) *
        whisk k (v.word L) [] (pieceCell k L (.interchangeInv v' (eraseZeros M) u) R) *
        whisk k [] (u.word (L ++ v'.input ++ M)) (pieceCell k L π (M ++ u.output ++ R))) := by
    simpa [hπ.top_eq, hπ.bottom_eq, hπ.source_eq, slideRightVertex, pieceCell, hπ₀, whisk_ι,
      Vertex.word_eq, hu₀, hv₀, hv₀', hi, ho, hi', ← hπ.output_eq, hoo, Vertex.shift_step,
      Nat.add_assoc, List.append_assoc] using hs
  have hw : wordAct (webAct n) (v'.word L)
      (some (eraseZeros (L ++ v'.input ++ M ++ u.input ++ R))) =
        some (eraseZeros (L ++ v.input ++ M ++ u.input ++ R)) := by
    simpa [hπ.input_eq, List.append_assoc] using hv'.act L (M ++ u.input ++ R)
  have hu' : wordAct (webAct n) (u.word (L ++ v'.input ++ M))
      (some (eraseZeros (L ++ v'.input ++ M ++ u.input ++ R))) =
        some (eraseZeros (L ++ v'.input ++ M ++ u.output ++ R)) := hu.act _ R
  have ma := whisk_mem (X := v.word L ++ u.word (L ++ v.input ++ M) ++ v'.word L)
    (Y := u.word (L ++ v.output ++ M) ++ v.word L ++ v'.word L)
    [] (v'.word L) (pieceCell_interchange_mem (k := k) L v M u R hv hu).1 hw (by simp) (by simp)
  have hm := whisk_mem (X := v.word L ++ u.word (L ++ v'.output ++ M) ++ v'.word L)
    (Y := v.word L ++ v'.word L ++ u.word (L ++ v'.input ++ M))
    (v.word L) [] (pieceCell_interchange_mem (k := k) L v' M u R hv' hu).2 rfl (by simp) (by simp)
  have hi₂ := (pieceCell_interchange_mul (k := k) L v M u R hv hu).1.whisk
    (X := v.word L ++ u.word (L ++ v.input ++ M) ++ v'.word L)
    (Y := v.word L ++ u.word (L ++ v.input ++ M) ++ v'.word L)
    [] (v'.word L) hw (by simp) (by simp)
  rw [map_one, map_mul] at hi₂
  have hc : pieceCell k L π (M ++ u.output ++ R) ∈ foamCells k n
      (some (eraseZeros (L ++ v'.input ++ M ++ u.output ++ R))) (v.word L ++ v'.word L) [] := by
    have hp := pieceCell_mem (k := k) (n := n) (π := π) hπ₀
      (by rw [hπ.source_eq, ← hi']; simp [eraseZeros]) (t := v'.input)
      (by rw [hπ.bottom_eq, hπ.source_eq]; exact act) (by rw [hπ.top_eq, hπ.source_eq]; rfl)
      L (M ++ u.output ++ R)
    simpa [Vertex.word_eq, hv₀, hv₀', hi', hπ.bottom_eq, hπ.top_eq, hπ.source_eq,
      Vertex.shift_step, List.append_assoc] using hp
  have e₁ := FoamEq.mul_left ma hs'
  rw [hπ.input_eq] at hi₂ e₁
  have e₂ := hi₂.mul_right (mul_mem_cells hm (whisk_mem (Y := u.word (L ++ v'.input ++ M))
    [] (u.word (L ++ v'.input ++ M)) hc hu' (by simp) (by simp)))
  simp only [mul_assoc, one_mul] at e₁ e₂
  exact (e₁.trans e₂).symm

end FoamCat

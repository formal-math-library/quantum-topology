/-
Crossing words of paths in a glued surface and the official cutting sequences.
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CrossingWord
import Canon.Published2.TriangulatedPath.Route

/-!
# Crossing words and cutting sequences

The proofs cut a path in a surface glued from ideal triangles into pieces in the triangles and write
down the edges that it crosses, as a word in the free group on the edges.  For a path with an
official route this word is the official cutting sequence.  The pieces of an official route run from
side to side inside their triangles, which the proofs do not ask.

## Main statements

* `Published2.Links.TriangulatedPath.crossingWord_eq_map_cuttingSequence`: the two words agree.
* `Published2.Links.TriangulatedPath.hasRoute_iff`: the routes in terms of the pieces of the proofs.
* `Published2.Links.TriangulatedPath.exists_isCrossingChain`: a path with a route is cut into pieces
  in the sense of the proofs, and its word is its cutting sequence.
-/

noncomputable section

open Set Surface.IdealRealization Published2.TriangulatedPath

namespace Published2.Links.TriangulatedPath

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : Surface.IdealTriangulation S F E)

/-- The transverse orientation of the edges in the proofs: the side of a face on the edge `e` that
they choose. -/
def leading (e : E) : F × Fin 3 :=
  leadingSide T.side (T.side_surjective e).choose (T.side_surjective e).choose_spec.choose

/-- The chosen side on the edge of a side. -/
theorem leading_side (f : F) (k : Fin 3) : leading T (T.side f k) = leadingSide T.side f k :=
  leadingSide_congr (T.side_surjective _).choose_spec.choose_spec

/-- The signs of crossings: `1` is `false` in the proofs, and `-1` is `true`. -/
def signEquiv : ℤˣ ≃ Bool where
  toFun u := decide (u = -1)
  invFun b := if b then -1 else 1
  left_inv := by decide
  right_inv := by decide

/-- **The crossing word of the proofs is the official cutting sequence**, for every list of steps
through the faces of an ideal triangulation. -/
theorem crossingWord_eq_map_cuttingSequence (l : List (F × Fin 3 × Fin 3)) (f : ℕ → F)
    (k : ℕ → Fin 3) (hf : ∀ (i : ℕ) (hi : i < l.length), l[i].1 = f i ∧ l[i].2.2 = k i) :
    crossingWord T.side (l.length - 1) f k =
      (cuttingSequence T (leading T) l).map (Prod.map id signEquiv) := by
  classical
  refine List.ext_getElem (by simp [crossingWord, cuttingSequence]) fun i h1 h2 => ?_
  have hi : i < l.length - 1 := by simpa [crossingWord] using h1
  obtain ⟨h3, h4⟩ := hf i (by omega)
  have h5 : (crossingWord T.side (l.length - 1) f k)[i] = crossingLetter T.side (f i) (k i) := by
    simp [crossingWord]
  have h6 : (cuttingSequence T (leading T) l)[i]'(by simpa using h2) = (T.side (f i) (k i),
      if leadingSide T.side (f i) (k i) = (f i, k i) then 1 else -1) := by
    simp [cuttingSequence, h3, h4, leading_side]
  rw [List.getElem_map, h5, h6, crossingLetter]
  refine Prod.ext rfl ?_
  by_cases h : leadingSide T.side (f i) (k i) = (f i, k i) <;> simp [h, signEquiv]

/-- **Routes in terms of the pieces of the proofs.**  A path has the official route `l` exactly when
it is cut into pieces in the sense of the proofs, one for every step of `l`, which have positive
length, run from the first to the second side of their step and stay inside their triangle in
between.  The proofs also allow pieces that are constant, run along an edge or end inside a
triangle. -/
theorem hasRoute_iff {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)} (hl : l ≠ []) :
    HasRoute T γ l ↔ ∃ t f k δ,
      IsCrossingChain T.side (fun r => T.toHomeomorph.symm (γ.extend r)) (l.length - 1) t f k δ ∧
        ∀ (i : ℕ) (hi : i < l.length), l[i].1 = f i ∧ l[i].2.2 = k i ∧ t i < t (i + 1) ∧
          (δ i (t i) : Fin 3 → ℝ) (l[i].2.1 + 2) = 0 ∧
          (δ i (t (i + 1)) : Fin 3 → ℝ) (l[i].2.2 + 2) = 0 ∧
          ∀ r ∈ Ioo (t i) (t (i + 1)), ∀ j, 0 < (δ i r : Fin 3 → ℝ) j := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  constructor
  · rintro ⟨hc, t, δ, h0, h1, hδ⟩
    let s : ℕ → F × Fin 3 × Fin 3 := fun i => l.getD i (l.head hl)
    have hs : ∀ (i : ℕ) (hi : i < l.length), l[i] = s i := fun i hi =>
      List.getElem_eq_getD _
    have hstep : ∀ i < l.length - 1,
        T.side (s i).1 (s i).2.2 = T.side (s (i + 1)).1 (s (i + 1)).2.1 ∧
          ((s i).1, (s i).2.2) ≠ ((s (i + 1)).1, (s (i + 1)).2.1) := fun i hi => by
      have := List.isChain_iff_getElem.1 hc i (by omega)
      rwa [hs, hs] at this
    have hpart : ∀ i < l.length - 1, ((s (i + 1)).1, (s (i + 1)).2.1) =
        partner T.side (s i).1 (s i).2.2 := fun i hi =>
      eq_partner T.sideLeTwo (hstep i hi).2.symm (hstep i hi).1.symm
    refine ⟨t, fun i => (s i).1, fun i => (s i).2.2, δ, ⟨h0, by rwa [Nat.sub_add_cancel hpos],
      fun i hi => (hδ i (by omega)).1.le, fun i hi => (hδ i (by omega)).2.1, fun i hi r hr => ?_,
      fun i hi hb => (hstep i hi).2 (hb (_, _) (hstep i hi).1.symm).symm,
      fun i hi => (congrArg Prod.fst (hpart i hi)).symm, fun i hi => ?_, fun i hi => ?_⟩,
      fun i hi => ?_⟩
    · rw [← (hδ i (by omega)).2.2.2.2.2 r hr, hs]
      exact T.toHomeomorph.symm_apply_apply _
    · have := (hδ i (by omega)).2.2.2.1
      rwa [hs] at this
    · have := (hδ (i + 1) (by omega)).2.2.1
      rw [hs] at this
      rw [← hpart i hi]
      exact this
    · obtain ⟨h2, -, h3, h4, h5, -⟩ := hδ i hi
      exact ⟨congrArg Prod.fst (hs i hi), congrArg (fun s => s.2.2) (hs i hi), h2, h3, h4, h5⟩
  · rintro ⟨t, f, k, δ, h, hδ⟩
    refine ⟨List.isChain_iff_getElem.2 fun i hi => ?_, t, δ, h.start, ?_, fun i hi => ?_⟩
    · obtain ⟨h1, h2⟩ := partner_spec (h.not_isBoundarySide i (by omega))
      obtain ⟨h3, -, -, h4, -⟩ := hδ (i + 1) hi
      have h5 := Surface.side_unique (δ (i + 1) (t (i + 1))).2 (h.enter_eq i (by omega)) h4
      have h6 : (l[i + 1].1, l[i + 1].2.1) = partner T.side l[i].1 l[i].2.2 := by
        rw [h3, (hδ i (by omega)).1, (hδ i (by omega)).2.1, ← h5, ← h.face_eq i (by omega)]
      rw [(hδ i (by omega)).1, (hδ i (by omega)).2.1] at h6 ⊢
      refine ⟨?_, h6 ▸ h1.symm⟩
      rw [← h2, ← h6]
    · have := h.finish
      rwa [Nat.sub_add_cancel hpos] at this
    · obtain ⟨h1, -, h2, h3, h4, h5⟩ := hδ i hi
      refine ⟨h2, h.continuousOn i (by omega), h3, h4, h5, fun r hr => ?_⟩
      rw [h1]
      exact (T.toHomeomorph.symm_apply_eq.1 (h.eq_mk i (by omega) r hr)).symm

/-- **A path with an official route is cut into pieces in the sense of the proofs**, and the word of
its crossings is its official cutting sequence. -/
theorem exists_isCrossingChain {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ l) (hl : l ≠ []) : ∃ t f k δ,
      IsCrossingChain T.side (fun r => T.toHomeomorph.symm (γ.extend r)) (l.length - 1) t f k δ ∧
        crossingWord T.side (l.length - 1) f k =
          (cuttingSequence T (leading T) l).map (Prod.map id signEquiv) := by
  obtain ⟨t, f, k, δ, hc, hδ⟩ := (hasRoute_iff T hl).1 h
  exact ⟨t, f, k, δ, hc, crossingWord_eq_map_cuttingSequence T l f k fun i hi =>
    ⟨(hδ i hi).1, (hδ i hi).2.1⟩⟩

end Published2.Links.TriangulatedPath

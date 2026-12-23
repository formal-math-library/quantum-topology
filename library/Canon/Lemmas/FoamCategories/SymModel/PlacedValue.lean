/-
The values of foams placed inside larger webs.
-/
import Canon.Lemmas.FoamCategories.SymModel.FoamPieces

/-!
# Foams placed in webs

A web with erased edges and a list of colourings fit when the path of the list has one colouring
more than the web has vertices; then a foam inside the web acts on the middle of the list.

* `FoamCat.SymModel.Fits`, `FoamCat.SymModel.fits_mergeWord`, `FoamCat.SymModel.fits_splitWord`:
  fitting lists.
* `FoamCat.SymModel.stateOp_whisk_smul`, `FoamCat.SymModel.stateOp_whisk_sum`: the values.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ}

/-- The path of the list `U` has one colouring more than the web `w` has vertices. -/
def Fits (w : List WebStep) (U : List (List (Finset (Fin n)))) : Prop :=
  (pathOf U).length = w.length + 1

/-- One colouring fits the empty web. -/
theorem fits_nil (a : List (Finset (Fin n))) : Fits [] [a] := rfl

/-- Fitting lists that meet in a colouring fit the composite web. -/
theorem Fits.append {u v : List WebStep} {U V : List (List (Finset (Fin n)))}
    {a : List (Finset (Fin n))} (hu : Fits u (U ++ [a])) (hv : Fits v (a :: V)) :
    Fits (u ++ v) (U ++ a :: V) := by
  rw [Fits] at *
  rw [pathOf_append_cons, List.length_append, List.length_dropLast, hu, hv, List.length_append]
  omega

variable {L : List ℕ} {CL CR : List (Finset (Fin n))}

/-- Two sets and their union fit a merge. -/
theorem fits_mergeWord (A B : Finset (Fin n)) {a b : ℕ} (hA : A.card = a) (hB : B.card = b) :
    Fits (mergeWord L a b) [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR] := by
  subst hA hB
  by_cases h : A = ∅ ∨ B = ∅
  · have e : visible (CL ++ [A ∪ B] ++ CR) = visible (CL ++ [A, B] ++ CR) := by
      rcases h with rfl | rfl <;> simp
    rw [Fits, pathOf, if_pos e, pathOf, mergeWord,
      if_pos (by simpa [Finset.card_eq_zero] using h)]
    rfl
  · rw [not_or] at h
    have e : visible (CL ++ [A ∪ B] ++ CR) ≠ visible (CL ++ [A, B] ++ CR) := fun e => by
      have := congrArg List.length e
      simp [h.1, h.2] at this
    rw [Fits, pathOf, if_neg e, pathOf, mergeWord,
      if_neg (by simp [Finset.card_eq_zero, h.1, h.2])]
    rfl

/-- Two sets and their union fit a split. -/
theorem fits_splitWord (A B : Finset (Fin n)) {a b : ℕ} (hA : A.card = a) (hB : B.card = b) :
    Fits (splitWord L a b) [CL ++ [A, B] ++ CR, CL ++ [A ∪ B] ++ CR] := by
  subst hA hB
  by_cases h : A = ∅ ∨ B = ∅
  · have e : visible (CL ++ [A, B] ++ CR) = visible (CL ++ [A ∪ B] ++ CR) := by
      rcases h with rfl | rfl <;> simp
    rw [Fits, pathOf, if_pos e, pathOf, splitWord,
      if_pos (by simpa [Finset.card_eq_zero] using h)]
    rfl
  · rw [not_or] at h
    have e : visible (CL ++ [A, B] ++ CR) ≠ visible (CL ++ [A ∪ B] ++ CR) := fun e => by
      have := congrArg List.length e
      simp [h.1, h.2] at this
    rw [Fits, pathOf, if_neg e, pathOf, splitWord,
      if_neg (by simp [Finset.card_eq_zero, h.1, h.2])]
    rfl

variable {K : Type*} [Field K] (x : Fin n → K) {u v : List WebStep}
  {U V T : List (List (Finset (Fin n)))} {a b : List (Finset (Fin n))} {m : FoamCell K}

/-- A foam that carries one path to a multiple of another does so inside a larger web. -/
theorem stateOp_whisk_smul (hu : Fits u (U ++ [a])) (hv : Fits v (b :: V)) (ha : T.head? = some a)
    (hb : T.getLast? = some b) {r : K} {T' : List (List (Finset (Fin n)))}
    (ha' : T'.head? = some a) (hb' : T'.getLast? = some b)
    (h : stateOp (foamLoc x) m (single (pathOf T) 1) = r • single (pathOf T') (1 : K)) :
    stateOp (foamLoc x) (whisk K u v m) (single (pathOf (U ++ T ++ V)) 1) =
      r • single (pathOf (U ++ T' ++ V)) (1 : K) := by
  rw [stateOp_whisk_pathOf _ hu hv ha hb, h, map_smul, embed_pathOf ha' hb']

/-- A foam that carries a path to another does so inside a larger web. -/
theorem stateOp_whisk_single (hu : Fits u (U ++ [a])) (hv : Fits v (b :: V))
    (ha : T.head? = some a) (hb : T.getLast? = some b) {T' : List (List (Finset (Fin n)))}
    (ha' : T'.head? = some a) (hb' : T'.getLast? = some b)
    (h : stateOp (foamLoc x) m (single (pathOf T) 1) = single (pathOf T') (1 : K)) :
    stateOp (foamLoc x) (whisk K u v m) (single (pathOf (U ++ T ++ V)) 1) =
      single (pathOf (U ++ T' ++ V)) (1 : K) := by
  rw [stateOp_whisk_pathOf _ hu hv ha hb, h, embed_pathOf ha' hb']

/-- A foam that carries a path to a sum of paths does so inside a larger web. -/
theorem stateOp_whisk_sum (hu : Fits u (U ++ [a])) (hv : Fits v (b :: V)) (ha : T.head? = some a)
    (hb : T.getLast? = some b) {ι : Type*} {I : Finset ι}
    {T' : ι → List (List (Finset (Fin n)))} (ha' : ∀ i ∈ I, (T' i).head? = some a)
    (hb' : ∀ i ∈ I, (T' i).getLast? = some b)
    (h : stateOp (foamLoc x) m (single (pathOf T) 1) = ∑ i ∈ I, single (pathOf (T' i)) (1 : K)) :
    stateOp (foamLoc x) (whisk K u v m) (single (pathOf (U ++ T ++ V)) 1) =
      ∑ i ∈ I, single (pathOf (U ++ T' i ++ V)) (1 : K) := by
  rw [stateOp_whisk_pathOf _ hu hv ha hb, h, map_sum]
  exact Finset.sum_congr rfl fun i hi => embed_pathOf (ha' i hi) (hb' i hi)

/-- A foam that kills a path does so inside a larger web. -/
theorem stateOp_whisk_zero (hu : Fits u (U ++ [a])) (hv : Fits v (b :: V)) (ha : T.head? = some a)
    (hb : T.getLast? = some b) (h : stateOp (foamLoc x) m (single (pathOf T) 1) = 0) :
    stateOp (foamLoc x) (whisk K u v m) (single (pathOf (U ++ T ++ V)) 1) = 0 := by
  rw [stateOp_whisk_pathOf _ hu hv ha hb, h, map_zero]

end FoamCat.SymModel

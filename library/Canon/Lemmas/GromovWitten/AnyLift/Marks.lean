/-
The vertices of localisation with marked points.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Gathering
import Canon.Lemmas.TopologicalVertex.HodgeSide.Assembly

/-!
# Vertices with marked points

A vertex of localisation may carry marked points with powers of their cotangent classes in addition
to its flags.  A marked point has the factors of a flag, so the flag `(i, d)` is the sum of
`(d / w i)^(k+1)` times a point with `ψ^k`.  In genus zero a point on the node at the end of one
line counts as well: it is the coefficient of the node between two lines.

## Main definitions

* `GromovWitten.AnyLift.markedNumber`, `GromovWitten.AnyLift.markedVertex`: the contribution.
* `GromovWitten.AnyLift.markedSeries`: the connected vertex as a series.
* `GromovWitten.AnyLift.markedAmplitude`: the sum over gatherings into vertices.

## Main results

* `GromovWitten.AnyLift.markedAmplitude_zero_right`: no marked points.
-/

noncomputable section

open Finset GraphSum TopologicalVertex.HodgeSide TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The number of a vertex of genus `g` with flags of parameters `z` and marked points with the
powers `k` of their cotangent classes. -/
def markedNumber (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) (k : Multiset ℕ) : K :=
  if k = 0 then flagNumber g w z
  else if g = 0 ∧ m = 1 ∧ k.card = 1 then (∏ i, w i) * ∏ j, (-z j) ^ k.sum
  else (∏ i, w i) ^ (((m + k.card : ℕ) : ℤ) - 1) *
    ∑ e : Fin m → Fin (3 * g + m + k.card + 1), (∏ j, (z j)⁻¹ ^ ((e j : ℕ) + 1)) *
      hodgeNumber g (univ.val.map (fun j => (e j : ℕ)) + k) (∏ i, dualHodgePolynomial g (w i))

/-- The numbering of the flags does not matter. -/
theorem markedNumber_comp_equiv (g : ℕ) (w : Fin 3 → K) {m m' : ℕ} (x : Fin m ≃ Fin m')
    (z : Fin m' → K) (k : Multiset ℕ) :
    markedNumber g w (fun j => z (x j)) k = markedNumber g w z k := by
  obtain rfl : m = m' := by simpa using Fintype.card_congr x
  simp only [markedNumber, flagNumber_comp_equiv, x.prod_comp fun j => (-z j) ^ k.sum]
  congr 3
  refine Fintype.sum_equiv (x.arrowCongr (Equiv.refl _)) _ _ fun e => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact Fintype.prod_equiv x _ _ fun j => by simp
  · refine congrArg (fun s => hodgeNumber g (s + k) _) ?_
    conv_rhs => rw [← Finset.map_univ_equiv x, Finset.map_val, Multiset.map_map]
    simp [Function.comp_def]

/-- The contribution of a vertex with the markings `L` of its flags and marked points `k`. -/
def markedVertex (g : ℕ) (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ) : K :=
  markedNumber g w (fun j : Fin L.toList.length => flagParameter w L.toList[j]) k

/-- Any listing of the markings gives the contribution. -/
theorem markedVertex_map (g : ℕ) (w : Fin 3 → K) {m : ℕ} (v : Fin m → Fin 3 × ℕ)
    (k : Multiset ℕ) :
    markedVertex g w (univ.val.map v) k = markedNumber g w (fun j => flagParameter w (v j)) k := by
  obtain ⟨x, hx⟩ := exists_equiv_of_map_eq
    (v := fun j : Fin (univ.val.map v).toList.length => (univ.val.map v).toList[j]) (v' := v)
    (map_univ_toList _)
  rw [← markedNumber_comp_equiv g w x]
  simp only [hx]
  rfl

/-- Without marked points it is the number of the vertex. -/
theorem markedVertex_zero_right (g : ℕ) (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) :
    markedVertex g w L 0 = vertexNumber g w L := by
  simp [markedVertex, markedNumber, vertexNumber]

/-- The connected vertex with flags and marked points as a series in `x`, where `q = e^x`. -/
def markedSeries (w : Fin 3 → K) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : LaurentSeries K :=
  if M = 0 then 0 else HahnSeries.single ((M.card : ℤ) - 2) 1 *
    toLaurent (PowerSeries.mk fun j => if Even j then (-1) ^ (j / 2 + 1) *
      markedVertex (j / 2) w (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?) else 0)

@[simp]
theorem markedSeries_zero (w : Fin 3 → K) : markedSeries w 0 = 0 :=
  if_pos rfl

/-- The connected vertex with the flags `L` and the marked points `k`. -/
theorem markedSeries_map_add_map (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ)
    (h : L ≠ 0 ∨ k ≠ 0) : markedSeries w (L.map Sum.inl + k.map Sum.inr) =
      HahnSeries.single ((L.card + k.card : ℕ) - 2 : ℤ) 1 * toLaurent (PowerSeries.mk fun j =>
        if Even j then (-1) ^ (j / 2 + 1) * markedVertex (j / 2) w L k else 0) := by
  have h0 : L.map Sum.inl + k.map Sum.inr ≠ 0 := fun h0 => by
    have := congrArg Multiset.card h0
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_zero, Nat.add_eq_zero_iff,
      Multiset.card_eq_zero] at this
    exact h.elim (fun h => h this.1) fun h => h this.2
  have h1 (L : Multiset (Fin 3 × ℕ)) :
      (L.map (Sum.inl : _ → (Fin 3 × ℕ) ⊕ ℕ)).filterMap Sum.getLeft? = L ∧
        (L.map (Sum.inl : _ → (Fin 3 × ℕ) ⊕ ℕ)).filterMap Sum.getRight? = 0 := by
    simp [Multiset.filterMap_map, Function.comp_def, Multiset.eq_zero_iff_forall_notMem]
  have h2 (k : Multiset ℕ) :
      (k.map (Sum.inr : _ → (Fin 3 × ℕ) ⊕ ℕ)).filterMap Sum.getRight? = k ∧
        (k.map (Sum.inr : _ → (Fin 3 × ℕ) ⊕ ℕ)).filterMap Sum.getLeft? = 0 := by
    simp [Multiset.filterMap_map, Function.comp_def, Multiset.eq_zero_iff_forall_notMem]
  rw [markedSeries, if_neg h0]
  simp [Multiset.filterMap_add, h1, h2]

/-- Without marked points it is the series of the vertex. -/
theorem markedSeries_map_inl (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) :
    markedSeries w (L.map Sum.inl) = vertexSeries w L := by
  obtain rfl | h := eq_or_ne L 0
  · simp [vertexSeries_zero]
  have e := markedSeries_map_add_map w L 0 (.inl h)
  rw [Multiset.map_zero, add_zero] at e
  rw [e, vertexSeries, if_neg h]
  simp [markedVertex_zero_right]

/-- The **amplitude with marked points**: the sum over the gatherings of the flags `L` and of marked
points with the powers `k` of their cotangent classes into vertices. -/
def markedAmplitude (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ) :
    LaurentSeries K :=
  gatheringSum (markedSeries w) (L.map Sum.inl + k.map Sum.inr)

/-- Without marked points the amplitude is the sum over the gatherings of the flags. -/
theorem markedAmplitude_zero_right (w : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) :
    markedAmplitude w L 0 = gatheringSum (vertexSeries w) L := by
  rw [markedAmplitude, Multiset.map_zero, add_zero, gatheringSum_map_eq]
  simp only [markedSeries_map_inl]

end GromovWitten.AnyLift

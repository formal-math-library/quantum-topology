/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeFan

/-!
# The two ends of a cap at a side

In the list of the ends of the tangle over a face, two neighbouring ends in one side belong to
neighbouring strands through the port of this side.

## Main results

* `FurtherTheorems.SLnInjective.exists_rowPlaces_eq_pair`
-/

open Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The entries of the list of the ends at a port. -/
theorem getElem?_endPlaces {N : ℕ} {x : ℝ} {g : Fin N → Bool} {i j : ℕ} (h : i + j + 1 = N) :
    (endPlaces N x g)[i]? = some (3 - (x + strandPos N ⟨j, by omega⟩ / 4), !g ⟨j, by omega⟩) := by
  have h1 : N - 1 - i = j := by omega
  rw [endPlaces, List.getElem?_reverse (by simp; omega), List.length_ofFn, List.getElem?_ofFn,
    dif_pos (by omega)]
  simp only [h1]

/-- The two ends of a cap at a side. -/
theorem exists_rowPlaces_eq_pair {n : ℕ} {w : Fin 3 → List Bool} {v a b : List Bool} {s : Bool}
    {k : Fin 3} (h : portWord w ++ fans n v = a ++ [s, !s] ++ b)
    (h1 : ∑ l ∈ Finset.Iio k, (w l).length ≤ a.length)
    (h2 : a.length + 2 ≤ ∑ l ∈ Finset.Iic k, (w l).length) :
    ∃ (j : ℕ) (hj : j + 2 ≤ (w k).length) (L R : List (ℝ × Bool)),
      rowPlaces n w (standardRow v) =
        L ++ [(3 - strandPlace k (w k).length ⟨j + 1, by omega⟩, s),
          (3 - strandPlace k (w k).length ⟨j, by omega⟩, !s)] ++ R ∧
      L.map Prod.snd = a ∧ R.map Prod.snd = b := by
  have hM : (rowPlaces n w (standardRow v)).map Prod.snd = a ++ [s, !s] ++ b := by
    rw [map_snd_rowPlaces, map_snd_standardRow, h]
  obtain ⟨M, R, hMR, hM, hR⟩ := List.map_eq_append_iff.1 hM
  obtain ⟨L, X, rfl, hL, hX⟩ := List.map_eq_append_iff.1 hM
  obtain ⟨⟨p, s₁⟩, Y, rfl, rfl, hY⟩ := List.map_eq_cons_iff.1 hX
  obtain ⟨⟨q, s₂⟩, Z, rfl, hs₂, hZ⟩ := List.map_eq_cons_iff.1 hY
  obtain rfl := List.map_eq_nil_iff.1 hZ
  obtain ⟨L₀, R₀, hE, hL₀, -, -⟩ := exists_flatten_ofFn_eq
    (fun l : Fin 3 => endPlaces (w l).length (portPlace l) (w l).get) k
  have h3 : ∑ l ∈ Finset.Iic k, (w l).length = ∑ l ∈ Finset.Iio k, (w l).length + (w k).length := by
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]
  have hL₀' : L₀.length = ∑ l ∈ Finset.Iio k, (w l).length := by simpa [endPlaces] using hL₀
  have hLa : L.length = a.length := by rw [← hL, List.length_map]
  have key : ∀ i : ℕ, i < (w k).length → (rowPlaces n w (standardRow v))[L₀.length + i]? =
      (endPlaces (w k).length (portPlace k) (w k).get)[i]? := fun i hi => by
    have hi' : i < (endPlaces (w k).length (portPlace k) (w k).get).length := by
      simpa [endPlaces] using hi
    rw [rowPlaces, hE, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi']
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h1
  have hj : i + ((w k).length - 2 - i + 1) + 1 = (w k).length := by omega
  have e1 := key i (by omega)
  have e2 := key (i + 1) (by omega)
  rw [getElem?_endPlaces hj, hMR] at e1
  rw [getElem?_endPlaces (j := (w k).length - 2 - i) (by omega), hMR] at e2
  rw [show L₀.length + i = L.length by omega] at e1
  rw [show L₀.length + (i + 1) = L.length + 1 by omega] at e2
  have e3 := congrArg Prod.fst (Option.some.inj ((by simp : _ = some (p, s₁)).symm.trans e1))
  have e4 := congrArg Prod.fst (Option.some.inj ((by simp : _ = some (q, s₂)).symm.trans e2))
  refine ⟨(w k).length - 2 - i, by omega, L, R, ?_, hL, hR⟩
  rw [hMR, show p = _ from e3, show q = _ from e4, show s₂ = _ from hs₂]
  rfl

end FurtherTheorems.SLnInjective

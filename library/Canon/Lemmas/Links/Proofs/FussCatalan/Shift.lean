/-
The shift of the Fuss–Catalan planar algebra.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.SelfPresentation
import Canon.Published.PlanarAlgebra.Shift

/-!
# The shift of the Fuss–Catalan planar algebra

The Fuss–Catalan algebras form a planar algebra, labelled by its own elements: each string of a
tangle is replaced by a block of parallel strands, one of each colour. Two more strings on the left
of a tangle are then two more blocks of vertical strands on the left of a diagram. So the shift by
two, which every planar algebra has, is here the map `TemperleyLiebB.FussCatalan.inclLeft`.

## Main results

* `Published.Links.FussCatalanShift.shift_eq_inclLeft`: the two maps are equal.
* `Published.Links.FussCatalanShift.exists_shift_eq_inclLeft`: the planar algebra exists.
-/

universe u

open PlanarAlgebraB TemperleyLiebB.FussCatalan

namespace Published.Links.FussCatalanShift

variable {K : Type u} [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K)

/-- **The shift of the Fuss–Catalan planar algebra.** Let `Φ` present the Fuss–Catalan algebras with
the loop values `a` on their own elements, so that a tangle is sent to its value under the
replacement of each string by a block of strands. Then `Published.PlanarAlgebra.shift Φ n` and
`TemperleyLiebB.FussCatalan.inclLeft a n` are the same linear map, for every `n`. -/
theorem shift_eq_inclLeft
    {ι : ∀ j, TemperleyLiebB.FussCatalan K a j →ₐ[K] TemperleyLiebB.FussCatalan K a (j + 1)}
    {Φ : Presentation K (fun j => TemperleyLiebB.FussCatalan K a j)
      (fun j => TemperleyLiebB.FussCatalan K a j) ι}
    (hΦ : ∀ (j : ℕ) (T : TangleB (fun j => TemperleyLiebB.FussCatalan K a j) false j j),
      Φ.toFun j (MonoidAlgebra.of K _ T) = tangleMap a T) (n : ℕ) :
    (Published.PlanarAlgebra.shift Φ n).toLinearMap = inclLeft a n := by
  refine LinearMap.ext fun x => ?_
  have h := hΦ n (TangleB.box x)
  rw [tangleMap_box] at h
  rw [← h, AlgHom.toLinearMap_apply, Published.PlanarAlgebra.shift_toFun, hΦ, hΦ]
  have hx : Valid (L := fun j => TemperleyLiebB.FussCatalan K a j) false n [Slice.box 0 x] n :=
    ⟨⟨(Nat.zero_add n).le, rfl⟩, by show n - n + n = n; omega⟩
  exact (wordValue_shift_two a _ hx (valid_shift_two hx)).symm

/-- The Fuss–Catalan planar algebra with the loop values `a`. -/
theorem exists_shift_eq_inclLeft :
    ∃ (ι : ∀ j, TemperleyLiebB.FussCatalan K a j →ₐ[K] TemperleyLiebB.FussCatalan K a (j + 1))
      (Φ : Presentation K (fun j => TemperleyLiebB.FussCatalan K a j)
        (fun j => TemperleyLiebB.FussCatalan K a j) ι),
      (∀ (j : ℕ) (T : TangleB (fun j => TemperleyLiebB.FussCatalan K a j) false j j),
        Φ.toFun j (MonoidAlgebra.of K _ T) = tangleMap a T) ∧
      ∀ n, (Published.PlanarAlgebra.shift Φ n).toLinearMap = inclLeft a n :=
  let ⟨ι, Φ, h⟩ := exists_presentation_tangleMap a
  ⟨ι, Φ, h, shift_eq_inclLeft a h⟩

end Published.Links.FussCatalanShift

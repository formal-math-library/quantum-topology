/-
The cell coordinates generate the functions on the trinion of SL₃ with the corner inverted.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellBracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.LegForm

/-!
# The functions on the cell of the trinion of `SL₃`

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.mem_adjoin_cell`: in an algebra with a map from the
  functions on the trinion where the corner is a unit, every coordinate is a polynomial in the
  coordinates of the cell and the inverse of the corner.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {B : Type} [CommRing B] [Algebra ℂ B]

/-- Where the corner is a unit the coordinates are polynomials in those of the cell and the
inverse of the corner. -/
theorem mem_adjoin_cell (Φ : PantsFunctions →ₐ[ℂ] B) {r : B}
    (hr : r * Φ (coord (cellVar .t)) = 1) (x : Var) :
    Φ (coord x) ∈ Algebra.adjoin ℂ (insert r (Set.range fun i ↦ Φ (coord (cellVar i)))) := by
  set S := Algebra.adjoin ℂ (insert r (Set.range fun i ↦ Φ (coord (cellVar i))))
  have hrS : r ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  set X₀ := Triple.ofCoord (Φ ∘ coord)
  obtain ⟨hx, hx', hx''⟩ := relations_ofCoord Φ
  have hmem : ∀ {i : CellVar} {y : Var}, cellVar i = y → Φ (coord y) ∈ S := fun h ↦
    h ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩)
  have htV : cellVar .t = .tensor ![0, 0, 0] := congrArg Var.tensor (vecCons_three_eta 0).symm
  have hr₀ : r * X₀.tensor 0 0 0 = 1 := by
    rw [htV] at hr; exact hr
  have hc : X₀.tensor 0 0 0 ∈ S := hmem (i := .t) htV
  have h1 : ∀ i : Fin 2, X₀.tensor i.succ 0 0 ∈ S := fun i ↦
    hmem (i := .v 0 i) (congrArg Var.tensor (funext fun l ↦ by fin_cases l <;> rfl))
  have h2 : ∀ i : Fin 2, X₀.tensor 0 i.succ 0 ∈ S := fun i ↦
    hmem (i := .v 1 i) (congrArg Var.tensor (funext fun l ↦ by fin_cases l <;> rfl))
  have h3 : ∀ i : Fin 2, X₀.tensor 0 0 i.succ ∈ S := fun i ↦
    hmem (i := .v 2 i) (congrArg Var.tensor (funext fun l ↦ by fin_cases l <;> rfl))
  have hu : ∀ l (i : Fin 2), X₀.moment l 0 i.succ ∈ S := fun l i ↦ hmem (i := .u l i) rfl
  have hz : ∀ i j k : Fin 2, X₀.cotensor i.succ j.succ k.succ ∈ S := fun i j k ↦
    hmem (i := .z ![i, j, k]) (congrArg Var.cotensor (funext fun l ↦ by fin_cases l <;> rfl))
  have h00 : X₀.moment 0 0 0 ∈ S := hmem (i := .h) rfl
  have h20 : X₀.moment 2 0 0 ∈ S :=
    Triple.IsCellData.corner_moment_mem hr₀ hrS hx hc h1 h3 hu h00
  have h10 : X₀.moment 1 0 0 ∈ S :=
    Triple.IsCellData.corner_moment_mem (x := X₀.rotLast.rotLast) hr₀ hrS hx'' hc h3 h2
      (fun l i ↦ by fin_cases l <;> exact hu _ i) h20
  have hd : Triple.IsCellData S X₀ := ⟨hc, h1, h2, h3, fun l i ↦ Fin.cases
    (by fin_cases l <;> assumption) (hu l) i, hz⟩
  obtain ⟨hm, hQ, hP⟩ := hd.mem hx hx' hx'' hr₀ hrS
  cases x with
  | moment l i j => exact hm l i j
  | tensor u => exact vecCons_three_eta u ▸ hQ (u 0) (u 1) (u 2)
  | cotensor u => exact vecCons_three_eta u ▸ hP (u 0) (u 1) (u 2)

end GarsideBaxter.MooreTachikawa.SlThree

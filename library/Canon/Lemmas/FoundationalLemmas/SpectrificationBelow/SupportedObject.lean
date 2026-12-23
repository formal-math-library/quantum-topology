import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SuspensionUnique
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Prespectrum objects with one given entry, and loop objects

In a quasicategory with a zero object every object is the entry at `(n, n)` of a prespectrum
object with the other entries zero: the diagram `0 ⟶ x ⟶ 0` pulled back along the position of a
point relative to `(n, n)`. Two pullback squares with zero off-diagonal corners and one last corner
have isomorphic first corners, so one is zero exactly when the other is.

## Main results

* `FoundationalLemmas.SpectrificationBelow.exists_prespectrum_gridValue`
* `FoundationalLemmas.SpectrificationBelow.isZeroVertex_corner`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

open SSet

variable {C : SSet.{u}}

/-- The position of a point relative to `(n, n)`: `1` at it, `2` above it, `0` elsewhere. -/
def position (n : ℤ) (p : ℤ × ℤ) : Fin 3 :=
  if p = (n, n) then 1 else if (n, n) ≤ p then 2 else 0

/-- The position is monotone. -/
theorem position_mono (n : ℤ) : Monotone (position n) := by
  intro p q h
  by_cases hp : (n, n) ≤ p
  · by_cases hq : q = (n, n)
    · obtain rfl : p = q := le_antisymm h (hq.le.trans hp)
      exact le_rfl
    · have e : position n q = 2 := by rw [position, if_neg hq, if_pos (hp.trans h)]
      rw [e]
      exact Fin.le_last _
  · rw [show position n p = 0 by rw [position, if_neg fun e => hp e.ge, if_neg hp]]
    exact Fin.zero_le _

/-- The map of the grid to the triangle given by the position. -/
def positionMap (n : ℤ) : nerve (ULift.{u} (ℤ × ℤ)) ⟶ (Δ[2] : SSet.{u}) where
  app _ := ↾fun x => stdSimplex.objMk ⟨fun i => position n (x.obj i).down,
    fun _ _ h => position_mono n (x.map (homOfLE h)).le⟩
  naturality _ _ _ := rfl

/-- Every vertex of a quasicategory with a zero object is the entry at `(n, n)` of a prespectrum
object. -/
theorem exists_prespectrum_gridValue [Quasicategory C] (h₀ : ∃ z, IsZeroVertex C z)
    (n : ℤ) (x : C _⦋0⦌) :
    ∃ X : (prespectrumObjects C : SSet.{u}) _⦋0⦌, gridValue C X.1 (n, n) = x := by
  obtain ⟨z, hz⟩ := h₀
  have hzero := InfinityCat.isZero_hoObj hz
  obtain ⟨a, ha⟩ := InfinityCat.TwoCells.exists_homMk_eq (hzero.to_ (hoObj x))
  obtain ⟨b, hb⟩ := InfinityCat.TwoCells.exists_homMk_eq (hzero.from_ (hoObj x))
  obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (hzero.to_ (hoObj x) ≫ hzero.from_ (hoObj x))
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff a b c).2 (by rw [ha, hb, hc])
  let Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C := positionMap n ≫ yonedaEquiv.symm s.simplex
  have hv : ∀ p, Z.app _ (gridVertex p) =
      C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (position n p)).op s.simplex := fun p => by
    refine congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ => C.map f.op s.simplex) ?_
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hz' : ∀ p, p ≠ (n, n) → IsZeroVertex C (Z.app _ (gridVertex p)) := fun p hp => by
    rw [hv, position, if_neg hp]
    split_ifs
    · rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl, op_comp, Functor.map_comp_apply]
      exact (congrArg (IsZeroVertex C) ((congrArg (C.δ 0) s.d₀).trans b.tgt_eq)).mpr hz
    · rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl, op_comp, Functor.map_comp_apply]
      exact (congrArg (IsZeroVertex C) ((congrArg (C.δ 1) s.d₂).trans a.src_eq)).mpr hz
  refine ⟨⟨diagramVertex Z, (vertex_mem_fullSubcomplex_iff_pred _ _).2 fun i j hij => ?_⟩, ?_⟩
  · rw [gridValue, homOfVertex_diagramVertex_eq]
    exact hz' _ fun e => hij ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
  · rw [gridValue, homOfVertex_diagramVertex_eq, hv, position, if_pos rfl,
      show SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl, op_comp, Functor.map_comp_apply]
    exact (congrArg (C.δ 0) s.d₂).trans a.tgt_eq

open InfinityCat in
/-- Pullback squares with zero off-diagonal corners and the same last corner: if the first corner
of one is zero, so is that of the other. -/
theorem isZeroVertex_corner [Quasicategory C] {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h₁₀ : IsZeroVertex C (z.app _ (unitSquareVertex 1 0)))
    (h₀₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (h₁₀' : IsZeroVertex C (z'.app _ (unitSquareVertex 1 0)))
    (h₀₁' : IsZeroVertex C (z'.app _ (unitSquareVertex 0 1)))
    (h₁₁ : z.app _ (unitSquareVertex 1 1) = z'.app _ (unitSquareVertex 1 1))
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hz' : IsPullbackSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z'))
    (h : IsZeroVertex C (z.app _ (unitSquareVertex 0 0))) :
    IsZeroVertex C (z'.app _ (unitSquareVertex 0 0)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have hop : ∀ {w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C},
      IsZeroVertex C (w.app _ (unitSquareVertex 1 0)) →
      IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
      InfinityCat.IsSuspension C.op (opObjEquiv.symm (w.app _ (unitSquareVertex 1 1)))
        (opObjEquiv.symm (w.app _ (unitSquareVertex 0 0))) := by
    intro w hr hl hw
    refine ⟨diagramVertex (opSquare w), (vertex_mem_fullSubcomplex_iff_pred _ _).2 ?_, ?_, ?_⟩
    · simp only [squareCorner, IsCoexactTriangle, homOfVertex_diagramVertex_eq, opSquare_app_vertex]
      exact ⟨⟨(isZeroVertex_op_iff _).2 hl, (isPullbackSquare_iff_opSquare w).1 hw⟩,
        (isZeroVertex_op_iff _).2 hr⟩
    · exact (congrArg (fun φ : _ ⟶ C.op => φ.app _ (unitSquareVertex 0 0))
        (homOfVertex_diagramVertex_eq _)).trans (opSquare_app_vertex w 0 0)
    · exact (congrArg (fun φ : _ ⟶ C.op => φ.app _ (unitSquareVertex 1 1))
        (homOfVertex_diagramVertex_eq _)).trans (opSquare_app_vertex w 1 1)
  obtain ⟨i⟩ := nonempty_iso_of_isSuspension (hop h₁₀ h₀₁ hz)
    (h₁₁ ▸ hop h₁₀' h₀₁' hz')
  exact (isZeroVertex_op_iff _).1 (isZeroVertex_of_iso i ((isZeroVertex_op_iff _).2 h))

end FoundationalLemmas.SpectrificationBelow

end

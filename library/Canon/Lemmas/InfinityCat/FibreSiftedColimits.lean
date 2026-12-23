import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# Sifted colimits in the fibres of an isofibration

A fibre of an isofibration is its pullback to a point, and the constant cocone under a constant
diagram of sifted shape is a colimit cocone.  So if an isofibration preserves colimits of a
sifted shape and its source has them, each fibre has them, and they are computed in the source.

## Main results

* `InfinityCat.hasColimitsOfShape_fibre`: the fibre has the colimits;
* `InfinityCat.isColimitCocone_fibre_iff`: they are those of the source;
* `InfinityCat.preservesColimitsOfShape_fibre`: maps of fibres preserve them.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {L X X' S S' : SSet.{u}} {r : X ⟶ S} {r' : X' ⟶ S'} {s : S _⦋0⦌} {s' : S' _⦋0⦌}

/-- Every cocone in a point is a colimit cocone. -/
theorem isColimitCocone_stdSimplex_zero (h : L ⊗ Δ[1] ⟶ Δ[0]) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsColimitCocone h x :=
  ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun n σ _ => ⟨SSet.const (altSlice.coconeVertex h x
    (stdSimplex.isTerminalObj₀.hom_ext _ _)), by
      ext m z
      exact altSlice.obj_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

/-- A cocone of sifted shape in a fibre of an isofibration is a colimit cocone if it is one in
the source. -/
theorem IsColimitCocone.of_fibre (hr : IsIsofibration r) (hL : IsSifted L)
    {h : L ⊗ Δ[1] ⟶ (fibre r s : SSet.{u})} {x : (fibre r s : SSet.{u}) _⦋0⦌}
    (hh : IsColimitCocone (h ≫ (fibre r s).ι) x.1) : IsColimitCocone h x := by
  obtain ⟨-, hS, hri, -⟩ := hr
  refine IsColimitCocone.of_isPullback_innerFibration (isPullback_fibre_const r s).flip ?_
    (isColimitCocone_stdSimplex_zero _ _) hh ?_
  · rw [← cancel_mono (fibre r s).ι, Category.assoc, hh.1, const_comp]
    rfl
  · rw [Category.assoc, fibre_ι_comp, comp_const]
    exact (congrArg (IsColimitCocone _) ((vertex_mem_fibre_iff r s x.1).1 x.2)).mpr
      (FoundationalLemmas.isColimitCocone_const_of_isSifted hL s)

/-- Diagrams of sifted shape in a fibre have colimit cocones that are colimit cocones in the
source. -/
theorem exists_isColimitCocone_fibre (hr : IsIsofibration r) (hL : IsSifted L)
    (hX : HasColimitsOfShape L X) (hrL : PreservesColimitsOfShape L r)
    (d : L ⟶ (fibre r s : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fibre r s : SSet.{u})) (x : (fibre r s : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ (fibre r s).ι) ((fibre r s).ι.app _ x) := by
  have := hr.2.1
  obtain ⟨h₂, x₂, hp₂, hh₂⟩ := hX (d ≫ (fibre r s).ι)
  obtain ⟨h, x, hp, hh, -, -, hb⟩ := exists_isColimitCocone_pullback hr
    (isPullback_fibre_const r s).flip d (h₁ := stdSimplex.isTerminalObj₀.from _)
    (x₁ := stdSimplex.obj₀Equiv.symm 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (isColimitCocone_stdSimplex_zero _ _)
    (by
      rw [comp_const]
      exact (congrArg (IsColimitCocone _) (SSet.yonedaEquiv_const s)).mpr
        (FoundationalLemmas.isColimitCocone_const_of_isSifted hL s)) hp₂ hh₂ (hrL _ _ hh₂)
  exact ⟨h, x, hp, hh, hb⟩

/-- **The fibres of an isofibration that preserves colimits of a sifted shape have them if the
source does.** -/
theorem hasColimitsOfShape_fibre (hr : IsIsofibration r) (hL : IsSifted L)
    (hX : HasColimitsOfShape L X) (hrL : PreservesColimitsOfShape L r) (s : S _⦋0⦌) :
    HasColimitsOfShape L (fibre r s : SSet.{u}) := fun d =>
  let ⟨h, x, hd, hh, _⟩ := exists_isColimitCocone_fibre hr hL hX hrL d
  ⟨h, x, hd, hh⟩

/-- **Colimits of sifted shape in a fibre are computed in the source.** -/
theorem isColimitCocone_fibre_iff (hr : IsIsofibration r) (hL : IsSifted L)
    (hX : HasColimitsOfShape L X) (hrL : PreservesColimitsOfShape L r)
    (h : L ⊗ Δ[1] ⟶ (fibre r s : SSet.{u})) (x : (fibre r s : SSet.{u}) _⦋0⦌) :
    IsColimitCocone h x ↔ IsColimitCocone (h ≫ (fibre r s).ι) x.1 :=
  have := hr.1
  ⟨preservesColimitsOfShape_of_exists (fibre r s).ι
    (exists_isColimitCocone_fibre hr hL hX hrL) h x, fun hh => hh.of_fibre hr hL⟩

/-- **A map of fibres preserves colimits of a sifted shape if the map of the sources does.** -/
theorem preservesColimitsOfShape_fibre (hr : IsIsofibration r) (hr' : IsIsofibration r')
    (hL : IsSifted L) (hX : HasColimitsOfShape L X) (hrL : PreservesColimitsOfShape L r)
    {g : X ⟶ X'} (hg : PreservesColimitsOfShape L g)
    (φ : (fibre r s : SSet.{u}) ⟶ (fibre r' s' : SSet.{u}))
    (hφ : φ ≫ (fibre r' s').ι = (fibre r s).ι ≫ g) : PreservesColimitsOfShape L φ :=
  fun h x hh => by
    refine IsColimitCocone.of_fibre hr' hL ?_
    have h₁ := hg _ _ ((isColimitCocone_fibre_iff hr hL hX hrL h x).1 hh)
    rw [Category.assoc, ← hφ, ← Category.assoc] at h₁
    exact (congrArg (fun ψ : (fibre r s : SSet.{u}) ⟶ X' => IsColimitCocone _ (ψ.app _ x)) hφ).mpr
      h₁

end InfinityCat

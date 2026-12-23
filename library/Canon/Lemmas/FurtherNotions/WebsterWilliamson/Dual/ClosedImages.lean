import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CoordinateCovers

/-!
# Direct images from closed subschemes

The direct image of sheaves on the charts of a closed subscheme of an affine scheme agrees with the
direct image of projective systems.

## Main definitions

* `RefinedNotions.idealPoint I`: the universal point of the closed subscheme.
* `RefinedNotions.directImageIso`: the two direct images agree.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack LisseEtale

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k B] (I : Ideal B)

/-- The universal point of a closed subscheme. -/
def idealPoint : (idealEquations (k := k) I).closedStack.Points (B ⧸ I) :=
  ⟨Ideal.Quotient.mkₐ k I, Ideal.map_quotient_self I⟩

theorem isSmooth_idealPoint : IsSmooth (idealPoint (k := k) I) := by
  intro D _ _ J hJ y f g h
  let y' : B →ₐ[k] D := y.1
  have hy (b : B) (hb : b ∈ I) : y' b = 0 :=
    (Submodule.mem_bot D).1 (y.2.le (Ideal.mem_map_of_mem y' hb))
  refine ⟨Ideal.Quotient.liftₐ I y' hy, g, Ideal.Quotient.algHom_ext _ ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val h).symm
  · rfl
  · exact Subtype.ext (Ideal.Quotient.liftₐ_comp I y' hy)

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type}
  [CommRing R]

/-- The closed part of a smooth scheme over the spectrum of `B` gives the same chart in two ways. -/
def fibreChartIso (p : LisseEtale (affineStack k B) F) (m : ℕ) :
    ((chartFibre F (isSmooth_idealPoint I)).obj p).toChart m ≅
      ((idealEquations I).closedChart F).obj (p.toChart m) :=
  Iso.refl _

theorem fibreChartIso_hom_comp {p q : LisseEtale (affineStack k B) F} (f : p ⟶ q) {m n : ℕ}
    (h : m ≤ n) :
    (fibreChartIso I p m).hom ≫ ((idealEquations I).closedChart F).map (LisseEtale.chartMap f h) =
      LisseEtale.chartMap ((chartFibre F (isSmooth_idealPoint I)).map f) h ≫
        (fibreChartIso I q n).hom :=
  Chart.Hom.ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl)) rfl rfl

theorem fibreChartIso_hom_comp_conj (p : LisseEtale (affineStack k B) F) (m : ℕ) :
    (fibreChartIso I p m).hom ≫ ((idealEquations I).closedChart F).map (p.chartConj m) =
      ((chartFibre F (isSmooth_idealPoint I)).obj p).chartConj m ≫
        (fibreChartIso I ((conj (Chart.frobenius k F).symm).obj p) m).hom :=
  Chart.Hom.ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl)) rfl rfl

variable (F R) in
/-- The direct image of a sheaf on the charts of a closed subscheme, as a system. -/
def directImageIso : (idealEquations (k := k) I).directImage F R ⋙ toSystem (affineStack k B) F R ≅
    toSystem _ F R ⋙ Weil.chartImage F (isSmooth_idealPoint I) R :=
  NatIso.ofComponents (fun M ↦ Weil.chartImageIso (hx := isSmooth_idealPoint I) (K := M)
      (L := ((idealEquations I).directImage F R).obj M)
      (e := fun p m ↦ M.obj.mapIso (fibreChartIso I p m).op)
      (fun f _ _ h ↦ (M.obj.map_comp _ _).symm.trans ((congrArg (fun g ↦ M.obj.map g.op)
        (fibreChartIso_hom_comp I f h)).trans (M.obj.map_comp _ _)))
      fun p m ↦ (M.obj.map_comp _ _).symm.trans ((congrArg (fun g ↦ M.obj.map g.op)
        (fibreChartIso_hom_comp_conj I p m)).trans (M.obj.map_comp _ _)))
    fun φ ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (NatTrans.ext (funext fun m ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨p⟩ ↦
        (φ.hom.naturality (fibreChartIso I p m.unop).hom.op).symm)))))

end RefinedNotions

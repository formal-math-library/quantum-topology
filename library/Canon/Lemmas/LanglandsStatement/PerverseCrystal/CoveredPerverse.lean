import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CoveredCrystals
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleFibres
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtalePerverse
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.ResolvedPoint

/-!
# Perverse crystals on a prestack with an étale cover

Let `Y` have an étale cover by a point that is étale over an affine space of dimension `n`.  A
coconnective crystal on `Y` is perverse if its values at the smooth charts of dimension `n` have no
homology below degree `-n`.

## Main results

* `LanglandsStatement.exists_chart_of_isEtaleCover`: a smooth chart of dimension `n`.
* `LanglandsStatement.isPerverse_of_isEtaleCover`.
-/

universe u

open CategoryTheory Simplicial SSet

namespace LanglandsStatement

open DerivedGeometry ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {n : ℕ}
  {a : Y.obj} {f : MvPolynomial (Fin n) k →ₐ[k] Y.p.obj a} (hf : f.Etale) (ha : Y.IsEtaleCover a)

include hf ha

/-- The cover lies under a dg point over a resolution of its algebra. -/
theorem exists_dgPoint_of_isEtaleCover : ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (w : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (g : MvPolynomial (Fin n) k →ₐ[k] R.1.zeroHomology) (_ : Y.p.obj a ≃ₐ[k] R.1.zeroHomology),
    (Prestack.dgPoints.algebra Y.deRham).app _ w = algebraVertex R ∧
      (∀ q ≠ 0, Subsingleton (R.1.homologyModule q)) ∧ IsReduced R.1.zeroHomology ∧ g.Etale ∧
        Nonempty (a ≅ classicalPointAt w) ∧ HasFiniteRationalFibres Y (deRhamPointObject Y w) := by
  have : Algebra.Smooth k (Y.p.obj a) := by
    let := f.toRingHom.toAlgebra
    have : IsScalarTower k (MvPolynomial (Fin n) k) (Y.p.obj a) :=
      .of_algebraMap_eq' f.comp_algebraMap.symm
    have : Algebra.Etale (MvPolynomial (Fin n) k) (Y.p.obj a) := hf
    have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
    exact .comp k (MvPolynomial (Fin n) k) _
  have : IsReduced (Y.p.obj a) := Algebra.Smooth.isReduced_of_field k
  obtain ⟨R, w, i, j, hw, hR⟩ := exists_dgPoint_of_isReduced a
  exact ⟨R, w, j.toAlgHom.comp f, j, hw, hR, isReduced_of_injective j.symm j.symm.injective,
    RingHom.Etale.respectsIso.1 _ j.toRingEquiv hf, ⟨i⟩,
    (hasFiniteRationalFibres_of_isEtaleCover ha).of_epi (b := classicalPointAt w) i.hom⟩

variable [IsAlgClosed k]

/-- **Smooth charts of dimension `n`** on a prestack with an étale cover of this dimension. -/
theorem exists_chart_of_isEtaleCover [Nontrivial (Y.p.obj a)] :
    ∃ y, IsSmoothQuasiFiniteChart Y n y := by
  obtain ⟨R, w, g, j, hw, hR, -, hg, -, hfin⟩ := exists_dgPoint_of_isEtaleCover hf ha
  have : Nontrivial R.1.zeroHomology := j.injective.nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R.1.zeroHomology) := inferInstance
  obtain ⟨-, -, -, -, y, -, -, -, -, hy⟩ :=
    exists_isSmoothQuasiFiniteChart hw hR hg hfin p.asIdeal
  exact ⟨y, hy⟩

/-- **Coconnective crystals without homology below degree `-n` at the charts are perverse** on a
prestack with an étale cover of dimension `n`. -/
theorem isPerverse_of_isEtaleCover {F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ perverseCoconnective Y)
    (h : ∀ y, IsSmoothQuasiFiniteChart Y n y → ∀ m < -(n : ℤ), ValueVanishes Y F y m) :
    IsPerverse Y F := by
  obtain ⟨R, w, g, -, hw, hR, _, hg, i, hfin⟩ := exists_dgPoint_of_isEtaleCover hf ha
  exact isPerverse_of_etale hw hR hg hfin hF fun M => subsingleton_hom_of_cover hf hR hw i
    ha.coversReduced
    fun m hm => valueVanishes_of_charts hw hR hg hfin fun y hy => h y hy m hm

end LanglandsStatement

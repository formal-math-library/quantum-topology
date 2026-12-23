/-
Sheaves of odd cochains of double covers.
-/
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddDirectImage

/-!
# Sheaves of odd cochains

The cochains of a double cover which change their sign under the exchange of the sheets form a
complex of flasque sheaves.  Its direct images are computed by the cochains of the cover as a space
over the other base.

## Main results

* `FurtherTheory.LagrangianFloer.isFlasque_oddCochains`.
* `FurtherTheory.LagrangianFloer.quasiIso_oddCochainsMap`.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (sheafify valueAt)

variable (k : Type) [Field k] {X Y : TopCat.{0}}

variable {k} in
/-- **The sheaves of odd cochains of a double cover are flasque.** -/
theorem isFlasque_oddCochains [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V) {r : Over Y}
    {σ : r ⟶ r} (hr : IsCover r σ) (n : ℤ) : ((oddCochainSheaf k r σ).X n).IsFlasque := by
  have hacyclic := ClassicalLanglands.isAcyclicClass_isFlasque (k := k) (X := Y)
  refine hacyclic.of_iso
    ((HomologicalComplex.eval _ _ n).mapIso (sheafifyOddCochainIso k r σ)) ?_
  rcases lt_or_ge n 0 with hn | hn
  · exact hacyclic.of_isZero ((sheafify k Y).map_isZero (isZero_oddCochainPresheaf_X k r σ hn))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    choose L hL using hr.exists_lift (n := n)
    have := isIso_restrictToLifts (k := k) hL hr
    exact hacyclic.of_iso ((sheafify k Y).mapIso (asIso (restrictToLifts k σ hL))).symm
      (FarTopology.CochainSheaf.isFlasque_cochainSheaf hY n)

/-- Composites of maps which a functor carries to quasi-isomorphisms. -/
theorem quasiIso_map_comp {C D : Type*} [Category C] [Category D] [Abelian D]
    (F : C ⥤ CochainComplex D ℤ) {A B B' : C} (f : A ⟶ B) (g : B ⟶ B') (hf : QuasiIso (F.map f))
    (hg : QuasiIso (F.map g)) : QuasiIso (F.map (f ≫ g)) := by
  rw [F.map_comp]
  exact quasiIso_comp _ _

/-- The values of a direct image are the values over the inverse image. -/
theorem quasiIso_valueAt_pushforward_iff (G : Y ⟶ X) (W : Opens X)
    {P Q : CochainComplex (Y.Presheaf (ModuleCat.{0} k)) ℤ} (f : P ⟶ Q) :
    QuasiIso (((valueAt k W).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex _).map f)) ↔
      QuasiIso (((valueAt k ((Opens.map G).obj W)).mapHomologicalComplex _).map f) :=
  Iff.rfl

/-- **The direct image of the sheaves of odd cochains of a double cover** is quasi-isomorphic to the
sheaves of odd cochains over the other base, if the cover is an inverse image from there. -/
theorem quasiIso_oddCochainsMap [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V) (G : Y ⟶ X)
    {q : Over X} {τ : q ⟶ q} (hq : IsCover q τ) {r : Over Y} {σ : r ⟶ r} (hr : IsCover r σ)
    (m : (Over.map G).obj r ⟶ q) (w : (Over.map G).map σ ≫ m = m ≫ τ) :
    QuasiIso (oddCochainsMap k G (𝟙 ((Over.map G).obj r)) (τ := (Over.map G).map σ) (σ := σ)
      (by rw [Category.comp_id, Category.id_comp])) := by
  have w' : (Over.map G).map σ ≫ 𝟙 ((Over.map G).obj r) =
      𝟙 ((Over.map G).obj r) ≫ (Over.map G).map σ := by rw [Category.comp_id, Category.id_comp]
  refine (quasiIso_iff_comp_left (sheafifyOddCochainIso k _ _).hom _).1
    (quasiIso_of_sections _ fun x V hx => ?_)
  obtain ⟨W, hW, hxW, s, hs⟩ := exists_sheet G hq hr m w x V hx
  refine ⟨W, hW, hxW, ?_⟩
  have := hY ((Opens.map G).obj W)
  have := quasiIso_oddUnit (k := k) hr ((Opens.map G).obj W) s hs
  have hu : QuasiIso (((valueAt k ((Opens.map G).obj W)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (oddUnit k r σ ≫
        ((TopCat.Sheaf.forget (ModuleCat.{0} k) Y).mapHomologicalComplex _).map
          (sheafifyOddCochainIso k r σ).hom)) :=
    quasiIso_map_comp _ _ _ this inferInstance
  have hu' := (quasiIso_valueAt_pushforward_iff k G W _).2 hu
  rw [homEquiv_oddCochainsMap k G w']
  exact quasiIso_map_comp _ _ _ inferInstance hu'

end FurtherTheory.LagrangianFloer

end

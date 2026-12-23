import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartPoints
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.SystemStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions

/-!
# The weights of direct images from a chart

Let a chart of a quotient stack be a closed subscheme of the spectrum of `B`. The direct image on
the spectrum of `B` of a Weil sheaf on the stack has the stalks of the sheaf at the points of the
chart, with the same Frobenius automorphisms, and no stalks elsewhere. So it has the weights of the
sheaf.

## Main results

* `WebsterWilliamson.hasPointwiseWeights_chartImage`: the weights of the direct image.
-/

open CategoryTheory Limits Functor Opposite
open CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale GrothendieckTopology.Point Weil RefinedNotions

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

section

variable (σ : F ≃ₐ[k] F)

theorem chartFibreConj_naturality {p q : LisseEtale (affineStack k B) F} (f : p ⟶ q) :
    (conj σ).map ((chartFibre F hx).map f) ≫ chartFibreConj F hx σ q =
      chartFibreConj F hx σ p ≫ (chartFibre F hx).map ((conj σ).map f) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

instance (q : LisseEtale (affineStack k B) F) : IsIso (chartFibreConj F hx σ q) :=
  inferInstanceAs (IsIso (𝟙 ((conj σ).obj ((chartFibre F hx).obj q))))

end

variable [IsAlgClosure k F] {P : GeometricPoint (affineStack k B) F}
  (hP : ¬P.scheme.ideal I ≤ P.prime.asIdeal)

include hP

/-- A point outside a closed subscheme has neighbourhoods outside the subscheme. -/
theorem exists_fiber_ideal_eq_top {X : LisseEtale (affineStack k B) F} (x : P.toPoint.fiber.obj X) :
    ∃ (Y : LisseEtale (affineStack k B) F) (f : Y ⟶ X) (y : P.toPoint.fiber.obj Y),
      P.toPoint.fiber.map f y = x ∧ Y.ideal I = ⊤ := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨W, f, rfl⟩ := fiberMk_jointly_surjective x
  obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
  let d := W.hom.1.algHom c
  have hd : W.left.value d ≠ 0 := fun h ↦ hcP ((DFunLike.congr_fun W.hom.2.2 c).symm.trans h)
  obtain ⟨Q, a, ha⟩ := W.left.exists_isUnit hd
  let W' : Over P := Over.mk (a ≫ W.hom)
  let a' : W' ⟶ W := Over.homMk a
  refine ⟨Q.scheme, a.1 ≫ f, fiberMk (U := W') (𝟙 Q.scheme), ?_, Ideal.eq_top_of_isUnit_mem _
    ((map_ideal I (a.1 ≫ W.hom.1)).le (Ideal.mem_map_of_mem (a.1 ≫ W.hom.1).algHom hc)) ha⟩
  refine (fiber_map_fiberMk _ _ _).trans ((congrArg fiberMk (Category.id_comp (a.1 ≫ f))).trans ?_)
  exact fiberMk_map_comp (p := Over.forget P ⋙ GeometricPoint.forget) a' f

/-- The direct images have no stalks outside the chart. -/
theorem isZero_sheafFiber_sheafChartImage {R : Type} [CommRing R]
    (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :
    IsZero (P.toPoint.sheafFiber.obj ((sheafChartImage F hx R).obj K)) := by
  let L := (sheafChartImage F hx R).obj K
  let M : ModuleCat R := P.toPoint.sheafFiber.obj L
  have h (a : M) : a = 0 := by
    obtain ⟨X, x, z, rfl⟩ := P.toPoint.toPresheafFiber_jointly_surjective (P := L.obj) a
    obtain ⟨Y, f, y, rfl, hY⟩ := exists_fiber_ideal_eq_top hP x
    have : Subsingleton ((chartFibre F hx).obj Y).ring := Ideal.Quotient.subsingleton_iff.2 hY
    have h : IsZero (L.obj.obj (op Y)) :=
      (Sheaf.isTerminalOfBotCover K _ bot_mem_lisseEtaleTopology).isZero
    have := ModuleCat.subsingleton_of_isZero h
    refine (P.toPoint.toPresheafFiber_w_apply f y L.obj z).symm.trans ?_
    exact (congrArg _ (Subsingleton.elim _ 0)).trans
      (map_zero (P.toPoint.toPresheafFiber Y y L.obj).hom)
  have : Subsingleton M := ⟨fun a b ↦ (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton M

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

section

variable [Algebra.IsAlgebraic k F] {P : (lisseEtaleTopology (affineStack k B) F).Point}
  {Q : (lisseEtaleTopology S F).Point} {ε : P.fiber ⟶ chartFibre F hx ⋙ Q.fiber}

theorem exists_systemStalk_chartImage_iso_of_initial (hε : (mapElements ε).Initial) {n : ℕ}
    (f : frobeniusPoint^[n] P ≅ P) (R : Type) [CommRing R] :
    ∃ g : frobeniusPoint^[n] Q ≅ Q, ∀ V : WeilSystem S F R,
      Nonempty ((systemStalk f).obj ((chartImage F hx R).obj V) ≅ (systemStalk g).obj V) :=
  exists_systemStalk_mapSystem_iso hε (chartFibreConj F hx _) (chartFibreConj_naturality hx _)
    (fun K q ↦ chartImageConj_hom_app F hx R _ K q) f

end

variable [IsAlgClosure k F]

/-- The stalks of the direct images at the points of the chart. -/
theorem exists_systemStalk_chartImage_iso {P : GeometricPoint (affineStack k B) F}
    (hP : P.scheme.ideal I ≤ P.prime.asIdeal) {n : ℕ}
    (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) (R : Type) [CommRing R] :
    ∃ g : frobeniusPoint^[n] (chartPoint hx P hP).toPoint ≅ (chartPoint hx P hP).toPoint,
      ∀ V : WeilSystem S F R,
        Nonempty ((systemStalk f).obj ((chartImage F hx R).obj V) ≅ (systemStalk g).obj V) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have := initial_chartNeighbourhood hx hP
  obtain ⟨ε, hε⟩ := exists_toPoint_fiber_map (u := chartFibre F hx) (chartNeighbourhood hx hP)
    (fun _ ↦ Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  exact exists_systemStalk_chartImage_iso_of_initial hx hε f R

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {A : Set ℤ} {V : WeilSystem S F O}

/-- The stalks of the direct image of a Weil sheaf have the weights of those of the sheaf. -/
theorem hasStalkWeights_chartImage (h : HasStalkWeights V A) :
    HasStalkWeights ((chartImage F hx O).obj V) A := fun P n f hn α hα ↦ by
  by_cases hP : P.scheme.ideal I ≤ P.prime.asIdeal
  · obtain ⟨g, hg⟩ := exists_systemStalk_chartImage_iso hx hP f O
    obtain ⟨e⟩ := hg V
    exact h _ n g hn α (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).1 hα)
  · exact absurd hα (not_withEigenvalue_frobeniusStalk f fun m ↦
      isZero_sheafFiber_sheafChartImage hx hP _)

/-- The direct image of a Weil sheaf has the pointwise weights of the sheaf. -/
theorem hasPointwiseWeights_chartImage (h : HasPointwiseWeights V A) :
    HasPointwiseWeights ((chartImage F hx O).obj V) A :=
  h.map (chartImage F hx O) (hasStalkWeights_chartImage hx)

end WebsterWilliamson

import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.CoordinateSheets
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# An étale coordinate gives a chart sheet

Let the functor of points `F` be corepresented by an algebra `R` of finite type that is formally
étale over the polynomial ring in its coordinate `t`.  Then `R` with the coordinate `t` and its
universal point is a chart sheet: as the nilradical of an algebra of finite type is nilpotent,
a map out of `R` is given by a point over the reduced algebra and a lift of the coordinate.

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.isChartSheet_of_formallyEtale`
* `DerivedGeometry.DeRhamLine.LinePoint.exists_isChartSheet_of_formallyEtale`
-/

noncomputable section

open CategoryTheory Polynomial
open LanglandsStatement.FormalLine (SheetsOf IsChartSheet)

universe u

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [Field k]

/-- The nilradical of an algebra of finite type is nilpotent. -/
theorem isNilpotent_nilradical_of_finiteType (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsNilpotent (nilradical A) :=
  have := Algebra.FiniteType.isNoetherianRing k A
  IsNoetherianRing.isNilpotent_nilradical A

/-- **The universal point of an étale coordinate is a chart sheet.** -/
theorem isChartSheet_of_formallyEtale {F : CommAlgCat.{u} k ⥤ Type u}
    {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
    (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
      c S (F.map f p) = f.hom (c R p))
    {R : CommAlgCat.{u} k} [Algebra k[X] R] [IsScalarTower k k[X] R]
    [Algebra.FormallyEtale k[X] R] [Algebra.FiniteType k R] (u₀ : F.obj R)
    (hu : ∀ S : CommAlgCat.{u} k, Function.Bijective fun f : R ⟶ S => F.map f u₀)
    (hc : c R u₀ = algebraMap k[X] R X) :
    IsChartSheet (J := coordinateSheets hmap)
      (AsSmall.up.obj ⟨⟨⟨R, algebraMap k[X] R X⟩, inferInstanceAs (Algebra.FiniteType k R)⟩,
        ⟨F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R))) u₀,
          (hmap _ _).trans (congrArg (CommAlgCat.ofHom
            (Ideal.Quotient.mkₐ k (nilradical R))).hom hc)⟩⟩)
      finitePoints_thickening_mem := by
  let mk : R ⟶ (CommAlgCat.nilradicalReduction k).obj R :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R))
  let τ : LinePoint k := ⟨R, algebraMap k[X] R X⟩
  refine ⟨fun {w} f g h => ?_, fun z m => ?_⟩
  · refine LanglandsStatement.FormalLine.sheets_hom_ext (LinePoint.hom_ext ?_)
    let B := (AsSmall.down.obj w).1.obj.alg
    have : Algebra.FiniteType k B := (AsSmall.down.obj w).1.property
    let f' : R →ₐ[k] B := ((LanglandsStatement.FormalLine.sheetsIncl _).map f).toAlgHom
    let g' : R →ₐ[k] B := ((LanglandsStatement.FormalLine.sheetsIncl _).map g).toAlgHom
    have hred : (Ideal.Quotient.mkₐ k (nilradical B)).comp f' =
        (Ideal.Quotient.mkₐ k (nilradical B)).comp g' := by
      refine congrArg CommAlgCat.Hom.hom ((hu _).1
        (a₁ := CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k (nilradical B)).comp f'))
        (a₂ := CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k (nilradical B)).comp g')) ?_)
      have e : ∀ φ : R →ₐ[k] B,
          F.map (CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k (nilradical B)).comp φ)) u₀ =
            F.map ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom φ))
              (F.map mk u₀) := fun φ => by
        rw [← Functor.map_comp_apply]
        rfl
      refine (e f').trans (Eq.trans ?_ (e g').symm)
      exact (congrArg Subtype.val (AsSmall.down.map f).2).trans
        (congrArg Subtype.val (AsSmall.down.map g).2).symm
    have hX : f' (algebraMap k[X] R X) = g' (algebraMap k[X] R X) :=
      (congrArg f' (coord_alg τ)).symm.trans (h.trans (congrArg g' (coord_alg τ)))
    let := (f'.comp (IsScalarTower.toAlgHom k k[X] R)).toRingHom.toAlgebra
    have hg : ∀ p, g' (algebraMap k[X] R p) = f' (algebraMap k[X] R p) :=
      fun p => (DFunLike.congr_fun (Polynomial.algHom_ext (f := f'.comp
        (IsScalarTower.toAlgHom k k[X] R)) (g := g'.comp (IsScalarTower.toAlgHom k k[X] R)) hX)
        p).symm
    let g₁ : R →ₐ[k[X]] B := { f' with commutes' := fun _ => rfl }
    let g₂ : R →ₐ[k[X]] B := { g' with commutes' := hg }
    have e : g₁ = g₂ := Algebra.FormallyUnramified.ext (nilradical B)
      (isNilpotent_nilradical_of_finiteType (k := k) B) fun x => DFunLike.congr_fun hred x
    exact AlgHom.ext fun x => DFunLike.congr_fun e x
  · let y := (AsSmall.down.obj
      (LanglandsStatement.FormalLine.thickPoint finitePoints_thickening_mem z m))
    let B := y.1.obj.alg
    have : Algebra.FiniteType k B := y.1.property
    let := (Polynomial.aeval (R := k) (y.1.obj.pt : B)).toRingHom.toAlgebra
    have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun a =>
      (AlgHom.commutes (Polynomial.aeval (R := k) (y.1.obj.pt : B)) a).symm
    obtain ⟨g₀, hg₀⟩ := (hu ((CommAlgCat.nilradicalReduction k).obj y.1.obj.alg)).2 y.2.1
    have hX : g₀.hom (algebraMap k[X] R X) = Ideal.Quotient.mk (nilradical B) y.1.obj.pt :=
      ((congrArg g₀.hom hc).symm.trans (hmap g₀ u₀).symm).trans
        ((congrArg (c _) hg₀).trans y.2.2)
    let g₁ : R →ₐ[k[X]] B ⧸ nilradical B :=
      { g₀.hom with
        commutes' := fun p => DFunLike.congr_fun (Polynomial.algHom_ext
          (f := g₀.hom.comp (IsScalarTower.toAlgHom k k[X] R))
          (g := (Ideal.Quotient.mkₐ k (nilradical B)).comp (Polynomial.aeval y.1.obj.pt))
          (hX.trans (congrArg (Ideal.Quotient.mk (nilradical B))
            (Polynomial.aeval_X (R := k) (y.1.obj.pt : B)).symm))) p }
    let l : R →ₐ[k[X]] B :=
      Algebra.FormallySmooth.lift (nilradical B)
        (isNilpotent_nilradical_of_finiteType (k := k) B) g₁
    have hl : l (algebraMap k[X] R X) = y.1.obj.pt :=
      (l.commutes X).trans (Polynomial.aeval_X (R := k) (y.1.obj.pt : B))
    let f : τ ⟶ y.1.obj := ⟨l.restrictScalars k, by
      rw [coord_alg, coord_alg]
      exact ⟨1, by simp [pow_one, τ, hl]⟩⟩
    refine ⟨LanglandsStatement.FormalLine.sheetHom f (Subtype.ext ?_),
      (congrArg f.toAlgHom (coord_alg τ)).trans (hl.trans (coord_alg _).symm)⟩
    refine ((Functor.map_comp_apply F mk _ u₀).symm.trans ?_).trans hg₀
    refine congrArg (fun φ => F.map φ u₀) (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    exact Algebra.FormallySmooth.mk_lift (nilradical B) _ g₁ x

/-- **An étale coordinate gives a chart sheet.** -/
theorem exists_isChartSheet_of_formallyEtale {F : CommAlgCat.{u} k ⥤ Type u}
    {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
    (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
      c S (F.map f p) = f.hom (c R p))
    {R : CommAlgCat.{u} k} [Algebra k[X] R] [IsScalarTower k k[X] R]
    [Algebra.FormallyEtale k[X] R] [Algebra.FiniteType k R] (u₀ : F.obj R)
    (hu : ∀ S : CommAlgCat.{u} k, Function.Bijective fun f : R ⟶ S => F.map f u₀)
    (hc : c R u₀ = algebraMap k[X] R X) :
    ∃ t : SheetsOf (coordinateSheets hmap), IsChartSheet t finitePoints_thickening_mem :=
  ⟨_, isChartSheet_of_formallyEtale hmap u₀ hu hc⟩

end DerivedGeometry.DeRhamLine.LinePoint

end

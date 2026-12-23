import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.OfAlgebra
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PicardFamily
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.LineFunctor
import Canon.Lemmas.LanglandsStatement.Hecke.TorsorModelMap
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors
import Canon.Lemmas.SatakeTheory.Tori.IdentityLift

/-!
# Torsors of the multiplicative group are line bundles

A locally trivial torsor of the multiplicative group over an algebra has a line on the spectrum of
the algebra.  So the prestack of these torsors is equivalent to that of line bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main definitions

* `LanglandsSpectral.RankOne.torsorLines`: the lines of torsors.

## Main results

* `LanglandsSpectral.RankOne.reachesPoints_torsorLines`: every line bundle is one; the functor is
  fully faithful.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.LineBundleTensor
open DerivedGeometry LanglandsTheory.BunPicard
open ClassicalLanglands hiding associatedBundle baseMap
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k]

variable (k) in
/-- Spectra of algebras. -/
def specAlgebra : CommAlgCat.{u} k ⥤ (Over (Spec (CommRingCat.of k)))ᵒᵖ :=
  (algSpec (CommRingCat.of k)).rightOp

/-- A locally trivial torsor of the multiplicative group as a torsor on a scheme. -/
def torsorScheme (T : LocallyTrivialTorsor k (LaurentPolynomial k)) :
    SchemeTorsor (multiplicativeGroup k) ((specAlgebra k).obj T.base).unop :=
  have : Algebra.FinitePresentation k (LaurentPolynomial k) := .of_finiteType.1
    (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ)))
  have : Algebra.FinitePresentation T.base T.torsor.A := T.torsor.isTorsor.finitePresentation
  SchemeTorsor.ofAlgebra T.torsor.isAlgebraCoaction T.torsor.isTorsor

/-- A map of torsors as a map of torsors on schemes. -/
theorem exists_mapOver_torsorScheme {S T : LocallyTrivialTorsor k (LaurentPolynomial k)}
    (m : S ⟶ T) : ∃ e : MapOver ((specAlgebra k).map m.base).unop (torsorScheme T) (torsorScheme S),
      e.hom = algHomEquivSpec m.map.toAlgHom := by
  have : Algebra.FinitePresentation k (LaurentPolynomial k) := .of_finiteType.1
    (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ)))
  have : Algebra.FinitePresentation T.base T.torsor.A := T.torsor.isTorsor.finitePresentation
  have : Algebra.FinitePresentation S.base S.torsor.A := S.torsor.isTorsor.finitePresentation
  obtain ⟨e, he⟩ := (isModel_ofAlgebra S.torsor.isAlgebraCoaction
    S.torsor.isTorsor).exists_mapOver_of_algHom (isModel_ofAlgebra T.torsor.isAlgebraCoaction
      T.torsor.isTorsor) (j := m.base.hom) m.map.toAlgHom m.map.map_algebraMap m.map.isEquivariant
  exact ⟨e, he.trans ((Category.id_comp _).trans (Category.comp_id _))⟩

/-- A map of torsors as a map of torsors on schemes. -/
def torsorSchemeMap {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : S ⟶ T) :
    MapOver ((specAlgebra k).map m.base).unop (torsorScheme T) (torsorScheme S) :=
  (exists_mapOver_torsorScheme m).choose

/-- Its map of total spaces. -/
theorem torsorSchemeMap_hom {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : S ⟶ T) :
    (torsorSchemeMap m).hom = algHomEquivSpec m.map.toAlgHom :=
  (exists_mapOver_torsorScheme m).choose_spec

/-- The maps of total spaces compose. -/
theorem torsorSchemeMap_comp_hom {R S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : R ⟶ S)
    (n : S ⟶ T) :
    (torsorSchemeMap (m ≫ n)).hom = (torsorSchemeMap n).hom ≫ (torsorSchemeMap m).hom :=
  (torsorSchemeMap_hom _).trans ((algHomEquivSpec_comp _ _).trans
    (congrArg₂ (· ≫ ·) (torsorSchemeMap_hom n).symm (torsorSchemeMap_hom m).symm))

/-- The line of a torsor, on the spectrum of its algebra. -/
def torsorLine (T : LocallyTrivialTorsor k (LaurentPolynomial k)) :
    ((Over.forget (Spec (CommRingCat.of k))).obj ((specAlgebra k).obj
      ((LocallyTrivialTorsor.forget k _).obj T)).unop).Modules :=
  (torsorScheme T).characterLine

/-- The line is that of the torsor on the scheme. -/
theorem torsorLine_heq (T : LocallyTrivialTorsor k (LaurentPolynomial k)) :
    HEq (torsorLine T) (torsorScheme T).characterLine :=
  HEq.rfl

/-- The map of spectra under a map of torsors. -/
theorem torsorLine_base_heq {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : S ⟶ T) :
    HEq (baseMap (F := Over.forget (Spec (CommRingCat.of k)))
      (H := specAlgebra k) ((LocallyTrivialTorsor.forget k _).map m))
      ((specAlgebra k).map m.base).unop.left :=
  HEq.rfl

/-- The scheme under a torsor. -/
theorem torsorLine_scheme_eq (T : LocallyTrivialTorsor k (LaurentPolynomial k)) :
    (Over.forget (Spec (CommRingCat.of k))).obj ((specAlgebra k).obj
      ((LocallyTrivialTorsor.forget k _).obj T)).unop = ((specAlgebra k).obj T.base).unop.left :=
  rfl

/-- The comparison of lines along a map of torsors. -/
def torsorLineIso (S T : LocallyTrivialTorsor k (LaurentPolynomial k)) (m : S ⟶ T) :
    (Scheme.Modules.pullback (baseMap (F := Over.forget (Spec (CommRingCat.of k)))
      (H := specAlgebra k) ((LocallyTrivialTorsor.forget k _).map m))).obj
        (torsorLine S) ≅ torsorLine T :=
  lineComparisonIso (torsorSchemeMap m) (torsorLine_scheme_eq S) (torsorLine_scheme_eq T)
    (torsorLine_base_heq m) (torsorLine_heq S) (torsorLine_heq T)

/-- The maps of spectra compose. -/
theorem torsorBaseMap_comp {R S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : R ⟶ S)
    (n : S ⟶ T) : ((specAlgebra k).map n.base).unop ≫ ((specAlgebra k).map m.base).unop =
      ((specAlgebra k).map (m ≫ n).base).unop :=
  congrArg Quiver.Hom.unop ((specAlgebra k).map_comp m.base n.base).symm

/-- The comparisons of lines compose. -/
theorem torsorLineIso_comp (R S T : LocallyTrivialTorsor k (LaurentPolynomial k)) (m : R ⟶ S)
    (n : S ⟶ T) (w : baseMap (F := Over.forget (Spec (CommRingCat.of k)))
          (H := specAlgebra k) ((LocallyTrivialTorsor.forget k _).map n) ≫
        baseMap ((LocallyTrivialTorsor.forget k _).map m) =
          baseMap ((LocallyTrivialTorsor.forget k _).map (m ≫ n))) :
    (torsorLineIso R T (m ≫ n)).hom =
      (Scheme.Modules.pullbackCompCongrIso w (torsorLine R)).inv ≫
        (Scheme.Modules.pullback (baseMap ((LocallyTrivialTorsor.forget k _).map n))).map
          (torsorLineIso R S m).hom ≫ (torsorLineIso S T n).hom :=
  lineComparisonIso_comp (torsorSchemeMap n) (torsorSchemeMap m) (torsorSchemeMap (m ≫ n))
    (torsorSchemeMap_comp_hom m n) (torsorBaseMap_comp m n)
    (torsorLine_scheme_eq R) (torsorLine_scheme_eq S) (torsorLine_scheme_eq T)
    (torsorLine_base_heq n) (torsorLine_base_heq m) (torsorLine_base_heq (m ≫ n))
    (torsorLine_heq R) (torsorLine_heq S) (torsorLine_heq T) w

variable (k) in
/-- **Torsors of the multiplicative group as line bundles** on affine schemes. -/
def torsorLinesFunctor : LocallyTrivialTorsor k (LaurentPolynomial k) ⥤
    Pseudofunctor.Grothendieck (points (Over.forget (Spec (CommRingCat.of k))) (specAlgebra k)) :=
  linesFunctor (LocallyTrivialTorsor.forget k _) torsorLine
    (fun T => (torsorScheme T).isInvertible_characterLine) torsorLineIso torsorLineIso_comp
    (fun _ => inferInstanceAs (IsGroupoid (Core _)))

variable (k) in
/-- **Torsors of the multiplicative group as line bundles** on affine schemes. -/
def torsorLines : (ClassicalPrestack.torsors k (LaurentPolynomial k)).toBasedCategory ⥤ᵇ
    (bundlePrestack (Over.forget (Spec (CommRingCat.of k))) (specAlgebra k)).toBasedCategory where
  toFunctor := torsorLinesFunctor k
  w := rfl

/-- The comparison of lines is adjoint to that of the associated bundles. -/
theorem torsorLineIso_hom {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : S ⟶ T) :
    (torsorLineIso S T m).hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction
        ((specAlgebra k).map m.base).unop.left).homEquiv _ _).symm
          (bundleComparison (torsorSchemeMap m) (FDComod.character k (1 : ℤ))) :=
  lineComparisonIso_hom (torsorSchemeMap m)

/-- The map of lines under a map of torsors is the comparison. -/
theorem moduleMap_torsorLines {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} (m : S ⟶ T) :
    moduleMap ((torsorLinesFunctor k).map m) = (torsorLineIso S T m).hom :=
  rfl

/-- Maps of torsors with one map of torsors on schemes are equal. -/
theorem torsorSchemeMap_injective {S T : LocallyTrivialTorsor k (LaurentPolynomial k)} {m n : S ⟶ T}
    (hb : m.base = n.base) (h : (torsorSchemeMap m).hom = (torsorSchemeMap n).hom) : m = n :=
  LocallyTrivialTorsor.Hom.ext hb (algHomEquivSpec.injective
    ((torsorSchemeMap_hom m).symm.trans (h.trans (torsorSchemeMap_hom n))))

/-- Maps of torsors over one map of algebras with one map of lines are equal. -/
theorem eq_of_torsorLineIso {S T : LocallyTrivialTorsor k (LaurentPolynomial k)}
    {f : S.base ⟶ T.base} {u v : HopfAlgebra.AffineTorsor.Hom f.hom S.torsor T.torsor}
    (h : (torsorLineIso S T ⟨f, u⟩).hom = (torsorLineIso S T ⟨f, v⟩).hom) : u = v := by
  have e : torsorSchemeMap (S := S) (T := T) ⟨f, u⟩ = torsorSchemeMap (S := S) (T := T) ⟨f, v⟩ :=
    eq_of_bundleComparison_eq (((Scheme.Modules.pullbackPushforwardAdjunction
      ((specAlgebra k).map f).unop.left).homEquiv _ _).symm.injective
        ((torsorLineIso_hom (S := S) (T := T) ⟨f, u⟩).symm.trans
          (h.trans (torsorLineIso_hom (S := S) (T := T) ⟨f, v⟩))))
  have h' := torsorSchemeMap_injective (S := S) (T := T) (m := ⟨f, u⟩) (n := ⟨f, v⟩) rfl
    (congrArg MapOver.hom e)
  injection h'

/-- Maps of torsors are determined by the maps of their lines. -/
theorem torsorLinesFunctor_map_injective {S T : LocallyTrivialTorsor k (LaurentPolynomial k)}
    {m n : S ⟶ T} (h : (torsorLinesFunctor k).map m = (torsorLinesFunctor k).map n) : m = n := by
  have hb : m.base = n.base := congrArg Pseudofunctor.Grothendieck.Hom.base h
  have hl : HEq (torsorLineIso S T m).hom (torsorLineIso S T n).hom :=
    (heq_of_eq (moduleMap_torsorLines m)).symm.trans
      ((moduleMap_heq h).trans (heq_of_eq (moduleMap_torsorLines n)))
  obtain ⟨f, u⟩ := m
  obtain ⟨g, v⟩ := n
  obtain rfl : f = g := hb
  exact congrArg (LocallyTrivialTorsor.Hom.mk f) (eq_of_torsorLineIso (eq_of_heq hl))

/-- An isomorphism from the inverse image of the line of a torsor comes from a map of torsors. -/
theorem exists_torsorLineIso_eq {S T : LocallyTrivialTorsor k (LaurentPolynomial k)}
    (f : S.base ⟶ T.base)
    (φ : (Scheme.Modules.pullback ((specAlgebra k).map f).unop.left).obj
      (torsorScheme S).characterLine ⟶ (torsorScheme T).characterLine) (hφ : IsIso φ) :
    ∃ u : HopfAlgebra.AffineTorsor.Hom f.hom S.torsor T.torsor,
      (torsorLineIso S T ⟨f, u⟩).hom = φ := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ((specAlgebra k).map f).unop.left
  have : IsIso ((adj.homEquiv (torsorScheme S).characterLine (torsorScheme T).characterLine).symm
      (adj.homEquiv (torsorScheme S).characterLine (torsorScheme T).characterLine φ)) := by
    rwa [Equiv.symm_apply_apply]
  obtain ⟨t, ht, -⟩ := existsUnique_mapOver_of_lineHom
    (adj.homEquiv (torsorScheme S).characterLine (torsorScheme T).characterLine φ)
  obtain ⟨u, hu⟩ : ∃ u : HopfAlgebra.AffineTorsor.Hom f.hom S.torsor T.torsor,
      torsorSchemeMap (S := S) (T := T) ⟨f, u⟩ = t := by
    have : Algebra.FinitePresentation k (LaurentPolynomial k) := .of_finiteType.1
      (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ)))
    have : Algebra.FinitePresentation T.base T.torsor.A := T.torsor.isTorsor.finitePresentation
    have : Algebra.FinitePresentation S.base S.torsor.A := S.torsor.isTorsor.finitePresentation
    obtain ⟨χ, h₁, h₂, h₃⟩ := (isModel_ofAlgebra S.torsor.isAlgebraCoaction
      S.torsor.isTorsor).exists_algHom_of_mapOver (isModel_ofAlgebra T.torsor.isAlgebraCoaction
        T.torsor.isTorsor) (j := f.hom) t
    refine ⟨⟨χ, h₂, h₁⟩, MapOver.ext ((torsorSchemeMap_hom _).trans (h₃.trans ?_).symm)⟩
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨u, (torsorLineIso_hom (S := S) (T := T) ⟨f, u⟩).trans ?_⟩
  rw [hu]
  exact (congrArg (adj.homEquiv _ _).symm ht).trans (Equiv.symm_apply_apply _ _)

/-- Every map of the lines of two torsors comes from a map of torsors. -/
theorem torsorLinesFunctor_map_surjective {S T : LocallyTrivialTorsor k (LaurentPolynomial k)}
    (x : (torsorLinesFunctor k).obj S ⟶ (torsorLinesFunctor k).obj T) :
    ∃ m : S ⟶ T, (torsorLinesFunctor k).map m = x := by
  obtain ⟨u, hu⟩ := exists_torsorLineIso_eq (S := S) (T := T) x.base (moduleMap x)
    (isIso_moduleMap x)
  exact ⟨⟨x.base, u⟩, hom_ext_of_moduleMap_heq rfl
    (heq_of_eq ((moduleMap_torsorLines (S := S) (T := T) ⟨x.base, u⟩).trans hu))⟩

/-- **Every line bundle on an affine scheme is the line of a locally trivial torsor.** -/
theorem exists_torsorScheme_iso [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)]
    (R : CommAlgCat.{u} k) {N : ((specAlgebra k).obj R).unop.left.Modules} (hN : N.IsInvertible) :
    ∃ (U : HopfAlgebra.AffineTorsor k (LaurentPolynomial k) R) (hU : U.IsLocallyTrivial),
      Nonempty ((torsorScheme ⟨R, U, hU⟩).characterLine ≅ N) := by
  obtain ⟨P, ⟨i⟩⟩ := exists_characterLine_iso (k := k) hN
  obtain ⟨A, _, _, _, _, ρ, hρ, e, he⟩ := exists_isModel (S := R) P
  let U : HopfAlgebra.AffineTorsor k (LaurentPolynomial k) R :=
    { A := A, coaction := ρ, isAlgebraCoaction := hρ, isTorsor := he.isTorsor }
  refine ⟨U, HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth U, ?_⟩
  have : Algebra.FinitePresentation k (LaurentPolynomial k) := .of_finiteType.1
    (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ)))
  have : Algebra.FinitePresentation R A := he.isTorsor.finitePresentation
  obtain ⟨m, -⟩ := he.exists_mapOver_of_algHom (isModel_ofAlgebra hρ he.isTorsor)
    (j := AlgHom.id k R) (AlgHom.id k A) (fun _ => rfl)
      (HopfAlgebra.AffineTorsor.Hom.id U).isEquivariant
  have := isIso_adjoint_bundleComparison m
  have h : (algHomEquivSpec (AlgHom.id k R)).left = 𝟙 _ :=
    congrArg CommaMorphism.left algHomEquivSpec_id
  exact ⟨(asIso (((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm
    (bundleComparison m (FDComod.character k (1 : ℤ))))).symm ≪≫
      (Scheme.Modules.pullbackCongr h).app _ ≪≫ (Scheme.Modules.pullbackId _).app _ ≪≫ i⟩

instance : (torsorLines k).toFunctor.Faithful :=
  ⟨fun h => torsorLinesFunctor_map_injective h⟩

instance : (torsorLines k).toFunctor.Full :=
  ⟨fun x => torsorLinesFunctor_map_surjective x⟩

/-- **Every line bundle** on an affine scheme is the line of a torsor. -/
theorem reachesPoints_torsorLines [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)] :
    ReachesPoints (torsorLines k) := fun y => by
  obtain ⟨R, ⟨⟨N, hN⟩⟩⟩ := y
  obtain ⟨U, hU, ⟨i⟩⟩ := exists_torsorScheme_iso R hN
  obtain ⟨x, hx⟩ := exists_lineArrow_id (F := Over.forget (Spec (CommRingCat.of k)))
    (H := specAlgebra k) (torsorScheme ⟨R, U, hU⟩).isInvertible_characterLine hN i
  exact ⟨(⟨R, U, hU⟩ : LocallyTrivialTorsor k (LaurentPolynomial k)), x,
    SatakeTheory.Tori.isHomLift_id_of_map_eq
      (bundlePrestack (Over.forget (Spec (CommRingCat.of k))) (specAlgebra k)) x rfl rfl hx⟩

end LanglandsSpectral.RankOne

end

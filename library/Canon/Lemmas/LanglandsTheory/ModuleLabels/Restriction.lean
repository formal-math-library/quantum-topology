import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Triples

/-!
# Spectral points over tuples with module output are local systems with tuples

A map out of the triples over tuples with module output extends from those over a subcomplex and
those of the de Rham stack of the curve, onto which all triples deform. So a spectral point over
such tuples is, up to contractible choices, a point of the prestack of local systems over the
algebras of the tuples.

## Main definitions and results

* `LanglandsTheory.ModuleLabels.restrictToCurve`: the local system of a spectral point.
* `LanglandsTheory.ModuleLabels.exists_restrictToCurve_lift`: local systems lift, relatively to any
  subcomplex.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory.SpectralFibration (Triples supportPoints)

noncomputable section

namespace LanglandsTheory.ModuleLabels

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K M : SSet.{u + 1}} {σ : K ⟶ (heckeTuples X).left}

/-- The triples of the de Rham stack among those over tuples with module output are natural in the
family of tuples. -/
theorem toTriples_natural (hσ : HasModuleOutput σ) (c : M ⟶ K) :
    toTriples (hσ.comp c) ≫ arrowTriplesMap c rfl (heckeSupport X).hom =
      arrowTriplesMap c (Category.assoc _ _ _).symm (schemeDeRham X).obj.hom ≫ toTriples hσ := by
  let m := arrowTriplesMap c (Category.assoc c σ (heckeTuples.toAlgebras X)).symm
    (schemeDeRham X).obj.hom
  let n := arrowTriplesMap (q := σ) c rfl (heckeSupport X).hom
  have hp : (toTriples (hσ.comp c) ≫ n) ≫ triplePoint σ _ = triplePoint _ _ ≫ c :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_point _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (toTriples_point (hσ.comp c)))))
  have hp' : (m ≫ toTriples hσ) ≫ triplePoint σ _ = triplePoint _ _ ≫ c :=
    (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (toTriples_point hσ)).trans
      (arrowTriplesMap_point _ _ _))
  have hn : (toTriples (hσ.comp c) ≫ n) ≫ tripleArrow σ _ =
      toTriples (hσ.comp c) ≫ tripleArrow (c ≫ σ) _ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (arrowTriplesMap_arrow _ _ _))
  have hm : toHomotopy ((m ≫ toTriples hσ) ≫ tripleArrow σ _) =
      m ▷ Δ[1] ≫ toHomotopy (toTriples hσ ≫ tripleArrow σ _) :=
    (congrArg toHomotopy (Category.assoc _ _ _)).trans (toHomotopy_comp _ _)
  refine hom_ext_of_const (hp.trans hp'.symm) ?_ ?_ ?_ ?_
  · rw [hp, hn, toTriples_operations]
    exact congrArg (fun g : _ ⟶ (heckeTuples X).left => fst _ _ ≫ g ≫ (heckeTuples X).hom ≫ fst _ _)
      (Category.assoc _ _ _).symm
  · rw [hp', hm]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toTriples_operations hσ)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_fst _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (fun g : _ ⟶ (heckeTuples X).left =>
      g ≫ (heckeTuples X).hom ≫ fst _ _) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ σ)
      (arrowTriplesMap_point _ _ _))
  · rw [hn, hm, toTriples_algebras]
    refine Eq.trans ?_ ((congrArg (m ▷ Δ[1] ≫ ·) (toTriples_algebras hσ)).symm.trans
      (Category.assoc _ _ _).symm)
    exact (congrArg toHomotopy (arrowTriplesMap_arrow _ _ _)).symm.trans (toHomotopy_comp _ _)
  · refine ((Category.assoc _ _ _).trans ((congrArg (toTriples _ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ supportPoints X)
        (arrowTriplesMap_end _ _ _)))).trans (toTriples_end _))).trans ?_
    refine Eq.trans ?_ (((congrArg (m ≫ ·) (toTriples_end hσ)).symm).trans
      (Category.assoc _ _ _).symm)
    exact ((congrArg (· ≫ curvePoints X) (arrowTriplesMap_end _ _ _)).symm.trans
      (Category.assoc _ _ _))

/-- The map out of the triples of a spectral point, on its targets, lies over the algebras. -/
theorem adjunctMap_fst_proj (f : Over.mk σ ⟶ localSystemPoints X W) :
    (mappingFibration.adjunctMap f ≫ pullback.fst _ _) ≫ W.proj =
      tripleEnd σ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X :=
  (Category.assoc _ _ _).trans ((congrArg (mappingFibration.adjunctMap f ≫ ·)
    pullback.condition).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (mappingFibration.adjunctMap_hom _)).trans (Category.assoc _ _ _))))

/-- **The local system of a spectral point over tuples with module output**: its map on the whole
de Rham stack of the curve. -/
def restrictToCurve (hσ : HasModuleOutput σ) (f : Over.mk σ ⟶ localSystemPoints X W) :
    Over.mk (σ ≫ heckeTuples.toAlgebras X) ⟶ (localSystems X W).obj :=
  mappingFibration.ofAdjunct (Over.homMk
    (toTriples hσ ≫ mappingFibration.adjunctMap f ≫ pullback.fst _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (toTriples hσ ≫ ·)
        (adjunctMap_fst_proj f)).trans ?_)
      exact toTriples_end_algebras hσ))

/-- Its map out of the triples of the de Rham stack is the restricted one. -/
theorem adjunctMap_restrictToCurve (hσ : HasModuleOutput σ)
    (f : Over.mk σ ⟶ localSystemPoints X W) :
    mappingFibration.adjunctMap (restrictToCurve hσ f) =
      toTriples hσ ≫ mappingFibration.adjunctMap f ≫ pullback.fst _ _ :=
  mappingFibration.adjunctMap_ofAdjunct _

/-- The local systems of spectral points are natural in the family of tuples. -/
theorem restrictToCurve_natural (hσ : HasModuleOutput σ) (c : M ⟶ K)
    (f : Over.mk σ ⟶ localSystemPoints X W) :
    restrictToCurve (hσ.comp c) ((Over.homMk c rfl : Over.mk (c ≫ σ) ⟶ Over.mk σ) ≫ f) =
      (Over.homMk c (Category.assoc _ _ _).symm :
        Over.mk ((c ≫ σ) ≫ heckeTuples.toAlgebras X) ⟶
          Over.mk (σ ≫ heckeTuples.toAlgebras X)) ≫ restrictToCurve hσ f := by
  refine mappingFibration.hom_ext_adjunctMap ?_
  refine (adjunctMap_restrictToCurve _ _).trans ?_
  refine Eq.trans ?_ (mappingFibration.adjunctMap_comp _ _).symm
  refine ((congrArg (fun g => toTriples (hσ.comp c) ≫ g ≫ pullback.fst _ _)
    (mappingFibration.adjunctMap_comp (Over.homMk c rfl : Over.mk (c ≫ σ) ⟶ Over.mk σ) f)).trans
      ?_).trans (congrArg (arrowTriplesMap c (Category.assoc _ _ _).symm _ ≫ ·)
        (adjunctMap_restrictToCurve hσ f).symm)
  refine (congrArg (toTriples (hσ.comp c) ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ mappingFibration.adjunctMap f ≫ pullback.fst _ _) (toTriples_natural hσ c))).trans
      (Category.assoc _ _ _)

/-- The local systems of spectral points depend on the points and their tuples alone. -/
theorem restrictToCurve_left_congr {σ' : K ⟶ (heckeTuples X).left} (e : σ = σ')
    (hσ : HasModuleOutput σ) (hσ' : HasModuleOutput σ')
    (f : Over.mk σ ⟶ localSystemPoints X W) (f' : Over.mk σ' ⟶ localSystemPoints X W)
    (h : f.left = f'.left) : (restrictToCurve hσ f).left = (restrictToCurve hσ' f').left := by
  subst e
  rw [Over.OverMorphism.ext h]

/-- A map on the triples over a subcomplex and a compatible map on those of the de Rham stack
extend, over the algebras, to all triples over tuples with module output. -/
theorem exists_extension (hσ : HasModuleOutput σ) (C : K.Subcomplex)
    (F : Triples (C.ι ≫ σ) ⟶ W.points)
    (hF : F ≫ W.proj = tripleEnd _ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X)
    (a : CurveTriples σ ⟶ W.points) (ha : a ≫ W.proj = arrowTriples.hom _ _)
    (hFa : toTriples (hσ.comp C.ι) ≫ F =
      arrowTriplesMap C.ι (Category.assoc _ _ _).symm (schemeDeRham X).obj.hom ≫ a) :
    ∃ g : Triples σ ⟶ W.points,
      g ≫ W.proj = tripleEnd _ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X ∧
      arrowTriplesMap C.ι rfl (heckeSupport X).hom ≫ g = F ∧ toTriples hσ ≫ g = a := by
  let j : Triples (C.ι ≫ σ) ⟶ Triples σ := arrowTriplesMap C.ι rfl (heckeSupport X).hom
  let i := toTriples hσ
  let N : (Triples σ).Subcomplex := Subcomplex.range j ⊔ Subcomplex.range i
  let π := tripleEnd σ (heckeSupport X).hom ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X
  have : Mono j := mono_arrowTriplesMap _ _ _
  have : Mono i := mono_of_mono_fac (toTriples_ofTriples hσ)
  have hp : j ≫ triplePoint _ _ = triplePoint _ _ ≫ C.ι := arrowTriplesMap_point _ _ _
  have hnat := toTriples_natural hσ C.ι
  obtain ⟨v, hv₁, hv₂⟩ := exists_glue j i N le_rfl F a fun d x y h => by
    have e : (triplePoint σ _).app d (i.app d y) = (triplePoint _ _).app d y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (toTriples_point hσ) d) y
    have e' : (triplePoint σ _).app d (j.app d x) = C.ι.app d ((triplePoint _ _).app d x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hp d) x
    have hy : (triplePoint (σ ≫ heckeTuples.toAlgebras X) _).app d y ∈ C.obj d :=
      (congrArg (· ∈ C.obj d) (e.symm.trans
        ((congrArg ((triplePoint _ _).app d) h.symm).trans e'))).mpr ((triplePoint _ _).app d x).2
    obtain ⟨z, hz⟩ : y ∈ (Subcomplex.range (arrowTriplesMap C.ι
        (Category.assoc C.ι σ (heckeTuples.toAlgebras X)).symm
        (schemeDeRham X).obj.hom)).obj d := mem_range_arrowTriplesMap _ C hy
    subst hz
    have hx : (toTriples (hσ.comp C.ι)).app d z = x :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j).1 inferInstance d)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hnat d) z).trans h.symm)
    rw [← hx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hFa d) z
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦπ, hΦp, hΦi⟩ := exists_deformation hσ
  have hj : j ≫ π = tripleEnd _ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (arrowTriplesMap_end _ _ _))
  obtain ⟨g, hg, hgv⟩ := exists_extension_of_vertical_contraction W.property π N Φ hΦπ hΦ₁ (by
      rw [hΦ₀]
      rintro d _ ⟨y, rfl⟩
      exact Or.inr ⟨(ofTriples σ).app d y, rfl⟩) (by
      rintro d _ ⟨⟨⟨y, hy⟩, t⟩, rfl⟩
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hy
      · refine Or.inl (mem_range_arrowTriplesMap σ C ?_)
        change (triplePoint _ _).app d (Φ.app d (j.app d x, t)) ∈ C.obj d
        have e : (triplePoint _ _).app d (Φ.app d (j.app d x, t)) =
            (triplePoint _ _).app d (j.app d x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hΦp d)
            ((j.app d x, t) : (Triples σ ⊗ Δ[1]).obj d)
        have e' : (triplePoint σ _).app d (j.app d x) = C.ι.app d ((triplePoint _ _).app d x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hp d) x
        exact (congrArg (· ∈ C.obj d) (e.trans e')).mpr ((triplePoint _ _).app d x).2
      · exact Or.inr ⟨(toTriples hσ ▷ Δ[1] ≫ Φ ≫ ofTriples σ).app d (x, t),
          ConcreteCategory.congr_hom (NatTrans.congr_app hΦi d)
            ((x, t) : (CurveTriples σ ⊗ Δ[1]).obj d)⟩) v (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
      change W.proj.app d (v.app d y) = π.app d y.1
      obtain ⟨x, hx⟩ | ⟨x, hx⟩ := y.2
      · rw [hv₁ d y x hx, ← hx]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF d) x).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hj d) x).symm
      · rw [hv₂ d y x hx, ← hx]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) x).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (toTriples_end_algebras hσ) d) x).symm)
  refine ⟨g, hg, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hgv d)
      ⟨j.app d x, Or.inl ⟨x, rfl⟩⟩).trans (hv₁ d _ x rfl)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hgv d)
      ⟨i.app d x, Or.inr ⟨x, rfl⟩⟩).trans (hv₂ d _ x rfl)

/-- **Over tuples with module output spectral points are the points of the prestack of local
systems**: a local system lifts to a spectral point, relatively to any subcomplex. -/
theorem exists_restrictToCurve_lift (hσ : HasModuleOutput σ) (C : K.Subcomplex)
    (b : Over.mk (C.ι ≫ σ) ⟶ localSystemPoints X W)
    (y : Over.mk (σ ≫ heckeTuples.toAlgebras X) ⟶ (localSystems X W).obj)
    (h : restrictToCurve (hσ.comp C.ι) b = (Over.homMk C.ι (Category.assoc _ _ _).symm :
      Over.mk ((C.ι ≫ σ) ≫ heckeTuples.toAlgebras X) ⟶
        Over.mk (σ ≫ heckeTuples.toAlgebras X)) ≫ y) :
    ∃ l : Over.mk σ ⟶ localSystemPoints X W,
      (Over.homMk C.ι rfl : Over.mk (C.ι ≫ σ) ⟶ Over.mk σ) ≫ l = b ∧
        restrictToCurve hσ l = y := by
  let F := mappingFibration.adjunctMap b ≫ pullback.fst _ _
  let a := mappingFibration.adjunctMap y
  have hFa : toTriples (hσ.comp C.ι) ≫ F =
      arrowTriplesMap C.ι (Category.assoc _ _ _).symm (schemeDeRham X).obj.hom ≫ a :=
    (adjunctMap_restrictToCurve _ b).symm.trans
      ((congrArg mappingFibration.adjunctMap h).trans (mappingFibration.adjunctMap_comp _ y))
  obtain ⟨g, hg, hgF, hga⟩ := exists_extension hσ C F (adjunctMap_fst_proj b) a
    (mappingFibration.adjunctMap_hom y) hFa
  let G : (arrowsOut (heckeSupport X)).obj (Over.mk σ) ⟶
      (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj :=
    Over.homMk (pullback.lift g (tripleEnd _ _ ≫ (heckeSupport X).hom)
      (hg.trans (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
  refine ⟨mappingFibration.ofAdjunct G, mappingFibration.hom_ext_adjunctMap ?_,
    mappingFibration.hom_ext_adjunctMap ?_⟩
  · refine (mappingFibration.adjunctMap_comp _ _).trans ((congrArg (_ ≫ ·)
      (mappingFibration.adjunctMap_ofAdjunct G)).trans (pullback.hom_ext ?_ ?_))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans hgF)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (arrowTriplesMap_end _ _ _)).trans
          (mappingFibration.adjunctMap_hom _).symm)))
  · refine (adjunctMap_restrictToCurve _ _).trans ?_
    rw [mappingFibration.adjunctMap_ofAdjunct]
    exact (congrArg (toTriples hσ ≫ ·) (pullback.lift_fst _ _ _)).trans hga

end LanglandsTheory.ModuleLabels

end

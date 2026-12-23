import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.UnderlyingNerve
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Published3.FactorizationHomology.DiskUnions

/-!
# The underlying ∞-category of a class of manifolds

The proofs about factorization homology use the coherent nerve of the simplicial category of the
manifolds of a class, and the disks among the manifolds of a class.  We compare them with the
underlying ∞-category of `FurtherTheory.GluedMfldOp` and with `Published3.diskUnions`, the disks
among the finitary manifolds.  The comparison takes place in the ∞-category of all topological
manifolds, where the disks of every class are the same.

## Main definitions

* `classIncl P`, `finitaryIncl n`: the inclusions of the ∞-categories of the manifolds of a class
  and of the finitary manifolds in that of all manifolds.
* `disksIso P`, `nerveDisksIso P`: the disks of a class, in the underlying ∞-category and in the
  coherent nerve, are the disk unions.

## Main results

* `exists_nerve_objs_iso`: the coherent nerve of the simplicial category of manifolds.
* `disksIso_hom_comp`, `nerveDisksIso_hom_comp`: the isomorphisms of disks do not change the
  manifolds and the embeddings.
* `isNerveDiskVertex_iff`: the vertices at disjoint unions of disks.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FurtherTheory FurtherTheory.GluedHomology

noncomputable section

namespace Published3.Links.UnderlyingManifolds

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- The ∞-category of all topological manifolds of dimension `n` and embeddings. -/
abbrev allManifoldCat (n : ℕ) : SSet.{u + 1} :=
  (underlying (MfldOp.proj (allManifolds.{u} n)) : SSet.{u + 1})

/-- The inclusion of the ∞-category of the manifolds of a class in that of all manifolds. -/
def classIncl : (underlying (MfldOp.proj P) : SSet.{u + 1}) ⟶ allManifoldCat.{u} n :=
  underlyingMap (MfldOp.incl allManifolds_of_mem) (MfldOp.incl_comp_proj _)

/-- The inclusion of the ∞-category of finitary manifolds in that of all manifolds. -/
def finitaryIncl (n : ℕ) :
    (underlying (FactorizationHomology.MfldOp.proj.{u} n) : SSet.{u + 1}) ⟶ allManifoldCat.{u} n :=
  underlyingMap (goodCoverIncl allManifolds_of_isFinitaryManifold) (goodCoverIncl_comp_proj _)

/-- A map between underlying ∞-categories is injective if it comes from an injective one. -/
theorem mono_underlyingMap {X V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : X ⟶ NFin.{u}} (F : X ⟶ V)
    [Mono F] (h : F ≫ q = p) : Mono (underlyingMap F h) :=
  have : Mono (underlyingMap F h ≫ (underlying q).ι) := by
    rw [underlyingMap_ι]
    infer_instance
  mono_of_mono _ (underlying q).ι

/-- A simplex of the underlying ∞-category in the image of a map over pointed finite sets is in the
image of the map between the underlying ∞-categories. -/
theorem mem_range_underlyingMap {X V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : X ⟶ NFin.{u}} {F : X ⟶ V}
    (h : F ≫ q = p) {d : SimplexCategoryᵒᵖ} {τ : (underlying q : SSet.{u}).obj d}
    (hτ : τ.1 ∈ Set.range (F.app d)) : τ ∈ Set.range ((underlyingMap F h).app d) := by
  obtain ⟨σ, hσ⟩ := hτ
  refine ⟨⟨σ, ?_⟩, Subtype.ext hσ⟩
  subst h
  exact (congrArg (fun z => q.app d z ∈ (Subcomplex.ofSimplex (NFin.pt 1)).obj d) hσ).mpr τ.2

/-- The inclusion of the manifolds of a class is injective. -/
instance mono_classIncl : Mono (classIncl P) :=
  mono_underlyingMap _ _

/-- The inclusion of the finitary manifolds is injective. -/
instance mono_finitaryIncl : Mono (finitaryIncl.{u} n) :=
  mono_underlyingMap _ _

/-- The disks among the manifolds of a class are those that are disks among all manifolds. -/
theorem disksPart_eq : disksPart P = (disksPart (allManifolds n)).preimage (classIncl P) :=
  rfl

/-- The disk unions are the finitary manifolds that are disks among all manifolds. -/
theorem diskUnions_eq : diskUnions.{u} n = (disksPart (allManifolds n)).preimage (finitaryIncl n) :=
  rfl

variable {P}

/-- A simplex of manifolds of a class comes from the ∞-category of these manifolds. -/
theorem mem_range_classIncl {d : SimplexCategoryᵒᵖ} {τ : (allManifoldCat.{u} n).obj d}
    (h : ∀ (v : ⦋0⦌ ⟶ d.unop) i,
      P.Mem ((OperadicNerve.family ((MfldOp (allManifolds n)).map v.op τ.1)).2 i)) :
    τ ∈ Set.range ((classIncl P).app d) :=
  mem_range_underlyingMap _ (MfldOp.exists_incl_eq _ τ.1 h)

/-- A simplex of finitary manifolds comes from the ∞-category of finitary manifolds. -/
theorem mem_range_finitaryIncl {d : SimplexCategoryᵒᵖ} {τ : (allManifoldCat.{u} n).obj d}
    (h : ∀ (v : ⦋0⦌ ⟶ d.unop) i, FactorizationHomology.IsFinitaryManifold n
      ((OperadicNerve.family ((MfldOp (allManifolds n)).map v.op τ.1)).2 i)) :
    τ ∈ Set.range ((finitaryIncl n).app d) :=
  mem_range_underlyingMap _ (mem_range_goodCoverIncl _ τ.1 h)

variable (P)

/-- **The disks of a class.** The disks among the manifolds of any class are the disk unions. -/
def disksIso : (disksPart P : SSet.{u + 1}) ≅ (diskUnions.{u} n : SSet.{u + 1}) :=
  preimageIso (classIncl P) (disksPart (allManifolds n)) (fun hy => mem_range_classIncl fun v i =>
      P.of_homeomorph_fin_prod (hy v i).choose_spec.some) ≪≫
    (preimageIso (finitaryIncl n) (disksPart (allManifolds n)) fun hy =>
      mem_range_finitaryIncl fun v i =>
        isFinitaryManifold_of_homeomorph_fin_prod (hy v i).choose_spec.some).symm

/-- Among all topological manifolds the isomorphism of disks is the identity. -/
theorem disksIso_hom_comp : (disksIso P).hom ≫ (diskUnions n).ι ≫ finitaryIncl n =
    (disksPart P).ι ≫ classIncl P := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 ?_)).trans
    (Subcomplex.fromPreimage_ι (disksPart (allManifolds n)) _))
  exact (Subcomplex.fromPreimage_ι (disksPart (allManifolds n)) _).symm

/-- **The disks in the coherent nerve.** The full part of the coherent nerve of the manifolds of a
class on the vertices at disjoint unions of disks is the ∞-category of disk unions. -/
def nerveDisksIso :
    ((SimplicialNerve (Mfld.Objs P)).fullSubcomplex_o Mfld.IsNerveDiskVertex : SSet.{u + 1}) ≅
      (diskUnions.{u} n : SSet.{u + 1}) :=
  Subcomplex.eqToIso (preimage_disksPart P).symm ≪≫
    preimageIso (nerveToUnderlying P) (disksPart P) (fun {d y} _ =>
      ((isIso_iff_bijective ((nerveToUnderlying P).app d)).1 inferInstance).2 y) ≪≫ disksIso P

/-- Among all topological manifolds this isomorphism is the identity. -/
theorem nerveDisksIso_hom_comp :
    (nerveDisksIso P).hom ≫ (diskUnions n).ι ≫ finitaryIncl n =
      ((SimplicialNerve (Mfld.Objs P)).fullSubcomplex_o Mfld.IsNerveDiskVertex).ι ≫
        nerveToUnderlying P ≫ classIncl P := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (disksIso_hom_comp P)))).trans ?_)
  rfl

variable {P}

/-- A vertex of the coherent nerve of the manifolds of a class is at a disjoint union of disks
exactly when it is an object of the ∞-category of disk unions, as a topological manifold. -/
theorem isNerveDiskVertex_iff (z : (SimplicialNerve (Mfld.Objs P)) _⦋0⦌) :
    Mfld.IsNerveDiskVertex z ↔ (nerveToUnderlying P ≫ classIncl P).app _ z ∈
      ((diskUnions.{u} n).image (finitaryIncl n)).obj (op ⦋0⦌) := by
  have h : Mfld.IsNerveDiskVertex z ↔ (nerveToUnderlying P).app _ z ∈ (disksPart P).obj (op ⦋0⦌) :=
    ⟨fun h => (nerveToUnderlying_mem_disksPart_iff z).2 (mem_fullSubcomplex_of_prop h),
      fun h => prop_of_mem_fullSubcomplex ((nerveToUnderlying_mem_disksPart_iff z).1 h)⟩
  refine h.trans ⟨fun hz => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := mem_range_finitaryIncl (n := n)
      (τ := (nerveToUnderlying P ≫ classIncl P).app _ z) fun v i =>
        isFinitaryManifold_of_homeomorph_fin_prod (hz v i).choose_spec.some
    exact ⟨w, (congrArg (· ∈ (disksPart (allManifolds n)).obj (op ⦋0⦌)) hw).mpr hz, hw⟩
  · rintro ⟨w, hw, e⟩
    exact (congrArg (· ∈ (disksPart (allManifolds n)).obj (op ⦋0⦌)) e).mp hw

/-- **The simplicial category of manifolds.** The coherent nerve of the simplicial category of the
manifolds glued from disks is the underlying ∞-category of the symmetric monoidal ∞-category of
finitary manifolds. A chain of embeddings corresponds to itself, as a chain of families with one
member. -/
theorem exists_nerve_objs_iso (n : ℕ) :
    ∃ e : SimplicialNerve (Mfld.Objs (gluedClass.{u} n)) ≅
        (underlying (GluedMfldOp.{u} n).2 : SSet.{u + 1}),
      ∀ {m : SimplexCategoryᵒᵖ} (c : (nerve (Mfld (gluedClass.{u} n))).obj m),
        (e.hom.app m ((CoherentNerve.ofNerve (Mfld.Objs (gluedClass.{u} n))).app m
          (c ⋙ toObjsFunctor (gluedClass n)))).1 = (MfldOp.ofNerve (gluedClass n)).app m c :=
  let e : SimplicialNerve (Mfld.Objs (gluedClass.{u} n)) ≅
      (underlying (MfldOp.proj (gluedClass.{u} n)) : SSet.{u + 1}) := asIso (nerveToUnderlying _)
  ⟨e, nerveToUnderlying_ofNerve⟩

end Published3.Links.UnderlyingManifolds

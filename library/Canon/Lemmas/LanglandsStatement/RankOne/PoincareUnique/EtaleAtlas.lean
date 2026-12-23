import Canon.Lemmas.ClassicalLanglands.Picard.AffineClasses
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingGm
import Canon.Lemmas.LanglandsSpectral.RK1.ProductFrames
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.LinesMap
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# The atlas `Y ⟶ Y × B𝔾ₘ` is an étale local surjection

Every line bundle on an affine scheme is trivial over one faithfully flat étale algebra.  So every
point of `Y × B𝔾ₘ` receives, over such an algebra, a morphism from a point of `Y` with the trivial
line bundle.

## Main definitions

* `LanglandsSpectral.RankOne.UnitPoint`: an étale atlas by a point whose automorphisms are units.
* `LanglandsSpectral.RankOne.unitPointGm`: the trivial line bundle.

## Main results

* `LanglandsSpectral.RankOne.exists_etale_mapRingHom_eq_one`: invertible modules.
* `LanglandsSpectral.RankOne.exists_etale_reach_trivialPointGm`: line bundles.
* `LanglandsSpectral.RankOne.UnitPoint.exists_reach_prodAtlas`: the atlas of a product.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral.RK1 (classifyingGm trivialPointGm gmBundle classifyingGmPoints
  nonempty_hom_of_modules prodAtlas prod_iso_hom prod_map_snd map_point_comp_frame
  autTrivialPointGmEquiv autTrivialPointGmEquiv_natural)
open LanglandsStatement.RankOne (gmPointsEquiv gmPointsEquiv_map)
open scoped CategoryTheory.Bicategory TensorProduct

noncomputable section

/-- A semilinear map of an invertible module to the ring whose image spans trivialises the base
change. -/
theorem CommRing.Pic.mapRingHom_eq_one_of_span {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : CommRing.Pic R) (m : c →ₛₗ[f] S) (hm : Submodule.span S (Set.range m) = ⊤) :
    CommRing.Pic.mapRingHom f c = 1 := by
  algebraize [f]
  let l : c →ₗ[R] S :=
    { toFun := m
      map_add' := map_add m
      map_smul' := fun r x => (map_smulₛₗ m r x).trans (Algebra.smul_def r (m x)).symm }
  have hl : Function.Surjective (l.liftBaseChange S) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hm, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp [l]⟩
  exact CommRing.Pic.mk_eq_one_iff.2 ⟨.ofBijective _ (Module.Invertible.bijective_of_surjective hl)⟩

namespace LanglandsSpectral.RankOne

section Product

variable {k : Type u} [CommRing k] {Y B : ClassicalPrestack k}
  (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- A point of a prestack that reaches all of it étale locally and whose automorphisms are the
units of the algebras. -/
structure UnitPoint where
  /-- The automorphisms of the point over an algebra are the units. -/
  equiv (R : CommAlgCat.{u} k) : {g : G₀.obj R ⟶ G₀.obj R // B.p.map g = 𝟙 _} ≃ Rˣ
  /-- The units are natural. -/
  equiv_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G₀.obj R ⟶ G₀.obj R)
    (hg : B.p.map g = 𝟙 _) (g' : G₀.obj S ⟶ G₀.obj S) (hg' : B.p.map g' = 𝟙 _)
    (h : G₀.map f ≫ g' = g ≫ G₀.map f) :
    equiv S ⟨g', hg'⟩ = Units.map f.hom.toRingHom.toMonoidHom (equiv R ⟨g, hg⟩)
  /-- Every point of the prestack receives the given point over a faithfully flat étale algebra. -/
  exists_reach (b : B.obj) : ∃ (R : (ClassicalPrestack.base k).obj) (b' : B.obj) (m : b ⟶ b'),
    Nonempty (G₀.obj R ⟶ b') ∧ (B.p.map m).hom.toRingHom.Etale ∧
      (B.p.map m).hom.toRingHom.FaithfullyFlat

/-- A point of `Y × B` whose second component receives the point of `B` receives the atlas. -/
theorem nonempty_prodAtlas_hom (x : (Y.prod B).obj) {R : (ClassicalPrestack.base k).obj}
    (g : G₀.obj R ⟶ FiberProductPoint.snd x) :
    Nonempty ((prodAtlas Y G₀).obj (FiberProductPoint.fst x) ⟶ x) := by
  let ψ := (frames G₀ B.toFinal).map g (framedProperty_obj (V := B.toFinal) G₀.w R).some
  have hx : B.p.obj (FiberProductPoint.snd x) = Y.p.obj (FiberProductPoint.fst x) :=
    FiberProductPoint.base_eq x
  let β : Y.p.obj (FiberProductPoint.fst x) ⟶ B.p.obj (FiberProductPoint.snd x) := eqToHom hx.symm
  exact ⟨show FiberProductPoint.Hom _ _ from
    { fst := 𝟙 _
      snd := G₀.map β ≫ ψ.1
      w := by
        change Y.p.map (𝟙 _) ≫ (FiberProductPoint.iso x).hom =
          eqToHom (G₀.w_obj _).symm ≫ B.p.map (_ ≫ _)
        refine ((congrArg₂ (· ≫ ·) (Y.p.map_id _) (prod_iso_hom x)).trans
          (Category.id_comp _)).trans (Eq.trans ?_
            (congrArg (eqToHom _ ≫ ·) (map_point_comp_frame G₀ β ψ)).symm)
        exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β)
          (eqToHom_trans _ _)).trans (Category.id_comp _))).symm }⟩

/-- A map of algebras conjugated by equalities stays étale and faithfully flat. -/
theorem etale_eqToHom_comp {A A' C C' : CommAlgCat.{u} k} (hA : A = A') (hC : C = C') (f : A ⟶ C)
    (he : f.hom.toRingHom.Etale) (hf : f.hom.toRingHom.FaithfullyFlat) :
    (eqToHom hA.symm ≫ f ≫ eqToHom hC).hom.toRingHom.Etale ∧
      (eqToHom hA.symm ≫ f ≫ eqToHom hC).hom.toRingHom.FaithfullyFlat := by
  subst hA hC
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨he, hf⟩

variable {G₀} in
/-- **If the point reaches `B` étale locally, the atlas reaches `Y × B` étale locally.** -/
theorem UnitPoint.exists_reach_prodAtlas (e : UnitPoint G₀) (x : (Y.prod B).obj) :
    ∃ (x' : (Y.prod B).obj) (m : x ⟶ x'),
      Nonempty ((prodAtlas Y G₀).obj (FiberProductPoint.fst x') ⟶ x') ∧
        ((Y.prod B).p.map m).hom.toRingHom.Etale ∧
          ((Y.prod B).p.map m).hom.toRingHom.FaithfullyFlat := by
  obtain ⟨R, b, n, ⟨g⟩, he, hf⟩ := e.exists_reach (FiberProductPoint.snd x)
  have hx : B.p.obj (FiberProductPoint.snd x) = (Y.prod B).p.obj x := FiberProductPoint.base_eq x
  obtain ⟨x', m, hm⟩ := (Y.prod B).exists_lift x (eqToHom hx.symm ≫ B.p.map n)
  have hx' : (Y.prod B).p.obj x' = B.p.obj b :=
    IsHomLift.codomain_eq (Y.prod B).p (eqToHom hx.symm ≫ B.p.map n) m
  have hmap : (Y.prod B).p.map m = eqToHom hx.symm ≫ B.p.map n ≫ eqToHom hx'.symm := by
    simpa using IsHomLift.fac' (Y.prod B).p (eqToHom hx.symm ≫ B.p.map n) m
  have hb' : B.p.obj (FiberProductPoint.snd x') = (Y.prod B).p.obj x' :=
    FiberProductPoint.base_eq x'
  have hsnd : B.p.map (FiberProductPoint.Hom.snd m) =
      eqToHom hx ≫ (Y.prod B).p.map m ≫ eqToHom hb'.symm := prod_map_snd m
  obtain ⟨χ, -, -⟩ := B.existsUnique_factor n (FiberProductPoint.Hom.snd m)
    (eqToHom (hx'.symm.trans hb'.symm)) (by rw [hsnd, hmap]; simp)
  refine ⟨x', m, nonempty_prodAtlas_hom G₀ x' (g ≫ χ), ?_⟩
  rw [hmap]
  exact etale_eqToHom_comp hx hx'.symm _ he hf

end Product

/-- **An invertible module is free over a faithfully flat étale algebra.** -/
theorem exists_etale_mapRingHom_eq_one {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
    (c : CommRing.Pic R) : ∃ (S : CommAlgCat.{u} k) (σ : R ⟶ S), σ.hom.toRingHom.Etale ∧
      σ.hom.toRingHom.FaithfullyFlat ∧ CommRing.Pic.mapRingHom σ.hom.toRingHom c = 1 := by
  let N : LanglandsStatement.LinePoint k :=
    ⟨R, ModuleCat.of R c, inferInstanceAs (Module.Invertible R c)⟩
  obtain ⟨x, m, he, hf⟩ := LanglandsStatement.exists_hom_classifyingToLines N
  let h : LanglandsStatement.LinePoint.Hom N _ := m
  exact ⟨_, h.base, he, hf, CommRing.Pic.mapRingHom_eq_one_of_span _ c h.map h.span_range⟩

/-- **Every line bundle receives, étale locally, a morphism from the trivial one.** -/
theorem exists_etale_reach_trivialPointGm {k : CommRingCat.{u}} (x : (classifyingGm k).obj) :
    ∃ (R : (ClassicalPrestack.base k).obj) (b : (classifyingGm k).obj) (m : x ⟶ b),
      Nonempty ((trivialPointGm k).obj R ⟶ b) ∧
        ((classifyingGm k).p.map m).hom.toRingHom.Etale ∧
          ((classifyingGm k).p.map m).hom.toRingHom.FaithfullyFlat := by
  let L : (Spec (CommRingCat.of x.base)).LineBundle := gmBundle x
  obtain ⟨S, f, he, hf, h⟩ := exists_etale_mapRingHom_eq_one (k := k) (R := x.base)
    (Scheme.LineClass.picEquiv (Scheme.LineClass.mk L.1 L.2))
  let b : (classifyingGm k).obj :=
    ⟨S, ((classifyingGmPoints k).map f.toLoc).toFunctor.obj x.fiber⟩
  let m : x ⟶ b := { base := f, fiber := 𝟙 _ }
  have h' : Scheme.LineClass.pullback (Spec.map (CommRingCat.ofHom f.hom.toRingHom))
      (Scheme.LineClass.mk L.1 L.2) = 1 :=
    Scheme.LineClass.picEquiv.injective ((Scheme.LineClass.picEquiv_pullback _ _).trans
      (h.trans (map_one _).symm))
  obtain ⟨e⟩ := Scheme.LineClass.mk_eq_one_iff.1 h'
  obtain ⟨φ⟩ : Nonempty (((trivialPointGm k).obj S).fiber ⟶ b.fiber) :=
    nonempty_hom_of_modules _ _ (Scheme.Modules.pullbackUnitIso _ ≪≫ e.symm) rfl rfl
  exact ⟨S, b, m, ⟨(Pseudofunctor.Grothendieck.fibreInclusion (classifyingGmPoints k) S).map φ⟩,
    he, hf⟩

/-- The trivial line bundle as a point of `B𝔾ₘ` with the units as automorphisms. -/
def unitPointGm (k : CommRingCat.{u}) : UnitPoint (trivialPointGm k) where
  equiv R := (autTrivialPointGmEquiv R).trans (gmPointsEquiv R)
  equiv_natural f g hg g' hg' h :=
    (congrArg (gmPointsEquiv _) (autTrivialPointGmEquiv_natural f g hg g' hg' h)).trans
      (gmPointsEquiv_map f _)
  exists_reach := exists_etale_reach_trivialPointGm

end LanglandsSpectral.RankOne

end

import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamElements

/-!
# Sections of the classifying map on de Rham prestacks

A prestack in groupoids classified over reduced algebras by a functor of sets has over the
elements of the functor at reduced algebras a functorial choice of points, so the map of de Rham
prestacks to that of the functor has a section.

## Main results

* `LanglandsTheory.FibreStages.existsUnique_hom`: morphisms of classified points;
* `LanglandsTheory.FibreStages.exists_section`: the section;
* `LanglandsTheory.FibreStages.isEquivalence_inducedFunctor`: the points over reduced algebras are
  equivalent.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsTheory.FibreStages

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {G : CommAlgCat.{u} k ⥤ Type u}
  (v : ∀ w, G.obj (W.p.obj w))
  (hv : ∀ {w w' : W.obj} (φ : w ⟶ w'), G.map (W.p.map φ) (v w) = v w')
  (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
    G.map (eqToHom e) (v w) = v w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)

include hv hiso in
/-- A morphism of algebras carrying one invariant to another comes from exactly one morphism of
points, when its target is reduced. -/
theorem existsUnique_hom {w w' : W.obj} (g : W.p.obj w ⟶ W.p.obj w') (hw' : IsReduced (W.p.obj w'))
    (hg : G.map g (v w) = v w') : ∃! φ : w ⟶ w', W.p.map φ = g := by
  obtain ⟨w₁, l, hl⟩ := W.exists_lift w g
  have h₁ : W.p.obj w₁ = W.p.obj w' := IsHomLift.codomain_eq W.p g l
  have hmap : W.p.map l ≫ eqToHom h₁ = g := by
    rw [IsHomLift.fac' W.p g l]
    simp
  have he : G.map (eqToHom h₁) (v w₁) = v w' := by
    rw [← hv l, ← Functor.map_comp_apply, hmap, hg]
  obtain ⟨χ, hχ, hχu⟩ := hiso h₁ (h₁.symm ▸ hw') he
  refine ⟨l ≫ χ, (W.p.map_comp _ _).trans ((congrArg (_ ≫ ·) hχ).trans hmap), fun φ hφ => ?_⟩
  obtain ⟨ψ, ⟨hψ, hψc⟩, -⟩ :=
    ClassicalPrestack.existsUnique_factor W l φ (eqToHom h₁) (hmap.trans hφ.symm)
  rw [← hψc, hχu ψ hψ]

variable (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : G.obj A,
    ∃ (w : W.obj) (e : W.p.obj w = A), G.map (eqToHom e) (v w) = a)

include hiso hsurj in
/-- **The classifying map is an equivalence on the points over reduced algebras.** -/
theorem isEquivalence_inducedFunctor (A : CommAlgCat.{u} k) (hA : IsReduced A) :
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (ClassicalPrestack.toFunctor v hv) A)).IsEquivalence := by
  set E := Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
    (ClassicalPrestack.toFunctor v hv) A)
  have hvert : ∀ {a a' : W.p.Fiber A} (m : a ⟶ a'),
      W.p.map m.1 = eqToHom (a.2.trans a'.2.symm) := fun {a a'} m =>
    (@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ (𝟙 A) _ m.2).trans (by simp)
  have : E.Faithful := ⟨fun {a a'} m n _ => Subtype.ext
    ((existsUnique_hom v hv hiso _ (a'.2.symm ▸ hA) (hv m.1)).unique rfl
      ((hvert n).trans (hvert m).symm))⟩
  have : E.Full := ⟨fun {a a'} η => by
    obtain ⟨φ, hφ, -⟩ := existsUnique_hom v hv hiso
      (show W.p.obj a.1 ⟶ W.p.obj a'.1 from η.1.1) (a'.2.symm ▸ hA) η.1.2
    have hη : η.1.1 = eqToHom (a.2.trans a'.2.symm) :=
      (@IsHomLift.fac' _ _ _ _ (ClassicalPrestack.ofFunctor G).p _ _ _ _ (𝟙 A) η.1 η.2).trans
        (by simp; rfl)
    exact ⟨⟨φ, IsHomLift.of_fac' W.p (𝟙 A) φ a.2 a'.2
      (hφ.trans (hη.trans (Eq.symm ((congrArg (eqToHom a.2 ≫ ·)
        (Category.id_comp (eqToHom a'.2.symm))).trans (eqToHom_trans _ _)))))⟩,
      Subtype.ext (CategoryOfElements.ext _ _ _ hφ)⟩⟩
  have : E.EssSurj := ⟨fun z => by
    obtain ⟨⟨A', x⟩, hA'⟩ := z
    obtain rfl : A' = A := hA'
    obtain ⟨w, e, he⟩ := hsurj A' hA x
    subst e
    rw [eqToHom_refl, Functor.map_id_apply] at he
    exact ⟨⟨w, rfl⟩, ⟨eqToIso (Subtype.ext (congrArg (Sigma.mk _) he))⟩⟩⟩
  exact { }

include hv hiso hsurj in
/-- The choice of points over the elements at reduced algebras. -/
theorem exists_choice :
    ∃ Φ : ((ReducedPoints.reducedAlgebras k).ι ⋙ G).Elements ⥤ W.obj,
      Φ ⋙ W.p = CategoryOfElements.π _ ⋙ (ReducedPoints.reducedAlgebras k).ι ∧
        Φ ⋙ (ClassicalPrestack.toFunctor v hv).toFunctor =
          elementsBaseMap (ReducedPoints.reducedAlgebras k).ι G := by
  let S := ((ReducedPoints.reducedAlgebras k).ι ⋙ G).Elements
  choose w e he using fun z : S => hsurj z.1.obj z.1.property z.2
  have hred : ∀ z, IsReduced (W.p.obj (w z)) := fun z => (e z).symm ▸ z.1.property
  have hg : ∀ {z z' : S} (f : z ⟶ z'),
      G.map (eqToHom (e z) ≫ f.1.hom ≫ eqToHom (e z').symm) (v (w z)) = v (w z') := by
    intro z z' f
    rw [Functor.map_comp_apply, Functor.map_comp_apply, he]
    refine (congrArg _ (show G.map f.1.hom z.2 = z'.2 from f.2)).trans ?_
    conv_lhs => rw [← he z']
    rw [← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl, Functor.map_id_apply]
  have cancel : ∀ {A B C A' B' C' : CommAlgCat.{u} k} (g : A ⟶ B) (h : B ⟶ C) (p : A' = A)
      (q : B' = B) (r : C' = C), (eqToHom p ≫ g ≫ eqToHom q.symm) ≫
        eqToHom q ≫ h ≫ eqToHom r.symm = eqToHom p ≫ (g ≫ h) ≫ eqToHom r.symm := by
    rintro A B C _ _ _ g h rfl rfl rfl
    simp
  have idc : ∀ {A B : CommAlgCat.{u} k} (p : B = A) (g : A ⟶ A), g = 𝟙 A →
      𝟙 B = eqToHom p ≫ g ≫ eqToHom p.symm := by
    rintro A B rfl g rfl
    simp
  choose φ hφ hu using fun {z z' : S} (f : z ⟶ z') =>
    existsUnique_hom v hv hiso _ (hred z') (hg f)
  have hid : ∀ z, 𝟙 (w z) = φ (𝟙 z) := fun z => hu (𝟙 z) (𝟙 (w z))
    ((W.p.map_id _).trans (idc (e z) _ rfl))
  have hcomp : ∀ {a b c : S} (f : a ⟶ b) (g : b ⟶ c), φ f ≫ φ g = φ (f ≫ g) :=
    fun {a b c} f g => hu (f ≫ g) (φ f ≫ φ g) ((W.p.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hφ f) (hφ g)).trans (cancel f.1.hom g.1.hom (e a) (e b) (e c))))
  let Φ : S ⥤ W.obj :=
    { obj := w
      map := fun f => φ f
      map_id := fun z => (hid z).symm
      map_comp := fun f g => (hcomp f g).symm }
  refine ⟨Φ, CategoryTheory.Functor.ext (fun z => e z) fun z z' f => ?_,
    CategoryTheory.Functor.ext (fun z => ?_) fun z z' f => CategoryOfElements.ext _ _ _ ?_⟩
  · exact hφ f
  · have key : ∀ (a b : G.Elements) (p : a.1 = b.1), G.map (eqToHom p) a.2 = b.2 → a = b := by
      rintro ⟨A, a⟩ ⟨B, b⟩ (rfl : A = B) h
      simp only [eqToHom_refl, Functor.map_id_apply] at h
      rw [h]
    exact key ⟨W.p.obj (w z), v (w z)⟩ ⟨z.1.obj, z.2⟩ (e z) (he z)
  · have ev : ∀ {a b : G.Elements} (p : a = b),
        (eqToHom p : a ⟶ b).val = eqToHom (congrArg Sigma.fst p) := by
      rintro a b rfl
      rfl
    refine Eq.trans ?_ (congrArg₂ (fun p q => p ≫ f.1.hom ≫ q) (ev _) (ev _)).symm
    exact hφ f

include hv hiso hsurj in
/-- **The map of de Rham prestacks to that of the classifying functor has a section.** -/
theorem exists_section :
    ∃ σ : (functorDeRham k).obj G ⟶ ClassicalPrestack.deRham W,
      σ ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.toFunctor v hv) = 𝟙 _ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_choice v hv hiso hsurj
  let sq := isPullback_fibreProduct W.pointsProjection (animatedAlgebras.reducedPiZero k)
  let sqG := isPullback_fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  let r := ReducedPoints.functorDeRhamToReduced G
  have hw : (r ≫ nerveMap Φ) ≫ W.pointsProjection =
      ((functorDeRham k).obj G).proj ≫ animatedAlgebras.reducedPiZero k := by
    refine (Category.assoc _ _ _).trans ?_
    change r ≫ nerveMap (Φ ⋙ W.p) = _
    rw [hΦ]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (ReducedPoints.isPullback_functorDeRhamToReduced G).w)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ReducedPoints.toReduced_comp k)))
  refine ⟨ObjectProperty.homMk (Over.homMk (sq.lift _ _ hw) (sq.lift_snd _ _ _)), ?_⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sqG.hom_ext ?_ ?_))
  · refine Eq.trans ?_ ((ReducedPoints.functorDeRhamToReduced_element G).trans
      (Category.id_comp _).symm)
    rw [← hΦ']
    refine Eq.trans ?_ ((congrArg (· ≫ ClassicalPrestack.pointsMap
      (ClassicalPrestack.toFunctor v hv)) (sq.lift_fst _ _ hw)).trans (Category.assoc _ _ _))
    rfl
  · exact (sq.lift_snd _ _ hw).trans (Category.id_comp _).symm

end LanglandsTheory.FibreStages

end

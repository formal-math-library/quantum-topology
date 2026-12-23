import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalSurjectionDetect
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionFunctor

/-!
# Points on animated algebras of slices of transports

A point of a slice is a point with a morphism to its image, so a point of the de Rham prestack
of the source lifts to the slice once its classical image receives a morphism.  A point of a
prestack over the points of an algebra that receives the same point as a section is joined to the
section point at its parameter by an edge over an identity of algebras.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.exists_dgPoint_lift`: lifts along a map of prestacks in groupoids;
* `LanglandsTheory.exists_edge_of_vertical`: edges over identities of algebras;
* `LanglandsTheory.exists_dgPoint_slice`: lifts to a slice;
* `LanglandsTheory.exists_edge_sectionPoint`: the edge to a section point;
* `LanglandsTheory.Hecke.exists_sliceHom_of_comp`: morphisms of slices of transports;
* `LanglandsTheory.Translations.exists_translationSection_edge`: points of the chains of steps under
  a translation chain are joined to the translation section.
-/

universe u v

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {W X V : ClassicalPrestack k}

/-- The classical point of an image is the image of the classical point. -/
theorem classicalPointAt_dgPointsMap (Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (q : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) :
    ClassicalPrestack.classicalPointAt
        ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ)).app _ q) =
      Φ.obj (ClassicalPrestack.classicalPointAt q) :=
  congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ClassicalPrestack.dgPointsMap_classicalPoints Φ) (op ⦋0⦌)) q)

/-- The algebra of an image is that of the point. -/
theorem algebra_dgPointsMap {Y Y' : Prestack k} (s : Y ⟶ Y')
    (q : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.dgPoints.algebra Y').app _ ((Prestack.dgPointsMap s).app _ q) =
      (Prestack.dgPoints.algebra Y).app _ q :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_algebra s) (op ⦋0⦌)) q

/-- **Lifts of points along a map of prestacks in groupoids**: a point over the classical point
of a point of the de Rham prestack is the classical point of one over it. -/
theorem exists_dgPoint_lift (Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (x : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) {w : W.obj}
    (hw : Φ.obj w = ClassicalPrestack.classicalPointAt x) :
    ∃ q, (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ)).app _ q = x ∧
      ClassicalPrestack.classicalPointAt q = w := by
  let v := (Prestack.dgPoints.algebra X.deRham).app _ x
  obtain ⟨q, hq, hqv⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints W).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show W.points _⦋0⦌ from nerveEquiv.symm w) v
    (ComposableArrows.ext₀ (((Φ.w_obj w).symm.trans (congrArg X.p.obj hw)).trans
      (ClassicalPrestack.obj_classicalPointAt rfl)))
  have hcp : ClassicalPrestack.classicalPointAt q = w :=
    (congrArg nerveEquiv hq).trans (Equiv.apply_symm_apply _ _)
  refine ⟨q, (Types.isPullback_iff _ _ _ _).1
    ((ClassicalPrestack.isPullback_classicalPoints X).map ((evaluation _ _).obj (op ⦋0⦌)))
    |>.2.1 _ _ ⟨?_, ?_⟩, hcp⟩
  · refine nerveEquiv.injective ?_
    exact (classicalPointAt_dgPointsMap Φ q).trans ((congrArg Φ.obj hcp).trans hw)
  · exact (algebra_dgPointsMap (ClassicalPrestack.deRhamMap Φ) q).trans hqv

/-- **Edges over identities**: an isomorphism of classical points over an identity comes from an
edge over a degenerate edge of algebras. -/
theorem exists_edge_of_vertical [CharZero k]
    {x y : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : (Prestack.dgPoints.algebra W.deRham).app _ x =
      (Prestack.dgPoints.algebra W.deRham).app _ y)
    (θ : ClassicalPrestack.classicalPointAt x ⟶ ClassicalPrestack.classicalPointAt y)
    (e : W.p.obj (ClassicalPrestack.classicalPointAt x) =
      W.p.obj (ClassicalPrestack.classicalPointAt y))
    (hθ : W.p.map θ = eqToHom e) :
    ∃ c : Edge x y, (Prestack.dgPoints.algebra W.deRham).app _ c.edge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ x) := by
  have hx : nerveEquiv.symm (ClassicalPrestack.classicalPointAt x) =
      (ClassicalPrestack.classicalPoints W).app _ x := nerveEquiv.symm_apply_apply _
  let a : Edge ((ClassicalPrestack.classicalPoints W).app _ x)
      ((ClassicalPrestack.classicalPoints W).app _ y) :=
    (nerve.edgeMk θ).ofEq hx (nerveEquiv.symm_apply_apply _)
  exact exists_edge_degenerate_snd (ClassicalPrestack.isPullback_classicalPoints W) a h
    ((ClassicalPrestack.nerveMap_app_edgeMk_of_eqToHom W.p θ e hθ).trans
      (congrArg (fun w => (nerve _).σ 0 ((nerveMap W.p).app _ w)) hx))

/-- **Lifts to a slice**: if the classical image of a point over the source is isomorphic over an
identity to a point under `v`, the point lifts to the slice under `v`, compatibly. -/
theorem exists_dgPoint_slice (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {v b : V.obj}
    (z : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) (g : v ⟶ b)
    (χ : F.obj (ClassicalPrestack.classicalPointAt z) ⟶ b)
    (e : V.p.obj (F.obj (ClassicalPrestack.classicalPointAt z)) = V.p.obj b)
    (hχ : V.p.map χ = eqToHom e) :
    ∃ (q : (Prestack.dgPoints (sliceTotal F v).deRham : SSet.{u + 1}) _⦋0⦌)
      (g' : v ⟶ F.obj (ClassicalPrestack.classicalPointAt z)),
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W
          (F.toFunctor ⋙ coyoneda.obj (op v))))).app _ q = z ∧
        ClassicalPrestack.classicalPointAt q =
          (⟨ClassicalPrestack.classicalPointAt z, g'⟩ :
            (F.toFunctor ⋙ coyoneda.obj (op v)).Elements) ∧
        g' ≫ χ = g ∧ (Prestack.dgPoints.algebra (sliceTotal F v).deRham).app _ q =
          (Prestack.dgPoints.algebra W.deRham).app _ z := by
  obtain ⟨ω, ⟨hω', hω⟩, -⟩ := V.existsUnique_factor χ
    (𝟙 (F.obj (ClassicalPrestack.classicalPointAt z))) (eqToHom e.symm) (by
      rw [hχ, eqToHom_trans, V.p.map_id, eqToHom_refl])
  have hωχ : ω ≫ χ = 𝟙 b :=
    (V.existsUnique_factor χ χ (𝟙 _) (Category.comp_id _)).unique
      ⟨by rw [V.p.map_comp, hω', hχ, eqToHom_trans, eqToHom_refl],
        by rw [← Category.assoc, hω, Category.id_comp]⟩ ⟨V.p.map_id _, Category.comp_id _⟩
  let w : (sliceTotal F v).obj :=
    (⟨ClassicalPrestack.classicalPointAt z, g ≫ ω⟩ : (F.toFunctor ⋙ coyoneda.obj (op v)).Elements)
  obtain ⟨q, hq, hw⟩ := exists_dgPoint_lift (ClassicalPrestack.elementsProj W
    (F.toFunctor ⋙ coyoneda.obj (op v))) z (w := w) rfl
  refine ⟨q, g ≫ ω, hq, hw, by rw [Category.assoc, hωχ, Category.comp_id], ?_⟩
  exact (algebra_dgPointsMap _ q).symm.trans (congrArg _ hq)

/-- **The edge to a section point**: a point that receives a point with invertible parameter,
from which a section receives morphisms, is joined to the section point at its parameter by an
edge over an identity of algebras. -/
theorem exists_edge_sectionPoint [CharZero k] {R : CommAlgCat.{u} k}
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    {G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hG : G.comp P = BasedFunctor.id _) {w : W.obj} [IsIso (ClassicalPrestack.valueAt P w)]
    (q : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌)
    (φ : w ⟶ G.obj (P.obj (ClassicalPrestack.classicalPointAt q)))
    (ψ : w ⟶ ClassicalPrestack.classicalPointAt q) :
    ∃ c : Edge q ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G)).app _
        ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap P)).app _ q)),
      (Prestack.dgPoints.algebra W.deRham).app _ c.edge =
        (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W.deRham).app _ q) := by
  let t := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G)).app _
    ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap P)).app _ q)
  have ht : ClassicalPrestack.classicalPointAt t =
      G.obj (P.obj (ClassicalPrestack.classicalPointAt q)) :=
    (classicalPointAt_dgPointsMap G _).trans (congrArg G.obj (classicalPointAt_dgPointsMap P q))
  let a := P.obj (ClassicalPrestack.classicalPointAt q)
  let e : W.p.obj (G.obj a) = W.p.obj (ClassicalPrestack.classicalPointAt q) :=
    (G.w_obj a).trans (P.w_obj _)
  have hval : ClassicalPrestack.valueAt P (G.obj a) ≫ eqToHom e =
      ClassicalPrestack.valueAt P (ClassicalPrestack.classicalPointAt q) := by
    have h : ClassicalPrestack.valueAt (G.comp P) a = _ :=
      congrArg (fun H => ClassicalPrestack.valueAt H a) hG
    rw [ClassicalPrestack.valueAt_comp] at h
    have key : ∀ {A B C : CommAlgCat.{u} k} (f : R ⟶ A) (g : R ⟶ B) (p : A = B) (p' : B = C)
        (r : A = C), f ≫ eqToHom p = g → f ≫ eqToHom r = g ≫ eqToHom p' := by
      rintro A B C f g rfl rfl r rfl
      simp
    exact key _ _ _ _ e (h.trans (Functor.map_id_apply _ _ _))
  have hmap : W.p.map φ = W.p.map ψ ≫ eqToHom e.symm := by
    have h₁ := ClassicalPrestack.valueAt_naturality P φ
    have h₂ := ClassicalPrestack.valueAt_naturality P ψ
    change ClassicalPrestack.valueAt P w ≫ W.p.map φ = _ at h₁
    change ClassicalPrestack.valueAt P w ≫ W.p.map ψ = _ at h₂
    refine (cancel_epi (ClassicalPrestack.valueAt P w)).1 ?_
    rw [← Category.assoc, h₁, h₂, ← hval, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := W.existsUnique_factor ψ φ (eqToHom e.symm) hmap.symm
  refine exists_edge_of_vertical ((algebra_dgPointsMap _ _).trans (algebra_dgPointsMap _ q)).symm
    (θ ≫ eqToHom ht.symm) (e.symm.trans (congrArg W.p.obj ht.symm)) ?_
  rw [W.p.map_comp, hθ, eqToHom_map, eqToHom_trans]

end LanglandsTheory

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) {v : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ}

/-- **Morphisms of slices of transports**: a map over the source commuting with the maps to `v`
gives one of the slice. -/
theorem exists_sliceHom_of_comp
    {w u : (sliceTotal (V := operationFibre p hlift hfac σ)
      (operationTransport p hlift hfac f) v).obj}
    (φ : w.1.1 ⟶ v.1) [Epi (p.map φ).2] (hφ : φ ≫ w.2.1 = transportHom p hlift f w.1)
    (ψ : w.1 ⟶ u.1) (hψ : φ ≫ u.2.1 = ψ.1 ≫ transportHom p hlift f u.1) :
    ∃ χ : w ⟶ u, χ.1 = ψ := by
  let T := operationTransport p hlift hfac f
  have hn := (existsUnique_transportMap p hlift hfac f ψ).choose_spec.1.2
  have h : φ ≫ (w.2 ≫ T.map ψ).1 = φ ≫ u.2.1 :=
    ((Category.assoc φ w.2.1 (T.map ψ).1).symm.trans
      ((congrArg (· ≫ (T.map ψ).1) hφ).trans hn)).trans
      hψ.symm
  have hm : p.map (w.2 ≫ T.map ψ).1 = p.map u.2.1 := by
    refine Prod.ext ((fiber_map_fst p (w.2 ≫ T.map ψ)).trans (fiber_map_fst p u.2).symm) ?_
    exact (cancel_epi (p.map φ).2).1 ((congrArg Prod.snd (p.map_comp φ _)).symm.trans
      ((congrArg (fun m => (p.map m).2) h).trans (congrArg Prod.snd (p.map_comp φ _))))
  exact ⟨CategoryOfElements.homMk w u ψ (Subtype.ext ((hfac φ (φ ≫ u.2.1) (p.map u.2.1)
    (p.map_comp _ _).symm).unique ⟨hm, h⟩ ⟨rfl, rfl⟩)), rfl⟩

end LanglandsTheory.Hecke

namespace LanglandsTheory.Translations

open AlgebraicGeometry ClassicalLanglands LanglandsStatement FactorisationOperation
open LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {p : ℕ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (v : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ)

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Points under a translation chain are joined to the translation section**: a point of the
de Rham prestack of the chains of steps whose chain receives the translation chain, compatibly
with the maps to the whole, has an edge over an identity of algebras to the section point at its
parameter. -/
theorem exists_translationSection_edge (l : Fin (p + 1) → (Λ →+ ℤ)) {c : Λ →+ ℤ}
    (hl : ∑ a, l a = c) :
    ∃ G : (ClassicalPrestack.ofFunctor (coyoneda.obj
          (op (translationPoint (k := k) (X := X) P v c).1.algebra))).toBasedCategory ⥤ᵇ
        (stepSlice p (translationPoint P v c)).toBasedCategory,
      G.comp (stepSliceParams p (translationPoint P v c)) = BasedFunctor.id _ ∧
      ∀ (q : (Prestack.dgPoints (stepSlice p (translationPoint P v c)).deRham : SSet.{u + 1}) _⦋0⦌)
        {z : (stepSlice p (translationPoint P v c)).obj}
        (_ : ClassicalPrestack.classicalPointAt q = z) (ψ : translationChain P v l ⟶ z.1),
        translationHom P v l hl ≫ z.2.1 = ψ.1 ≫ transportHom (chainBase k H X) chainBase_exists_lift
          (toOutputPart (stepsOperation p)) z.1 →
        ∃ e : Edge q ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G)).app _
            ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
              (stepSliceParams p (translationPoint P v c)))).app _ q)),
          (Prestack.dgPoints.algebra (stepSlice p (translationPoint P v c)).deRham).app _ e.edge =
            (DGAlgebra k).σ 0
              ((Prestack.dgPoints.algebra (stepSlice p (translationPoint P v c)).deRham).app _
                q) := by
  obtain ⟨⟨a, m⟩, h, hw, hc⟩ := exists_translationSection P v l hl
  obtain rfl : a = translationChain P v l := h
  obtain ⟨G, hG, hφ⟩ := exists_section_of_point (stepSliceParams p (translationPoint P v c))
    ⟨translationChain P v l, m⟩ (Iso.refl _) hw
  refine ⟨G, hG, fun q z hq ψ hψ => ?_⟩
  subst hq
  have : IsIso (ClassicalPrestack.valueAt (stepSliceParams p (translationPoint P v c))
      (⟨translationChain P v l, m⟩ : (stepSlice p (translationPoint P v c)).obj)) := by
    rw [hw]
    exact (Iso.refl R).isIso_hom
  have : Epi ((chainBase k H X).map (translationHom P v l hl)).2 := inferInstanceAs (Epi (𝟙 R))
  obtain ⟨χ, -⟩ := exists_sliceHom_of_comp (p := chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor (toOutputPart (stepsOperation p)) (v := translationPoint P v c)
    (w := ⟨translationChain P v l, m⟩) (u := ClassicalPrestack.classicalPointAt q)
    (translationHom P v l hl) ((Category.id_comp _).symm.trans hc) ψ hψ
  exact exists_edge_sectionPoint _ hG q (hφ _).choose χ

end LanglandsTheory.Translations

end

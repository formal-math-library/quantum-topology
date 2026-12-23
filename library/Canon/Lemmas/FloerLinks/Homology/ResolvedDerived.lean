/-
Left derived functors from K-projective resolutions inside a class of complexes.
-/
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Left derived functors from K-projective resolutions

Let `P` be a class of cochain complexes of an abelian category in which every complex has a
quasi-isomorphism from a K-projective one. A functor `G` on `P` that does not distinguish
homotopic maps has a left derived functor for the quasi-isomorphisms, and the counit is invertible
at the K-projective complexes of `P`. No functorial choice of resolutions is needed.

## Main results

* `FloerLinks.exists_lift_up_to_homotopy`: maps from a K-projective complex lift through
  quasi-isomorphisms up to homotopy.
* `FloerLinks.isLeftDerivedFunctor_of_isIso_at_kProjective`: a counit invertible at the
  K-projective complexes exhibits a left derived functor.
* `FloerLinks.exists_leftDerivedFunctor_of_resolutions`: such a functor exists.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Limits

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A]

section Lift

variable {R R' K : CochainComplex A ℤ} [R.IsKProjective]

attribute [local instance] HasDerivedCategory.standard in
/-- A map out of a K-projective complex lifts through a quasi-isomorphism up to homotopy. -/
theorem exists_lift_up_to_homotopy (s : R' ⟶ K) [QuasiIso s] (f : R ⟶ K) :
    ∃ g : R ⟶ R', Nonempty (Homotopy (g ≫ s) f) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hs : IsIso (DerivedCategory.Qh.map (q.map s)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s).2 inferInstance
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective R (q.obj R')).2
    (DerivedCategory.Qh.map (q.map f) ≫ CategoryTheory.inv (DerivedCategory.Qh.map (q.map s)))
  obtain ⟨g, rfl⟩ := q.map_surjective g
  refine ⟨g, ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective R (q.obj K)).1 ?_)⟩⟩
  simp [q] at hg ⊢
  simp [hg]

attribute [local instance] HasDerivedCategory.standard in
/-- Two maps out of a K-projective complex are homotopic if they are after a quasi-isomorphism. -/
theorem homotopy_of_homotopy_comp (s : R' ⟶ K) [QuasiIso s] (g g' : R ⟶ R')
    (h : Homotopy (g ≫ s) (g' ≫ s)) : Nonempty (Homotopy g g') := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hs : IsIso (DerivedCategory.Qh.map (q.map s)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s).2 inferInstance
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective R (q.obj R')).1 ?_)⟩
  rw [← cancel_mono (DerivedCategory.Qh.map (q.map s))]
  simp only [← Functor.map_comp]
  exact congrArg _ (HomotopyCategory.eq_of_homotopy _ _ h)

end Lift

variable {P : ObjectProperty (CochainComplex A ℤ)} {W : MorphismProperty P.FullSubcategory}
  {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
  {L : P.FullSubcategory ⥤ D} [L.IsLocalization W] {G : P.FullSubcategory ⥤ E}

/-- If the counit is invertible at the K-projective complexes, the functor is a left derived
functor. -/
theorem isLeftDerivedFunctor_of_isIso_at_kProjective
    (hW : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), W f ↔ QuasiIso f.hom)
    (hL : ∀ {X Y : P.FullSubcategory} (f g : X ⟶ Y), Homotopy f.hom g.hom → L.map f = L.map g)
    (hres : ∀ K : P.FullSubcategory, ∃ (R : P.FullSubcategory) (ε : R ⟶ K),
      R.obj.IsKProjective ∧ QuasiIso ε.hom)
    {LF : D ⥤ E} (α : L ⋙ LF ⟶ G)
    (hα : ∀ R : P.FullSubcategory, R.obj.IsKProjective → IsIso (α.app R)) :
    LF.IsLeftDerivedFunctor α W := by
  choose R ε hR hε using hres
  have hLε : ∀ X, IsIso (L.map (ε X)) := fun X =>
    Localization.inverts L W _ ((hW _).2 (hε X))
  have hαR : ∀ X, IsIso (α.app (R X)) := fun X => hα _ (hR X)
  have key : ∀ (G' : D ⥤ E) (β : L ⋙ G' ⟶ G),
      ∃! γ : G' ⟶ LF, Functor.whiskerLeft L γ ≫ α = β := by
    intro G' β
    let τ : L ⋙ G' ⟶ L ⋙ LF :=
      { app := fun X => CategoryTheory.inv (G'.map (L.map (ε X))) ≫ β.app (R X) ≫
          CategoryTheory.inv (α.app (R X)) ≫ LF.map (L.map (ε X))
        naturality := fun X Y f => by
          have := hR X
          have := hε Y
          obtain ⟨g, ⟨hg⟩⟩ := exists_lift_up_to_homotopy (ε Y).hom ((ε X).hom ≫ f.hom)
          let g' : R X ⟶ R Y := ObjectProperty.homMk g
          have hsq : L.map g' ≫ L.map (ε Y) = L.map (ε X) ≫ L.map f := by
            simp only [← L.map_comp]
            exact hL _ _ hg
          have h1 : G'.map (L.map f) ≫ CategoryTheory.inv (G'.map (L.map (ε Y))) =
              CategoryTheory.inv (G'.map (L.map (ε X))) ≫ G'.map (L.map g') := by
            rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp G',
              ← Functor.map_comp G', hsq]
          have h2 : G.map g' ≫ CategoryTheory.inv (α.app (R Y)) =
              CategoryTheory.inv (α.app (R X)) ≫ LF.map (L.map g') := by
            rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
            exact (α.naturality g').symm
          have h3 : G'.map (L.map g') ≫ β.app (R Y) = β.app (R X) ≫ G.map g' := β.naturality g'
          dsimp
          rw [reassoc_of% h1, reassoc_of% h3, reassoc_of% h2, ← Functor.map_comp, hsq,
            Functor.map_comp]
          simp }
    refine ⟨Localization.liftNatTrans L W (L ⋙ G') (L ⋙ LF) G' LF τ, ?_, fun γ hγ => ?_⟩
    · ext X
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Localization.liftNatTrans_app]
      dsimp [τ]
      simp only [Category.comp_id, Category.id_comp, Category.assoc]
      have hn : LF.map (L.map (ε X)) ≫ α.app X = α.app (R X) ≫ G.map (ε X) := α.naturality (ε X)
      rw [hn, IsIso.inv_hom_id_assoc, IsIso.inv_comp_eq]
      exact (β.naturality (ε X)).symm
    · refine Localization.natTrans_ext L W fun X => ?_
      have h : γ.app (L.obj (R X)) ≫ α.app (R X) = β.app (R X) := congr_app hγ (R X)
      simp only [Localization.liftNatTrans_app]
      dsimp [τ]
      simp only [Category.comp_id, Category.id_comp]
      rw [IsIso.eq_inv_comp, γ.naturality (L.map (ε X)), ← h]
      simp
  exact (Functor.isLeftDerivedFunctor_iff_isRightKanExtension _ _ W).2
    ⟨⟨IsTerminal.ofUniqueHom
      (fun G' => CostructuredArrow.homMk (key G'.left G'.hom).choose
        (key G'.left G'.hom).choose_spec.1)
      fun G' m => CostructuredArrow.hom_ext _ _
        ((key G'.left G'.hom).choose_spec.2 m.left (CostructuredArrow.w m))⟩⟩

/-- A functor that identifies homotopic maps has a left derived functor on a class of complexes
with K-projective resolutions; its counit is invertible at the K-projective complexes. -/
theorem exists_leftDerivedFunctor_of_resolutions
    (hW : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), W f ↔ QuasiIso f.hom)
    (hL : ∀ {X Y : P.FullSubcategory} (f g : X ⟶ Y), Homotopy f.hom g.hom → L.map f = L.map g)
    (hres : ∀ K : P.FullSubcategory, ∃ (R : P.FullSubcategory) (ε : R ⟶ K),
      R.obj.IsKProjective ∧ QuasiIso ε.hom)
    (hG : ∀ {X Y : P.FullSubcategory} (f g : X ⟶ Y), Homotopy f.hom g.hom → G.map f = G.map g) :
    ∃ (LF : D ⥤ E) (α : L ⋙ LF ⟶ G), LF.IsLeftDerivedFunctor α W ∧
      ∀ R : P.FullSubcategory, R.obj.IsKProjective → IsIso (α.app R) := by
  choose R ε hR hε using hres
  have hlift : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y), ∃ g : R X ⟶ R Y,
      Nonempty (Homotopy (g.hom ≫ (ε Y).hom) ((ε X).hom ≫ f.hom)) := fun X Y f => by
    have := hR X
    have := hε Y
    obtain ⟨g, hg⟩ := exists_lift_up_to_homotopy (ε Y).hom ((ε X).hom ≫ f.hom)
    exact ⟨ObjectProperty.homMk g, hg⟩
  choose l hl using hlift
  have huniq : ∀ {X : P.FullSubcategory} {S Y : P.FullSubcategory}, S.obj.IsKProjective →
      ∀ (s : X ⟶ Y) (g g' : S ⟶ X), QuasiIso s.hom →
        Homotopy (g.hom ≫ s.hom) (g'.hom ≫ s.hom) → G.map g = G.map g' := by
    intro X S Y _ s g g' _ h
    obtain ⟨h'⟩ := homotopy_of_homotopy_comp s.hom g.hom g'.hom h
    exact hG g g' h'
  let RG : P.FullSubcategory ⥤ E :=
    { obj := fun X => G.obj (R X)
      map := fun {X Y} f => G.map (l _ _ f)
      map_id := fun X => (huniq (hR X) (ε X) (l _ _ (𝟙 X)) (𝟙 _) (hε X)
        ((hl _ _ (𝟙 X)).some.trans (Homotopy.ofEq (by simp)))).trans (G.map_id _)
      map_comp := fun {X Y Z} f g => (huniq (hR X) (ε Z) (l _ _ (f ≫ g)) (l _ _ f ≫ l _ _ g) (hε Z)
        ((hl _ _ (f ≫ g)).some.trans ((Homotopy.ofEq (by simp)).trans
          (((hl _ _ f).some.compRight g.hom).symm.trans ((Homotopy.ofEq (by simp)).trans
            (((hl _ _ g).some.compLeft (l _ _ f).hom).symm.trans (Homotopy.ofEq (by simp)))))))).trans
              (G.map_comp _ _) }
  have hinv : W.IsInvertedBy RG := fun X Y f hf => by
    have := hR X
    have := hR Y
    have := hε X
    have := hε Y
    have := (hW f).1 hf
    have : QuasiIso ((l _ _ f).hom ≫ (ε Y).hom) := ⟨fun i => by
      rw [quasiIsoAt_iff_isIso_homologyMap, (hl _ _ f).some.homologyMap_eq i]
      infer_instance⟩
    have : QuasiIso (l _ _ f).hom := quasiIso_of_comp_right _ (ε Y).hom
    obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff (l _ _ f).hom).1 inferInstance
    refine ⟨G.map (ObjectProperty.homMk e.inv : R Y ⟶ R X), ?_, ?_⟩
    · exact ((G.map_comp _ _).symm.trans (hG _ (𝟙 _)
        ((Homotopy.ofEq (by simp [he])).trans e.homotopyHomInvId))).trans (G.map_id _)
    · exact ((G.map_comp _ _).symm.trans (hG _ (𝟙 _)
        ((Homotopy.ofEq (by simp [he])).trans e.homotopyInvHomId))).trans (G.map_id _)
  let α : L ⋙ Localization.lift RG hinv L ⟶ G :=
    (Localization.fac RG hinv L).hom ≫
      { app := fun X => G.map (ε X)
        naturality := fun X Y f => ((G.map_comp _ _).symm.trans
          (hG (l _ _ f ≫ ε Y) (ε X ≫ f) (hl _ _ f).some)).trans (G.map_comp _ _) }
  have hα : ∀ S : P.FullSubcategory, S.obj.IsKProjective → IsIso (α.app S) := by
    intro S hS
    have := hR S
    have := hε S
    obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff (ε S).hom).1 inferInstance
    have : IsIso (G.map (ε S)) := by
      refine ⟨G.map (ObjectProperty.homMk e.inv : S ⟶ R S), ?_, ?_⟩
      · exact ((G.map_comp _ _).symm.trans (hG _ (𝟙 _)
          ((Homotopy.ofEq (by simp [he])).trans e.homotopyHomInvId))).trans (G.map_id _)
      · exact ((G.map_comp _ _).symm.trans (hG _ (𝟙 _)
          ((Homotopy.ofEq (by simp [he])).trans e.homotopyInvHomId))).trans (G.map_id _)
    dsimp [α]
    infer_instance
  exact ⟨_, α, isLeftDerivedFunctor_of_isIso_at_kProjective hW hL
    (fun K => ⟨R K, ε K, hR K, hε K⟩) α hα, hα⟩

end FloerLinks

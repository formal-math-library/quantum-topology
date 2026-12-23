import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.PathObject

/-!
# Equivalences through a pulled back multifusion 2-category

A strict equivalence onto a multifusion 2-category with identified centres makes its source another
one.  A compatible monoidal equivalence from the latter whose 2-functor factors through the strict
equivalence comes from one of the former, and one to the former whose 2-functor factors through the
strict equivalence comes from one to the latter.

## Main definitions

* `FurtherNotions.PathGray.pullObjectFst`: the strict equivalence, as a compatible monoidal equivalence.

## Main results

* `FurtherNotions.PathGray.exists_descend`: equivalences from the source whose 2-functor factors.
* `FurtherNotions.PathGray.exists_lift`: equivalences to the target whose 2-functor factors.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- A natural transformation is monoidal when its image under a faithful monoidal functor is. -/
theorem isMonoidal_of_whiskerRight {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] {F G : A ⥤ B} [F.LaxMonoidal]
    [G.LaxMonoidal] (H : B ⥤ C) [H.Monoidal] [H.Faithful] {α : F ⟶ G}
    (h : NatTrans.IsMonoidal (CategoryTheory.Functor.whiskerRight α H)) :
    NatTrans.IsMonoidal α where
  unit := by
    have h' := h.unit
    simp only [CategoryTheory.Functor.LaxMonoidal.comp_ε, CategoryTheory.Functor.whiskerRight_app,
      Category.assoc] at h'
    rw [← H.map_comp] at h'
    exact H.map_injective ((cancel_epi _).1 h')
  tensor X Y := by
    have h' := h.tensor X Y
    simp only [CategoryTheory.Functor.LaxMonoidal.comp_μ, CategoryTheory.Functor.whiskerRight_app,
      Category.assoc] at h'
    rw [← H.map_comp, CategoryTheory.Functor.LaxMonoidal.μ_natural_assoc, ← H.map_comp] at h'
    exact H.map_injective ((cancel_epi _).1 h')

section Central

variable {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι} {i j l : ι}
  {Φ : D' ⟶ D}
  {hΦ : ∀ i j (x y : D'.hom i j), ((LinearGrayCat.Functor.fn Φ i j).map x y).IsEquivalence}
  {K : ∀ i, D.EndUnit i ⥤ D'.EndUnit i}
  {hK : ∀ i, K i ⋙ LinearGrayCat.Functor.endMap Φ i = 𝟭 _}
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J : D.CentralFunctor E} {J'' : D''.CentralFunctor E}
  [∀ i, (K i).Braided] {hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i))}
  {hl : ∀ i, (K i).Additive ∧ (K i).Linear k} {Ψ : D ⟶ D''}

/-- An isomorphism from the values at the section of a composite, as one from the values of the
second factor. -/
def descendIso (hK : ∀ i, K i ⋙ LinearGrayCat.Functor.endMap Φ i = 𝟭 _) {C : Type*} [Category* C]
    {i : ι} {J : C ⥤ D.EndUnit i} {J' : C ⥤ D''.EndUnit i}
    (α : (J ⋙ K i) ⋙ LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i ≅ J') :
    J ⋙ LinearGrayCat.Functor.endMap Ψ i ≅ J' :=
  CategoryTheory.Functor.isoWhiskerRight (sectionIso Φ K hK J).symm _ ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ (LinearGrayCat.Functor.endMapCompIso Φ Ψ i).symm ≪≫ α

omit [∀ i, (K i).Braided] in
/-- Reading values through the section changes nothing. -/
theorem cell_descendIso {C : Type*} [Category* C] {i : ι} {J : C ⥤ D.EndUnit i}
    {J' : C ⥤ D''.EndUnit i} (α : (J ⋙ K i) ⋙ LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i ≅ J') (c : C) :
    cell ((descendIso hK α).hom.app c) = cell (α.hom.app c) := by
  have h₁ : (sectionIso Φ K hK J).inv.app c =
      eqToHom (Functor.congr_obj (hK i) (J.obj c)).symm := by
    simp [sectionIso, eqToHom_app]
  simp [-cell_comp_eq, descendIso, h₁, eqToHom_map, LinearGrayCat.Functor.endMapCompIso,
    eqToHom_app]

theorem isMonoidal_descendIso (hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i))) {C : Type*}
    [Category* C] [MonoidalCategory C] {i : ι} {J : C ⥤ D.EndUnit i} [J.LaxMonoidal]
    {J' : C ⥤ D''.EndUnit i} [J'.LaxMonoidal]
    {α : (J ⋙ K i) ⋙ LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i ≅ J'} (hα : NatTrans.IsMonoidal α.hom) :
    NatTrans.IsMonoidal (descendIso hK α).hom := by
  have := isMonoidal_sectionIso Φ K hK hm J
  dsimp [descendIso]
  infer_instance

/-- A compatibility of the composite with a pulled back central functor, as one of the second
factor. -/
def descendCompat (hs : ∀ i j, Function.Surjective (LinearGrayCat.Functor.obj Φ i j))
    (c : LinearGrayCat.CentralFunctor.Compat (Φ ≫ Ψ) (pullCentral Φ hΦ K hK J hm hl) J'') :
    LinearGrayCat.CentralFunctor.Compat Ψ J J'' where
  iso i := descendIso hK (c.iso i)
  isMonoidal i := isMonoidal_descendIso hm (J := J.fn i) (c.isMonoidal i)
  halfBraiding e i j x := by
    obtain ⟨x, rfl⟩ := hs i j x
    apply eq_of_cell
    have h := congrArg cell (c.halfBraiding e x)
    simp at h ⊢
    exact (congrArg₂ vcomp (congrArg (mapCell (LinearGrayCat.Functor.fn Ψ i j))
      (cell_pullBraiding Φ hΦ K hK J e x).symm) (congrArg (leftCell D'' _)
        (cell_descendIso (J := J.fn j) (c.iso j) e))).trans (h.trans (congrArg (vcomp · _)
          (congrArg (rightCell D'' _) (cell_descendIso (J := J.fn i) (c.iso i) e).symm)))

section Lift

variable {D₁ : LinearGrayCat.{w, u} k ι} {J₁ : D₁.CentralFunctor E} {W : D₁ ⟶ D'}

/-- An isomorphism from the values of a composite, as one from those of the first factor. -/
noncomputable def liftIso
    (hΦ : ∀ i j (x y : D'.hom i j), ((LinearGrayCat.Functor.fn Φ i j).map x y).IsEquivalence)
    (hK : ∀ i, K i ⋙ LinearGrayCat.Functor.endMap Φ i = 𝟭 _) {C : Type*} [Category* C]
    {i : ι} {J₁ : C ⥤ D₁.EndUnit i} {J : C ⥤ D.EndUnit i}
    (α : J₁ ⋙ LinearGrayCat.Functor.endMap (W ≫ Φ) i ≅ J) :
    J₁ ⋙ LinearGrayCat.Functor.endMap W i ≅ J ⋙ K i :=
  have := isEquivalence_endMap Φ hΦ i
  CategoryTheory.Functor.fullyFaithfulCancelRight (LinearGrayCat.Functor.endMap Φ i)
    (CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ (LinearGrayCat.Functor.endMapCompIso W Φ i).symm ≪≫
        α ≪≫ (sectionIso Φ K hK J).symm)

omit [∀ i, (K i).Braided] in
/-- The image of the lifted isomorphism is the given one. -/
theorem cell_liftIso {C : Type*} [Category* C] {i : ι} {J₁ : C ⥤ D₁.EndUnit i}
    {J : C ⥤ D.EndUnit i} (α : J₁ ⋙ LinearGrayCat.Functor.endMap (W ≫ Φ) i ≅ J) (c : C) :
    mapCell (LinearGrayCat.Functor.fn Φ i i) (cell ((liftIso hΦ hK α).hom.app c)) =
      cell (α.hom.app c) := by
  have h₁ : (sectionIso Φ K hK J).inv.app c =
      eqToHom (Functor.congr_obj (hK i) (J.obj c)).symm := by
    simp [sectionIso, eqToHom_app]
  refine (cell_endMap Φ _).symm.trans ?_
  simp [-cell_comp_eq, -cell_endMap, liftIso, h₁, LinearGrayCat.Functor.endMapCompIso, eqToHom_app]

theorem isMonoidal_liftIso (hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i))) {C : Type*}
    [Category* C] [MonoidalCategory C] {i : ι} {J₁ : C ⥤ D₁.EndUnit i} [J₁.LaxMonoidal]
    {J : C ⥤ D.EndUnit i} [J.LaxMonoidal] {α : J₁ ⋙ LinearGrayCat.Functor.endMap (W ≫ Φ) i ≅ J}
    (hα : NatTrans.IsMonoidal α.hom) : NatTrans.IsMonoidal (liftIso hΦ hK α).hom := by
  have := isMonoidal_sectionIso Φ K hK hm J
  have := isEquivalence_endMap Φ hΦ i
  refine isMonoidal_of_whiskerRight (LinearGrayCat.Functor.endMap Φ i) ?_
  have h : CategoryTheory.Functor.whiskerRight (liftIso hΦ hK α).hom
      (LinearGrayCat.Functor.endMap Φ i) = (CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ (LinearGrayCat.Functor.endMapCompIso W Φ i).symm ≪≫
        α ≪≫ (sectionIso Φ K hK J).symm).hom := by
    ext c
    simp [liftIso]
  rw [h]
  dsimp
  infer_instance

/-- A compatibility of a composite, as one of its first factor. -/
noncomputable def liftCompat (c : LinearGrayCat.CentralFunctor.Compat (W ≫ Φ) J₁ J) :
    LinearGrayCat.CentralFunctor.Compat W J₁ (pullCentral Φ hΦ K hK J hm hl) where
  iso i := liftIso hΦ hK (c.iso i)
  isMonoidal i := isMonoidal_liftIso hm (c.isMonoidal i)
  halfBraiding e i j x := by
    have := hΦ i j (LinearGrayCat.Functor.obj W i j x) (LinearGrayCat.Functor.obj W i j x)
    refine ((LinearGrayCat.Functor.fn Φ i j).map _ _).map_injective (eq_of_cell ?_)
    have h := congrArg cell (c.halfBraiding e x)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp [mapCell_leftCell, mapCell_rightCell, eqToHom_map] at h ⊢
    exact (congrArg (vcomp _ <| leftCell D _ ·) (cell_liftIso (c.iso j) e)).trans
      (h.trans (congrArg₂ vcomp (congrArg (rightCell D _) (cell_liftIso (c.iso i) e).symm)
        (cell_pullBraiding Φ hΦ K hK J e _).symm))

end Lift

end Central

/-- 2-morphisms that agree without their ends are equal. -/
theorem heq_of_cell {B : Type*} [Bicategory B] {a b : B} {f g f' g' : a ⟶ b} {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : cell η = cell θ) : HEq η θ := by
  cases h; rfl

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y : StrictIdentified.{w, u} (k := k) π} {D' : LinearGrayCat.{w, u} k (Fin 1)}
  {Φ : D' ⟶ X.toCentralCat.toGrayCat}
  {hΦ : ∀ i j, (LinearGrayCat.Functor.fn Φ i j).IsEquivalence}
  {hs : ∀ i j, Function.Surjective (LinearGrayCat.Functor.obj Φ i j)}
  {K : ∀ i, X.toCentralCat.toGrayCat.EndUnit i ⥤ D'.EndUnit i} [∀ i, (K i).Braided]
  {hl : ∀ i, (K i).Additive ∧ (K i).Linear k}
  {hK : ∀ i, K i ⋙ LinearGrayCat.Functor.endMap Φ i = 𝟭 _}
  {hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i))}

variable (hΦ hs hl hm) in
/-- The strict equivalence to the given multifusion 2-category. -/
noncomputable abbrev pullObjectFst : pullObject X Φ hΦ hs K hl hK hm ⟶ X :=
  pullObjectHom X Φ hΦ hs K hl hK hm Φ (hΦ 0 0) hK hm
    fun e _ _ x => cell_pullBraiding Φ (fun i j => (hΦ i j).1) K hK X.toCentralCat.central e x

section Comp

variable {Ψ : LinearGrayCat.Functor D' X.toCentralCat.toGrayCat} {hΨ : (Ψ.fn 0 0).IsEquivalence}
  {hK' : ∀ i, K i ⋙ Ψ.endMap i = 𝟭 _} {hm' : ∀ i, NatTrans.IsMonoidal (eqToHom (hK' i))}
  {hb : ∀ (e : E) {i j : Fin 1} (x : D'.hom i j), mapCell (Ψ.fn i j)
    (cell (pullBraiding Φ (fun i j => (hΦ i j).1) K hK X.toCentralCat.central e x).hom) =
      cell (X.toCentralCat.central.halfBraiding e (Ψ.obj i j x)).hom}

/-- The compatibility of a composite to `X` through the pulled back multifusion 2-category. -/
theorem cell_comp_pullObjectHom (g : Y ⟶ pullObject X Φ hΦ hs K hl hK hm) (i : Fin 1) (e : E) :
    cell (((g ≫ pullObjectHom X Φ hΦ hs K hl hK hm Ψ hΨ hK' hm' hb).toHom.compat.iso i).hom.app e) =
      mapCell (Ψ.fn i i) (cell ((g.toHom.compat.iso i).hom.app e)) := by
  refine (congrArg cell (CentralCat.comp_app _ _ i e)).trans ?_
  refine (cell_eqToHom_comp _ _).trans ?_
  refine (congrArg (fun t => cell (_ ≫ t)) (sectionIso_app Ψ K hK' _ e)).trans ?_
  exact (cell_comp_eqToHom _ _).trans (cell_endMap Ψ _)

/-- The identification of centres of a composite to `X` through the pulled back multifusion
2-category. -/
theorem cell_comp_pullObjectHom_centreIso (g : Y ⟶ pullObject X Φ hΦ hs K hl hK hm) (z : F) :
    cell ((g ≫ pullObjectHom X Φ hΦ hs K hl hK hm Ψ hΨ hK' hm' hb).centreIso.hom.app z) =
      mapCell (Ψ.fn 0 0) (cell (g.centreIso.hom.app z)) := by
  refine (congrArg cell (StrictIdentified.compIso_app _ _ z)).trans ?_
  refine (cell_eqToHom_comp _ _).trans ?_
  refine (congrArg (fun t => cell (_ ≫ t)) (sectionIso_app Ψ K hK' _ z)).trans ?_
  exact (cell_comp_eqToHom _ _).trans (cell_endMap Ψ _)

/-- The compatibility of a composite from the pulled back multifusion 2-category through `X`. -/
theorem cell_pullObjectHom_comp (g : X ⟶ Y) (i : Fin 1) (e : E) :
    cell (((pullObjectHom X Φ hΦ hs K hl hK hm Ψ hΨ hK' hm' hb ≫ g).toHom.compat.iso i).hom.app e) =
      cell ((g.toHom.compat.iso i).hom.app e) := by
  refine (congrArg cell (CentralCat.comp_app _ _ i e)).trans ?_
  refine (cell_eqToHom_comp _ _).trans ?_
  refine (congrArg (fun t => cell ((LinearGrayCat.Functor.endMap g.toHom.functor i).map t ≫ _))
    (sectionIso_app Ψ K hK' _ e)).trans ?_
  rw [eqToHom_map]
  exact cell_eqToHom_comp _ _

/-- The identification of centres of a composite from the pulled back multifusion 2-category through
`X`. -/
theorem cell_pullObjectHom_comp_centreIso (g : X ⟶ Y) (z : F) :
    cell ((pullObjectHom X Φ hΦ hs K hl hK hm Ψ hΨ hK' hm' hb ≫ g).centreIso.hom.app z) =
      cell (g.centreIso.hom.app z) := by
  refine (congrArg cell (StrictIdentified.compIso_app _ _ z)).trans ?_
  refine (cell_eqToHom_comp _ _).trans ?_
  refine (congrArg (fun t => cell ((LinearGrayCat.Functor.endMap g.toHom.functor 0).map t ≫ _))
    (sectionIso_app Ψ K hK' _ z)).trans ?_
  rw [eqToHom_map]
  exact cell_eqToHom_comp _ _

end Comp

/-- A second factor of an equivalence is one when the first factor is one. -/
theorem isEquivalence_of_comp {B C D : LinearTwoCat.{w, u} k} {f : B → C} {g : C → D}
    {F : LinearTwoFun B C f} {G : LinearTwoFun C D g} (hF : F.IsEquivalence)
    (hf : Function.Surjective f) (h : (F.comp G).IsEquivalence) : G.IsEquivalence := by
  refine ⟨fun x y => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    have := hF.1 x y
    have : (F.map x y ⋙ G.map (f x) (f y)).IsEquivalence := h.1 x y
    exact Functor.isEquivalence_of_comp_left (F.map x y) _
  · obtain ⟨b, hb⟩ := h.2 d
    exact ⟨f b, hb⟩

/-- An equivalence from a pulled back multifusion 2-category whose 2-functor factors through the
given one comes from it. -/
theorem exists_descend (g : pullObject X Φ hΦ hs K hl hK hm ⟶ Y)
    (Ψ : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat) (h : g.toHom.functor = Φ ≫ Ψ) :
    ∃ g' : X ⟶ Y, g'.toHom.functor = Ψ ∧ pullObjectFst hΦ hs hl hm ≫ g' = g := by
  obtain ⟨⟨Γ, c⟩, he, ci, hci, hc⟩ := g
  dsimp only at h
  subst h
  have he' : (LinearGrayCat.Functor.fn Ψ 0 0).IsEquivalence :=
    isEquivalence_of_comp (hΦ 0 0) (hs 0 0) he
  let α : X.identification.centre ⋙ LinearGrayCat.Functor.endMap Ψ 0 ≅ Y.identification.centre :=
    descendIso hK ci
  have hα : NatTrans.IsMonoidal α.hom := isMonoidal_descendIso hm hci
  have hα' (z : F) : cell (α.hom.app z) = cell (ci.hom.app z) := cell_descendIso ci z
  let γ := descendCompat (hl := hl) (hm := hm) hs c
  have hβ (i : Fin 1) (e : E) : cell ((γ.iso i).hom.app e) = cell ((c.iso i).hom.app e) :=
    cell_descendIso (J := X.toCentralCat.central.fn i) (c.iso i) e
  have hsq (e : E) : (LinearGrayCat.Functor.endMap Ψ 0).map (X.identification.square.hom.app e) ≫
      α.hom.app (π.obj e) = (γ.iso 0).hom.app e ≫
        Y.identification.square.hom.app e := by
    apply eq_of_cell
    have h := congrArg cell (hc e)
    rw [cell_comp_eq, cell_comp_eq] at h ⊢
    rw [hα', hβ]
    refine (congrArg (vcomp · _) ?_).trans h
    refine (cell_endMap Ψ _).trans (Eq.trans ?_ (cell_endMap (Φ ≫ Ψ) _).symm)
    exact congrArg (mapCell (LinearGrayCat.Functor.fn Ψ 0 0)) ((mapCell_section Φ K hK _).symm.trans
      (congrArg (fun t => mapCell (LinearGrayCat.Functor.fn Φ 0 0) (cell t))
        (pullObject_square X Φ hΦ hs K hl hK hm e).symm))
  refine ⟨(⟨⟨Ψ, γ⟩, he', α, hα, hsq⟩ : StrictIdentified.Hom X Y), rfl,
    StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_cell ?_)
      fun z => heq_of_cell ?_⟩
  · exact (cell_pullObjectHom_comp _ i e).trans (hβ i e)
  · exact (cell_pullObjectHom_comp_centreIso _ z).trans (hα' z)

/-- A first factor of an equivalence is one when the second factor is one. -/
theorem isEquivalence_of_comp_right {B C D : LinearTwoCat.{w, u} k} {f : B → C} {g : C → D}
    {F : LinearTwoFun B C f} {G : LinearTwoFun C D g} (hG : G.IsEquivalence)
    (h : (F.comp G).IsEquivalence) : F.IsEquivalence := by
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := hG.1 (f x) (f y)
    have : (F.map x y ⋙ G.map (f x) (f y)).IsEquivalence := h.1 x y
    exact Functor.isEquivalence_of_comp_right _ (G.map (f x) (f y))
  · obtain ⟨b, ⟨e⟩⟩ := h.2 (g c)
    exact ⟨b, ShortProofs.HigherFusion.nonempty_equivalence_of_map
      (ShortProofs.WeakEquivalence.toPseudofunctor G) hG.1 e⟩

/-- An equivalence whose 2-functor factors through the given one comes from one to the pulled back
multifusion 2-category. -/
theorem exists_lift (g : Y ⟶ X) (W : Y.toCentralCat.toGrayCat ⟶ D')
    (h : g.toHom.functor = W ≫ Φ) :
    ∃ g' : Y ⟶ pullObject X Φ hΦ hs K hl hK hm,
      g'.toHom.functor = W ∧ g' ≫ pullObjectFst hΦ hs hl hm = g := by
  obtain ⟨⟨Γ, c⟩, he, ci, hci, hc⟩ := g
  dsimp only at h
  subst h
  have he' : (LinearGrayCat.Functor.fn W 0 0).IsEquivalence :=
    isEquivalence_of_comp_right (hΦ 0 0) he
  let α : Y.identification.centre ⋙ LinearGrayCat.Functor.endMap W 0 ≅
      X.identification.centre ⋙ K 0 := liftIso (fun i j => (hΦ i j).1) hK ci
  have hα : NatTrans.IsMonoidal α.hom := isMonoidal_liftIso hm hci
  have hα' (z : F) : mapCell (LinearGrayCat.Functor.fn Φ 0 0) (cell (α.hom.app z)) =
      cell (ci.hom.app z) := cell_liftIso ci z
  let γ := liftCompat (hΦ := fun i j => (hΦ i j).1) (hK := hK) (hl := hl) (hm := hm) c
  have hβ (i : Fin 1) (e : E) : mapCell (LinearGrayCat.Functor.fn Φ i i)
      (cell ((γ.iso i).hom.app e)) = cell ((c.iso i).hom.app e) :=
    cell_liftIso (hΦ := fun i j => (hΦ i j).1) (J := X.toCentralCat.central.fn i) (c.iso i) e
  have hsq (e : E) : (LinearGrayCat.Functor.endMap W 0).map (Y.identification.square.hom.app e) ≫
      α.hom.app (π.obj e) = (γ.iso 0).hom.app e ≫
        (pullObject X Φ hΦ hs K hl hK hm).identification.square.hom.app e := by
    have := isEquivalence_endMap Φ (fun i j => (hΦ i j).1) 0
    refine (LinearGrayCat.Functor.endMap Φ 0).map_injective (eq_of_cell ?_)
    have h := (cell_comp_eq _ _).symm.trans ((congrArg cell (hc e)).trans (cell_comp_eq _ _))
    refine (congrArg cell (Functor.map_comp _ _ _)).trans ((cell_comp_eq _ _).trans
      (Eq.trans ?_ ((cell_comp_eq _ _).symm.trans (congrArg cell (Functor.map_comp _ _ _).symm))))
    refine (congrArg₂ vcomp ?_ ((cell_endMap Φ _).trans (hα' _))).trans
      (h.trans (congrArg₂ vcomp ((cell_endMap Φ _).trans (hβ 0 e)).symm ?_))
    · exact (cell_endMap Φ _).trans ((congrArg (mapCell _) (cell_endMap W _)).trans
        (cell_endMap (W ≫ Φ) _).symm)
    · exact ((cell_endMap Φ _).trans ((congrArg (fun t => mapCell (LinearGrayCat.Functor.fn Φ 0 0)
        (cell t)) (pullObject_square X Φ hΦ hs K hl hK hm e)).trans
          (mapCell_section Φ K hK _))).symm
  refine ⟨(⟨⟨W, γ⟩, he', α, hα, hsq⟩ :
    StrictIdentified.Hom Y (pullObject X Φ hΦ hs K hl hK hm)), rfl,
    StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_cell ?_)
      fun z => heq_of_cell ?_⟩
  · exact (cell_comp_pullObjectHom _ i e).trans (hβ i e)
  · exact (cell_comp_pullObjectHom_centreIso _ z).trans (hα' z)

end FurtherNotions.PathGray

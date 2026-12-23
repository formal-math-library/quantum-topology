import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction

/-!
# Sections along a family of points

A map `σ : P ⊗ W ⟶ C` over `S` takes coCartesian sections over `v : C ⟶ S` to coCartesian sections
along `P`, with parameters `W`; the edges of `W` give coCartesian edges.  This is natural in `W`
and compatible with restriction.

## Main definitions and results

* `InfinityCat.MarkedPair.sectionsAlong q σ h`.
* `InfinityCat.MarkedPair.isCoCartesianEdge_sectionsAlong`.
* `InfinityCat.MarkedPair.restriction_sectionsAlong`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S C C' P P' W W' Z : SSet.{u}} {q : X ⟶ S} {v : C ⟶ S} {g : P ⊗ Z ⟶ S}
  {g' : P' ⊗ Z ⟶ S} {c : W ⟶ Z}

/-- The base of the trivial parameters. -/
abbrev pointParameter : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- The family of sections along a family of points. -/
abbrev alongFamily (q : X ⟶ S) (v : C ⟶ S) (σ : P ⊗ W ⟶ C) :
    P ⊗ (sectionsOver q v ⊗ W) ⟶ X :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ σ) (snd _ _ ≫ fst _ _) ≫
    sectionFamily q (fst C Δ[0] ≫ v) pointParameter

theorem exists_sectionsAlong (q : X ⟶ S) (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) :
    ∃ F : sectionsOver q v ⊗ W ⟶ (coCartesianSections q g : SSet.{u}),
      MonoidalClosed.uncurry (F ≫ (coCartesianSections q g).ι ≫ fst _ _) = alongFamily q v σ ∧
        F ≫ (coCartesianSections q g).ι ≫ snd _ _ = snd _ _ ≫ c := by
  refine exists_hom_coCartesianFamilies _ _ ?_ fun e y => ?_
  · rw [Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst, Category.assoc, h,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc,
      ← Category.assoc (P ◁ snd _ _)]
    congr 1
  · exact isCoCartesianEdge_sectionFamily (q := q) _ y.1

/-- **Sections along a family of points.** -/
def sectionsAlong (q : X ⟶ S) (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) :
    sectionsOver q v ⊗ W ⟶ (coCartesianSections q g : SSet.{u}) :=
  (exists_sectionsAlong q σ h).choose

/-- The family of sections along a family of points. -/
theorem sectionsAlong_family (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) :
    MonoidalClosed.uncurry (sectionsAlong q σ h ≫ (coCartesianSections q g).ι ≫ fst _ _) =
      alongFamily q v σ :=
  (exists_sectionsAlong q σ h).choose_spec.1

/-- Sections along a family of points lie over its parameters. -/
theorem sectionsAlong_proj (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) :
    sectionsAlong q σ h ≫ coCartesianSectionsProj q g = snd _ _ ≫ c :=
  (exists_sectionsAlong q σ h).choose_spec.2

/-- Sections along equal families of points agree. -/
theorem sectionsAlong_congr {σ σ' : P ⊗ W ⟶ C} {c' : W ⟶ Z} (eσ : σ = σ') (ec : c = c')
    (h : σ ≫ v = P ◁ c ≫ g) (h' : σ' ≫ v = P ◁ c' ≫ g) :
    sectionsAlong q σ h = sectionsAlong q σ' h' := by
  subst eσ ec
  rfl

/-- Sections along a family of points are natural in the parameters. -/
theorem whiskerLeft_sectionsAlong (j : W' ⟶ W) (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) :
    sectionsOver q v ◁ j ≫ sectionsAlong q σ h =
      sectionsAlong q (c := j ≫ c) (P ◁ j ≫ σ)
        (by rw [Category.assoc, h, MonoidalCategory.whiskerLeft_comp_assoc]) := by
  refine coCartesianFamilies_hom_ext ?_ ?_
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, sectionsAlong_family,
      sectionsAlong_family]
    refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ◁ j ≫ ·) (sectionsAlong_proj σ h)).trans
      (by rw [whiskerLeft_snd_assoc, sectionsAlong_proj]))

/-- Edges of the parameters give coCartesian edges. -/
theorem isCoCartesianEdge_sectionsAlong [Quasicategory S] [Quasicategory Z]
    (hq : IsCoCartesianFibration q) (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) (e : W _⦋1⦌)
    (y : (sectionsOver q v) _⦋0⦌) :
    IsCoCartesianEdge (coCartesianSectionsProj q g)
      ((sectionsAlong q σ h).app _ ((sectionsOver q v).σ 0 y, e)) := by
  refine (hq.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_
  have hk := congrArg (fun φ : P ⊗ (sectionsOver q v ⊗ W) ⟶ X =>
    φ.app _ (P.σ 0 k, ((sectionsOver q v).σ 0 y, e)))
    ((uncurry_eq_familiesMap (sectionsAlong q σ h)).symm.trans (sectionsAlong_family σ h))
  refine cast (congrArg (IsCoCartesianEdge q) hk.symm) ?_
  exact isCoCartesianEdge_sectionFamily (q := q) _ y

/-- Restricting sections restricts those along families of points. -/
theorem restriction_sectionsAlong {u : C' ⟶ S} {r : C' ⟶ C} (hr : r ≫ v = u) (a : P' ⟶ P)
    (σ : P ⊗ W ⟶ C) (h : σ ≫ v = P ◁ c ≫ g) (σ' : P' ⊗ W ⟶ C') (h' : σ' ≫ u = P' ◁ c ≫ g')
    (hσ : σ' ≫ r = a ▷ W ≫ σ)
    (R : (coCartesianSections q g : SSet.{u}) ⟶ (coCartesianSections q g' : SSet.{u}))
    (hR : R ≫ coCartesianSectionsProj q g' = coCartesianSectionsProj q g)
    (hRf : R ≫ (coCartesianSections q g').ι ≫ fst _ _ =
      ((coCartesianSections q g).ι ≫ fst _ _) ≫ (MonoidalClosed.pre a).app X) :
    restriction q r hr ▷ W ≫ sectionsAlong q σ' h' = sectionsAlong q σ h ≫ R := by
  refine coCartesianFamilies_hom_ext ?_ ?_
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, sectionsAlong_family, Category.assoc,
      hRf, ← Category.assoc (sectionsAlong q σ h), MonoidalClosed.uncurry_pre_app, sectionsAlong_family,
      alongFamily,
      alongFamily]
    have e : P' ◁ (restriction q r hr ▷ W) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ σ') (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ σ') (snd _ _ ≫ fst _ _) ≫
        C' ◁ restriction q r hr := by
      refine SSet.hom_ext fun d => ?_
      refine ConcreteCategory.hom_ext _ _ fun z => ?_
      rfl
    rw [reassoc_of% e, restriction_family, lift_whiskerRight_assoc, Category.assoc, hσ]
    refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ▷ W ≫ ·) (sectionsAlong_proj σ' h')).trans
      ?_)
    rw [whiskerRight_snd_assoc, Category.assoc]
    exact ((congrArg (sectionsAlong q σ h ≫ ·) hR).trans (sectionsAlong_proj σ h)).symm

/-- Along the constant family at one point, sections are their restriction along that point. -/
theorem lift_const_sectionsAlong {e : P ⟶ C} {z : Z _⦋0⦌}
    {F : sectionsOver q v ⟶ (sectionsAt q g z : SSet.{u})}
    (hF : P ◁ F ≫ sectionFamily q g z = e ▷ _ ≫ sectionFamily q (fst C Δ[0] ≫ v) pointParameter)
    (h : (fst P Δ[0] ≫ e) ≫ v = P ◁ SSet.const z ≫ g) :
    lift (𝟙 _) (SSet.const pointParameter) ≫ sectionsAlong q (fst P Δ[0] ≫ e) h =
      F ≫ (sectionsAt q g z).ι := by
  refine coCartesianFamilies_hom_ext ?_ ?_
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, sectionsAlong_family, Category.assoc,
      MonoidalClosed.uncurry_natural_left, ← sectionFamily, hF]
    refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (sectionsAlong_proj (fst P Δ[0] ≫ e) h)).trans ?_)
    rw [lift_snd_assoc, const_comp, Category.assoc, fibre_ι_comp, comp_const]
    refine congrArg SSet.const ?_
    exact (congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => Z.map r.op z) (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply Z _ z)

/-- Restrictions to points are natural. -/
theorem restriction_comp_restrict {u : C' ⟶ S} {r : C' ⟶ C} (hr : r ≫ v = u) (a : P' ⟶ P)
    {e : P ⟶ C} {e' : P' ⟶ C'} (he : e' ≫ r = a ≫ e) {z : Z _⦋0⦌}
    {F : sectionsOver q v ⟶ (sectionsAt q g z : SSet.{u})}
    (hF : P ◁ F ≫ sectionFamily q g z = e ▷ _ ≫ sectionFamily q (fst C Δ[0] ≫ v) pointParameter)
    {F' : sectionsOver q u ⟶ (sectionsAt q g' z : SSet.{u})}
    (hF' : P' ◁ F' ≫ sectionFamily q g' z =
      e' ▷ _ ≫ sectionFamily q (fst C' Δ[0] ≫ u) pointParameter)
    (R : (coCartesianSections q g : SSet.{u}) ⟶ (coCartesianSections q g' : SSet.{u}))
    (hRf : R ≫ (coCartesianSections q g').ι ≫ fst _ _ =
      ((coCartesianSections q g).ι ≫ fst _ _) ≫ (MonoidalClosed.pre a).app X)
    {G : (sectionsAt q g z : SSet.{u}) ⟶ (sectionsAt q g' z : SSet.{u})}
    (hG : G ≫ (sectionsAt q g' z).ι = (sectionsAt q g z).ι ≫ R) :
    restriction q r hr ≫ F' = F ≫ G := by
  refine sectionsAt_hom_ext ?_
  have hGf : P' ◁ G ≫ sectionFamily q g' z = a ▷ _ ≫ sectionFamily q g z := by
    rw [sectionFamily, ← MonoidalClosed.uncurry_natural_left, reassoc_of% hG, hRf,
      ← Category.assoc (sectionsAt q g z).ι, MonoidalClosed.uncurry_pre_app]
  rw [whiskerLeft_comp_sectionFamily (restriction_family r hr) hF',
    whiskerLeft_comp_sectionFamily hF hGf, he]

end InfinityCat.MarkedPair

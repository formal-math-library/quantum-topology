import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.FullSections
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.FunctorFamily

/-!
# Linear functors to sheaves as sections

Let `q` be a family of symmetric monoidal infinity-categories over `S`, let `v : K ⟶ S`, and let `M`
be tensored over sheaves on `v`.  A functor from `M` to sheaves on a family `T` of points of `K` has
values at these points, so it is a section over `T` of the family of functors from `M` to the
members of `q`.  The linear functors are a full part of all sections.  If no further condition is
imposed on them, they are the sections of the family of linear functors.

## Main definitions and results

* `FurtherTheorems.PerfectTransforms.IsRestrictedAction`: the actions over `T` and over `K` agree.
* `FurtherTheorems.PerfectTransforms.linearSections`, `isFullInclusion_linearSections`
* `FurtherTheorems.PerfectTransforms.exists_isIso_linearSections`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {A E S K M T Z : SSet.{u}} {q : E ⟶ S ⊗ NFin.{u}} {v : K ⟶ S}

/-- The sheaves `F` over `A` on `w`, read over `M`, are the restriction along `τ` of the sheaves
`r` on `v`. -/
structure IsRestrictedAction (τ : T ⟶ K) {w : T ⟶ S} (r : M ⟶ sheaves q v) (a : M ⟶ A)
    (F : A ⟶ sheaves q w) : Prop where
  /-- the points of `T` lie over those of `K` -/
  base : τ ≫ v = w
  /-- the shapes agree -/
  shape : a ≫ F ≫ sheavesProj q w = r ≫ sheavesProj q v
  /-- the values agree -/
  values : T ◁ (a ≫ F) ≫ sheafValues q w = τ ▷ M ≫ K ◁ r ≫ sheafValues q v

/-- Regrouping of the variables of the values. -/
abbrev regroup (M T Z : SSet.{u}) : (Δ[1] ⊗ M) ⊗ (T ⊗ Z) ⟶ T ⊗ (Δ[1] ⊗ (M ⊗ Z)) :=
  lift (snd _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)))

/-- The values of the sections over `τ` of the family of functors. -/
abbrev sectionValues (r : M ⟶ sheaves q v) (τ : T ⟶ K) :
    (Δ[1] ⊗ M) ⊗ (T ⊗ sectionsOver (functorFamilyProj q v r) τ) ⟶ E :=
  (Δ[1] ⊗ M) ◁ sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) ≫
    functorValues q v r

variable {τ : T ⟶ K} {w : T ⟶ S} {r : M ⟶ sheaves q v} {a : M ⟶ A} {F : A ⟶ sheaves q w}
  (h : IsRestrictedAction τ r a F)

/-- Maps to the sections are determined by their values. -/
theorem sections_hom_ext {s s' : Z ⟶ sectionsOver (functorFamilyProj q v r) τ}
    (hs : (Δ[1] ⊗ M) ◁ T ◁ s ≫ sectionValues r τ = (Δ[1] ⊗ M) ◁ T ◁ s' ≫ sectionValues r τ) :
    s = s' := by
  refine sectionsAt_hom_ext (extensionFamily.hom_ext ?_ ?_)
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    exact hs
  · rw [Category.assoc, Category.assoc, sectionFamily_comp, whiskerLeft_fst_assoc,
      whiskerLeft_fst_assoc]

/-- Whiskering twice is functorial. -/
theorem whiskerLeft_whiskerLeft_comp {Q Z' Z'' : SSet.{u}} (c : Z ⟶ Z') (f : Z' ⟶ Z'')
    (Φ : Q ⊗ (T ⊗ Z'') ⟶ E) : Q ◁ T ◁ (c ≫ f) ≫ Φ = Q ◁ T ◁ c ≫ Q ◁ T ◁ f ≫ Φ := by
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The values of sections lie over the points, in the marked shape. -/
theorem sectionValues_comp :
    sectionValues r τ ≫ q = (Δ[1] ⊗ M) ◁ (fst _ _ ≫ τ) ≫ functorBase q v r := by
  rw [sectionValues, Category.assoc, extensionFamily.diagram_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, sectionFamily_comp, baseAt_fst]

/-- At the end of `Δ[1]` the values of sections are those of the acting sheaves. -/
theorem endIncl_sectionValues :
    endIncl 1 M ▷ _ ≫ sectionValues r τ = M ◁ (fst _ _ ≫ τ) ≫ functorEnd q v r := by
  rw [sectionValues, ← whisker_exchange_assoc, extensionFamily.restrict_diagram,
    ← MonoidalCategory.whiskerLeft_comp_assoc, sectionFamily_comp, baseAt_fst]

/-- The values of a family of functors into the modules of sheaves. -/
def pointValues (g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F) :
    (Δ[1] ⊗ M) ⊗ (T ⊗ Z) ⟶ E :=
  regroup M T Z ≫ T ◁ Δ[1] ◁ g ≫ moduleValues F

/-- The values are natural in the parameters. -/
theorem pointValues_whiskerLeft {Z' : SSet.{u}} (c : Z' ⟶ Z)
    (g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F) :
    pointValues (M ◁ c ≫ g) = (Δ[1] ⊗ M) ◁ T ◁ c ≫ pointValues g :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Families of functors over `A` are determined by their values. -/
theorem eq_of_pointValues_eq {g g' : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (hg : g ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F =
      g' ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F)
    (hv : pointValues g = pointValues g') : g = g' := by
  refine module_hom_ext hg ?_
  have e := congrArg (fun φ => lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))
      (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)) ≫ φ) hv
  exact e

include h

/-- The values of functors over the action lie over the points, in the marked shape. -/
theorem pointValues_comp {g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (hg : g ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F = fst _ _ ≫ a) :
    pointValues g ≫ q = (Δ[1] ⊗ M) ◁ (fst _ _ ≫ τ) ≫ functorBase q v r := by
  rw [pointValues, Category.assoc, Category.assoc, moduleValues_comp, whiskerLeft_comp_tensorHom,
    whiskerLeft_markedShape, reassoc_of% hg, h.shape, ← whiskerLeft_markedShape, ← h.base]
  ext d ⟨⟨t, m⟩, x, z⟩
  · rfl
  · rfl

/-- At the end of `Δ[1]` the values of functors over the action are those of the acting sheaves. -/
theorem endIncl_pointValues {g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (hg : g ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F = fst _ _ ≫ a) :
    endIncl 1 M ▷ _ ≫ pointValues g = M ◁ (fst _ _ ≫ τ) ≫ functorEnd q v r := by
  have e : endIncl 1 M ▷ (T ⊗ Z) ≫ regroup M T Z =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ T ◁ endIncl 1 (M ⊗ Z) :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [pointValues, reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp_assoc, ← endIncl_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_endIncl_moduleValues,
    ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hg,
    MonoidalCategory.whiskerLeft_comp_assoc, h.values]
  ext d ⟨m, x, z⟩
  rfl

variable [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K]

/-- The family over `T` of the functors into sheaves. -/
theorem exists_section (hq : IsCoCartesianFibration q)
    {g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (hg : g ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F = fst _ _ ≫ a) :
    ∃ s : Z ⟶ sectionsOver (functorFamilyProj q v r) τ,
      (Δ[1] ⊗ M) ◁ T ◁ s ≫ sectionValues r τ = pointValues g := by
  obtain ⟨l, hl, hlp⟩ := extensionFamily.exists_lift (i := endIncl 1 M) (q := q)
    (b := functorBase q v r) (e := functorEnd q v r) (pointValues g) (fst _ _ ≫ τ)
    (pointValues_comp h hg) (endIncl_pointValues h hg)
  obtain ⟨s, hs⟩ := exists_hom_sectionsAt (q := functorFamilyProj q v r)
    (g := fst T (Δ[0] : SSet.{u}) ≫ τ) (t := stdSimplex.obj₀Equiv.symm 0) l
    (by rw [baseAt_fst]; exact hlp) fun e z => by
      rw [isCoCartesianEdge_functorFamilyProj_iff v r hq]
      intro x
      have hσ := σ_naturality_apply (Δ[1] ◁ g) 0 ((x.1, x.2, z) : (Δ[1] ⊗ (M ⊗ Z) : SSet.{u}) _⦋0⦌)
      refine ((congrArg (fun φ : (Δ[1] ⊗ M) ⊗ (T ⊗ Z) ⟶ E => IsCoCartesianEdge q
        (φ.app (op ⦋1⦌) ((Δ[1] ⊗ M : SSet.{u}).σ 0 x, e, Z.σ 0 z))) hl).trans
        (congrArg (fun y => IsCoCartesianEdge q ((moduleValues F).app (op ⦋1⦌) (e, y))) hσ)).mpr ?_
      exact isCoCartesianEdge_moduleValues F e _
  exact ⟨s, by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hs, hl]⟩

omit h in
/-- The values of sections move along coCartesian edges. -/
theorem isCoCartesianEdge_sectionValues (hq : IsCoCartesianFibration q) (e : T _⦋1⦌)
    (x : (Δ[1] ⊗ M : SSet.{u}) _⦋0⦌) (y : (sectionsOver (functorFamilyProj q v r) τ) _⦋0⦌) :
    IsCoCartesianEdge q ((sectionValues r τ).app _ ((Δ[1] ⊗ M : SSet.{u}).σ 0 x, e,
      (sectionsOver (functorFamilyProj q v r) τ).σ 0 y)) :=
  (isCoCartesianEdge_functorFamilyProj_iff v r hq _).1 (isCoCartesianEdge_sectionFamily e y) x

omit h [Quasicategory K] in
/-- The edge of `Δ[1]` has coCartesian values. -/
theorem isCoCartesianEdge_pointValues (hq : IsCoCartesianFibration q)
    (g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F) (m : M _⦋0⦌) (t : T _⦋0⦌) (z : Z _⦋0⦌) :
    IsCoCartesianEdge q ((pointValues g).app _
      ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), T.σ 0 t, Z.σ 0 z)) := by
  have hσ := σ_naturality_apply g 0 ((m, z) : (M ⊗ Z : SSet.{u}) _⦋0⦌)
  refine (congrArg (fun y => IsCoCartesianEdge q ((moduleValues F).app (op ⦋1⦌)
    (T.σ 0 t, SSet.yonedaEquiv (𝟙 Δ[1]), y))) hσ).mpr ?_
  exact isCoCartesianEdge_moduleValues_edge hq t _

/-- Sections of linear functors are the values of functors into the modules of sheaves. -/
theorem exists_module_of_section (hq : IsCoCartesianFibration q)
    (s : Z ⟶ sectionsOver (functorFamilyProj q v r) τ)
    (hs : ∀ (m : M _⦋0⦌) (t : T _⦋0⦌) (z : Z _⦋0⦌),
      IsCoCartesianEdge q (((Δ[1] ⊗ M) ◁ T ◁ s ≫ sectionValues r τ).app _
        ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), T.σ 0 t, Z.σ 0 z))) :
    ∃ g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F,
      g ≫ leftModuleOfFunctor.toAlgebra (sheavesProj q w) F = fst _ _ ≫ a ∧
        pointValues g = (Δ[1] ⊗ M) ◁ T ◁ s ≫ sectionValues r τ := by
  let ρ : T ⊗ (Δ[1] ⊗ (M ⊗ Z)) ⟶ (Δ[1] ⊗ M) ⊗ (T ⊗ Z) :=
    lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))
      (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))
  let Φ := (Δ[1] ⊗ M) ◁ T ◁ s ≫ sectionValues r τ
  have hΦ : (ρ ≫ Φ) ≫ q = w ⊗ₘ markedShape ((fst _ _ ≫ a) ≫ F ≫ sheavesProj q w) := by
    rw [Category.assoc, Category.assoc, sectionValues_comp, Category.assoc, h.shape,
      ← whiskerLeft_markedShape, ← h.base]
    ext d ⟨x, t, m, z⟩
    · rfl
    · rfl
  have h₁ : T ◁ endIncl 1 (M ⊗ Z) ≫ ρ ≫ Φ = T ◁ ((fst _ _ ≫ a) ≫ F) ≫ sheafValues q w := by
    have e : T ◁ endIncl 1 (M ⊗ Z) ≫ ρ ≫ Φ =
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ M ◁ T ◁ s ≫
          endIncl 1 M ▷ _ ≫ sectionValues r τ :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [e, endIncl_sectionValues, Category.assoc, MonoidalCategory.whiskerLeft_comp T (fst M Z),
      Category.assoc, h.values]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hT (e : T _⦋1⦌) (z : (Δ[1] ⊗ (M ⊗ Z) : SSet.{u}) _⦋0⦌) :
      IsCoCartesianEdge q ((ρ ≫ Φ).app _ (e, (Δ[1] ⊗ (M ⊗ Z) : SSet.{u}).σ 0 z)) := by
    have hσ := σ_naturality_apply s 0 z.2.2
    refine (congrArg (fun y => IsCoCartesianEdge q ((sectionValues r τ).app (op ⦋1⦌)
      ((Δ[1] ⊗ M : SSet.{u}).σ 0 (z.1, z.2.1), e, y))) hσ).mpr ?_
    exact isCoCartesianEdge_sectionValues hq e _ _
  obtain ⟨g, hg, hgv⟩ := exists_module (F := F) hq (ρ ≫ Φ) (fst _ _ ≫ a) hΦ h₁ hT
    fun t z => hs z.1 t z.2
  refine ⟨g, hg, ?_⟩
  rw [pointValues, hgv]
  rfl

section Linear

variable (pA : A ⟶ NDelta.{u} 1) (P : (M ⟶ leftModuleOfFunctor (sheavesProj q w) F) → Prop)

omit h [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K] in
/-- Families of linear functors lie over `A`. -/
theorem uncurry_linearFunctorsOn_toAlgebra :
    uncurry (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P).ι ≫
      leftModuleOfFunctor.toAlgebra (sheavesProj q w) F = fst _ _ ≫ a :=
  uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left))

variable (hq : IsCoCartesianFibration q)

/-- **Linear functors into sheaves on `T` as sections over `T`**. -/
def linearSections :
    (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P : SSet.{u}) ⟶
      sectionsOver (functorFamilyProj q v r) τ :=
  (exists_section h hq (uncurry_linearFunctorsOn_toAlgebra pA P)).choose

/-- The values of the sections are those of the functors. -/
theorem linearSections_values :
    (Δ[1] ⊗ M) ◁ T ◁ linearSections h pA P hq ≫ sectionValues r τ = pointValues (uncurry
      (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P).ι) :=
  (exists_section h hq (uncurry_linearFunctorsOn_toAlgebra pA P)).choose_spec

/-- The values of the sections given by a family of linear functors. -/
theorem comp_linearSections_values
    (s : Z ⟶ (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P :
      SSet.{u})) :
    (Δ[1] ⊗ M) ◁ T ◁ (s ≫ linearSections h pA P hq) ≫ sectionValues r τ =
      pointValues (uncurry (s ≫ (linearFunctorsOn pA a _ P).ι)) := by
  rw [MonoidalClosed.uncurry_natural_left, pointValues_whiskerLeft, ← linearSections_values h,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **They are a full part of all sections**. -/
theorem isFullInclusion_linearSections : IsFullInclusion (linearSections h pA P hq) where
  mono := ⟨fun s s' hs => by
    rw [← cancel_mono (linearFunctorsOn pA a _ P).ι]
    refine MonoidalClosed.uncurry_injective (eq_of_pointValues_eq ?_ ?_)
    · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, Category.assoc,
        Category.assoc, uncurry_linearFunctorsOn_toAlgebra, whiskerLeft_fst_assoc,
        whiskerLeft_fst_assoc]
    · rw [← comp_linearSections_values h pA P hq, ← comp_linearSections_values h pA P hq, hs]⟩
  exists_lift := fun {Z} f hf => by
    let L := linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P
    obtain ⟨g, hg, hgv⟩ := exists_module_of_section h hq f fun m t z => by
      obtain ⟨s, hs⟩ := hf z
      have hσ : f.app _ (Z.σ 0 z) = (linearSections h pA P hq).app _ ((L : SSet.{u}).σ 0 s) := by
        rw [σ_naturality_apply, σ_naturality_apply, hs]
      refine (congrArg (fun y => IsCoCartesianEdge q ((sectionValues r τ).app (op ⦋1⦌)
        ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), T.σ 0 t, y))) hσ).mpr ?_
      refine (congrArg (fun φ : (Δ[1] ⊗ M) ⊗ (T ⊗ (L : SSet.{u})) ⟶ E => IsCoCartesianEdge q
        (φ.app (op ⦋1⦌) ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), T.σ 0 t, (L : SSet.{u}).σ 0 s)))
          (linearSections_values h pA P hq)).mpr ?_
      exact isCoCartesianEdge_pointValues hq _ m t s
    obtain ⟨k, hk⟩ := exists_hom_linearFunctorsOn (p := pA) (P := P) g hg fun z => by
      obtain ⟨s, hs⟩ := hf z
      have e : M ◁ (SSet.const z : Δ[0] ⟶ Z) ≫ g = M ◁ (SSet.const s : Δ[0] ⟶ _) ≫ uncurry L.ι := by
        refine eq_of_pointValues_eq ?_ ?_
        · rw [Category.assoc, Category.assoc, hg, uncurry_linearFunctorsOn_toAlgebra,
            whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
        · rw [pointValues_whiskerLeft, pointValues_whiskerLeft, hgv,
            ← linearSections_values h pA P hq, ← whiskerLeft_whiskerLeft_comp,
            ← whiskerLeft_whiskerLeft_comp, const_comp, const_comp, hs]
      have e' : lift (𝟙 M) (SSet.const z) ≫ g = (homVertexEquiv M _).symm s.1 :=
        (congrArg (fun φ => lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ) e).trans
          (homVertexEquiv_symm_family L.ι s).symm
      exact e' ▸ linearFunctorsOn_vertex s
    refine ⟨k, sections_hom_ext ?_⟩
    rw [comp_linearSections_values h pA P hq, hk, hgv]

omit h [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K] in
/-- The value of a section at a point is a linear functor exactly when the values there are
coCartesian at the edges concerned. -/
theorem sectionFamily_mem_linearObjects_iff (t : T _⦋0⦌)
    (y : (sectionsOver (functorFamilyProj q v r) τ) _⦋0⦌) :
    (MarkedPair.sectionFamily (functorFamilyProj q v r) (fst T Δ[0] ≫ τ)
      (stdSimplex.obj₀Equiv.symm 0)).app _ (t, y) ∈ linearObjects q v r ↔
      (∀ m : M _⦋0⦌, IsCoCartesianEdge q ((sectionValues r τ).app _
        ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), T.σ 0 t,
          (sectionsOver (functorFamilyProj q v r) τ).σ 0 y))) ∧
      ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ sheavesProj q v) e →
        IsCoCartesianEdge q ((sectionValues r τ).app _
          (((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e), T.σ 0 t,
            (sectionsOver (functorFamilyProj q v r) τ).σ 0 y)) := by
  have hσ := σ_naturality_apply (MarkedPair.sectionFamily (functorFamilyProj q v r)
    (fst T (Δ[0] : SSet.{u}) ≫ τ) (stdSimplex.obj₀Equiv.symm 0)) 0
      ((t, y) : (T ⊗ sectionsOver (functorFamilyProj q v r) τ : SSet.{u}) _⦋0⦌)
  have hv (x : (Δ[1] ⊗ M : SSet.{u}) _⦋1⦌) := congrArg (fun z =>
    IsCoCartesianEdge q ((functorValues q v r).app (op ⦋1⦌) (x, z))) hσ
  exact and_congr (forall_congr' fun m => Iff.of_eq (hv _).symm)
    (forall_congr' fun e => imp_congr_right fun _ => Iff.of_eq (hv _).symm)

/-- **The sections given by linear functors** are those with linear values. -/
theorem exists_linearSections_eq_iff (hpA : IsCoCartesianFibration pA)
    (hF : IsMonoidalFunctor pA (sheavesProj q w) F)
    (ha : ∀ e : M _⦋1⦌, IsCoCartesianEdge (a ≫ pA) e → IsCoCartesianEdge pA (a.app _ e))
    (hP : ∀ G, IsLinearFunctor pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) G → P G)
    (y : (sectionsOver (functorFamilyProj q v r) τ) _⦋0⦌) :
    (∃ s, (linearSections h pA P hq).app _ s = y) ↔ ∀ t : T _⦋0⦌,
      (MarkedPair.sectionFamily (functorFamilyProj q v r) (fst T Δ[0] ≫ τ)
        (stdSimplex.obj₀Equiv.symm 0)).app _ (t, y) ∈ linearObjects q v r := by
  have hn : r ≫ sheavesProj q v = a ≫ pA := by rw [← h.shape, hF.1]
  let L := linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P
  constructor
  · rintro ⟨s, rfl⟩ t
    have hσ (x : (Δ[1] ⊗ M : SSet.{u}) _⦋1⦌) : (sectionValues r τ).app (op ⦋1⦌) (x, T.σ 0 t,
        (sectionsOver (functorFamilyProj q v r) τ).σ 0 ((linearSections h pA P hq).app _ s)) =
          (pointValues (uncurry L.ι)).app (op ⦋1⦌) (x, T.σ 0 t, (L : SSet.{u}).σ 0 s) := by
      rw [← linearSections_values h pA P hq, ← σ_naturality_apply]
      rfl
    refine (sectionFamily_mem_linearObjects_iff t _).2 ⟨fun m => ?_, fun e he => ?_⟩
    · exact (congrArg (IsCoCartesianEdge q) (hσ _)).mpr (isCoCartesianEdge_pointValues hq _ m t s)
    · rw [hn] at he
      have hG := ((isCoCartesianEdge_module_iff hpA hq hF _).1
        ((linearFunctorsOn_vertex s).1.2 e he)).2 t
      refine (congrArg (IsCoCartesianEdge q) (hσ _)).mpr ((congrArg (fun y => IsCoCartesianEdge q
        ((moduleValues F).app (op ⦋1⦌) (T.σ 0 t,
          (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), y))) ?_).mp hG)
      exact (congrArg (fun φ => φ.app (op ⦋1⦌) e) (homVertexEquiv_symm_family L.ι s)).trans
        (congrArg (fun y => (uncurry L.ι).app (op ⦋1⦌) (e, y)) (const_app_one s e))
  · intro hy
    have hσ (z : (Δ[0] : SSet.{u}) _⦋0⦌) :
        (SSet.const y : Δ[0] ⟶ sectionsOver (functorFamilyProj q v r) τ).app _
          ((Δ[0] : SSet.{u}).σ 0 z) = (sectionsOver (functorFamilyProj q v r) τ).σ 0 y :=
      const_app_one y _
    have hyt (t : T _⦋0⦌) := (sectionFamily_mem_linearObjects_iff t y).1 (hy t)
    obtain ⟨g, hg, hgv⟩ := exists_module_of_section h hq (SSet.const y : Δ[0] ⟶ _) fun m t z =>
      (congrArg (fun y => IsCoCartesianEdge q ((sectionValues r τ).app (op ⦋1⦌)
        ((SSet.yonedaEquiv (𝟙 Δ[1]), M.σ 0 m), T.σ 0 t, y))) (hσ z)).mpr ((hyt t).1 m)
    have hlin (z : (Δ[0] : SSet.{u}) _⦋0⦌) : IsLinearFunctor pA a
        (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) (lift (𝟙 M) (SSet.const z) ≫ g) := by
      have hG : (lift (𝟙 M) (SSet.const z) ≫ g) ≫ leftModuleOfFunctor.toAlgebra _ F = a := by
        rw [Category.assoc, hg, lift_fst_assoc, Category.id_comp]
      refine ⟨hG, fun e he => (isCoCartesianEdge_module_iff hpA hq hF _).2 ⟨?_, fun t => ?_⟩⟩
      · exact (congrArg (fun φ : M ⟶ A => IsCoCartesianEdge pA (φ.app (op ⦋1⦌) e)) hG).mpr
          (ha e he)
      · let x : (Δ[1] ⊗ M : SSet.{u}) _⦋1⦌ :=
          ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)
        have h₁ : (lift (𝟙 M) (SSet.const z) ≫ g).app (op ⦋1⦌) e =
            g.app _ (e, (Δ[0] : SSet.{u}).σ 0 z) :=
          congrArg (fun y => g.app (op ⦋1⦌) (e, y)) (const_app_one z e)
        have h₂ := congrArg (fun φ : (Δ[1] ⊗ M) ⊗ (T ⊗ Δ[0]) ⟶ E =>
          φ.app (op ⦋1⦌) (x, T.σ 0 t, (Δ[0] : SSet.{u}).σ 0 z)) hgv
        have h₃ := congrArg (fun y => (sectionValues r τ).app (op ⦋1⦌) (x, T.σ 0 t, y)) (hσ z)
        refine (congrArg (fun y => IsCoCartesianEdge q ((moduleValues F).app (op ⦋1⦌) (T.σ 0 t,
          (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), y))) h₁).mpr
            ((congrArg (IsCoCartesianEdge q) (h₂.trans h₃)).mpr ((hyt t).2 e (hn ▸ he)))
    obtain ⟨k, hk⟩ := exists_hom_linearFunctorsOn (p := pA) (P := P) g hg fun z =>
      ⟨hlin z, hP _ (hlin z)⟩
    refine ⟨k.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    have e : k ≫ linearSections h pA P hq = SSet.const y := sections_hom_ext (by
      rw [comp_linearSections_values h pA P hq, hk, hgv])
    exact (congrArg (fun φ : Δ[0] ⟶ sectionsOver (functorFamilyProj q v r) τ =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) e).trans (const_app_zero _ _)

/-- **Linear functors into sheaves on `T` are the sections over `T` of the family of linear
functors.** -/
theorem exists_isIso_linearSections (hpA : IsCoCartesianFibration pA)
    (hF : IsMonoidalFunctor pA (sheavesProj q w) F)
    (ha : ∀ e : M _⦋1⦌, IsCoCartesianEdge (a ≫ pA) e → IsCoCartesianEdge pA (a.app _ e))
    (hP : ∀ G, IsLinearFunctor pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) G → P G) :
    ∃ Θ : (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P : SSet.{u}) ⟶
        sectionsOver ((InfinityCat.fullSubcomplex _ (linearObjects q v r)).ι ≫
          functorFamilyProj q v r) τ,
      IsIso Θ ∧ (T ◁ Θ ≫ MarkedPair.sectionFamily _ (fst T Δ[0] ≫ τ)
          (stdSimplex.obj₀Equiv.symm 0)) ≫ (InfinityCat.fullSubcomplex _ (linearObjects q v r)).ι =
        T ◁ linearSections h pA P hq ≫ MarkedPair.sectionFamily _ (fst T Δ[0] ≫ τ)
          (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨j, hj, hji, hjv⟩ := exists_fullSections (isCoCartesianFibration_functorFamilyProj v r hq)
    (isPushforwardClosed_linearObjects v r hq) τ
  obtain ⟨Θ, hΘ, hΘj⟩ := exists_isIso_of_isFullInclusion
    (isFullInclusion_linearSections h pA P hq) hji fun y =>
      (exists_linearSections_eq_iff h pA P hq hpA hF ha hP y).trans (hjv y).symm
  exact ⟨Θ, hΘ, by rw [Category.assoc, ← hj, ← MonoidalCategory.whiskerLeft_comp_assoc, hΘj]⟩

end Linear

end FurtherTheorems.PerfectTransforms

end

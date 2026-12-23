import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFamilyFibration

/-!
# Commutative algebras in sections are sections of algebras

Let `v` send the points of `K` to semifree algebras.  A commutative algebra in the pointwise
tensor product of coCartesian families of modules over `v` is the same as a coCartesian section
over `v` of the family of commutative algebras in modules: both are arrays of modules indexed by
a point of `K` and a pointed finite set, coCartesian along `K` and along inert maps.

## Main definitions and results

* `LanglandsSpectral.IsAlgebraArray v F`: the arrays.
* `LanglandsSpectral.algebrasInSectionsIso v`: the isomorphism.
* `LanglandsSpectral.algebrasInSectionsIso_forget`: it keeps underlying modules.
* `LanglandsSpectral.algebrasInSectionsIso_naturality`: it commutes with restriction.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- An exchange of the first two of three factors. -/
abbrev middleSwap (A B L : SSet.{u + 1}) : A ⊗ (B ⊗ L) ⟶ B ⊗ (A ⊗ L) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- Exchanging twice does nothing. -/
theorem middleSwap_middleSwap (A B L : SSet.{u + 1}) :
    middleSwap A B L ≫ middleSwap B A L = 𝟙 _ := by
  ext d x <;> rfl

/-- The exchange is natural in the last factor. -/
theorem middleSwap_naturality (A B : SSet.{u + 1}) {L L' : SSet.{u + 1}} (g : L ⟶ L') :
    A ◁ (B ◁ g) ≫ middleSwap A B L' = middleSwap A B L ≫ B ◁ (A ◁ g) := by
  ext d x <;> rfl

variable (k) in
/-- The family of tuples of modules of the family of algebras. -/
abbrev algebraTuples : NFin.{u + 1} ⊗ (algebraFamily k : SSet.{u + 1}) ⟶ moduleFamily k :=
  MonoidalClosed.uncurry (algebraFamilyFunctor k)

/-- The tuples lie over the algebra and the position. -/
theorem algebraTuples_comp :
    algebraTuples k ≫ moduleFamilyProj k =
      NFin.{u + 1} ◁ algebraFamilyProj k ≫ (β_ NFin.{u + 1} (DGAlgebra k)).hom := by
  rw [algebraTuples, ← MonoidalClosed.uncurry_natural_right, algebraFamilyFunctor_comp,
    MonoidalClosed.uncurry_natural_left, constantBase, MonoidalClosed.uncurry_curry]

/-- The tuples of an algebra have coCartesian inert edges. -/
theorem isCoCartesianEdge_algebraTuples {e : NFin.{u + 1} _⦋1⦌} (he : NFin.IsInertEdge e)
    (z : (algebraFamily k : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((algebraTuples k).app _ (e, (algebraFamily k : SSet.{u + 1}).σ 0 z)) := by
  have h := z.2.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  have hz : (algebraFamilyFunctor k).app _ z =
      (fst ((ihom NFin.{u + 1}).obj (moduleFamily k)) (DGAlgebra k)).app _ z.1 := rfl
  refine cast (congrArg (IsCoCartesianEdge _) ?_) (h e he)
  rw [← hz, homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply]
  exact congrArg (fun w => (algebraTuples k).app _ (e, w)) (const_app_one z e)

/-- Tuples over an algebra and a position with coCartesian inert edges are those of a map to the
family of algebras. -/
theorem exists_hom_algebraFamily {L : SSet.{u + 1}} (G : NFin.{u + 1} ⊗ L ⟶ moduleFamily k)
    (c : L ⟶ DGAlgebra k)
    (hG : G ≫ moduleFamilyProj k = NFin.{u + 1} ◁ c ≫ (β_ NFin.{u + 1} (DGAlgebra k)).hom)
    (hI : ∀ (y : L _⦋0⦌) e, NFin.IsInertEdge e →
      IsCoCartesianEdge (moduleFamilyProj k) (G.app _ (e, L.σ 0 y))) :
    ∃ h : L ⟶ (algebraFamily k : SSet.{u + 1}),
      NFin.{u + 1} ◁ h ≫ algebraTuples k = G ∧ h ≫ algebraFamilyProj k = c := by
  have hc : MonoidalClosed.curry G ≫ (ihom NFin.{u + 1}).map (moduleFamilyProj k) =
      c ≫ constantBase k := by
    rw [← MonoidalClosed.curry_natural_right, hG, MonoidalClosed.curry_natural_left]
  have hle : Subcomplex.range (lift (MonoidalClosed.curry G) c) ≤ algebraFamily k := by
    rintro d _ ⟨y, rfl⟩
    refine show _ ∧ _ from ⟨?_, fun w => ?_⟩
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hc d) y
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
      exact h
    show ((ihom NFin.{u + 1}).obj (moduleFamily k)).map w.op
      ((MonoidalClosed.curry G).app d y) ∈ inertFamilies k
    rw [← NatTrans.naturality_apply]
    intro e he
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      NatTrans.comp_app_apply]
    exact cast (congrArg (fun z => IsCoCartesianEdge _ (G.app _ (e, z)))
      (const_app_one (L.map w.op y) e).symm) (hI _ e he)
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← MonoidalClosed.uncurry_natural_left, algebraFamilyFunctor, Subcomplex.lift_ι_assoc,
      lift_fst, MonoidalClosed.uncurry_curry]
  · rw [algebraFamilyProj, Subcomplex.lift_ι_assoc, lift_snd]

/-- Maps to the family of algebras are determined by their tuples and algebras. -/
theorem algebraFamily_hom_ext {L : SSet.{u + 1}} {h h' : L ⟶ (algebraFamily k : SSet.{u + 1})}
    (e₁ : NFin.{u + 1} ◁ h ≫ algebraTuples k = NFin.{u + 1} ◁ h' ≫ algebraTuples k)
    (e₂ : h ≫ algebraFamilyProj k = h' ≫ algebraFamilyProj k) : h = h' := by
  rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left] at e₁
  refine (cancel_mono (algebraFamily k).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa only [Category.assoc] using MonoidalClosed.uncurry_injective e₁
  · simpa only [Category.assoc] using e₂

variable [Algebra ℚ k]

/-- An edge of the family of algebras is coCartesian exactly when its values are. -/
theorem isCoCartesianEdge_algebraFamily_iff (e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (algebraFamilyProj k) e ↔ ∀ l : NFin.{u + 1} _⦋0⦌,
      IsCoCartesianEdge (moduleFamilyProj k)
        ((algebraTuples k).app _ (NFin.{u + 1}.σ 0 l, e)) := by
  have hval : ∀ l (w : (algebraFamily k : SSet.{u + 1}) _⦋1⦌),
      ((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
        (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ w) =
        (algebraTuples k).app _ (NFin.{u + 1}.σ 0 l, w) := fun l w => by
    rw [algebraTuples, MonoidalClosed.uncurry_eq, NatTrans.comp_app_apply]
    rfl
  refine ⟨fun he l => ?_, fun h =>
    isCoCartesianEdge_algebraFamily k e fun l => (hval l e) ▸ h l⟩
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := hp.1
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  obtain ⟨x, hx⟩ : ∃ x, x = (algebraFamily k : SSet.{u + 1}).δ 1 e := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = (algebraFamilyProj k).app _ e := ⟨_, rfl⟩
  have hxf : (DGAlgebra k).δ 1 f = (algebraFamilyProj k).app _ x := by
    rw [hx, hf]
    exact (δ_naturality_apply (algebraFamilyProj k) 1 e).symm
  obtain ⟨g, hg₁, hgf, hg⟩ := hq.exists_ihom_lift
    NFin.{u + 1} ((algebraFamilyFunctor k).app _ x) ((constantBase k).app _ f) (by
      refine (δ_naturality_apply (constantBase k) 1 f).symm.trans ((congrArg _ hxf).trans ?_)
      exact
        (ConcreteCategory.congr_hom (NatTrans.congr_app (algebraFamilyFunctor_comp k) _) x).symm)
  have hsrc : ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 1 g ∈ inertFamilies k := by
    rw [hg₁]
    have h := x.2.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  let e₀ : ((ihom NFin.{u + 1}).obj (moduleFamily k) ⊗ DGAlgebra k : SSet.{u + 1}) _⦋1⦌ := (g, f)
  have hmem : e₀ ∈ (algebraFamily k).obj (op ⦋1⦌) := by
    refine show _ ∧ _ from ⟨hgf, mem_fullSubcomplex_of_edge (Edge.mk' g) hsrc
      (mem_inertFamilies_of_coCartesian k g hg hsrc)⟩
  let h : (algebraFamily k : SSet.{u + 1}) _⦋1⦌ := ⟨e₀, hmem⟩
  have hh₁ : (algebraFamily k : SSet.{u + 1}).δ 1 h = x := Subtype.ext (Prod.ext hg₁ hxf)
  have hhg : ∀ l, IsCoCartesianEdge (moduleFamilyProj k)
      ((algebraTuples k).app _ (NFin.{u + 1}.σ 0 l, h)) := fun l => (hval l h) ▸ hg l
  have hhc := isCoCartesianEdge_algebraFamily k h hg
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hhc.exists_two_simplex e (hx.symm.trans hh₁.symm)
    ((DGAlgebra k).σ 1 f) ((δ_comp_σ_succ_apply (i := 1) _).trans rfl)
    ((δ_comp_σ_self_apply (i := 1) _).trans hf)
  have hr : IsCoCartesianEdge (algebraFamilyProj k)
      ((algebraFamily k : SSet.{u + 1}).δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle inferInstance σ (hσ₂ ▸ hhc) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := (DGAlgebra k).δ 0 f)
    ((δ_naturality_apply (algebraFamilyProj k) 0 σ).trans ((congrArg _ hσ).trans
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)))
  let c : (algebraFamily k : SSet.{u + 1}) ⟶ moduleFamily k :=
    lift (SSet.const l) (𝟙 _) ≫ algebraTuples k
  have hc : ∀ w, c.app _ w = (algebraTuples k).app _ (NFin.{u + 1}.σ 0 l, w) := fun w =>
    congrArg (fun z => (algebraTuples k).app _ (z, w)) (const_app_one l w)
  rw [← hc, ← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂, hc]
    exact hhg l
  · rw [← δ_naturality_apply]
    intro n σ₀ τ w hd
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(I.map c).ofEq hd.symm⟩

variable {K : SSet.{u + 1}} (v : K ⟶ DGAlgebra k)

/-- An array of modules over `v` and pointed finite sets that is coCartesian along `K` and along
inert maps. -/
structure IsAlgebraArray {L : SSet.{u + 1}}
    (F : K ⊗ (NFin.{u + 1} ⊗ L) ⟶ moduleFamily k) : Prop where
  over : F ≫ moduleFamilyProj k = K ◁ fst _ _ ≫ v ▷ NFin.{u + 1}
  point : ∀ (e : K _⦋1⦌) (n : NFin.{u + 1} _⦋0⦌) (y : L _⦋0⦌),
    IsCoCartesianEdge (moduleFamilyProj k) (F.app _ (e, (NFin.{u + 1}.σ 0 n, L.σ 0 y)))
  inert : ∀ (x : K _⦋0⦌) (e : NFin.{u + 1} _⦋1⦌), NFin.IsInertEdge e → ∀ y : L _⦋0⦌,
    IsCoCartesianEdge (moduleFamilyProj k) (F.app _ (K.σ 0 x, (e, L.σ 0 y)))

/-- The commutative algebras in the coCartesian families of modules over `v`. -/
abbrev algebrasInSections : SSet.{u + 1} :=
  commutativeAlgebras (coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1}))

/-- The family of sheaves of the algebras. -/
abbrev algebraSheaves : NFin.{u + 1} ⊗ algebrasInSections v ⟶
    (coCartesianSections (moduleFamilyProj k) (v ▷ NFin.{u + 1}) : SSet.{u + 1}) :=
  MonoidalClosed.uncurry (operadAlgebras (𝟙 NFin.{u + 1}) _).ι

/-- The array of the algebras. -/
abbrev algebrasArray : K ⊗ (NFin.{u + 1} ⊗ algebrasInSections v) ⟶ moduleFamily k :=
  K ◁ algebraSheaves v ≫ familiesMap (moduleFamilyProj k) (v ▷ NFin.{u + 1})

omit [Algebra ℚ k] in
/-- The sheaves lie over the positions. -/
theorem algebraSheaves_comp :
    algebraSheaves v ≫ coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1}) =
      fst _ _ := by
  have h := uncurry_sections_comp (π := coCartesianSectionsProj (moduleFamilyProj k)
    (v ▷ NFin.{u + 1})) (u := 𝟙 NFin.{u + 1})
    (Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 NFin.{u + 1}) _ ≤ sections _ _))
  rw [Category.comp_id] at h
  exact h

/-- The coCartesian edges of families of modules over `v` are pointwise. -/
theorem isCoCartesianEdge_sectionsProj_iff
    (e : (coCartesianSections (moduleFamilyProj k) (v ▷ NFin.{u + 1}) : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})) e ↔
      ∀ x : K _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
        ((familiesMap (moduleFamilyProj k) (v ▷ NFin.{u + 1})).app _ (K.σ 0 x, e)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  exact (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj_iff e

/-- The array of the algebras is coCartesian along `K` and inert maps. -/
theorem isAlgebraArray_algebrasArray : IsAlgebraArray v (algebrasArray v) where
  over := by
    rw [Category.assoc, familiesMap_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      algebraSheaves_comp]
  point e n y := by
    have h := isCoCartesianEdge_uncurry_coCartesianFamilies (algebraSheaves v) e
      ((n, y) : (NFin.{u + 1} ⊗ algebrasInSections v : SSet.{u + 1}) _⦋0⦌)
    rw [uncurry_eq_familiesMap] at h
    exact h
  inert x e he y := by
    have hy := (vertex_mem_fullSubcomplex_iff _).1 y.2.2
    have hc := (hy.2 e ⟨he, isCoCartesianEdge_id e⟩).2
    rw [show y.1 = (operadAlgebras (𝟙 NFin.{u + 1}) _).ι.app _ y from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply] at hc
    refine (isCoCartesianEdge_sectionsProj_iff v _).1 ?_ x
    exact cast (congrArg (fun z => IsCoCartesianEdge _ ((algebraSheaves v).app _ (e, z)))
      (const_app_one y e)) hc

/-- An array is that of a unique map to the algebras. -/
theorem exists_hom_algebrasInSections {L : SSet.{u + 1}}
    {F : K ⊗ (NFin.{u + 1} ⊗ L) ⟶ moduleFamily k} (hF : IsAlgebraArray v F) :
    ∃ h : L ⟶ algebrasInSections v, K ◁ (NFin.{u + 1} ◁ h) ≫ algebrasArray v = F := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies F (fst _ _) hF.over
    fun e ⟨n, y⟩ => hF.point e n y
  rw [uncurry_eq_familiesMap] at h₁
  obtain ⟨g, hg⟩ : ∃ g : L ⟶ algebrasInSections v,
      MonoidalClosed.uncurry (g ≫ (operadAlgebras (𝟙 NFin.{u + 1}) _).ι) = h :=
    exists_hom_sectionsWith
    (π := coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})) (m := 𝟙 NFin.{u + 1})
    (P := IsOperadMap (𝟙 _) (coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})))
    h (by rw [h₂, Category.comp_id]) fun y => by
      refine ⟨by rw [Category.assoc, h₂, lift_fst], fun e he => ?_⟩
      have e₀ : (lift (𝟙 NFin.{u + 1}) (SSet.const y) ≫ h).app _ e = h.app _ (e, L.σ 0 y) :=
        congrArg (fun z => h.app _ (e, z)) (const_app_one y e)
      rw [e₀]
      refine ⟨?_, (isCoCartesianEdge_sectionsProj_iff v _).2 fun x => ?_⟩
      · refine cast (congrArg NFin.IsInertEdge ?_) he.1
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _)
          ((e, L.σ 0 y) : (NFin.{u + 1} ⊗ L : SSet.{u + 1}) _⦋1⦌)).symm
      · exact cast (congrArg (IsCoCartesianEdge _) (ConcreteCategory.congr_hom
          (NatTrans.congr_app h₁ _)
          ((K.σ 0 x, (e, L.σ 0 y)) : (K ⊗ (NFin.{u + 1} ⊗ L) : SSet.{u + 1}) _⦋1⦌)).symm)
          (hF.inert x e he.1 y)
  refine ⟨g, ?_⟩
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, algebraSheaves,
    ← MonoidalClosed.uncurry_natural_left g, hg, h₁]

omit [Algebra ℚ k] in
/-- Maps to the algebras are determined by their arrays. -/
theorem algebrasInSections_hom_ext {L : SSet.{u + 1}} {g g' : L ⟶ algebrasInSections v}
    (e : K ◁ (NFin.{u + 1} ◁ g) ≫ algebrasArray v =
      K ◁ (NFin.{u + 1} ◁ g') ≫ algebrasArray v) : g = g' := by
  refine (cancel_mono (operadAlgebras (𝟙 NFin.{u + 1}) _).ι).1
    (MonoidalClosed.uncurry_injective (coCartesianFamilies_hom_ext ?_ ?_))
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc]
    exact e
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      Category.assoc, Category.assoc]
    change _ ≫ algebraSheaves v ≫ coCartesianSectionsProj _ _ =
      _ ≫ algebraSheaves v ≫ coCartesianSectionsProj _ _
    rw [algebraSheaves_comp, whiskerLeft_fst, whiskerLeft_fst]

/-- The family of the sections of algebras over `v`. -/
abbrev sectionsAlgebras :
    K ⊗ MarkedPair.sectionsOver (algebraFamilyProj k) v ⟶ (algebraFamily k : SSet.{u + 1}) :=
  MarkedPair.sectionFamily (algebraFamilyProj k) (fst K Δ[0] ≫ v)
    (stdSimplex.obj₀Equiv.symm 0)

/-- The array of the sections of algebras. -/
abbrev sectionsArray :
    K ⊗ (NFin.{u + 1} ⊗ MarkedPair.sectionsOver (algebraFamilyProj k) v) ⟶ moduleFamily k :=
  middleSwap _ _ _ ≫ NFin.{u + 1} ◁ sectionsAlgebras v ≫ algebraTuples k

omit [Algebra ℚ k] in
/-- The sections lie over `v`. -/
theorem sectionsAlgebras_comp : sectionsAlgebras v ≫ algebraFamilyProj k = fst _ _ ≫ v := by
  rw [MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst]

/-- The array of the sections of algebras is coCartesian along `K` and inert maps. -/
theorem isAlgebraArray_sectionsArray : IsAlgebraArray v (sectionsArray v) where
  over := by
    rw [Category.assoc, Category.assoc, algebraTuples_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, sectionsAlgebras_comp]
    ext d x <;> rfl
  point e n y := (isCoCartesianEdge_algebraFamily_iff _).1
    (MarkedPair.isCoCartesianEdge_sectionFamily e y) n
  inert x e he y := cast (congrArg (fun z => IsCoCartesianEdge _ ((algebraTuples k).app _ (e, z)))
    (σ_naturality_apply (sectionsAlgebras v) 0 (x, y)).symm)
    (isCoCartesianEdge_algebraTuples he _)

/-- An array is that of a map to the sections of algebras. -/
theorem exists_hom_sectionsAlgebras {L : SSet.{u + 1}}
    {F : K ⊗ (NFin.{u + 1} ⊗ L) ⟶ moduleFamily k} (hF : IsAlgebraArray v F) :
    ∃ h : L ⟶ MarkedPair.sectionsOver (algebraFamilyProj k) v,
      K ◁ (NFin.{u + 1} ◁ h) ≫ sectionsArray v = F := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_hom_algebraFamily (middleSwap _ _ _ ≫ F) (fst _ _ ≫ v) (by
    rw [Category.assoc, hF.over]
    ext d x <;> rfl) fun ⟨x, y⟩ e he => hF.inert x e he y
  obtain ⟨h, hh⟩ := MarkedPair.exists_hom_sectionsAt (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) g (by rw [hg₂, MarkedPair.baseAt_fst]) fun e y =>
      (isCoCartesianEdge_algebraFamily_iff _).2 fun n => cast (congrArg (IsCoCartesianEdge _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ _)
          ((NFin.{u + 1}.σ 0 n, (e, L.σ 0 y)) :
            (NFin.{u + 1} ⊗ (K ⊗ L) : SSet.{u + 1}) _⦋1⦌)).symm) (hF.point e n y)
  refine ⟨h, ?_⟩
  rw [← Category.assoc, middleSwap_naturality, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hh, hg₁, ← Category.assoc, middleSwap_middleSwap,
    Category.id_comp]

omit [Algebra ℚ k] in
/-- Maps to the sections of algebras are determined by their arrays. -/
theorem sectionsAlgebras_hom_ext {L : SSet.{u + 1}}
    {g g' : L ⟶ MarkedPair.sectionsOver (algebraFamilyProj k) v}
    (e : K ◁ (NFin.{u + 1} ◁ g) ≫ sectionsArray v =
      K ◁ (NFin.{u + 1} ◁ g') ≫ sectionsArray v) : g = g' := by
  refine MarkedPair.sectionsAt_hom_ext (algebraFamily_hom_ext ?_ ?_)
  · have : IsIso (middleSwap K NFin.{u + 1} L) :=
      ⟨middleSwap _ _ _, middleSwap_middleSwap _ _ _, middleSwap_middleSwap _ _ _⟩
    rw [← cancel_epi (middleSwap K NFin.{u + 1} L)]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← reassoc_of% (middleSwap_naturality K NFin.{u + 1} g),
      ← reassoc_of% (middleSwap_naturality K NFin.{u + 1} g')]
    exact e
  · rw [Category.assoc, Category.assoc, sectionsAlgebras_comp]
    ext d x
    rfl

/-- **Commutative algebras in sections are sections of algebras.** -/
def algebrasInSectionsIso :
    algebrasInSections v ≅ MarkedPair.sectionsOver (algebraFamilyProj k) v where
  hom := (exists_hom_sectionsAlgebras v (isAlgebraArray_algebrasArray v)).choose
  inv := (exists_hom_algebrasInSections v (isAlgebraArray_sectionsArray v)).choose
  hom_inv_id := algebrasInSections_hom_ext v (by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      (exists_hom_algebrasInSections v (isAlgebraArray_sectionsArray v)).choose_spec,
      (exists_hom_sectionsAlgebras v (isAlgebraArray_algebrasArray v)).choose_spec]
    simp)
  inv_hom_id := sectionsAlgebras_hom_ext v (by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      (exists_hom_sectionsAlgebras v (isAlgebraArray_algebrasArray v)).choose_spec,
      (exists_hom_algebrasInSections v (isAlgebraArray_sectionsArray v)).choose_spec]
    simp)

/-- The isomorphism keeps arrays. -/
theorem algebrasInSectionsIso_array :
    K ◁ (NFin.{u + 1} ◁ (algebrasInSectionsIso v).hom) ≫ sectionsArray v = algebrasArray v :=
  (exists_hom_sectionsAlgebras v (isAlgebraArray_algebrasArray v)).choose_spec

/-- **The isomorphism keeps underlying modules.** -/
theorem algebrasInSectionsIso_forget :
    K ◁ (commutativeAlgebraForget
        (coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})) ≫
          (underlying (coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1}))).ι) ≫
        familiesMap (moduleFamilyProj k) (v ▷ NFin.{u + 1}) =
      K ◁ (algebrasInSectionsIso v).hom ≫ sectionsAlgebras v ≫ algebraFamilyForget k := by
  have h := congrArg (K ◁ lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 _) ≫ ·)
    (algebrasInSectionsIso_array v)
  refine Eq.trans ?_ (h.symm.trans ?_)
  ext d x
  rfl
  · rw [algebraFamilyForget, evalVertex]
    ext d x
    rfl

/-- **The isomorphism commutes with restriction along a map of points.**  A map of algebras with
the restricted array corresponds to the restriction of sections. -/
theorem algebrasInSectionsIso_naturality {K' : SSet.{u + 1}} {v' : K' ⟶ DGAlgebra k} (j : K' ⟶ K)
    (hj : j ≫ v = v') {Φ : algebrasInSections v ⟶ algebrasInSections v'}
    (hΦ : K' ◁ (NFin.{u + 1} ◁ Φ) ≫ algebrasArray v' = j ▷ _ ≫ algebrasArray v) :
    Φ ≫ (algebrasInSectionsIso v').hom =
      (algebrasInSectionsIso v).hom ≫ MarkedPair.restriction (algebraFamilyProj k) j hj := by
  refine sectionsAlgebras_hom_ext v' ?_
  have hR : K' ◁ (NFin.{u + 1} ◁ MarkedPair.restriction (algebraFamilyProj k) j hj) ≫
      sectionsArray v' = j ▷ _ ≫ sectionsArray v := by
    rw [sectionsArray, ← Category.assoc, middleSwap_naturality, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, MarkedPair.restriction_family]
    ext d x
    rfl
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    algebrasInSectionsIso_array, hΦ, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, hR, whisker_exchange_assoc,
    algebrasInSectionsIso_array]

end LanglandsSpectral

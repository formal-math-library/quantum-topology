import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SingleBundle
import Canon.Lemmas.LanglandsSpectral.CF.RightAdjointOnFibres

/-!
# Chains over the module without labels and bundles with roots

The chains over tuples with the module without labels alone are equivalent to the bundles with
roots, compatibly with the algebras and the operations.

## Main definitions

* `LanglandsTheory.BundleLevel.chains`: the chains of the bundles with roots.
* `LanglandsTheory.BundleLevel.gerbeMap`, `gerbeUnit`: the bundle with root of the chain of one, and
  its comparison with the identity.
* `LanglandsTheory.BundleLevel.counit`: the comparison of a chain with that of its bundle with root.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  DerivedGeometry
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace LanglandsTheory.BundleLevel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The chains of bundles with roots**, among those over the module without labels alone. -/
def chains : SquareRootPoint L ⥤ (HeckeChain.IsBunLevel χ hχ).FullSubcategory :=
  (HeckeChain.IsBunLevel χ hχ).lift (SingleBundle.functor ⋙ Collage.inclLeft)
    fun _ => ⟨rfl, rfl⟩

/-- The comparison of a bundle with root with that of its chain, as a transformation. -/
def unit : 𝟭 (SquareRootPoint L) ⟶ chains χ hχ ⋙ HeckeChain.bunRoots χ hχ where
  app P := SingleBundle.toStart P
  naturality {P Q} f := by
    refine ((congrArg (SingleBundle.toStart P ≫ ·) (SingleBundle.root_map f
      (PlainChain.cut_eq (SingleBundle.isPlain_rootedChain P) _ _))).trans ?_).symm
    exact IsIso.hom_inv_id_assoc (SingleBundle.toStart P) _

/-- The bundle with root of the chain of a bundle with root keeps the algebras. -/
theorem chains_bunRoots_base :
    (chains χ hχ ⋙ HeckeChain.bunRoots χ hχ) ⋙ SquareRootPoint.base L = SquareRootPoint.base L := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun P Q f => heq_of_eq ?_
  have hn := congrArg (SquareRootPoint.base L).map ((unit χ hχ).naturality f)
  simp only [Functor.map_comp, Functor.id_map] at hn
  have h : ∀ R : SquareRootPoint L,
      (SquareRootPoint.base L).map ((unit χ hχ).app R) = 𝟙 R.point.algebra :=
    fun R => SingleBundle.map_toCut R.point _
  rw [h P, h Q] at hn
  exact ((Category.id_comp _).symm.trans (hn.symm.trans (Category.comp_id _)))

/-- The bundle with root of the chain of a bundle with root, over algebras. -/
def gerbeMap : (squareRootGerbe L).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory where
  toFunctor := chains χ hχ ⋙ HeckeChain.bunRoots χ hχ
  w := chains_bunRoots_base χ hχ

/-- **The comparison with the identity**, over algebras. -/
def gerbeUnit : BasedFunctor.id (squareRootGerbe L).toBasedCategory ⟶ gerbeMap χ hχ where
  toNatTrans := unit χ hχ
  isHomLift' P := IsHomLift.of_fac' (squareRootGerbe L).p _ _ rfl rfl
    ((SingleBundle.map_toCut P.point _).trans (by simp; rfl))

/-- The operation of a chain over the module without labels alone is plain. -/
theorem isPlain_of_isBunLevel {A : RootedGlobalChain.{u, u + 1} L}
    (h : HeckeChain.IsBunLevel χ hχ (Collage.left A : HeckeChain χ hχ)) :
    PlainChain.IsPlain A.chain.operation :=
  h

/-- A chain over the module without labels alone to that of its bundle with root. -/
theorem exists_toChain {A : RootedGlobalChain.{u, u + 1} L}
    (h : HeckeChain.IsBunLevel χ hχ (Collage.left A : HeckeChain χ hχ)) :
    ∃ (f : A ⟶ SingleBundle.rootedChain (A.rootPoint (GlobalCut.start A.chain.operation)))
      (e : GlobalCut.start A.chain.operation =
        (SingleBundle.cut (A.rootPoint (GlobalCut.start A.chain.operation)).point).lift
          f.chain.operation),
      f.root e = SingleBundle.toStart (A.rootPoint (GlobalCut.start A.chain.operation)) :=
  PlainChain.exists_hom (isPlain_of_isBunLevel χ hχ h) (SingleBundle.isPlain_rootedChain _) _ _ _

/-- The comparison of a chain with that of its bundle with root. -/
def counitApp (c : (HeckeChain.IsBunLevel χ hχ).FullSubcategory) :
    c.obj ⟶ ((HeckeChain.bunRoots χ hχ ⋙ chains χ hχ).obj c).obj :=
  match c with
  | ⟨.left _, h⟩ => (Collage.inclLeft (P := partMaps χ hχ)).map (exists_toChain χ hχ h).choose
  | ⟨.right (.inl B), h⟩ => (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  | ⟨.right (.inr s), h⟩ => (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- **The comparison of chains with those of their bundles with roots.** -/
def counit : (HeckeChain.IsBunLevel χ hχ).ι ⟶
    HeckeChain.bunRoots χ hχ ⋙ chains χ hχ ⋙ (HeckeChain.IsBunLevel χ hχ).ι where
  app := counitApp χ hχ
  naturality {c c'} g := by
    obtain ⟨c, hc⟩ := c
    obtain ⟨c', hc'⟩ := c'
    rcases c with A | B | s
    · rcases c' with A' | B | s
      · obtain ⟨e, he⟩ := (exists_toChain χ hχ hc).choose_spec
        obtain ⟨e', he'⟩ := (exists_toChain χ hχ hc').choose_spec
        let f : A ⟶ A' := g.hom
        let P := A.rootPoint (GlobalCut.start A.chain.operation)
        let P' := A'.rootPoint (GlobalCut.start A'.chain.operation)
        have hA := isPlain_of_isBunLevel χ hχ hc
        have eg : GlobalCut.start A.chain.operation =
            (GlobalCut.start A'.chain.operation).lift f.chain.operation :=
          PlainChain.cut_eq hA _ _
        let r : P ⟶ P' := f.root eg
        have em : SingleBundle.cut P.point = (SingleBundle.cut P'.point).lift
            (SingleBundle.functor.map r).chain.operation :=
          PlainChain.cut_eq (SingleBundle.isPlain_rootedChain P) _ _
        have k₁ : GlobalCut.start A.chain.operation = (SingleBundle.cut P'.point).lift
            (RootedGlobalChain.Hom.comp f (exists_toChain χ hχ hc').choose).chain.operation :=
          PlainChain.cut_eq hA _ _
        have k₂ : GlobalCut.start A.chain.operation = (SingleBundle.cut P'.point).lift
            (RootedGlobalChain.Hom.comp (exists_toChain χ hχ hc).choose
              (SingleBundle.functor.map r)).chain.operation :=
          PlainChain.cut_eq hA _ _
        refine PlainChain.hom_ext hA (SingleBundle.isPlain_rootedChain P') k₁ k₂ ?_
        refine (RootedGlobalChain.Hom.comp_root _ _ k₁ eg e').trans
          (Eq.trans ?_ (RootedGlobalChain.Hom.comp_root _ _ k₂ e em).symm)
        refine (congrArg (f.root eg ≫ ·) he').trans (Eq.trans ?_
          (congrArg₂ (· ≫ ·) he (SingleBundle.root_map r em)).symm)
        exact (IsIso.hom_inv_id_assoc (SingleBundle.toStart P) _).symm
      · exact (HeckeChain.isEmpty_colours hc'.2).1.elim B.operation.root
      · exact (HeckeChain.isEmpty_colours hc'.2).2.elim s.1.root
    · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root

/-- The comparison of a chain is constant on operations and algebras. -/
theorem toBase_counit (c : (HeckeChain.IsBunLevel χ hχ).FullSubcategory) :
    HEq ((HeckeChain.toBase χ hχ).map ((counit χ hχ).app c))
      (𝟙 ((HeckeChain.toBase χ hχ).obj c.obj)) := by
  obtain ⟨c, hc⟩ := c
  rcases c with A | B | s
  · obtain ⟨e, he⟩ := (exists_toChain χ hχ hc).choose_spec
    obtain ⟨⟨⟨s, t, o⟩, R, x, T, res, hrefl, htrans⟩, root, inv', sq, hsq⟩ := A
    obtain ⟨hs, ht⟩ := hc
    change s = moduleObject 0 at hs
    change t = moduleObject 0 at ht
    subst hs ht
    obtain rfl : o = 𝟙 _ := Subsingleton.elim (h :=
      LanglandsSpectral.subsingleton_moduleObject_hom) _ _
    refine heq_of_eq (CategoryTheory.Prod.hom_ext ?_ ?_)
    · exact InfinityCat.Operation.Hom.ext
        (Subsingleton.elim (h := LanglandsSpectral.subsingleton_moduleObject_hom) _ _)
        (Subsingleton.elim (h := LanglandsSpectral.subsingleton_moduleObject_hom) _ _)
    · exact (congrArg BunPoint.Hom.map (((RootedGlobalChain.Hom.root_point _ e).symm).trans
        (congrArg SquareRootPoint.Hom.point he))).trans (SingleBundle.map_toCut _ _)
  · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root

/-- The chains of bundles with roots keep the algebras. -/
theorem chains_toBase_algebra :
    chains χ hχ ⋙ (HeckeChain.IsBunLevel χ hχ).ι ⋙ HeckeChain.toBase χ hχ ⋙
      CategoryTheory.Prod.snd _ _ = SquareRootPoint.base L :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun P Q f =>
    (HeckeChain.base_rootMap χ hχ ((chains χ hχ).map f).hom ((chains χ hχ).obj P).property
      ((chains χ hχ).obj Q).property).symm.trans
      (congr_arg_heq (fun F : SquareRootPoint L ⥤ CommAlgCat.{u} k => F.map f)
        (chains_bunRoots_base χ hχ))

/-- A chain and that of its bundle with root have one operation and one algebra. -/
theorem toBase_counit_obj (c : (HeckeChain.IsBunLevel χ hχ).FullSubcategory) :
    (HeckeChain.toBase χ hχ).obj c.obj =
      (HeckeChain.toBase χ hχ).obj ((HeckeChain.bunRoots χ hχ ⋙ chains χ hχ).obj c).obj := by
  obtain ⟨c, hc⟩ := c
  rcases c with A | B | s
  · obtain ⟨⟨⟨s, t, o⟩, R, x, T, res, hrefl, htrans⟩, root, inv', sq, hsq⟩ := A
    obtain ⟨hs, ht⟩ := hc
    change s = moduleObject 0 at hs
    change t = moduleObject 0 at ht
    subst hs ht
    obtain rfl : o = 𝟙 _ := Subsingleton.elim (h :=
      LanglandsSpectral.subsingleton_moduleObject_hom) _ _
    rfl
  · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root

/-- A chain and that of its bundle with root have one chain of operations and algebras. -/
theorem toBase_counit_functor :
    (HeckeChain.IsBunLevel χ hχ).ι ⋙ HeckeChain.toBase χ hχ =
      (HeckeChain.bunRoots χ hχ ⋙ chains χ hχ ⋙ (HeckeChain.IsBunLevel χ hχ).ι) ⋙
        HeckeChain.toBase χ hχ := by
  refine CategoryTheory.Functor.hext (toBase_counit_obj χ hχ) fun c c' f => ?_
  have hn := congrArg (HeckeChain.toBase χ hχ).map ((counit χ hχ).naturality f)
  simp only [Functor.map_comp] at hn
  have key : ∀ {P Q P' Q' : HeckeOperationWithAlgebra k} (g : P ⟶ Q) (g' : P' ⟶ Q') (a : P ⟶ P')
      (a' : Q ⟶ Q'), P = P' → Q = Q' → HEq a (𝟙 P) → HEq a' (𝟙 Q) → g ≫ a' = a ≫ g' →
        HEq g g' := by
    rintro P Q _ _ g g' a a' rfl rfl ha ha' h
    rw [eq_of_heq ha, eq_of_heq ha', Category.comp_id, Category.id_comp] at h
    exact heq_of_eq h
  exact key _ _ _ _ (toBase_counit_obj χ hχ c) (toBase_counit_obj χ hχ c') (toBase_counit χ hχ c)
    (toBase_counit χ hχ c') hn

end LanglandsTheory.BundleLevel

end

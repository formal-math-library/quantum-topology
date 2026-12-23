import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFamily

/-!
# The family of algebras is a coCartesian fibration over semifree algebras

Base change of a family of tuples along a map of semifree algebras is taken position by position,
and keeps inert edges coCartesian.  So the algebras in modules form a coCartesian fibration over
semifree algebras, with the pointwise coCartesian edges.

## Main results

* `LanglandsSpectral.innerFibration_algebraFamilyProj`.
* `LanglandsSpectral.isCoCartesianFibration_algebraFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open MonoidalClosed (curry uncurry)

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k]

/-- A semifree algebra as the constant family of algebras, with the identity of positions. -/
abbrev constantBase : DGAlgebra k ⟶ (ihom NFin.{u + 1}).obj (DGAlgebra k ⊗ NFin.{u + 1}) :=
  curry (β_ NFin.{u + 1} (DGAlgebra k)).hom

/-- The family of tuples of an object or simplex of algebras. -/
abbrev algebraFamilyFunctor :
    (algebraFamily k : SSet.{u + 1}) ⟶ (ihom NFin.{u + 1}).obj (moduleFamily k) :=
  (algebraFamily k).ι ≫ fst _ _

/-- The family of tuples lies over the constant family. -/
theorem algebraFamilyFunctor_comp :
    algebraFamilyFunctor k ≫ (ihom NFin.{u + 1}).map (moduleFamilyProj k) =
      algebraFamilyProj k ≫ constantBase k := by
  ext d x
  exact x.2.1

/-- A simplex of families over one of semifree algebras, with its vertices in the family, is one
of the family. -/
theorem exists_lift_algebraFamily {W V : SSet.{u + 1}} {j : V ⟶ W}
    (hj : Function.Surjective (j.app (op ⦋0⦌))) (σ₀ : V ⟶ (algebraFamily k : SSet.{u + 1}))
    (τ : W ⟶ DGAlgebra k) (hτ : σ₀ ≫ algebraFamilyProj k = j ≫ τ)
    (σ : W ⟶ (ihom NFin.{u + 1}).obj (moduleFamily k))
    (hσ : j ≫ σ = σ₀ ≫ algebraFamilyFunctor k)
    (hστ : σ ≫ (ihom NFin.{u + 1}).map (moduleFamilyProj k) = τ ≫ constantBase k) :
    ∃ l : W ⟶ (algebraFamily k : SSet.{u + 1}), j ≫ l = σ₀ ∧ l ≫ algebraFamilyProj k = τ := by
  have hrange : Subcomplex.range (lift σ τ) ≤ algebraFamily k := by
    rintro d _ ⟨w, rfl⟩
    refine show _ ∧ _ from ⟨?_, fun v => ?_⟩
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hστ d) w
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply] at h
      exact h
    show ((ihom NFin.{u + 1}).obj (moduleFamily k)).map v.op (σ.app d w) ∈ inertFamilies k
    rw [← NatTrans.naturality_apply]
    obtain ⟨a, ha⟩ := hj (W.map v.op w)
    rw [← ha, ← NatTrans.comp_app_apply, hσ]
    have h := (σ₀.app _ a).2.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  refine ⟨Subcomplex.lift _ hrange, (cancel_mono (algebraFamily k).ι).1 ?_, ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, hσ, Category.assoc]
    · rw [Category.assoc, lift_snd, ← hτ, Category.assoc]
  · rw [algebraFamilyProj, Subcomplex.lift_ι_assoc, lift_snd]

variable [Algebra ℚ k]

/-- The family of algebras is an inner fibration over semifree algebras. -/
theorem innerFibration_algebraFamilyProj : InnerFibration (algebraFamilyProj k) := by
  have := innerFibration_moduleFamilyProj k
  have hI : InnerFibration ((ihom NFin.{u + 1}).map (moduleFamilyProj k)) := inferInstance
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, hn⟩
  rename_i n
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  obtain ⟨⟨σ⟩⟩ := (hI.mem _ (SSet.horn_ι_mem_innerHornInclusions h₀ hn)).sq_hasLift
    (⟨by rw [Category.assoc, algebraFamilyFunctor_comp, ← Category.assoc, sq.w, Category.assoc]⟩ :
      CommSq (σ₀ ≫ algebraFamilyFunctor k) Λ[n + 2, i].ι
        ((ihom NFin.{u + 1}).map (moduleFamilyProj k)) (τ ≫ constantBase k))
  obtain ⟨l, hl, hlτ⟩ := exists_lift_algebraFamily k (j := Λ[n + 2, i].ι)
    (fun b => ⟨⟨b, by rw [SSet.horn_obj_zero]; trivial⟩, rfl⟩) σ₀ τ sq.w σ.l σ.fac_left
    σ.fac_right
  exact CommSq.HasLift.mk' ⟨l, hl, hlτ⟩

/-- An edge of the family with coCartesian values is coCartesian. -/
theorem isCoCartesianEdge_algebraFamily (e : (algebraFamily k : SSet.{u + 1}) _⦋1⦌)
    (he : ∀ l : NFin.{u + 1} _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _
        (NFin.{u + 1}.σ 0 l, (algebraFamilyFunctor k).app _ e))) :
    IsCoCartesianEdge (algebraFamilyProj k) e := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have := innerFibration_moduleFamilyProj k
  intro n σ₀ τ hτ hσ₀
  obtain ⟨σ, hσ, hστ⟩ := isCoCartesianEdge_ihom_map inferInstance _ he n
    (σ₀ ≫ algebraFamilyFunctor k) (τ ≫ constantBase k)
    (by rw [Category.assoc, algebraFamilyFunctor_comp, ← Category.assoc, hτ, Category.assoc])
    (by rw [NatTrans.comp_app_apply, hσ₀])
  obtain ⟨l, hl, hlτ⟩ := exists_lift_algebraFamily k (j := Λ[n + 2, 0].ι)
    (fun b => ⟨⟨b, by rw [SSet.horn_obj_zero]; trivial⟩, rfl⟩) σ₀ τ hτ σ hσ hστ
  exact ⟨l, hl, hlτ⟩

/-- Transport position by position of a family with coCartesian inert edges has coCartesian
inert edges. -/
theorem mem_inertFamilies_of_coCartesian (g : ((ihom NFin.{u + 1}).obj (moduleFamily k)) _⦋1⦌)
    (hg : ∀ l, IsCoCartesianEdge (moduleFamilyProj k)
      (((ihom.ev NFin.{u + 1}).app (moduleFamily k)).app _ (NFin.{u + 1}.σ 0 l, g)))
    (h : ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 1 g ∈ inertFamilies k) :
    ((ihom NFin.{u + 1}).obj (moduleFamily k)).δ 0 g ∈ inertFamilies k := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have hq := innerFibration_moduleFamilyProj k
  let N := NFin.{u + 1}
  let F := (ihom N).obj (moduleFamily k)
  let ev := (ihom.ev N).app (moduleFamily k)
  have hval : ∀ (z : F _⦋0⦌) (e : N _⦋1⦌),
      ((homVertexEquiv _ _).symm z).app _ e = ev.app _ (e, F.σ 0 z) := fun z e => by
    have := homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 F) z
    rw [NatTrans.id_app, ConcreteCategory.id_apply, MonoidalClosed.uncurry_id_eq_ev] at this
    rw [this]
    exact congrArg (fun w => ev.app _ (e, w))
      (congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => F.map φ.op z) (Subsingleton.elim _ _))
  intro e he
  let val : N _⦋1⦌ → F _⦋1⦌ → (moduleFamily k) _⦋1⦌ := fun a b => ev.app _ (a, b)
  have hface : ∀ (t : N _⦋2⦌) (w : F _⦋2⦌) (i : Fin 3),
      (moduleFamily k).δ i (ev.app _ (t, w)) = val (N.δ i t) (F.δ i w) := fun t w i =>
    (NatTrans.naturality_apply ev _ _).symm
  have hσ₁ : ∀ {X : SSet.{u + 1}} (a : X _⦋1⦌), X.δ 0 (X.σ 1 a) = X.σ 0 (X.δ 0 a) ∧
      X.δ 1 (X.σ 1 a) = a ∧ X.δ 2 (X.σ 1 a) = a := fun a =>
    ⟨δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl a, δ_comp_σ_self_apply 1 a,
      δ_comp_σ_succ_apply 1 a⟩
  have hσ₀ : ∀ {X : SSet.{u + 1}} (a : X _⦋1⦌), X.δ 0 (X.σ 0 a) = a ∧
      X.δ 1 (X.σ 0 a) = a ∧ X.δ 2 (X.σ 0 a) = X.σ 0 (X.δ 1 a) := fun a =>
    ⟨δ_comp_σ_self_apply 0 a, δ_comp_σ_succ_apply 0 a,
      δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by simp) a⟩
  rw [hval]
  show IsCoCartesianEdge (moduleFamilyProj k) (val e (F.σ 0 (F.δ 0 g)))
  have hsrc : IsCoCartesianEdge (moduleFamilyProj k) (val e (F.σ 0 (F.δ 1 g))) :=
    (congrArg (IsCoCartesianEdge _) (hval _ e)).mp (h e he)
  have hdiag : IsCoCartesianEdge (moduleFamilyProj k) (val e g) := by
    have t := fun i => hface (N.σ 1 e) (F.σ 0 g) i
    have ht := IsCoCartesianEdge.long_of_triangle hq (ev.app _ (N.σ 1 e, F.σ 0 g))
    rw [t 0, t 1, t 2, (hσ₁ e).1, (hσ₁ e).2.1, (hσ₁ e).2.2, (hσ₀ g).1, (hσ₀ g).2.1,
      (hσ₀ g).2.2] at ht
    exact ht hsrc (hg _)
  have t := fun i => hface (N.σ 0 e) (F.σ 1 g) i
  have ht := IsCoCartesianEdge.second_of_triangle hq (ev.app _ (N.σ 0 e, F.σ 1 g))
  rw [t 0, t 1, t 2, (hσ₀ e).1, (hσ₀ e).2.1, (hσ₀ e).2.2, (hσ₁ g).1, (hσ₁ g).2.1,
    (hσ₁ g).2.2] at ht
  exact ht (hg _) hdiag

/-- The family of algebras is a coCartesian fibration over semifree algebras, with coCartesian
edges taken position by position. -/
theorem isCoCartesianFibration_algebraFamilyProj :
    IsCoCartesianFibration (algebraFamilyProj k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine ⟨innerFibration_algebraFamilyProj k, fun x f hxf => ?_⟩
  obtain ⟨g, hg₁, hgf, hg⟩ := (isCoCartesianFibration_moduleFamilyProj k).exists_ihom_lift
    NFin.{u + 1} ((algebraFamilyFunctor k).app _ x) ((constantBase k).app _ f) (by
      refine (δ_naturality_apply (constantBase k) 1 f).symm.trans
        ((congrArg _ hxf).trans ?_)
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
  refine ⟨⟨e₀, hmem⟩, Subtype.ext (Prod.ext hg₁ hxf), rfl, isCoCartesianEdge_algebraFamily k _ hg⟩

end LanglandsSpectral

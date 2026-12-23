/-
Algebras over the associative ∞-operad on the disks of the line.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.InertAssociative
import Canon.Lemmas.FurtherNotions.LineAlgebras.Associative
import Canon.Lemmas.FurtherNotions.LineAlgebras.IntervalOrders

/-!
# Associative algebras on the disks of the line

Let `T` be an algebra over the nerve of the category of finite sets with ordered fibres.  Its value
on a disk of the line is the tensor product of its values on the components, in their order.  This
gives an `E₁`-algebra.

## Main results

* `FurtherNotions.LineAlgebras.isE1Algebra_end`: associative algebras give `E₁`-algebras.
* `FurtherNotions.LineAlgebras.exists_isE1Algebra`: algebras over the little intervals do.
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp FurtherTheory

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The components of families of disks, over pointed finite sets. -/
theorem componentsMap_comp_forgetMap :
    componentsMap.{u} ≫ intervalsOrders ≫ AssociativeCut.forgetMap =
      nerveMap (components.{u} ⋙ inclusion) ≫ IntervalOp.proj univ :=
  rfl

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : assNerve.{u + 1} ⟶ V}

/-- The value of an associative algebra on the components of disks, pushed forward to the disks. -/
theorem exists_pushforward (hq : IsCoCartesianFibration q) (hT : T ≫ q = AssociativeCut.forgetMap) :
    ∃ G : nerve (Fam.{u} (univ : Set ℝ)) ⊗ Δ[1] ⟶ V,
      G ≫ q = nerveHomotopy counit ≫ IntervalOp.proj univ ∧
        ι₀ ≫ G = componentsMap ≫ intervalsOrders ≫ T ∧
          ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) := by
  refine hq.exists_coCartesian_homotopy _ _ ?_
  exact (ι₀_nerveHomotopy_assoc counit _).trans (componentsMap_comp_forgetMap.symm.trans
    (congrArg (componentsMap ≫ intervalsOrders ≫ ·) hT.symm))

/-- The end of the push-forward sends a morphism to a coCartesian edge when every component of the
target contains exactly one component of the source. -/
theorem isCoCartesianEdge_end (hq : IsCoCartesianFibration q)
    (hT : IsOperadMap AssociativeCut.forgetMap q T)
    {G : nerve (Fam.{u} (univ : Set ℝ)) ⊗ Δ[1] ⟶ V}
    (hG₀ : ι₀ ≫ G = componentsMap ≫ intervalsOrders ≫ T)
    (hG : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    {X Y : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y)
    (hf : ∀ b, ∃! a, (components.map f).1 a = some b) :
    IsCoCartesianEdge q ((ι₁ ≫ G).app _ (ComposableArrows.mk₁ f)) := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  refine isCoCartesianEdge_app_end hq.1 G _ ?_ hG
  have h : NFin.IsInertEdge (AssociativeCut.forgetMap.app _
      ((componentsMap.{u} ≫ intervalsOrders).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := hf
  rw [hG₀]
  exact (hT.2 _ (isInertEdgeOver_forgetMap h)).2

/-- A morphism of families of disks is inert on components when it is on decompositions. -/
theorem isInert_components_map_of_isDecomposition {X Y : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y)
    {R R' : IntervalFam} {ε : R.toFam ⟶ X} {ε' : R'.toFam ⟶ Y} (hε : IsDecomposition ε)
    (hε' : IsDecomposition ε') (m : R ⟶ R') (h : inclusion.map m ≫ ε' = ε ≫ f)
    (hm : ∀ b, ∃! a, m.1 a = some b) : ∀ b, ∃! a, (components.map f).1 a = some b := by
  obtain ⟨u, hu⟩ := (isDecomposition_ofComponents X).exists_iso hε
  obtain ⟨v, hv⟩ := (isDecomposition_ofComponents Y).exists_iso hε'
  let p : IntervalFam ⥤ FinPtd.{0} := orders ⋙ AssociativeCut.forgetOrders
  have key : ∀ (ε : inclusion.obj R ⟶ X) (ε' : inclusion.obj R' ⟶ Y),
      inclusion.map m ≫ ε' = ε ≫ f → inclusion.map (u.hom ≫ m ≫ v.inv) ≫ inclusion.map v.hom ≫ ε' =
        (inclusion.map u.hom ≫ ε) ≫ f := fun ε ε' h => by
    rw [← Functor.map_comp_assoc, Category.assoc, Category.assoc, v.inv_hom_id, Category.comp_id,
      Functor.map_comp, Category.assoc, Category.assoc, h]
  replace key : components.map f = u.hom ≫ m ≫ v.inv :=
    components_map_eq _ _ ((congrArg (_ ≫ ·) hv.symm).trans ((key ε ε' h).trans
      (congrArg (· ≫ f) hu)))
  have h' : FinPtd.IsInert (p.map (u.hom ≫ m ≫ v.inv)) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact (FinPtd.IsInert.of_isIso _).comp (FinPtd.IsInert.comp (f := p.map m) hm (.of_isIso _))
  rw [key]
  exact h'

/-- A disk is decomposed by every family of disjoint intervals with that union. -/
theorem exists_isDecomposition_single {k : ℕ} {I : Fin k → Set ℝ} (hI : ∀ i, IsBasic univ (I i))
    (hd : Pairwise (Function.onFun Disjoint I)) {U : Set ℝ} (hU : IsDiscLike univ U)
    (h : U = ⋃ i, I i) :
    ∃ ε : (IntervalFam.mk k fun i => ⟨I i, hI i⟩).toFam ⟶ Fam.single.{u} hU,
      IsDecomposition ε ∧ ∀ i, ε.down.1 i = some (0 : Fin 1) :=
  ⟨Fam.homMk (fun _ => some (0 : Fin 1)) ⟨fun _ _ _ _ _ hne => hd hne,
    fun i _ _ => (subset_iUnion I i).trans h.superset⟩, ⟨fun _ => Option.some_ne_none _,
      fun j x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (h.subset hx)
        exact ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩⟩, fun _ => rfl⟩

/-- An isotopy equivalence of disks is a bijection of the components. -/
theorem isInert_components_map_of_isIsotopyEquivalence {U U' : Set ℝ}
    (h : IsIsotopyEquivalence univ U U') :
    ∀ b, ∃! a, (components.map (Fam.homMk.{u} (X := Fam.single h.isDiscLike_left)
      (Y := Fam.single h.isDiscLike_right) some
        (Fam.isAdmissible_some_single _ _ h.subset))).1 a = some b := by
  obtain ⟨k, I, I', hI, hd, hU, hU'⟩ := id h
  obtain ⟨ε, hε, h₀⟩ := exists_isDecomposition_single.{u} (fun i => (hI i).1)
    (fun i j hij => (hd hij).mono (hI i).2.2.1 (hI j).2.2.1) h.isDiscLike_left hU
  obtain ⟨ε', hε', h₀'⟩ := exists_isDecomposition_single.{u} (fun i => (hI i).2.1) hd
    h.isDiscLike_right hU'
  refine isInert_components_map_of_isDecomposition _ hε hε' ⟨some, fun i j l hi hj hne => ?_,
    fun i j hij => ?_⟩ ?_ fun b => ⟨b, rfl, fun _ h => Option.some_injective _ h⟩
  · exact absurd (Option.some_injective _ (hi.trans hj.symm)) hne
  · obtain rfl := Option.some_injective _ hij
    exact (hI i).2.2.1
  · refine Fam.hom_ext (funext fun i => ?_)
    exact (h₀' i).trans (congrArg (Option.bind · some) (h₀ i)).symm

/-- **The value of an associative algebra on the components of disks is an `E₁`-algebra.** -/
theorem isE1Algebra_end (hq : IsSymmetricMonoidal q) (hT : IsOperadMap AssociativeCut.forgetMap q T)
    {G : nerve (Fam.{u} (univ : Set ℝ)) ⊗ Δ[1] ⟶ V}
    (hGq : G ≫ q = nerveHomotopy counit ≫ IntervalOp.proj univ)
    (hG₀ : ι₀ ≫ G = componentsMap ≫ intervalsOrders ≫ T)
    (hG : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))) :
    IsE1Algebra.{u} q (ι₁ ≫ G) := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hq' := hq.isCoCartesianFibration
  have hin := hq'.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hproj : (ι₁ ≫ G) ≫ q = IntervalOp.proj univ :=
    (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hGq).trans (ι₁_nerveHomotopy_assoc counit _))
  refine ⟨hq, ⟨hproj, fun e he => ?_⟩, fun U U' h => ?_⟩
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact isCoCartesianEdge_end hq' hT hG₀ hG f
      (isInert_components_map f (subset_pushMem_of_isCoCartesianEdge he))
  · refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hin _
      (isCoCartesianEdge_end hq' hT hG₀ hG _
        (isInert_components_map_of_isIsotopyEquivalence h)) ?_)
    have hb : q.app _ ((ι₁ ≫ G).app _ (inclEdge h.isDiscLike_left h.isDiscLike_right
        h.subset).edge) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hproj _) _).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact (congrArg NFin.{u + 1}.IsInvertibleEdge hb).mpr (isInvertibleEdge_nerve_mk₁ (𝟙 _))

/-- On families of intervals the `E₁`-algebra of an associative algebra is that algebra. -/
theorem areNaturallyEquivalentOver_intervals_end (hq : IsCoCartesianFibration q)
    {G : nerve (Fam.{u} (univ : Set ℝ)) ⊗ Δ[1] ⟶ V}
    (hGq : G ≫ q = nerveHomotopy counit ≫ IntervalOp.proj univ)
    (hG₀ : ι₀ ≫ G = componentsMap ≫ intervalsOrders ≫ T)
    (hG : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))) :
    AreNaturallyEquivalentOver q (intervalsOrders ≫ T) (intervals ≫ ι₁ ≫ G) := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hin := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have h₀ : ι₀ ≫ intervals.{u} ▷ Δ[1] ≫ G = intervalsOrders ≫ T :=
    (congrArg (intervals.{u} ≫ ·) hG₀).trans
      (congrArg (· ≫ intervalsOrders ≫ T) intervals_comp_componentsMap)
  have hGq' : (intervals.{u} ▷ Δ[1] ≫ G) ≫ q = fst _ _ ≫ intervals ≫ IntervalOp.proj univ :=
    (congrArg (intervals.{u} ▷ Δ[1] ≫ ·) hGq).trans
      (congrArg (· ≫ IntervalOp.proj univ) intervals_whiskerRight_nerveHomotopy_counit)
  have hT : (intervalsOrders ≫ T) ≫ q = intervals ≫ IntervalOp.proj univ :=
    (congrArg (· ≫ q) h₀).symm.trans ((congrArg (ι₀ ≫ ·) hGq').trans (ι₀_fst_assoc _ _))
  rw [← hT] at hGq'
  refine areNaturallyEquivalentOver_of_transformation (intervals.{u} ▷ Δ[1] ≫ G) h₀ rfl hGq'
    fun x => (isInvertibleEdge_iff_edge _).2
      (IsCoCartesianEdge.isInvertibleEdge_of_base hin _ ?_ ?_)
  · have h : lift (SSet.const x) (𝟙 Δ[1]) ≫ intervals.{u} ▷ Δ[1] ≫ G =
        lift (SSet.const (intervals.app _ x)) (𝟙 Δ[1]) ≫ G :=
      (lift_whiskerRight_assoc _ _ _ _).trans (congrArg (lift · _ ≫ G) (const_comp _ _))
    exact (congrArg (fun g => IsCoCartesianEdge q (SSet.yonedaEquiv g)) h).mpr (hG _)
  · exact (congrArg NFin.{u + 1}.IsInvertibleEdge (app_component_eq hGq' x)).mpr
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- **Every algebra over the little intervals is an `E₁`-algebra**: on the families of boxes it is
equivalent to the restriction of an `E₁`-algebra on the disks of the line. -/
theorem exists_isE1Algebra (hq : IsSymmetricMonoidal q) {A : LittleCubesOperad.lift.{u + 1} 1 ⟶ V}
    (hA : IsOperadMap (LittleCubesOperad.liftProj 1) q A) :
    ∃ B : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V, IsE1Algebra q B ∧
      AreNaturallyEquivalentOver q (boxes ≫ B) (boxTupleToCubes 1 ≫ A) := by
  have hq' := hq.isCoCartesianFibration
  obtain ⟨T, hT, h⟩ := exists_associative_extension hq' hA
  obtain ⟨G, hGq, hG₀, hG⟩ := exists_pushforward hq' hT.1
  refine ⟨ι₁ ≫ G, isE1Algebra_end hq hT hGq hG₀ hG, CatTransfer.areNaturallyEquivalentOver_trans hq'
    (CatTransfer.areNaturallyEquivalentOver_symm hq' ?_)
      (CatTransfer.areNaturallyEquivalentOver_comp_left (boxTupleToCubes 1) h)⟩
  have := CatTransfer.areNaturallyEquivalentOver_comp_left boxesToIntervals
    (areNaturallyEquivalentOver_intervals_end hq' hGq hG₀ hG)
  exact (congrArg (fun F => AreNaturallyEquivalentOver q (F ≫ T) (boxes ≫ ι₁ ≫ G))
    boxTupleToCubes_comp_toAssNerve).mpr this

end FurtherNotions.LineAlgebras

end

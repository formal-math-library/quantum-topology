import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.ModuleCategory.SegalProjections
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Edges among presentable infinity-categories preserve colimits in each variable

An edge between families of presentable infinity-categories gives a functor that preserves small
colimits in each variable.  Over the fold map of two points it is a functor of two variables.

## Main results

* `InfinityCat.PrLTensor.preservesSmallColimits_functor_proj`
* `InfinityCat.PrLTensor.preservesColimitsInEachVariable_of_fold`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits

open FurtherTheory FurtherTheory.PrLAlgebra

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- The functor at an edge preserves small colimits in each variable that the edge does not forget,
with values in the member to which the edge sends it. -/
theorem preservesSmallColimits_functor_proj {m n : ℕ} (C : Fin m → PresentableObj.{w, u})
    (D : Fin n → PresentableObj.{w, u}) (f : Edge (object C) (object D))
    {α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n}
    (hp : proj.{w, u}.app (op ⦋1⦌) f.edge = (nerve.edgeMk α).edge) {i : Fin m} {j : Fin n}
    (hij : α i = some j) (x : ∀ i', i' ≠ i → (C i').carrier _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (piSSetInsert (X := fun l => (C l).carrier) i x ≫
      (CatInfty.functor (f.map opValue)).hom ≫ piSSetProj (X := fun l => (D l).carrier) j) := by
  obtain ⟨φ, hφ⟩ := CoherentNerve.exists_nerveEdge_eq f
  obtain rfl : CoherentNerve.nerveEdge φ = f := Edge.ext hφ
  let g : toCatFamily ⟨m, C⟩ ⟶ toCatFamily ⟨n, D⟩ := φ.1
  have hidx : CatFamily.index g i = some j :=
    (congrFun (show (CatFamily.index g : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) = α from
      Arrow.mk_injective (T := FinPtd.{u + 1}) _ _
        (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => Arrow.mk z.hom)
          ((proj_homEdge _).symm.trans hp))) i).trans hij
  have hml : IsMultilinear.{w} g := by
    have := φ.2 (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at this
    exact (congrArg IsMultilinear.{w}
      ((homEquiv' (toCatFamily ⟨m, C⟩) (toCatFamily ⟨n, D⟩)).symm_apply_apply g)).mp this
  have key : piSSetInsert (X := fun l => (C l).carrier) i x ≫
      (CatInfty.functor ((CoherentNerve.nerveEdge φ).map opValue)).hom ≫
        piSSetProj (X := fun l => (D l).carrier) j =
        piSSetInsert (X := fun q : {q : Fin m // CatFamily.index g q = some j} =>
          (C q.1).carrier) ⟨i, hidx⟩ (fun q hq => x q.1 fun he => hq (Subtype.ext he)) ≫
          CatFamily.operation g j := by
    refine (congrArg (fun F => piSSetInsert i x ≫ F ≫ piSSetProj j) (mapOf_homEdge φ)).trans ?_
    exact congrArg (· ≫ CatFamily.operation g j) (piSSetInsert_comp_reindex
      (X := fun l => (C l).carrier) (fun q : {q : Fin m //
        CatFamily.index g q = some j} => q.1) Subtype.val_injective ⟨i, hidx⟩ x)
  exact (congrArg SSet.PreservesSmallColimits.{w} key).mpr (hml j _ _)

/-- The functor at an edge over the fold map preserves small colimits in each variable. -/
theorem preservesColimitsSeparately_functor {n : ℕ} (C : Fin n → PresentableObj.{w, u})
    {z : PrLTensor.{w, u} _⦋0⦌} (f : Edge (object C) z)
    (hp : proj.{w, u}.app (op ⦋1⦌) f.edge = (NFin.fold.{u + 1} n).edge) :
    PreservesColimitsSeparately.{w} (X := fun l => (C l).carrier)
      (CatInfty.functor (f.map opValue)).hom := by
  obtain ⟨D, rfl⟩ := exists_eq_object (n := 1) (x := z) (by
    rw [← f.tgt_eq, δ_naturality_apply, hp]
    exact (NFin.fold n).tgt_eq)
  intro i x
  let δ : (D 0).carrier ⟶ piSSet (fun l => (D l).carrier) := piSSetLift fun k =>
    eqToHom (congrArg (fun l => (D l).carrier) (Subsingleton.elim (0 : Fin 1) k))
  have hδ : piSSetProj (X := fun l => (D l).carrier) 0 ≫ δ = 𝟙 _ := piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, hδ⟩
  have h := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_functor_proj C D f hp (i := i) (j := 0) rfl x)
    (isEquivalence_of_isIso δ).preservesSmallColimits
  exact (congrArg (fun g => SSet.PreservesSmallColimits.{w} (piSSetInsert i x ≫
    (CatInfty.functor (f.map opValue)).hom ≫ g)) hδ).mp h

/-- The pairing of the two members of a family of two. -/
theorem exists_pairing (X : Fin 2 → SSet.{u}) {T : SSet.{u}} {φ : piSSet X ⟶ T}
    (hφ : PreservesColimitsSeparately.{w} φ) :
    ∃ j : X 0 ⊗ X 1 ⟶ piSSet X, j ≫ piSSetProj 0 = fst _ _ ∧ j ≫ piSSetProj 1 = snd _ _ ∧
      PreservesColimitsInEachVariable.{w} (j ≫ φ) := by
  let j : X 0 ⊗ X 1 ⟶ piSSet X := piSSetLift fun l => match l with
    | 0 => fst _ _
    | 1 => snd _ _
  refine ⟨j, rfl, rfl, fun (y : (X 1) _⦋0⦌) => ?_, fun (y : (X 0) _⦋0⦌) => ?_⟩
  · let x : ∀ l, l ≠ (0 : Fin 2) → (X l) _⦋0⦌ := fun l h => match l, h with
      | 0, h => absurd rfl h
      | 1, _ => y
    have e : lift (𝟙 (X 0)) (SSet.const y) ≫ j = piSSetInsert 0 x := by
      refine piSSet_hom_ext fun l => ?_
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact (lift_fst (𝟙 (X 0)) (SSet.const y)).trans (piSSetInsert_proj_self 0 x).symm
      · exact (lift_snd (𝟙 (X 0)) (SSet.const y)).trans
          (piSSetInsert_proj_of_ne 0 x (i' := 1) (by decide)).symm
    exact (congrArg SSet.PreservesSmallColimits.{w}
      ((Category.assoc _ j φ).symm.trans (congrArg (· ≫ φ) e))).mpr (hφ 0 x)
  · let x : ∀ l, l ≠ (1 : Fin 2) → (X l) _⦋0⦌ := fun l h => match l, h with
      | 0, _ => y
      | 1, h => absurd rfl h
    have e : lift (SSet.const y) (𝟙 (X 1)) ≫ j = piSSetInsert 1 x := by
      refine piSSet_hom_ext fun l => ?_
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact (lift_fst (SSet.const y) (𝟙 (X 1))).trans
          (piSSetInsert_proj_of_ne 1 x (i' := 0) (by decide)).symm
      · exact (lift_snd (SSet.const y) (𝟙 (X 1))).trans (piSSetInsert_proj_self 1 x).symm
    exact (congrArg SSet.PreservesSmallColimits.{w}
      ((Category.assoc _ j φ).symm.trans (congrArg (· ≫ φ) e))).mpr (hφ 1 x)

/-- The end of a coCartesian edge over a projection is presentable. -/
theorem isPresentable_of_rho {x y : PrLTensor.{w, u} _⦋0⦌} {n : ℕ}
    (hx : proj.{w, u}.app _ x = NFin.pt n) (e : Edge x y)
    (he : IsCoCartesianEdge proj.{w, u} e.edge) {i : Fin n}
    (hp : proj.{w, u}.app _ e.edge = (NFin.rho.{u + 1} n i).edge) :
    ∃ _ : Quasicategory (CatInfty.obj (opValue.app _ y)).obj,
      IsPresentable.{w} (CatInfty.obj (opValue.app _ y)).obj := by
  obtain ⟨C, rfl⟩ := exists_eq_object hx
  obtain ⟨E, hE, -⟩ := exists_isEquivalence_functor C i e he hp
  obtain ⟨_, _, -⟩ := id hE
  exact ⟨inferInstance, hE.isPresentable_iff.1 (C i).isPresentable⟩

/-- A functor of two variables that turns the functors at the two projections of a family of two
into one at the fold map preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_of_fold {x y₀ y₁ z : PrLTensor.{w, u} _⦋0⦌}
    (hx : proj.{w, u}.app _ x = NFin.pt 2) {e₀ : Edge x y₀} {e₁ : Edge x y₁} {f : Edge x z}
    (he₀ : IsCoCartesianEdge proj.{w, u} e₀.edge) (he₁ : IsCoCartesianEdge proj.{w, u} e₁.edge)
    (hp₀ : proj.{w, u}.app _ e₀.edge = (NFin.rho.{u + 1} 2 0).edge)
    (hp₁ : proj.{w, u}.app _ e₁.edge = (NFin.rho.{u + 1} 2 1).edge)
    (hf : proj.{w, u}.app _ f.edge = (NFin.fold.{u + 1} 2).edge)
    {m : (CatInfty.obj (opValue.app _ y₀)).obj ⊗ (CatInfty.obj (opValue.app _ y₁)).obj ⟶
      (CatInfty.obj (opValue.app _ z)).obj}
    (h : AreNaturallyEquivalent (lift (CatInfty.functor (e₀.map opValue)).hom
      (CatInfty.functor (e₁.map opValue)).hom ≫ m) (CatInfty.functor (f.map opValue)).hom) :
    PreservesColimitsInEachVariable.{w} m := by
  obtain ⟨C, rfl⟩ := exists_eq_object hx
  let Y₀ := (CatInfty.obj (opValue.app _ y₀)).obj
  let Y₁ := (CatInfty.obj (opValue.app _ y₁)).obj
  have : Quasicategory Y₀ := (CatInfty.obj _).property
  have : Quasicategory Y₁ := (CatInfty.obj _).property
  have : Quasicategory (CatInfty.obj (opValue.app _ z)).obj := (CatInfty.obj _).property
  obtain ⟨E₀, hE₀, h₀⟩ := exists_isEquivalence_functor C 0 e₀ he₀ hp₀
  obtain ⟨E₁, hE₁, h₁⟩ := exists_isEquivalence_functor C 1 e₁ he₁ hp₁
  obtain ⟨j, j₀, j₁, hP⟩ := exists_pairing _ (preservesColimitsSeparately_functor C f hf)
  -- along the two equivalences the functor of two variables is the operation at the fold map
  have hm : AreNaturallyEquivalent ((E₀ ⊗ₘ E₁) ≫ m)
      (j ≫ (CatInfty.functor (f.map opValue)).hom) := by
    refine AreNaturallyEquivalent.trans (AreNaturallyEquivalent.symm ?_) (h.comp_left j)
    have e := ((h₀.comp_left j).prod_lift (h₁.comp_left j)).comp_right m
    have p₀ := (Category.assoc j _ E₀).symm.trans (congrArg (· ≫ E₀) j₀)
    have p₁ := (Category.assoc j _ E₁).symm.trans (congrArg (· ≫ E₁) j₁)
    have l := (congrArg₂ lift p₀ p₁).trans (lift_fst_comp_snd_comp E₀ E₁)
    have r : j ≫ lift (CatInfty.functor (e₀.map opValue)).hom
        (CatInfty.functor (e₁.map opValue)).hom ≫ m =
          lift (j ≫ (CatInfty.functor (e₀.map opValue)).hom)
            (j ≫ (CatInfty.functor (e₁.map opValue)).hom) ≫ m :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (comp_lift _ _ _))
    exact r ▸ l ▸ e
  obtain ⟨q₀, _, G₀, a₀, b₀⟩ := id hE₀
  obtain ⟨q₁, _, G₁, a₁, b₁⟩ := id hE₁
  have hG₀ : IsEquivalence G₀ := ⟨inferInstance, q₀, E₀, b₀.symm, a₀.symm⟩
  have hG₁ : IsEquivalence G₁ := ⟨inferInstance, q₁, E₁, b₁.symm, a₁.symm⟩
  have hG : AreNaturallyEquivalent ((G₀ ⊗ₘ G₁) ≫ (E₀ ⊗ₘ E₁) ≫ m) m := by
    have e := ((b₀.comp_left (fst Y₀ Y₁)).prod_lift (b₁.comp_left (snd Y₀ Y₁))).comp_right m
    rw [Category.comp_id, Category.comp_id] at e
    exact e
  refine ModuleAlong.preservesColimitsInEachVariable_of_comp (isEquivalence_of_isIso (𝟙 _))
    hG₀.preservesSmallColimits hG₁.preservesSmallColimits hP ?_
  rw [Category.comp_id]
  exact hG.symm.trans (hm.comp_left (G₀ ⊗ₘ G₁))

end InfinityCat.PrLTensor

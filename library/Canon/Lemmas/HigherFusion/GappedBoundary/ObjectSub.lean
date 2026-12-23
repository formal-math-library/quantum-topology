/-
The part of a symmetric monoidal higher category on a class of objects.
-/
import Canon.Lemmas.CobordismLow.ObjectPart
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.Lemmas.HigherFusion.GappedBoundary.FullSub

/-!
# Full sub-functors on a class of objects

A class of objects of a symmetric monoidal higher category `A` that is closed under paths spans a
full part of it: all higher cells between its objects are kept. If the class contains the units and
the products of its members, the part is symmetric monoidal.

* `Supplements.ObjectSub.mem_range_ι_iff`: the points of the part.
* `Supplements.ObjectSub.isDwyerKanEquivalence_homSpaceMap_ι`: the part is full.
* `Supplements.ObjectSub.isSymmetricMonoidal`: the part is symmetric monoidal.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  CobordismLow.DualLink TensorCat

universe w

noncomputable section

namespace Supplements.ObjectSub

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (p : Set (A.obj (1 : ℕ)).Obj)

/-- A point belongs to the part on a class of objects exactly when all its objects do. -/
theorem mem_range_ι_iff (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (z : ((A.obj m).obj K) _⦋0⦌) :
    z ∈ Set.range ((((subGamma.ι A p Set.univ).app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex (n + 1) ⟶ K.unop, ∀ g : m ⟶ ((1 : ℕ) : SegalGamma),
        objMap (A.map g) (((A.obj m).map v.op).app (op ⦋0⦌) z) ∈ p := by
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩ v g
    have h := (hz g (𝟙 _)).1 v.op
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at h
    exact h
  · intro hz
    refine ⟨⟨z, fun g v => ⟨fun φ => ?_, fun _ => trivial⟩⟩, rfl⟩
    obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply]
    exact hz φ.unop g

variable (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p)
include hp

/-- The part on a class of objects closed under paths consists of path components. -/
theorem isComponentInclusion_ι (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((subGamma.ι A p Set.univ).app m).app K) where
  injective _ := Subtype.val_injective
  mem_range := by
    rintro l s v ⟨⟨a, ha⟩, rfl : a = _⟩
    refine ⟨⟨s, fun g w => ⟨fun φ => ?_, fun _ => trivial⟩⟩, rfl⟩
    have hw : SSet.π₀.mk (((A.obj m).obj K).map v.op s) =
        SSet.π₀.mk (((A.obj m).obj K).map w s) := by
      rw [SimplexCategory.eq_const_of_zero v, ← w.op_unop, SimplexCategory.eq_const_of_zero w.unop]
      exact π₀_mk_vertex_eq s _ _
    have h := ha g (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at h
    exact hp _ _ (congrArg (SSet.mapπ₀ ((A.obj m).map φ ≫ (A.map g).app _)) hw) (h.1 φ)

omit hp in
/-- A point whose two ends in the first direction belong to the part belongs to it: each object
under it lies under one of its ends. -/
theorem mem_range_ι_of_ends (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (z : (((A.obj m).curry _⦋1⦌).obj K) _⦋0⦌)
    (hz : ∀ j : Fin 2,
      (((A.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K).app (op ⦋0⦌) z ∈
        Set.range ((((curryMap ((subGamma.ι A p Set.univ).app m)).app (op ⦋0⦌)).app K).app
          (op ⦋0⦌))) :
    z ∈ Set.range ((((curryMap ((subGamma.ι A p Set.univ).app m)).app (op ⦋1⦌)).app K).app
      (op ⦋0⦌)) := by
  refine (mem_range_ι_iff A p m (op ((consFunctor n).obj (⦋1⦌, K.unop))) z).2 fun v g => ?_
  let d (j : Fin 2) : (consFunctor n).obj (⦋0⦌, K.unop) ⟶ (consFunctor n).obj (⦋1⦌, K.unop) :=
    (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) :
      (⦋0⦌, K.unop) ⟶ (⦋1⦌, K.unop))
  obtain ⟨j, w, rfl⟩ : ∃ (j : Fin 2) (w : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, K.unop)),
      w ≫ d j = v := by
    refine ⟨((v 0).toOrderHom 0 : Fin 2), Fin.cases (𝟙 ⦋0⦌) fun i => v i.succ, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (SimplexCategory.eq_const_of_zero (v 0)).symm
    · exact Category.comp_id (v i.succ)
  have h := (mem_range_ι_iff A p m (op ((consFunctor n).obj (⦋0⦌, K.unop))) _).1 (hz j) w g
  rw [op_comp, Functor.map_comp]
  exact h

/-- The part on a class of objects closed under paths is full: between two of its objects it has all
1-morphisms and all higher cells. -/
theorem isDwyerKanEquivalence_homSpaceMap_ι (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (m : SegalGamma) (x y : ((subGamma A p Set.univ).obj m).Obj) :
    IsDwyerKanEquivalence (homSpaceMap ((subGamma.ι A p Set.univ).app m) x y) :=
  FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (fun K =>
      have := kA m K
      (isComponentInclusion_ι A p hp m K).kanComplex) _ _)
    (kanComplex_homSpace_obj (kA m) _ _) fun K =>
      FullSub.isWeakEquivalence_homSpaceMapOfEq _ rfl rfl (isComponentInclusion_ι A p hp m) K
        (mem_range_ι_of_ends A p m K)

omit hp in
/-- In a class of objects with the units and the folds of its pairs, a tuple of members has all its
images in the class. -/
theorem objMap_mem_of_segalMorphism
    (hunit : ∀ e : (A.obj (0 : ℕ)).Obj, objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e ∈ p)
    (hfold : ∀ t : (A.obj (2 : ℕ)).Obj, objMap (A.map (SegalGamma.segalMorphism 2 0)) t ∈ p →
      objMap (A.map (SegalGamma.segalMorphism 2 1)) t ∈ p → objMap (A.map gammaFold) t ∈ p)
    {m : ℕ} {t : (A.obj m).Obj}
    (ht : ∀ β : Fin m, objMap (A.map (SegalGamma.segalMorphism m β)) t ∈ p)
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : objMap (A.map g) t ∈ p := by
  have key : ∀ s : Finset (Fin m),
      objMap (A.map (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0)) t ∈ p := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [show SegalGamma.ofFun (m' := 1) (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then 1
            else 0) = gammaToZero m ≫ SegalGamma.unitHom (1 : ℕ) from
          SegalGamma.hom_ext fun j => Fin.cases rfl (fun i => by simp; rfl) j, A.map_comp]
      exact hunit _
    | @insert β s hβ ih =>
      let σ : GammaSplit (SegalGamma.segalMorphism m β)
          (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0)
          (SegalGamma.ofFun fun i => if i ∈ insert β s then 1 else 0) :=
        GammaSplit.ofValues fun j => by
          refine Fin.cases (Or.inl ⟨(SegalGamma.segalMorphism m β).hom.map_point, rfl⟩)
            (fun i => ?_) j
          by_cases hi : i = β
          · subst hi
            exact Or.inr ⟨if_neg hβ, (if_pos (Finset.mem_insert_self i s)).trans
              (if_pos rfl).symm⟩
          · exact Or.inl ⟨if_neg fun h => hi (Fin.succ_injective _ (Fin.ext h)),
              if_congr (by simp [hi]) rfl rfl⟩
      have h₀ := ht β
      rw [← σ.fst_eq, A.map_comp] at h₀
      rw [← σ.snd_eq, A.map_comp] at ih
      rw [← σ.fold_eq, A.map_comp]
      exact hfold _ h₀ ih
  have hg : g = SegalGamma.ofFun (fun i => if i ∈ Finset.univ.filter
      (fun i : Fin m => g.hom.toFun i.succ = 1) then 1 else 0) :=
    SegalGamma.hom_ext fun j => Fin.cases g.hom.map_point (fun i => by
      have e : ∀ x : Fin 2, x = if x = 1 then 1 else 0 := by decide
      exact (e _).trans (if_congr (by simp) rfl rfl)) j
  rw [hg]
  exact key _

omit hp in
/-- The objects of the part lie in the class. -/
theorem objMap_ι_mem (x : ((subGamma A p Set.univ).obj (1 : ℕ)).Obj) :
    objMap ((subGamma.ι A p Set.univ).app (1 : ℕ)) x ∈ p := by
  have h := (mem_range_ι_iff A p (1 : ℕ) (op (zeroIndex (n + 1))) _).1 ⟨x, rfl⟩ (𝟙 _) (𝟙 _)
  rwa [op_id, (A.obj (1 : ℕ)).map_id, A.map_id] at h

omit hp in
/-- Every member of a class with the units and the folds of its pairs is an object of the part. -/
theorem exists_objMap_ι_eq
    (hunit : ∀ e : (A.obj (0 : ℕ)).Obj, objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e ∈ p)
    (hfold : ∀ t : (A.obj (2 : ℕ)).Obj, objMap (A.map (SegalGamma.segalMorphism 2 0)) t ∈ p →
      objMap (A.map (SegalGamma.segalMorphism 2 1)) t ∈ p → objMap (A.map gammaFold) t ∈ p)
    {x : (A.obj (1 : ℕ)).Obj} (hx : x ∈ p) :
    ∃ y, objMap ((subGamma.ι A p Set.univ).app (1 : ℕ)) y = x := by
  refine (mem_range_ι_iff A p (1 : ℕ) (op (zeroIndex (n + 1))) x).2 fun v g => ?_
  obtain rfl : v = 𝟙 _ := hom_zeroIndex_ext _ _
  rw [op_id, (A.obj (1 : ℕ)).map_id]
  refine objMap_mem_of_segalMorphism A p hunit hfold (m := 1) (fun β => ?_) g
  rwa [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
    A.map_id]

/-- The part on a class of objects that is closed under paths and has the units and the products of
its members is symmetric monoidal. -/
theorem isSymmetricMonoidal (hA : IsSymmetricMonoidal A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (hunit : ∀ e : (A.obj (0 : ℕ)).Obj, objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e ∈ p)
    (hfold : ∀ t : (A.obj (2 : ℕ)).Obj, objMap (A.map (SegalGamma.segalMorphism 2 0)) t ∈ p →
      objMap (A.map (SegalGamma.segalMorphism 2 1)) t ∈ p → objMap (A.map gammaFold) t ∈ p) :
    IsSymmetricMonoidal (subGamma A p Set.univ) := by
  obtain ⟨D, ι, hι, hD⟩ := exists_symmetricMonoidalPart hA kA
    (fun m => {t | ∀ g : m ⟶ ((1 : ℕ) : SegalGamma), objMap (A.map g) t ∈ p})
    (fun m x y h hx g => hp _ _ ((SSet.mapπ₀_mk _ x).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans
      (SSet.mapπ₀_mk ((A.map g).app (op (zeroIndex (n + 1)))) y))) (hx g))
    (fun {m m'} g t ht g' => by
      have h := ht (g ≫ g')
      rwa [A.map_comp] at h)
    (fun m t ht g => objMap_mem_of_segalMorphism A p hunit hfold (fun β => by
      have h := ht β (𝟙 _)
      rwa [A.map_id] at h) g)
  have hS := isComponentInclusion_ι A p hp
  have hr : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ Set.range ((((subGamma.ι A p Set.univ).app m).app K).app (op ⦋0⦌)) := fun m K z =>
    ((hι m K).2 z).trans (mem_range_ι_iff A p m K z).symm
  obtain ⟨F, hF⟩ := exists_hom_lift hS ι fun m K b => (hr m K _).1 ⟨b, rfl⟩
  obtain ⟨G, hG⟩ := exists_hom_lift (fun m K => (hι m K).1) (subGamma.ι A p Set.univ)
    fun m K b => (hr m K _).2 ⟨b, rfl⟩
  have e : ∀ {B E : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} {f g : B ⟶ E}, f = g →
      ∀ m K, (f.app m).app K = (g.app m).app K := fun h _ _ => h ▸ rfl
  refine (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise F
    (fun m K => have := kA m K; (hι m K).1.kanComplex)
    (fun m K => have := kA m K; (hS m K).kanComplex) fun m K => ?_).1 hD
  have := (hι m K).1.mono
  have := (hS m K).mono
  have : IsIso ((F.app m).app K) := ⟨(G.app m).app K, (cancel_mono ((ι.app m).app K)).1 ?_,
    (cancel_mono (((subGamma.ι A p Set.univ).app m).app K)).1 ?_⟩
  · exact isWeakEquivalence_of_isIso _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e hG m K)).trans
      ((e hF m K).trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e hF m K)).trans
      ((e hG m K).trans (Category.id_comp _).symm))

end Supplements.ObjectSub

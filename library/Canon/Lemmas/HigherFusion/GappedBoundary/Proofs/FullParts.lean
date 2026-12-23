/-
Full embeddings are equivalences with full parts.
-/
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Full
import Canon.Lemmas.HigherCat.GammaLevelwise
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.HigherCat.SegalVertexLift
import Canon.Lemmas.HigherFusion.Condensation.FullSubComplete
import Canon.Lemmas.HigherFusion.GappedBoundary.ObjectSub

/-!
# Full embeddings and full parts

The full part of a symmetric monoidal 3-category on a class of objects that is closed under
equivalence and has the unit and the products of its members is a symmetric monoidal 3-category. The
symmetric monoidal 3-categories with a full embedding are those equivalent to such a part.

* `HigherFusion.isSymmetricMonoidalComplete_subGamma`: the part on such a class.
* `HigherFusion.FullEmbedding.nonempty_iff_exists_subGamma`: full embeddings and full parts.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Supplements
  FurtherTheory.FusionLoops.CobordismLow.DimensionTwo.DualPart

universe w

namespace HigherFusion

section Part

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (p : Set (A.obj (1 : ℕ)).Obj)
  (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p)
include hp

/-- The part on a class of objects closed under paths is complete where the whole is. -/
theorem isCompleteNFoldSegal_subGamma {m : SegalGamma} (hA : IsCompleteNFoldSegal (A.obj m)) :
    IsCompleteNFoldSegal ((subGamma A p Set.univ).obj m) := by
  let S : Set (SSet.π₀ ((A.obj m).obj (op (zeroIndex (n + 1))))) :=
    {c | ∀ x, SSet.π₀.mk x = c → ∀ g : m ⟶ ((1 : ℕ) : SegalGamma), objMap (A.map g) x ∈ p}
  have hS : ∀ x : (A.obj m).Obj, SSet.π₀.mk x ∈ S ↔
      ∀ g : m ⟶ ((1 : ℕ) : SegalGamma), objMap (A.map g) x ∈ p := fun x =>
    ⟨fun h => h x rfl, fun h y hy g => hp _ _
      (congrArg (SSet.mapπ₀ ((A.map g).app (op (zeroIndex (n + 1))))) hy.symm) (h g)⟩
  have e : ∀ K, subGammaLevel A p Set.univ m K = fullSubLevel (A.obj m) S K.unop := by
    intro K
    ext L s
    constructor
    · intro h v i
      refine (hS _).2 fun g => ?_
      exact (congrArg (fun t => objMap (A.map g) t ∈ p)
        (NatTrans.naturality_apply ((A.obj m).map v.op) _ s)).mp
          ((h g (SimplexCategory.const ⦋0⦌ L.unop i).op).1 v.op)
    · refine fun h g v => ⟨fun φ => ?_, fun _ => trivial⟩
      rw [← v.op_unop, SimplexCategory.eq_const_of_zero v.unop]
      exact (congrArg (fun t => objMap (A.map g) t ∈ p)
        (NatTrans.naturality_apply ((A.obj m).map φ) _ s)).mpr ((hS _).1 (h φ.unop _) g)
  let f : (subGamma A p Set.univ).obj m ⟶ fullSub (A.obj m) S :=
    { app := fun K => Subfunctor.homOfLe (e K).le
      naturality := fun _ _ _ => rfl }
  have hf : ∀ K, IsIso (f.app K) := fun K =>
    ⟨Subfunctor.homOfLe (e K).ge, rfl, rfl⟩
  have kA := hA.1.kanComplex_level
  have hW := Condensation.isCompleteNFoldSegal_fullSub hA S
  exact (isCompleteNFoldSegal_iff_of_levelwise f (fun K =>
    have := kA K
    (ObjectSub.isComponentInclusion_ι A p hp m K).kanComplex) hW.1.kanComplex_level fun K =>
      isWeakEquivalence_of_isIso (f.app K)).2 hW

/-- **The full part on a class of objects** with the unit and the products of its members, closed
under paths, is a symmetric monoidal higher category. -/
theorem isSymmetricMonoidalComplete_subGamma (hA : IsSymmetricMonoidalComplete A)
    (hunit : ∀ e : (A.obj (0 : ℕ)).Obj, objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e ∈ p)
    (hfold : ∀ t : (A.obj (2 : ℕ)).Obj, objMap (A.map (SegalGamma.segalMorphism 2 0)) t ∈ p →
      objMap (A.map (SegalGamma.segalMorphism 2 1)) t ∈ p → objMap (A.map gammaFold) t ∈ p) :
    IsSymmetricMonoidalComplete (subGamma A p Set.univ) :=
  ⟨ObjectSub.isSymmetricMonoidal A p hp hA.1 (fun m => (hA.2 m).1.kanComplex_level) hunit hfold,
    fun m => isCompleteNFoldSegal_subGamma A p hp (hA.2 m)⟩

end Part

section Image

variable {B D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (F : FullEmbedding B D)
  (hD : IsSymmetricMonoidalComplete D)

/-- The objects equivalent to the image of one under a full embedding. -/
def FullEmbedding.imageObjects : Set (D.obj (1 : ℕ)).Obj :=
  {x | ∃ y, IsEquivalentObj (D.obj (1 : ℕ)) (objMap (F.incl.app (1 : ℕ)) y) x}

namespace FullEmbedding

include hD

/-- An object is in the image as soon as it lies in the path component of one. -/
theorem mem_imageObjects_iff {x : (D.obj (1 : ℕ)).Obj} : x ∈ F.imageObjects ↔
    ∃ y, SSet.π₀.mk (objMap (F.incl.app (1 : ℕ)) y) = SSet.π₀.mk x :=
  exists_congr fun _ => isEquivalentObj_iff_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) _ _

/-- The unit is in the image. -/
theorem unit_mem_imageObjects (e : (D.obj (0 : ℕ)).Obj) :
    objMap (D.map (SegalGamma.unitHom (1 : ℕ))) e ∈ F.imageObjects := by
  obtain ⟨d, -⟩ := F.model_complete.1.exists_vertex_segal 0 (op (zeroIndex 3)) fun β => β.elim0
  refine (F.mem_imageObjects_iff hD).2 ⟨objMap (F.model.map (SegalGamma.unitHom (1 : ℕ))) d, ?_⟩
  have h := hD.1.π₀_mk_eq_of_segal 0 (op (zeroIndex 3))
    (w := objMap (F.incl.app (0 : ℕ)) d) (w' := e) fun β => β.elim0
  refine Eq.trans ?_ (congrArg
    (SSet.mapπ₀ ((D.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3)))) h)
  exact congrArg (fun f => SSet.π₀.mk (objMap f d)) (F.incl.naturality (SegalGamma.unitHom (1 : ℕ)))

/-- The products of objects of the image are in the image. -/
theorem fold_mem_imageObjects {t : (D.obj (2 : ℕ)).Obj}
    (h₀ : objMap (D.map (SegalGamma.segalMorphism 2 0)) t ∈ F.imageObjects)
    (h₁ : objMap (D.map (SegalGamma.segalMorphism 2 1)) t ∈ F.imageObjects) :
    objMap (D.map gammaFold) t ∈ F.imageObjects := by
  rw [F.mem_imageObjects_iff hD] at h₀ h₁ ⊢
  obtain ⟨y₀, h₀⟩ := h₀
  obtain ⟨y₁, h₁⟩ := h₁
  obtain ⟨s, hs⟩ := F.model_complete.1.exists_vertex_segal 2 (op (zeroIndex 3)) ![y₀, y₁]
  refine ⟨objMap (F.model.map gammaFold) s, ?_⟩
  have h : SSet.π₀.mk (objMap (F.incl.app (2 : ℕ)) s) = SSet.π₀.mk t := by
    refine (hD.1.2 2 (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_mk_eq_of_forall_pi_π fun β => ?_
    have e (r : (D.obj (2 : ℕ)).Obj) := congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) r))
      (Limits.Pi.lift_π (fun β : Fin 2 =>
        (D.map (SegalGamma.segalMorphism 2 β)).app (op (zeroIndex 3))) β)
    have hβ : SSet.π₀.mk (objMap (F.incl.app (1 : ℕ)) (![y₀, y₁] β)) =
        SSet.π₀.mk (objMap (D.map (SegalGamma.segalMorphism 2 β)) t) := by
      fin_cases β
      exacts [h₀, h₁]
    refine (e _).trans (Eq.trans ?_ (hβ.trans (e t).symm))
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ ((F.incl.app (1 : ℕ)).app (op (zeroIndex 3)))) (hs β))
    exact congrArg (fun f => SSet.π₀.mk (objMap f s))
      (F.incl.naturality (SegalGamma.segalMorphism 2 β)).symm
  refine Eq.trans ?_ (congrArg (SSet.mapπ₀ ((D.map gammaFold).app (op (zeroIndex 3)))) h)
  exact congrArg (fun f => SSet.π₀.mk (objMap f s)) (F.incl.naturality gammaFold)

/-- **A full embedding is an equivalence with the full part on its image.** -/
theorem exists_hom_subGamma :
    ∃ e : F.model ⟶ subGamma D F.imageObjects Set.univ,
      e ≫ subGamma.ι D F.imageObjects Set.univ = F.incl ∧
        ∀ m K, IsWeakEquivalence ((e.app m).app K) := by
  have hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ F.imageObjects → b ∈ F.imageObjects :=
    fun a b h ha => (F.mem_imageObjects_iff hD).2
      (((F.mem_imageObjects_iff hD).1 ha).imp fun _ hy => hy.trans h)
  have hS := isSymmetricMonoidalComplete_subGamma D F.imageObjects hp hD
    (F.unit_mem_imageObjects hD) fun t => F.fold_mem_imageObjects hD
  have hι := ObjectSub.isComponentInclusion_ι D F.imageObjects hp
  obtain ⟨e, he⟩ := CobordismLow.DualLink.exists_hom_lift hι F.incl fun m K b =>
    (ObjectSub.mem_range_ι_iff D F.imageObjects m K _).2 fun v g =>
      (F.mem_imageObjects_iff hD).2 ⟨objMap (F.model.map g) (((F.model.obj m).map v.op).app _ b),
        congrArg SSet.π₀.mk ((congrArg (fun f => objMap f (((F.model.obj m).map v.op).app _ b))
          (F.incl.naturality g)).trans (congrArg (fun f => objMap (D.map g) (f.app _ b))
            ((F.incl.app m).naturality v.op)))⟩
  refine ⟨e, he, isWeakEquivalence_app_of_one e (F.model_complete.2 _).1.kanComplex_level
    (hS.2 _).1.kanComplex_level F.model_complete.1.2 hS.1.2 ?_⟩
  refine IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal ⟨fun z => ?_,
    fun x y => ?_⟩ (F.model_complete.2 _) (hS.2 _)
  · obtain ⟨y, hy⟩ := (F.mem_imageObjects_iff hD).1 (ObjectSub.objMap_ι_mem D F.imageObjects z)
    have := (hD.2 (1 : ℕ)).1.kanComplex_level (op (zeroIndex 3))
    refine ⟨y, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hS.2 (1 : ℕ)) _ _).2
      (injective_mapπ₀_of_componentInclusion (hι (1 : ℕ) (op (zeroIndex 3))) ?_)⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine Eq.trans ?_ hy
    exact congrArg (fun f => SSet.π₀.mk (objMap (f.app (1 : ℕ)) y)) he
  · have h : IsDwyerKanEquivalence (homSpaceMap (e.app (1 : ℕ)) x y ≫
        homSpaceMap ((subGamma.ι D F.imageObjects Set.univ).app (1 : ℕ))
          (objMap (e.app (1 : ℕ)) x) (objMap (e.app (1 : ℕ)) y)) := by
      rw [← homSpaceMap_comp]
      have h := F.fullyFaithful
      rw [← he] at h
      exact h x y
    exact (isDwyerKanEquivalence_iff_of_levelwise (a := 𝟙 _) (Category.id_comp _).symm
      ((F.model_complete.2 _).1.homSpace x y) ((hS.2 _).1.homSpace _ _)
      ((F.model_complete.2 _).1.homSpace x y) ((hD.2 _).1.homSpace _ _)
      (fun K => isWeakEquivalence_id _) (fun K => FullSub.isWeakEquivalence_homSpaceMapOfEq _ rfl
        rfl (hι _) K (ObjectSub.mem_range_ι_of_ends D F.imageObjects _ K))
      (kanComplex_homSpace_obj (F.model_complete.2 _).1.kanComplex_level _ _)
      (kanComplex_homSpace_obj (hS.2 _).1.kanComplex_level _ _)
      (kanComplex_homSpace_obj (F.model_complete.2 _).1.kanComplex_level _ _)
      (kanComplex_homSpace_obj (hD.2 _).1.kanComplex_level _ _)).2 h

omit hD in
/-- **Full embeddings and full parts.** A symmetric monoidal 3-category `D` contains `B` as a full
sub-3-category exactly when a class of objects of `D`, closed under equivalence and with the unit
and the products of its members, spans a full part of `D` that is equivalent to `B`. -/
theorem nonempty_iff_exists_subGamma (hD : IsSymmetricMonoidalComplete D) :
    Nonempty (FullEmbedding B D) ↔ ∃ p : Set (D.obj (1 : ℕ)).Obj,
      (∀ a b, IsEquivalentObj (D.obj (1 : ℕ)) a b → a ∈ p → b ∈ p) ∧
      (∀ e : (D.obj (0 : ℕ)).Obj, objMap (D.map (SegalGamma.unitHom (1 : ℕ))) e ∈ p) ∧
      (∀ t : (D.obj (2 : ℕ)).Obj, objMap (D.map (SegalGamma.segalMorphism 2 0)) t ∈ p →
        objMap (D.map (SegalGamma.segalMorphism 2 1)) t ∈ p → objMap (D.map gammaFold) t ∈ p) ∧
      ∃ (M : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (b : M ⟶ B) (e : M ⟶ subGamma D p Set.univ),
        IsSymmetricMonoidalComplete M ∧ (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((e.app m).app K) := by
  have hE := isEquivalentObj_iff_of_isCompleteNFoldSegal (hD.2 (1 : ℕ))
  constructor
  · rintro ⟨F⟩
    obtain ⟨e, -, he⟩ := F.exists_hom_subGamma hD
    exact ⟨F.imageObjects, fun a b h ha => (F.mem_imageObjects_iff hD).2
      (((F.mem_imageObjects_iff hD).1 ha).imp fun _ hy => hy.trans ((hE a b).1 h)),
      F.unit_mem_imageObjects hD, fun t => F.fold_mem_imageObjects hD, F.model, F.toBase, e,
      F.model_complete, F.toBase_weakEquivalence, he⟩
  · rintro ⟨p, hp, hunit, hfold, M, b, e, hM, hb, he⟩
    have hp' : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p := fun a b h =>
      hp a b ((hE a b).2 h)
    have hS := isSymmetricMonoidalComplete_subGamma D p hp' hD hunit hfold
    exact ⟨{
      model := M
      model_complete := hM
      toBase := b
      toBase_weakEquivalence := hb
      incl := e ≫ subGamma.ι D p Set.univ
      fullyFaithful := fun x y => (isDwyerKanEquivalence_homSpaceMapOfEq_iff_of
        isDwyerKanEquivalence_iff_of_levelwise (Category.comp_id _) (hM.2 _).1 (hD.2 _).1
        (hS.2 _).1 (hD.2 _).1 (he _) (fun _ => isWeakEquivalence_of_isIso _)
        rfl rfl rfl rfl rfl rfl rfl rfl).2 (ObjectSub.isDwyerKanEquivalence_homSpaceMap_ι D p hp'
          (fun m => (hD.2 m).1.kanComplex_level) _ _ _) }⟩

end FullEmbedding

end Image

end HigherFusion

/-
Cartesian edges and Cartesian fibrations through slices over edges.
-/
import Canon.CategoryTheory.InfinityTwo.Seq
import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.Lifting
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.Proofs.StronglyFinalSlice

/-!
# Cartesian edges and Cartesian fibrations through slices

Lurie calls an edge `f : x ⟶ y` of `C` Cartesian for an inner fibration `q : C ⟶ D` if the map of
slices `C_{/f} ⟶ C_{/y} ×_{D_{/q y}} D_{/q f}` is a trivial Kan fibration.  The library asks for
fillers of horns instead.  We prove that the two conditions agree.  For coCartesian edges this is
known, and the slice over a diagram is opposite to the slice under the opposite diagram.

## Main definitions and results

* `FoundationalLemmas.CoCartesianSlice.sliceMapOver`: the map of slices.
* `FoundationalLemmas.CoCartesianSlice.trivialFibrations_sliceMapOver_iff`: Cartesian edges.
* `FoundationalLemmas.CoCartesianSlice.isCartesianFibration_iff`,
  `FoundationalLemmas.CoCartesianSlice.isCartesianFibration_iff_of_op`: Cartesian fibrations.

## See more

* J. Lurie, *Higher topos theory*, Definitions 2.4.1.1 and 2.4.2.1.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite SSet
open AugmentedSimplexCategory Published2.OrdinalSum

noncomputable section

namespace FoundationalLemmas.CoCartesianSlice

variable {K L C D : SSet.{u}}

/-- The map of slices over diagrams that restricts the diagrams. -/
def restrictOver (i : K ⟶ L) {r : L ⟶ C} {r' : K ⟶ C} (e : i ≫ r = r') :
    sliceOver r ⟶ sliceOver r' where
  app _ := ↾fun η ↦ ⟨augMap i ≫ η.1, fun b σ ↦ by
    subst e
    exact (η.2 b ((augMap i).app b σ)).trans (by rw [Functor.map_comp, Functor.map_comp]; rfl)⟩
  naturality _ _ _ := rfl

/-- The map of slices over diagrams that composes with a map out of `C`. -/
def pushOver (q : C ⟶ D) {r : K ⟶ C} {r' : K ⟶ D} (e : r ≫ q = r') :
    sliceOver r ⟶ sliceOver r' where
  app n := ↾fun η ↦ ⟨η.1 ≫ Functor.whiskerLeft
    ((curriedTensor AugmentedSimplexCategory).obj (inclusion.obj n.unop)).op (augMap q),
    fun b σ ↦ by
      subst e
      refine (NatTrans.naturality_apply (augMap q) (inr (inclusion.obj n.unop) b.unop).op
        (η.1.app b σ)).symm.trans ((congrArg ((augMap q).app b) (η.2 b σ)).trans ?_)
      rw [Functor.map_comp, Functor.map_comp]
      rfl⟩
  naturality n n' θ := by
    ext η
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
    exact NatTrans.naturality_apply (augMap q) _ (η.1.app b σ)

/-- The map of slices under diagrams that restricts the diagrams. -/
def restrictUnder (i : K ⟶ L) {r : L ⟶ C} {r' : K ⟶ C} (e : i ≫ r = r') :
    sliceUnder r ⟶ sliceUnder r' where
  app _ := ↾fun η ↦ ⟨augMap i ≫ η.1, fun b σ ↦ by
    subst e
    exact (η.2 b ((augMap i).app b σ)).trans (by rw [Functor.map_comp, Functor.map_comp]; rfl)⟩
  naturality _ _ _ := rfl

theorem isIso_restrictUnder (i : K ⟶ L) [IsIso i] {r : L ⟶ C} {r' : K ⟶ C} (e : i ≫ r = r') :
    IsIso (restrictUnder i e) := by
  subst e
  exact InfinityCat.isIso_sliceUnderRestrict i r

/-- The opposite of the slice over a diagram, as the slice under a reindexed opposite diagram. -/
def toUnder (e : L ⟶ K.op) {r : K ⟶ C} {r' : L ⟶ C.op} (h : e ≫ opFunctor.map r = r') :
    (sliceOver r).op ⟶ sliceUnder r' :=
  (sliceOverOpIso r).hom ≫ restrictUnder e h

theorem isIso_toUnder (e : L ⟶ K.op) [IsIso e] {r : K ⟶ C} {r' : L ⟶ C.op}
    (h : e ≫ opFunctor.map r = r') : IsIso (toUnder e h) :=
  have := isIso_restrictUnder e h
  IsIso.comp_isIso

theorem augMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    augMap (f ≫ g) = augMap f ≫ augMap g := by
  rw [augMap, Functor.map_comp, Functor.map_comp]

/-- Simplices on an ordinal sum read backwards are natural. -/
theorem reverse_naturality (p : C ⟶ D) (a b : AugmentedSimplexCategory)
    (z : C.trivAugmentationPresheaf.obj (op (a ⊗ b))) :
    reverse D a b ((trivAugmentationPresheafMap p).app (op (a ⊗ b)) z) =
      (trivAugmentationPresheafMap (opFunctor.map p)).app (op (b ⊗ a)) (reverse C a b z) :=
  (congrArg _ (NatTrans.naturality_apply (trivAugmentationPresheafMap p) _ z).symm).trans
    (augOp_naturality p _)

/-- The opposite of a map of slices over diagrams that restricts the diagrams. -/
theorem restrictOver_toUnder {K' L' : SSet.{u}} {i : K ⟶ L} {r : L ⟶ C} {r' : K ⟶ C}
    (h : i ≫ r = r') {e : L' ⟶ L.op} {t : L' ⟶ C.op} (he : e ≫ opFunctor.map r = t)
    {e' : K' ⟶ K.op} {t' : K' ⟶ C.op} (he' : e' ≫ opFunctor.map r' = t') {j : K' ⟶ L'}
    (hj : j ≫ t = t') (hij : e' ≫ opFunctor.map i = j ≫ e) :
    opFunctor.map (restrictOver i h) ≫ toUnder e' he' = toUnder e he ≫ restrictUnder j hj := by
  ext n s
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  refine congrArg (fun z ↦ reverse C (inclusion.obj n.unop) b.unop ((opObjEquiv s).1.app b z))
    ((Equiv.eq_symm_apply _).2 ((augOp_naturality i _).trans ?_))
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
  have H : augMap e' ≫ augMap (opFunctor.map i) = augMap j ≫ augMap e := by
    rw [← augMap_comp, ← augMap_comp, hij]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app H b) σ

/-- The opposite of a map of slices over diagrams that composes with a map. -/
theorem pushOver_toUnder {m : ℕ} {p : C ⟶ D} {r : K ⟶ C} {r' : K ⟶ D} (h : r ≫ p = r')
    {e : Δ[m] ⟶ K.op} {t : Δ[m] ⟶ C.op} (he : e ≫ opFunctor.map r = t) {t' : Δ[m] ⟶ D.op}
    (he' : e ≫ opFunctor.map r' = t') (ht : t ≫ opFunctor.map p = t') :
    opFunctor.map (pushOver p h) ≫ toUnder e he' = toUnder e he ≫ push t (opFunctor.map p) ht := by
  ext n s
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  exact reverse_naturality p _ _ _

variable (q : C ⟶ D) (f : C _⦋1⦌)

/-- The target of an edge, as a map out of the point, restricts the edge. -/
theorem δ_zero_comp_edge (f : C _⦋1⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm f = SSet.const (C.δ 0 f) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  apply SSet.yonedaEquiv.injective
  rw [InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The map `C_{/y} ⟶ D_{/q y}` of slices over the target `y` of an edge. -/
def vertexMapOver : sliceOverVertex (C.δ 0 f) ⟶ sliceOverVertex (q.app _ (C.δ 0 f)) :=
  pushOver q (SSet.const_comp _ _)

/-- The map `D_{/q f} ⟶ D_{/q y}` that restricts to the target of the edge. -/
def targetMap :
    sliceOver (yonedaEquiv.symm (q.app _ f)) ⟶ sliceOverVertex (q.app _ (C.δ 0 f)) :=
  restrictOver (stdSimplex.δ (0 : Fin 2))
    ((δ_zero_comp_edge _).trans (congrArg SSet.const (NatTrans.naturality_apply q _ f).symm))

/-- The map `C_{/f} ⟶ C_{/y} ×_{D_{/q y}} D_{/q f}`. -/
def sliceMapOver :
    sliceOver (yonedaEquiv.symm f) ⟶ pullback (vertexMapOver q f) (targetMap q f) :=
  pullback.lift (restrictOver (stdSimplex.δ (0 : Fin 2)) (δ_zero_comp_edge f))
    (pushOver q (edge_comp q f)) (by
      ext n η
      rfl)

/-- The opposite of a simplex of `C`, as a map out of the standard simplex. -/
theorem opIso_inv_comp {m : ℕ} (s : C _⦋m⦌) :
    (stdSimplex.opIso.{u} ⦋m⦌).inv ≫ opFunctor.map (yonedaEquiv.symm s) =
      yonedaEquiv.symm (opObjEquiv.symm s : C.op _⦋m⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have h : opObjEquiv (yonedaEquiv (stdSimplex.opIso.{u} ⦋m⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋m⦌) := SSet.stdSimplex.ext _ _ fun i ↦ Fin.rev_rev i
  refine congrArg opObjEquiv.symm ((congrArg ((yonedaEquiv.symm s).app _) h).trans ?_)
  exact Functor.map_id_apply C _ s

theorem opIso_inv_comp_const (x : C _⦋0⦌) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (SSet.const x) =
      SSet.const (opObjEquiv.symm x : C.op _⦋0⦌) := by
  ext n s
  exact congrArg (fun f : n.unop ⟶ ⦋0⦌ ↦ opObjEquiv.symm (C.map f.op x)) (Subsingleton.elim _ _)

theorem opIso_inv_comp_δ :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) =
      stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv := by
  apply SSet.yonedaEquiv.injective
  refine SSet.opObjEquiv.injective (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  rfl

/-- The opposite of a slice over a vertex. -/
def opVertex {x : C _⦋0⦌} {x' : C.op _⦋0⦌} (h : opObjEquiv.symm x = x') :
    (sliceOverVertex x).op ⟶ sliceUnderVertex x' :=
  toUnder (r := (SSet.const x : Δ[0] ⟶ C)) (stdSimplex.opIso.{u} ⦋0⦌).inv
    ((opIso_inv_comp_const x).trans (congrArg SSet.const h))

instance {x : C _⦋0⦌} {x' : C.op _⦋0⦌} (h : opObjEquiv.symm x = x') : IsIso (opVertex h) :=
  isIso_toUnder _ _

/-- The opposite of a slice over an edge. -/
def opEdge {e : C _⦋1⦌} {e' : C.op _⦋1⦌} (h : opObjEquiv.symm e = e') :
    (sliceOver (yonedaEquiv.symm e)).op ⟶ sliceUnder (yonedaEquiv.symm e') :=
  toUnder (r := yonedaEquiv.symm e) (stdSimplex.opIso.{u} ⦋1⦌).inv
    ((opIso_inv_comp e).trans (congrArg yonedaEquiv.symm h))

instance {e : C _⦋1⦌} {e' : C.op _⦋1⦌} (h : opObjEquiv.symm e = e') : IsIso (opEdge h) :=
  isIso_toUnder _ _

theorem vertexMapOver_opVertex {f' : C.op _⦋1⦌} (h : opObjEquiv.symm (C.δ 0 f) = C.op.δ 1 f')
    (h' : opObjEquiv.symm (q.app _ (C.δ 0 f)) = (opFunctor.map q).app _ (C.op.δ 1 f')) :
    opFunctor.map (vertexMapOver q f) ≫ opVertex h' =
      opVertex h ≫ vertexMap (opFunctor.map q) f' := by
  delta opVertex vertexMap vertexMapOver
  exact pushOver_toUnder _ _ _ _

theorem restrictOver_opVertex {e : C _⦋1⦌} {y : C _⦋0⦌}
    (hy : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e = SSet.const y) {e' : C.op _⦋1⦌}
    {y' : C.op _⦋0⦌} (hy' : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e' = SSet.const y')
    (h : opObjEquiv.symm e = e') (h' : opObjEquiv.symm y = y') :
    opFunctor.map (restrictOver (stdSimplex.δ (0 : Fin 2)) hy) ≫ opVertex h' =
      opEdge h ≫ restrict (yonedaEquiv.symm e') (SimplexCategory.δ (1 : Fin 2)) hy' := by
  delta opVertex opEdge
  exact restrictOver_toUnder _ _ _ hy' opIso_inv_comp_δ

theorem targetMap_opVertex {f' : C.op _⦋1⦌}
    (h : opObjEquiv.symm (q.app _ f) = (opFunctor.map q).app _ f')
    (h' : opObjEquiv.symm (q.app _ (C.δ 0 f)) = (opFunctor.map q).app _ (C.op.δ 1 f')) :
    opFunctor.map (targetMap q f) ≫ opVertex h' = opEdge h ≫ sourceMap (opFunctor.map q) f' :=
  restrictOver_opVertex _ _ _ _

theorem pushOver_opEdge {f' : C.op _⦋1⦌} (h : opObjEquiv.symm f = f')
    (h' : opObjEquiv.symm (q.app _ f) = (opFunctor.map q).app _ f') :
    opFunctor.map (pushOver q (edge_comp q f)) ≫ opEdge h' =
      opEdge h ≫ push (yonedaEquiv.symm f') (opFunctor.map q) (edge_comp _ f') := by
  delta opEdge
  exact pushOver_toUnder _ _ _ _

/-- An edge is Cartesian exactly when the map of slices is a trivial Kan fibration. -/
theorem trivialFibrations_sliceMapOver_iff :
    trivialFibrations (sliceMapOver q f) ↔ SSet.IsCartesianEdge q f := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  have : trivialFibrations.{u}.RespectsIso :=
    inferInstanceAs (MorphismProperty.monomorphisms SSet.{u}).rlp.RespectsIso
  obtain ⟨f', hf⟩ : ∃ f' : C.op _⦋1⦌, opObjEquiv.symm f = f' := ⟨_, rfl⟩
  have h₀ : opObjEquiv.symm (C.δ 0 f) = C.op.δ 1 f' := hf ▸ (op_δ C 1 _).symm
  have h₁ : opObjEquiv.symm (q.app _ f) = (opFunctor.map q).app _ f' :=
    congrArg ((opFunctor.map q).app _) hf
  have h₂ : opObjEquiv.symm (q.app _ (C.δ 0 f)) = (opFunctor.map q).app _ (C.op.δ 1 f') :=
    congrArg ((opFunctor.map q).app _) h₀
  let e₀ : opFunctor.obj _ ≅ _ := asIso (opVertex h₀)
  let e₁ : opFunctor.obj _ ≅ _ := asIso (opEdge h₁)
  let e₂ : opFunctor.obj _ ≅ _ := asIso (opVertex h₂)
  have h := ((IsPullback.of_hasPullback (vertexMapOver q f) (targetMap q f)).map
    opFunctor).of_iso (Iso.refl _) e₀ e₁ e₂
      (Category.id_comp _).symm (Category.id_comp _).symm
      (vertexMapOver_opVertex q f h₀ h₂) (targetMap_opVertex q f h₁ h₂)
  have key : opFunctor.map (sliceMapOver q f) ≫ h.isoPullback.hom =
      opEdge hf ≫ sliceMap (opFunctor.map q) f' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h.isoPullback_hom_fst, ← Functor.map_comp_assoc]
      refine (congrArg (opFunctor.map · ≫ e₀.hom) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ (congrArg (opEdge hf ≫ ·) (pullback.lift_fst _ _ _)).symm)
      exact restrictOver_opVertex _ _ hf h₀
    · rw [Category.assoc, Category.assoc, h.isoPullback_hom_snd, ← Functor.map_comp_assoc]
      refine (congrArg (opFunctor.map · ≫ e₁.hom) (pullback.lift_snd _ _ _)).trans
        (Eq.trans ?_ (congrArg (opEdge hf ≫ ·) (pullback.lift_snd _ _ _)).symm)
      exact pushOver_opEdge q f hf h₁
  rw [InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op, ← trivialFibrations_sliceMap_iff, hf,
    ← InfinityCat.trivialFibrations_opFunctor_map_iff,
    ← trivialFibrations.cancel_right_of_respectsIso _ h.isoPullback.hom, key,
    trivialFibrations.cancel_left_of_respectsIso]

/-- A map is a Cartesian fibration exactly when it is an inner fibration and every edge of the base
lifts, with a given target, to an edge for which the map of slices over it is a trivial Kan
fibration. -/
theorem isCartesianFibration_iff : SSet.IsCartesianFibration q ↔ InnerFibration q ∧
    ∀ (y : C _⦋0⦌) (f : D _⦋1⦌), D.δ 0 f = q.app _ y →
      ∃ e : C _⦋1⦌, C.δ 0 e = y ∧ q.app _ e = f ∧ trivialFibrations (sliceMapOver q e) := by
  simp only [trivialFibrations_sliceMapOver_iff]
  exact Iff.rfl

/-- The same for Cartesian edges defined as the edges with coCartesian opposites. -/
theorem isCartesianFibration_iff_of_op : InfinityCat.IsCartesianFibration q ↔ InnerFibration q ∧
    ∀ (y : C _⦋0⦌) (f : D _⦋1⦌), D.δ 0 f = q.app _ y →
      ∃ e : C _⦋1⦌, C.δ 0 e = y ∧ q.app _ e = f ∧ trivialFibrations (sliceMapOver q e) := by
  simp only [trivialFibrations_sliceMapOver_iff,
    InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op]
  exact Iff.rfl

end FoundationalLemmas.CoCartesianSlice

end

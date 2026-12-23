import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Directions of multisimplicial spaces

In each direction a multisimplicial space gives a simplicial space, with all other indices fixed.
This file computes the indices it runs through, also for the inner parts of a diagram, and passes
the Segal conditions and completeness along levelwise weak equivalences.

## Main results

* `FurtherTheorems.TangleHypothesis.innerPart_direction`: a direction of an inner part is one of the
  whole diagram.
* `FurtherTheorems.TangleHypothesis.isCompleteSegalSpace_iff_of_levelwise`
* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_lift_of_contractible`: a homotopy pullback over
  a contractible Kan complex is a product.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Canon Canon.MultiSimplicialSpace HigherCat.Bridge

namespace FurtherTheorems.TangleHypothesis

/-! ### The indices of a direction -/

section Indices

variable {n : ℕ} {i j : Fin n} {k : MultiSimplex n}

/-- The index of the direction runs. -/
theorem directionFunctor_obj_self (a : SimplexCategory) : (directionFunctor i k).obj a i = a :=
  congrArg (fun F : SimplexCategory ⥤ SimplexCategory => F.obj a) (if_pos rfl)

/-- The other indices are fixed. -/
theorem directionFunctor_obj_of_ne (h : j ≠ i) (a : SimplexCategory) :
    (directionFunctor i k).obj a j = k j :=
  congrArg (fun F : SimplexCategory ⥤ SimplexCategory => F.obj a) (if_neg h)

/-- The indices of a direction are the fixed ones with one of them replaced. -/
theorem directionFunctor_obj (i : Fin n) (k : MultiSimplex n) (a : SimplexCategory) :
    (directionFunctor i k).obj a = Function.update k i a := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · rw [directionFunctor_obj_self, Function.update_self]
  · rw [directionFunctor_obj_of_ne h, Function.update_of_ne h]

/-- In the index of the direction, a morphism is itself. -/
theorem directionFunctor_map_self {a b : SimplexCategory} (f : a ⟶ b) :
    (directionFunctor i k).map f i = eqToHom (directionFunctor_obj_self a) ≫ f ≫
      eqToHom (directionFunctor_obj_self b).symm :=
  Functor.congr_hom (if_pos rfl) f

/-- In the other indices, a morphism is the identity. -/
theorem directionFunctor_map_of_ne (h : j ≠ i) {a b : SimplexCategory} (f : a ⟶ b) :
    (directionFunctor i k).map f j = eqToHom (directionFunctor_obj_of_ne h a) ≫
      eqToHom (directionFunctor_obj_of_ne h b).symm :=
  (Functor.congr_hom (if_neg h) f).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The direction `i` does not depend on the `i`-th of the fixed indices. -/
theorem direction_update (Z : MultiSimplicialSpace.{u} n) (i : Fin n) (k : MultiSimplex n)
    (a : SimplexCategory) : Z.direction i (Function.update k i a) = Z.direction i k := by
  refine congrArg (fun F : ∀ _ : Fin n, SimplexCategory ⥤ SimplexCategory =>
    (Functor.pi' F).op ⋙ Z) (funext fun j => ?_)
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne h]

/-- The index of the `k`-cells is `1` in the first `k` places and `0` in the others. -/
theorem cell_len (k n : ℕ) (i : Fin n) :
    (MultiSimplex.cell k n i).len = if i.val < k then 1 else 0 := by
  induction n generalizing k with
  | zero => exact i.elim0
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact (ih k i).trans (by simp)

end Indices

/-! ### Inner parts -/

section Inner

variable {d r : ℕ}

/-- The outer indices of an inner part are the chosen ones. -/
theorem innerIncl_obj_castAdd (o : MultiSimplex d) (b : MultiSimplex r) (i : Fin d) :
    o.innerIncl.obj b (Fin.castAdd r i) = o i := by
  simp [MultiSimplex.innerIncl]

/-- The inner indices of an inner part run. -/
theorem innerIncl_obj_natAdd (o : MultiSimplex d) (b : MultiSimplex r) (i : Fin r) :
    o.innerIncl.obj b (Fin.natAdd d i) = b i := by
  simp [MultiSimplex.innerIncl]

/-- The inner indices of an inner part, as functors. -/
theorem innerIncl_comp_eval_natAdd (o : MultiSimplex d) (i : Fin r) :
    o.innerIncl ⋙ Pi.eval _ (Fin.natAdd d i) = Pi.eval (fun _ : Fin r => SimplexCategory) i :=
  (Functor.pi'_eval _ _).trans (Fin.addCases_right i)

/-- In the inner indices, a morphism is itself. -/
theorem innerIncl_map_natAdd (o : MultiSimplex d) {b b' : MultiSimplex r} (f : b' ⟶ b)
    (i : Fin r) : o.innerIncl.map f (Fin.natAdd d i) = eqToHom (innerIncl_obj_natAdd o b' i) ≫
      f i ≫ eqToHom (innerIncl_obj_natAdd o b i).symm :=
  Functor.congr_hom (innerIncl_comp_eval_natAdd o i) f

/-- A direction of an inner part is one of the whole diagram. -/
theorem innerPart_direction {o : MultiSimplex d} (X : MultiSimplicialSpace.{u} (d + r))
    (i : Fin r) (k : MultiSimplex r) :
    (X.innerPart o).direction i k = X.direction (Fin.natAdd d i) (o.innerIncl.obj k) := by
  refine congrArg (fun F : SimplexCategory ⥤ MultiSimplex (d + r) => F.op ⋙ X)
    (Functor.pi_ext _ _ fun j => ?_ : directionFunctor i k ⋙ o.innerIncl =
      directionFunctor (Fin.natAdd d i) (o.innerIncl.obj k))
  rw [Functor.pi'_eval]
  induction j using Fin.addCases with
  | left l =>
    have h : Fin.castAdd r l ≠ Fin.natAdd d i := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have e : o.innerIncl ⋙ Pi.eval _ (Fin.castAdd r l) = (Functor.const _).obj (o l) :=
      (Functor.pi'_eval _ _).trans (Fin.addCases_left l)
    rw [if_neg h, innerIncl_obj_castAdd]
    exact congrArg (directionFunctor i k ⋙ ·) e
  | right l =>
    refine (congrArg (directionFunctor i k ⋙ ·) (innerIncl_comp_eval_natAdd o l)).trans
      ((Functor.pi'_eval _ _).trans ?_)
    rw [innerIncl_obj_natAdd]
    simp only [Fin.natAdd_inj]

end Inner

/-! ### Levelwise weak equivalences -/

section Levelwise

variable {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}

/-- The Segal condition passes along levelwise weak equivalences to diagrams of Kan complexes. -/
theorem isSegalSpace_of_levelwise (hX : X.IsSegalSpace) (hF : IsLevelwiseWeakEquivalence F)
    (hY : ∀ a, SSet.KanComplex (Y.obj a)) : Y.IsSegalSpace :=
  canon_isSegalSpace ((HigherCat.isSegalSpace_iff_of_isWeakEquivalence F
    (fun _ => (isWeakEquivalence_iff _).1 (hF _)) (fun _ => hX.isKan _) fun _ => hY _).1
      (isSegalSpace_of_canon hX))

/-- Completeness passes along levelwise weak equivalences of diagrams of Kan complexes, in both
directions. -/
theorem isCompleteSegalSpace_iff_of_levelwise (hF : IsLevelwiseWeakEquivalence F)
    (hX : ∀ a, SSet.KanComplex (X.obj a)) (hY : ∀ a, SSet.KanComplex (Y.obj a)) :
    X.IsCompleteSegalSpace ↔ Y.IsCompleteSegalSpace := by
  have h := HigherCat.isCompleteSegalSpace_iff_of_isWeakEquivalence F
    (fun _ => (isWeakEquivalence_iff _).1 (hF _)) (fun _ => hX _) fun _ => hY _
  exact ⟨fun hc => canon_isCompleteSegalSpace (h.1 (isCompleteSegalSpace_of_canon hc)),
    fun hc => canon_isCompleteSegalSpace (h.2 (isCompleteSegalSpace_of_canon hc))⟩

/-- A map of simplicial spaces preserves invertible edges. -/
theorem isInvertibleEdge_map (F : X ⟶ Y) {f : (X _⦋1⦌) _⦋0⦌} (hf : X.IsInvertibleEdge f) :
    Y.IsInvertibleEdge ((F.app (op ⦋1⦌)).app (op ⦋0⦌) f) := by
  have key : ∀ {a b : SimplexCategoryᵒᵖ} (u : a ⟶ b) (s : (X.obj a) _⦋0⦌),
      (F.app b).app _ ((X.map u).app _ s) = (Y.map u).app _ ((F.app a).app _ s) := fun u s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality u) _) s
  have hδ : ∀ (p : Fin 3) (s : (X _⦋2⦌) _⦋0⦌) (g : (X _⦋1⦌) _⦋0⦌),
      SSet.π₀.mk ((X.δ p).app _ s) = SSet.π₀.mk g →
        SSet.π₀.mk ((Y.δ p).app _ ((F.app _).app _ s)) = SSet.π₀.mk ((F.app _).app _ g) :=
    fun p s g h => (congrArg SSet.π₀.mk (key (SimplexCategory.δ p).op s)).symm.trans
      (π₀_mk_app_eq _ h)
  have hσ : ∀ z : (X _⦋0⦌) _⦋0⦌, (F.app _).app _ ((X.σ 0).app _ z) =
      (Y.σ 0).app (op ⦋0⦌) ((F.app _).app _ z) := key (SimplexCategory.σ 0).op
  obtain ⟨⟨s, z, h₁, h₂⟩, t, w, h₃, h₄⟩ := hf
  exact ⟨⟨_, _, hδ _ _ _ h₁, (hδ _ _ _ h₂).trans (congrArg _ (hσ z))⟩, _, _, hδ _ _ _ h₃,
    (hδ _ _ _ h₄).trans (congrArg _ (hσ w))⟩

variable {n : ℕ} {X Y : MultiSimplicialSpace.{u} n} {F : X ⟶ Y}

/-- A map of diagrams that is bijective on simplices is an isomorphism. -/
theorem isIso_of_bijective (F : X ⟶ Y) (h : ∀ b m, Function.Bijective ((F.app b).app m)) :
    IsIso F := by
  have : ∀ b, IsIso (F.app b) := fun b => by
    have : ∀ m, IsIso ((F.app b).app m) := fun m => (isIso_iff_bijective _).2 (h b m)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A levelwise weak equivalence is one in each direction. -/
theorem isLevelwiseWeakEquivalence_direction (hF : IsLevelwiseWeakEquivalence F) (i : Fin n)
    (k : MultiSimplex n) :
    IsLevelwiseWeakEquivalence (Functor.whiskerLeft (directionFunctor i k).op F) :=
  fun _ => hF _

/-- The Segal conditions in all directions pass along levelwise weak equivalences to diagrams of
Kan complexes. -/
theorem isNUpleSegalSpace_of_levelwise (hX : X.IsNUpleSegalSpace)
    (hF : IsLevelwiseWeakEquivalence F) (hY : ∀ k, SSet.KanComplex (Y.obj k)) :
    Y.IsNUpleSegalSpace :=
  ⟨hY, fun i k => isSegalSpace_of_levelwise (hX.isSegal i k)
    (isLevelwiseWeakEquivalence_direction hF i k) fun _ => hY _⟩

end Levelwise

/-! ### Homotopy pullbacks -/

/-- A homotopy pullback over a contractible Kan complex is a product. -/
theorem isWeakEquivalence_lift_of_contractible {W A B Z : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex Z] (hZ : Canon.IsWeakEquivalence (toUnit Z)) {p : W ⟶ A}
    {q : W ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z} {w : p ≫ f = q ≫ g} (h : Canon.IsHomotopyPullback p q w) :
    Canon.IsWeakEquivalence (lift p q) := by
  let t : Z ⟶ HigherCat.discrete.obj PUnit.{u + 1} := SSet.const PUnit.unit
  have ht : HigherCat.IsWeakEquivalence t :=
    .of_comp_right ((HigherCat.isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2
      ⟨inferInstance⟩) ((isWeakEquivalence_iff _).1 hZ)
  refine (isWeakEquivalence_iff _).2 (HigherCat.isWeakEquivalence_lift_of_isHomotopyPullback
    (Iso.refl _) (f := f ≫ t) (g := g ≫ t) ?_)
  exact (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence (HigherCat.isWeakEquivalence_id W)
    (HigherCat.isWeakEquivalence_id A) (HigherCat.isWeakEquivalence_id B) ht (Category.comp_id _)
    (Category.comp_id _) (Category.id_comp _).symm (Category.id_comp _).symm w
    (by rw [reassoc_of% w])).1 (isHomotopyPullback_of_canon h)

end FurtherTheorems.TangleHypothesis

import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartLoops
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValuePoints
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Values at an output as tensor products of sheaves on a prestack

Let the dg points of a prestack be mapped, over the algebras, to the space of the part at the
start of an output.  If the move of the level is coCartesian at their images, the value at the
end, pulled back along a transport, is the tensor product of the values at the inputs, pulled back
along transports to them.  For two inputs the classes of sheaves multiply.

## Main results

* `LanglandsTheory.HeckeAction.sheafClass_pulledSheaf_eq_of_homotopy`: homotopic maps give one class.
* `LanglandsTheory.HeckeAction.isTensorOf_pulledSheaf`: the tensor product.
* `LanglandsTheory.HeckeAction.sheafClass_pulledSheaf_eq_mul`: **the classes multiply**.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open LanglandsTheory.Hecke (pulledSheaf leafPart leafHom card_leaves_eq_one)

noncomputable section

namespace LanglandsTheory.HeckeAction

/-- A tensor product of a family indexed by two is one of a pair. -/
theorem isTensorOf_pair {V : SSet.{u}} {q : V ⟶ NFin.{u}} {m : ℕ} {x : Fin m → V _⦋0⦌}
    {t : V _⦋0⦌} (h : m = 2) (ht : IsTensorOf q x t) :
    IsTensorOf q ![x (Fin.cast h.symm 0), x (Fin.cast h.symm 1)] t := by
  subst h
  convert ht using 1
  exact funext fun i => by fin_cases i <;> rfl

/-- An isomorphism lying over an identification of bases is one in the fibre. -/
theorem nonempty_fiber_iso {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {S : D}
    {x y : Functor.Fiber P S} (i : x.1 ≅ y.1) (e : P.obj x.1 = P.obj y.1)
    (h : P.map i.hom = eqToHom e) : Nonempty (x ≅ y) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  subst hx
  have : P.IsHomLift (𝟙 (P.obj x)) i.hom :=
    IsHomLift.of_fac' P _ _ rfl hy (by simp [h])
  exact ⟨⟨⟨i.hom, inferInstance⟩, ⟨i.inv, inferInstance⟩, Subtype.ext i.hom_inv_id,
    Subtype.ext i.inv_hom_id⟩⟩

section Homotopic

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ} {σ : ComposableArrows O n}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s) {Y : Prestack k}

include hs in
/-- **Homotopic maps pull a value back to sheaves of one class.** -/
theorem sheafClass_pulledSheaf_eq_of_homotopy {y : SubOperation π σ} (hy : y.leaves.card = 1)
    {g₀ g₁ : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) y}
    (h₀ : g₀ ≫ partSpace.base _ (pullback.snd a (toAnimated k)) y = Prestack.dgPoints.algebra Y)
    (h₁ : g₁ ≫ partSpace.base _ (pullback.snd a (toAnimated k)) y = Prestack.dgPoints.algebra Y)
    (H : (Prestack.dgPoints Y : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) y)
    (hH : H ≫ partSpace.base _ (pullback.snd a (toAnimated k)) y =
      fst _ _ ≫ Prestack.dgPoints.algebra Y)
    (e₀ : ι₀ ≫ H = g₀) (e₁ : ι₁ ≫ H = g₁) :
    Prestack.sheafClass (pulledSheaf hs y hy g₀ h₀) =
      Prestack.sheafClass (pulledSheaf hs y hy g₁ h₁) := by
  subst e₀ e₁
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := isEquivalence_sectionsFunctor_fst (isCoCartesianFibration_moduleFamilyProj k)
    (Prestack.dgPoints.algebra Y)
  let p := moduleFamilyProj k
  let R := sectionsFunctor p H hH
  have hU : R ⋙ sectionsFunctor p ι₀ (ι₀_fst_assoc (X := _) (Prestack.dgPoints.algebra Y)) =
      sectionsFunctor p (ι₀ ≫ H) h₀ :=
    sectionsFunctor_comp p _ _ _ _
  have hU' : R ⋙ sectionsFunctor p ι₁ (ι₁_fst_assoc (X := _) (Prestack.dgPoints.algebra Y)) =
      sectionsFunctor p (ι₁ ≫ H) h₁ :=
    sectionsFunctor_comp p _ _ _ _
  let τ := factorsIso (sectionsFunctor p (fst _ Δ[1])
    (rfl : fst _ _ ≫ Prestack.dgPoints.algebra Y = _)) R (sectionsFunctor_fst_ends p _) hU hU'
  obtain ⟨e, he⟩ := map_factorsIso (sectionsFunctor p (fst _ Δ[1])
    (rfl : fst _ _ ≫ Prestack.dgPoints.algebra Y = _)) R (sectionsFunctor_fst_ends p _) hU hU'
    (sectionsIndex p (Prestack.dgPoints.algebra Y))
    ((sectionsFunctor_index p _ _).trans (sectionsFunctor_index p _ _).symm) τ rfl (valueObj hs y)
  refine Prestack.toSkeleton_eq_toSkeleton_iff.2 (nonempty_fiber_iso (τ.app (valueObj hs y)) e he)

end Homotopic

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 1}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  {Y : Prestack k} {r : Fin (π.obj (σ.obj 1)).card}
  (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (pushHom r))
  (L : ∀ i, PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (leafHom r i))
  (f : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    partSpace (pullback.fst a (toAnimated k) ≫ ω) (startPart r))
  (hf : f ≫ partSpace.base _ (pullback.snd a (toAnimated k)) (startPart r) =
    Prestack.dgPoints.algebra Y)

omit [CharZero k] in
include hf in
/-- A map to the start followed by a transport lies over the algebras. -/
theorem comp_target_base {y : SubOperation π σ} {g : startPart r ⟶ y}
    (M : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) g) :
    (f ≫ M.target) ≫ partSpace.base _ (pullback.snd a (toAnimated k)) y =
      Prestack.dgPoints.algebra Y :=
  (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) M.target_base).trans hf)

/-- A map of pointed sets as the edge of one it is identified with. -/
theorem mk₁_eq_of_comp_eqToHom {A B B' : FinPtd.{u + 1}} {g : A ⟶ B} {g' : A ⟶ B'} (e : B = B')
    (h : g ≫ eqToHom e = g') : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g' := by
  subst e h
  rw [eqToHom_refl, Category.comp_id]

/-- An edge read between equal vertices keeps what holds of it. -/
theorem exists_edge_eq {X : SSet.{v}} {a b a' b' : X _⦋0⦌} (E : Edge a b) (h₀ : a = a')
    (h₁ : b = b') {P : X _⦋1⦌ → Prop} (hP : P E.edge) :
    ∃ e : Edge a' b', e.edge = E.edge ∧ P e.edge :=
  ⟨E.ofEq h₀ h₁, rfl, hP⟩

/-- The value of a transport out of the start, pulled back and read between pulled-back sheaves,
lies over the map of positions. -/
theorem qcohProj_map_valueEdge {y : SubOperation π σ} {g : startPart r ⟶ y}
    (M : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) g)
    (hy : y.leaves.card = 1) :
    ∃ e : Edge ((sectionsPullback (moduleFamilyProj k) f hf).app (op ⦋0⦌)
          (SSet.yonedaEquiv (partValue (startPart r) hs)))
        (pulledSheaf hs y hy (f ≫ M.target) (comp_target_base f hf M)).1,
      e.edge = ((M.valueEdge hs).map (sectionsPullback (moduleFamilyProj k) f hf)).edge ∧
      (Prestack.qcohProj Y).app _ e.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map g) := by
  refine exists_edge_eq ((M.valueEdge hs).map (sectionsPullback (moduleFamilyProj k) f hf)) rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsPullback_comp (moduleFamilyProj k) M.target M.target_base f hf) (op ⦋0⦌)) _)
    (P := fun z => (Prestack.qcohProj Y).app _ z =
      ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map g)) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (sectionsPullback_proj (moduleFamilyProj k) f hf) (op ⦋1⦌)) (M.valueEdge hs).edge).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv
    (partsValue_proj (partEdge g) M.path M.path_toOperation _ M.path_base hs)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The value at the end is the tensor product of the values at the inputs.** -/
theorem isTensorOf_pulledSheaf
    (hκ : ∀ v, IsCoCartesianEdge (moduleFamilyProj k) (s.app _
      (moveEdge le_rfl (Fin.zero_le 1) le_rfl r _
        (app_snd_partSpace (startPart r) (f.app (op ⦋0⦌) v))).edge)) :
    IsTensorOf (Prestack.qcohProj Y)
      (fun i => (pulledSheaf hs (leafPart r i) (card_leaves_eq_one _ rfl) (f ≫ (L i).target)
        (comp_target_base f hf (L i))).1)
      (pulledSheaf hs (endPart r) (card_leaves_eq_one _ rfl) (f ≫ T.target)
        (comp_target_base f hf T)).1 := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  refine ⟨(sectionsPullback (moduleFamilyProj k) f hf).app _
    (SSet.yonedaEquiv (partValue (startPart r) hs)), fun i => ?_, ?_⟩
  · obtain ⟨e, he, hp'⟩ := qcohProj_map_valueEdge hs f hf (L i) (card_leaves_eq_one _ rfl)
    refine ⟨e, (hp.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_, hp'.trans
      (mk₁_eq_of_comp_eqToHom _ (Hecke.leafHom_rho r i))⟩
    have h : IsCoCartesianEdge (moduleFamilyProj k) (evalEdge ((L i).valueEdge hs |>.map
        (sectionsPullback (moduleFamilyProj k) f hf)) v).edge := by
      rw [evalEdge_valueEdge hs (L i) f hf v]
      refine hs.2 _ ?_
      refine (congrArg SubOperation.IsLevelEdge ?_).mpr (rfl :
        SubOperation.IsLevelEdge (ComposableArrows.mk₁ (leafHom r i)))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
        partsPoints (partEdge (leafHom r i)) (L i).path (L i).path_toOperation ≫ _ = _)
          (op ⦋1⦌)) _).trans ((SSet.yonedaEquiv_comp _ (partEdge (leafHom r i))).symm.trans
            ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
              (Equiv.apply_symm_apply _ _)))
    refine (congrArg (fun y => IsCoCartesianEdge (moduleFamilyProj k) ((familiesMap _ _).app _
      ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 v, y))) he).mpr ?_
    exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (coCartesianSectionsEval_app_one v _)).mp h
  · obtain ⟨e, he, hp'⟩ := qcohProj_map_valueEdge hs f hf T (card_leaves_eq_one _ rfl)
    refine ⟨e, (hp.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_, hp'.trans
      (mk₁_eq_of_comp_eqToHom _ (funext (Hecke.map_pushHom_apply r)))⟩
    obtain ⟨ha, t, ht₂, ht₁, ht₀, -⟩ := exists_evalEdge_triangle hs T f hf v
    have h := IsCoCartesianEdge.long_of_triangle hp.1 t (ht₂ ▸ hκ v) ht₀
    rw [ht₁] at h
    refine (congrArg (fun y => IsCoCartesianEdge (moduleFamilyProj k) ((familiesMap _ _).app _
      ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 v, y))) he).mpr ?_
    exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (coCartesianSectionsEval_app_one v _)).mp h

/-- **For two inputs the classes multiply.** -/
theorem sheafClass_pulledSheaf_eq_mul (h2 : (startPart (π := π) r).leaves.card = 2)
    (hκ : ∀ v, IsCoCartesianEdge (moduleFamilyProj k) (s.app _
      (moveEdge le_rfl (Fin.zero_le 1) le_rfl r _
        (app_snd_partSpace (startPart r) (f.app (op ⦋0⦌) v))).edge)) :
    Prestack.sheafClass (pulledSheaf hs (endPart r) (card_leaves_eq_one _ rfl) (f ≫ T.target)
        (comp_target_base f hf T)) =
      Prestack.sheafClass (pulledSheaf hs (leafPart r (Fin.cast h2.symm 0))
        (card_leaves_eq_one _ rfl) (f ≫ (L _).target) (comp_target_base f hf (L _))) *
      Prestack.sheafClass (pulledSheaf hs (leafPart r (Fin.cast h2.symm 1))
        (card_leaves_eq_one _ rfl) (f ≫ (L _).target) (comp_target_base f hf (L _))) := by
  refine Prestack.sheafClass_eq_mul_iff.2 ((Operators.isTensorOf_pair_iff
    (C := ⟨_, Prestack.qcohProj Y, Prestack.isSymmetricMonoidal_qcoh Y⟩)).1 ?_)
  exact isTensorOf_pair h2 (isTensorOf_pulledSheaf hs T L f hf hκ)

end LanglandsTheory.HeckeAction

end

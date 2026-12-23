import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.AssocCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Reading

/-!
# Graded 2-vector spaces map to the delooping of a datum

Let a homomorphism from a group `G` to the group of a datum be given, on whose image the associator
has no charge. If the scalars of the pentagonator are there the values of a cocycle of `G`, then the
graded 2-vector spaces with one summand that the cocycle twists map to the delooping of the datum.
All 1-morphisms in the axiom (HTA1) are copies of the unit, so its 2-morphisms have values. The
value of one side is the scalar of the pentagonator, and that of the other side is the cocycle.

## Main definitions

* `FurtherProofs.EmergentFermions.OneSummand.homomorphism`: the monoidal homomorphism.
-/

universe w v u

open CategoryTheory Bicategory TensorComparison HigherFusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

open StepDelooping StepDelooping.Point FermionDelooping

open MonoidalCategory in
/-- The value of a 2-morphism between copies of the unit is its effect on the points. -/
theorem FermionDelooping.Value.of_push {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f]
    [IsLine g] {η : f ⟶ g} {e : 𝟙_ M ≅ Hom.obj f} {e' : 𝟙_ M ≅ Hom.obj g} (he : IsUnitOf f e)
    (he' : IsUnitOf g e') {z : ℂ} (h : push (e.hom : Point f) η = z • (e'.hom : Point g)) :
    Value η z := by
  have h₁ := (FermionLines.HasValue.inv he (one_mul 1)).comp (he'.smul z)
  rw [one_mul, mul_one] at h₁
  have h₂ : e.hom ≫ mor η = z • e'.hom := h
  rw [← h₂, Iso.inv_hom_id_assoc] at h₁
  exact h₁

namespace OneSummand

variable [HasFiniteBiproducts M] (P : LineCrossing F) (hc : c.elt ≠ 1) {x : AssociatorCochain c}
  {G : Type} [Group G] {a : (Fin 4 → G) → ℂˣ} {ha : IsNormalizedCocycle a} {s : G →* K}
  {X Y Z W X' Y' : (oneSummand a ha).Obj}

/-- The image of a 1-morphism with one basis vector is the unit. -/
def vecIso (f : X ⟶ Y) [Unique (basis f)] :
    MonoidalCategory.tensorUnit M ≅ Hom.obj ((copiesFunctor (F := F) hc s).map f) :=
  Frame.iso (.ofIso (Iso.refl _)) (Frame.sum _) (Equiv.ofUnique Unit (basis f))

theorem vecIso_hom (f : X ⟶ Y) [Unique (basis f)] (b : basis f) :
    (vecIso (F := F) hc (s := s) f).hom = vec hc s f b := by
  obtain rfl := Unique.eq_default b
  exact (Category.id_comp _).symm.trans
    ((Frame.ofIso (Iso.refl (MonoidalCategory.tensorUnit M))).pt_desc
      (fun i => (Frame.sum _).pt (Equiv.ofUnique Unit (basis f) i)) ())

instance (f : X ⟶ Y) [Unique (basis f)] : IsLine ((copiesFunctor (F := F) hc s).map f) :=
  ⟨0, (vecIso hc f).symm ≪≫ F.unit⟩

instance (X Y : (oneSummand a ha).Obj) : IsLine (χApp (comparison P hc x s) X Y) :=
  ⟨0, F.unit⟩

theorem charge_map (f : X ⟶ Y) [Unique (basis f)] :
    IsLine.charge ((copiesFunctor (F := F) hc s).map f) = 0 := rfl

theorem charge_χApp (X Y : (oneSummand a ha).Obj) :
    IsLine.charge (χApp (comparison P hc x s) X Y) = 0 := rfl

theorem isUnitOf_map (f : X ⟶ Y) [Unique (basis f)] :
    IsUnitOf ((copiesFunctor (F := F) hc s).map f) (vecIso hc f) :=
  ⟨rfl, ((vecIso hc f).hom_inv_id_assoc _).trans (by simp)⟩

theorem isUnitOf_χApp (X Y : (oneSummand a ha).Obj) :
    IsUnitOf (χApp (comparison P hc x s) X Y) (Iso.refl (MonoidalCategory.tensorUnit M)) :=
  FermionLines.HasValue.id F.unit

theorem value_map₂ {f g : X ⟶ Y} [Unique (basis f)] [Unique (basis g)] (η : f ⟶ g) :
    Value ((copiesFunctor (F := F) hc s).map₂ η)
      ((Restriction.Cell.val η).mat default default) := by
  refine .of_push (isUnitOf_map hc f) (isUnitOf_map hc g) ?_
  rw [vecIso_hom hc f default, vecIso_hom hc g default]
  exact (push_vec hc s η default).trans (Fintype.sum_unique _)

theorem value_mapId (X : (oneSummand a ha).Obj) :
    Value ((copiesFunctor (F := F) hc s).mapId X).hom 1 := by
  refine .of_push (isUnitOf_map hc _) (.id _) ?_
  rw [one_smul, vecIso_hom hc (𝟙 X) default]
  exact push_copiesId hc s X _

theorem value_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) [Unique (basis f)] [Unique (basis g)] :
    Value ((copiesFunctor (F := F) hc s).mapComp f g).hom 1 := by
  refine .of_push (isUnitOf_map hc _) ((isUnitOf_map hc f).comp (isUnitOf_map hc g)) ?_
  rw [one_smul, vecIso_hom hc (f ≫ g) default]
  refine (push_copiesComp hc s f g _).trans ?_
  rw [← vecIso_hom hc f, ← vecIso_hom hc g]
  rfl

theorem value_mapComp₃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) [Unique (basis f)] [Unique (basis g)]
    [Unique (basis h)] : Value ((copiesFunctor (F := F) hc s).mapComp₃ f g h).hom 1 :=
  .congr ((value_mapComp hc f (g ≫ h)).comp ((value_mapComp hc g h).whiskerLeft _)) (one_mul 1)

theorem value_χNat (f : X ⟶ X') (g : Y ⟶ Y') [Unique (basis f)] [Unique (basis g)] :
    Value (χNat (comparison P hc x s) f g).hom 1 := by
  refine .of_push (((isUnitOf_map hc f).tensorHom (isUnitOf_map hc g)).comp
    (isUnitOf_χApp P hc X' Y')) ((isUnitOf_χApp P hc X Y).comp (isUnitOf_map hc _)) ?_
  have h := push_joinNat (x := x) P hc s f g default default
  rw [← vecIso_hom hc f, ← vecIso_hom hc g, ← vecIso_hom hc] at h
  rw [one_smul]
  exact h

variable (hx : ∀ g h k : G, x.charge (s g) (s h) (s k) = 0)

theorem value_assocJoin (X Y Z : (oneSummand a ha).Obj) :
    Value (ωFig (comparison P hc x s) (assocJoin P hc hx) X Y Z).symm.hom 1 := by
  refine .of_push ((((isUnitOf_χApp P hc X Y).tensorHom (.id _))).comp
    ((isUnitOf_χApp P hc _ Z).comp (isUnitOf_map hc _)))
    ((IsUnitOf.assocApp (A := (copiesFunctor hc s).obj X) (B := (copiesFunctor hc s).obj Y)
      (C := (copiesFunctor hc s).obj Z) (hx _ _ _)).comp (((IsUnitOf.id _).tensorHom
        (isUnitOf_χApp P hc Y Z)).comp (isUnitOf_χApp P hc X _))) ?_
  have h := push_assocJoin P hc hx X Y Z default
  rw [← vecIso_hom hc] at h
  rw [one_smul]
  exact h

variable (h₀ : ¬ IsZero (MonoidalCategory.tensorUnit M))
  {π : Pentagonator (tensorAssociator P x)} {L : K → K → K → K → ℂˣ}
  (hπ : ∀ A B C D, Value (π.app A B C D).hom (L A.elt B.elt C.elt D.elt))

include h₀

include hπ in
theorem value_hta1Left (X Y Z W : (oneSummand a ha).Obj) :
    Value (hta1Left (S := (oneSummand a ha).tensorAssociator) (comparison P hc x s)
      (assocJoin P hc hx) π X Y Z W) (L (s (deg X)) (s (deg Y)) (s (deg Z)) (s (deg W))) := by
  unfold hta1Left
  refine .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.whiskerRight
    (.comp (.inv (value_χNat P hc _ _) (one_mul 1)) (.whiskerRight
      (.tensorHomIso P x (.id _) (value_mapId hc _)) _)) _)) (.bicategoricalComp (.whiskerRight
    (.tensorIso33 P x (value_assocJoin P hc hx _ _ _) (.id _) ?_) _) (.bicategoricalComp
    (.whiskerLeft _ (.whiskerRight (value_assocJoin P hc hx _ _ _) _)) (.bicategoricalComp
    (.whiskerLeft _ (.whiskerRight (.assocNat P x h₀ _ _ _) _)) (.bicategoricalComp (.whiskerLeft _
    (.comp (.inv (value_χNat P hc _ _) (one_mul 1)) (.whiskerRight
      (.tensorHomIso P x (value_mapId hc _) (.id _)) _))) (.bicategoricalComp (.whiskerLeft _
    (.whiskerRight (.tensorIso33 P x (.id _) (value_assocJoin P hc hx _ _ _) ?_) _))
    (.bicategoricalComp (.whiskerRight (hπ _ _ _ _) _) (.id _))))))))) ?_
  all_goals simp only [charge_assocApp, charge_id, charge_χApp, charge_map, elt_tensorObj,
    charge_comp, charge_tensorHom, add_zero, mul_zero, zero_mul, sign_zero, mul_one, one_mul]
  rfl

theorem value_hta1Right (X Y Z W : (oneSummand a ha).Obj) :
    Value (hta1Right (S := (oneSummand a ha).tensorAssociator) (comparison P hc x s)
      (assocJoin P hc hx) (oneSummand a ha).pentagonator X Y Z W)
      (a ![deg X, deg Y, deg Z, deg W]) := by
  unfold hta1Right
  refine .congr (.bicategoricalComp (.id _) (.bicategoricalComp (.whiskerLeft _ (.comp
    (.inv (value_mapComp₃ hc _ _ _) (one_mul 1)) (.comp (value_map₂ hc _) (value_mapComp hc _ _))))
    (.bicategoricalComp (.whiskerLeft _ (.whiskerRight (value_assocJoin P hc hx _ _ _) _))
    (.bicategoricalComp (.whiskerRight (.comp (.assocNat P x h₀ _ _ _) (.whiskerLeft _
      (.tensorHomIso P x (.id _) (.tensorIdIso P x _ _)))) _) (.bicategoricalComp (.whiskerLeft _
    (.whiskerRight (.tensorNat P x (.idNat _) (.inv (.idNat _) (one_mul 1))) _))
    (.bicategoricalComp (.whiskerLeft _ (value_assocJoin P hc hx _ _ _)) (.bicategoricalComp
    (.whiskerLeft _ (.whiskerRight (.comp (.whiskerRight (.tensorHomIso P x
      (.inv (.tensorIdIso P x _ _) (one_mul 1)) (.id _)) _) (.assocNat P x h₀ _ _ _)) _))
      (.id _)))))))) ?_
  simp only [charge_id, charge_χApp, elt_tensorObj, add_zero, mul_zero, zero_mul, sign_zero,
    mul_one, one_mul]
  refine (if_pos (Subsingleton.elim (α := basis ((oneSummand a ha).tensorAssociator.assocApp
    ((oneSummand a ha).tensorAssociator.tensorObj X Y) Z W ≫
      (oneSummand a ha).tensorAssociator.assocApp X Y
        ((oneSummand a ha).tensorAssociator.tensorObj Z W))) _ _)).trans ?_
  simp only [GradedTwoVect.quadDeg, deg_apply]

include hπ in
theorem hta1 (hL : ∀ g h k l : G, L (s g) (s h) (s k) (s l) = a ![g, h, k, l]) :
    HTA1 (S := (oneSummand a ha).tensorAssociator) (comparison P hc x s) (assocJoin P hc hx)
      (oneSummand a ha).pentagonator π := fun X Y Z W =>
  (Value.eq_iff h₀ (value_hta1Left P hc hx h₀ hπ X Y Z W)
    (value_hta1Right P hc hx h₀ X Y Z W)).2 (congrArg _ (hL _ _ _ _))

variable (ha) {d : FermionDatum} {s : G →* d.group}
  (hx : ∀ g h k : G, d.cochain.charge (s g) (s h) (s k) = 0)
  (hL : ∀ g h k l : G, d.scalar (s g) (s h) (s k) (s l) = a ![g, h, k, l])

/-- **Twisted graded 2-vector spaces map to the delooping of a datum.** -/
def homomorphism : MonoidalHomomorphism (oneSummand a ha).monoidal (d.monoidal P) :=
  have e : (⟨1⟩ : FermionDelooping F d.involution) = ⟨s 1⟩ := congrArg _ (map_one s).symm
  let ι : Bicategory.Equivalence (⟨1⟩ : FermionDelooping F d.involution) ⟨s 1⟩ := e ▸ .id _
  homomorphismOfTensor (MB := (oneSummand a ha).monoidal) (MB' := d.monoidal P)
    (StatementNotions.equivalenceOfTrans (comparison (ha := ha) P d.ne_one d.cochain s)
      (isPseudonaturalEquivalence_comparison P d.ne_one d.cochain s))
    ι (assocJoin P d.ne_one hx) (assocJoin_natural P d.ne_one hx)
    (hta1 P d.ne_one hx h₀ (value_pentagonator P d.cochain d.isPentagonScalar d.isCocycle) hL)

end OneSummand

end FurtherProofs.EmergentFermions

end

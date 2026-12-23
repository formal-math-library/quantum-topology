import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PowerPoints
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ClassifyingPairs

/-!
# The power of a classifying stack is a classifying stack

If `η` exhibits a prestack as `pt/G`, then the map of classifying prestacks to its power exhibits
the power as the classifying stack of an affine group with the points of `Gᵐ`: for `m = 0` the
trivial group and the point, then the product with one more factor.

## Main results

* `LanglandsTheory.exists_isClassifyingStack_power`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open InfinityCat (baseProd fibrewisePower)
open InfinityCat.LeftLocalization (Restricts)
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- A member of a point of the power of a prestack. -/
def powerEval (W : Prestack k) (m : ℕ) (i : Fin m) : (prestackPower W m).obj ⟶ W.obj :=
  Over.homMk (lift (SSet.const (show (labelSet.{u} m) _⦋0⦌ from ⟨i⟩)) (𝟙 _) ≫
    fibrewisePower.ev (labelSet m) W.obj) (by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibrewisePower.ev_hom (labelSet m) W.obj)).trans ?_)
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp _))

/-- The map to the power with given members. -/
def powerLift {W : Prestack k} {m : ℕ} {T : Over (animatedAlgebras k)}
    (f : Fin m → (T ⟶ W.obj)) : T ⟶ (prestackPower W m).obj :=
  fibrewisePower.lift (labelFamily fun i => (f i).left)
    (labelFamily_comp _ _ _ fun i => Over.w (f i))

/-- The members of the map given by a family are the family. -/
theorem powerLift_powerEval {W : Prestack k} {m : ℕ} {T : Over (animatedAlgebras k)}
    (f : Fin m → (T ⟶ W.obj)) (i : Fin m) : powerLift f ≫ powerEval W m i = f i := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (fibrewisePower.lift_ev
    (labelFamily fun i => (f i).left) (labelFamily_comp _ _ _ fun i => Over.w (f i))) d)
      ((⟨i⟩, x) : (labelSet m ⊗ T.left).obj d)

/-- Maps to the power are equal if their members are. -/
theorem powerEval_hom_ext {W : Prestack k} {m : ℕ} {T : Over (animatedAlgebras k)}
    {a b : T ⟶ (prestackPower W m).obj}
    (h : ∀ i, a ≫ powerEval W m i = b ≫ powerEval W m i) : a = b := by
  refine fibrewisePower.hom_ext (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_))
  rintro ⟨⟨i⟩, x⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun g => g.left) (h i)) d) x

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- The members of the map of classifying prestacks to the power. -/
theorem powerClassifyingMap_powerEval (m : ℕ) (i : Fin m) :
    powerClassifyingMap η m ≫ powerEval BG m i = powerClassifyingProj i ≫ η :=
  powerLift_powerEval (fun i => powerClassifyingProj i ≫ η) i

/-- Composition with an isomorphism keeps a map universal among maps to derived stacks. -/
theorem isUniversalMapTo_comp_iso {k : Type u} [CommRing k] {T Y Z : Over (animatedAlgebras k)}
    {g : T ⟶ Y} (hg : IsUniversalMapTo IsDerivedStack g) (j : Y ≅ Z) :
    IsUniversalMapTo IsDerivedStack (g ≫ j.hom) := by
  have : IsIso j.inv.left := inferInstanceAs (IsIso ((Over.forget _).map j.inv))
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp j.inv.left :=
    MorphismProperty.rlp_of_isIso _ _
  have hY := hg.2.1
  have hZ : leftFibrations Z.hom := by
    rw [← Over.w j.inv]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.rlp_of_isIso _ _) hY.1
  have hs : IsDerivedStack Z := (isDerivedStack_iff hZ).2 fun c => isLocalAlong_of_restricts hZ
    (Restricts.of_trivialFibration j.inv (MorphismProperty.rlp_of_isIso _ _) hr
      ((isLocalAlong_iff_restricts c.inclusion hY.1).1 ((isDerivedStack_iff hY.1).1 hY c)))
  exact ⟨hZ, hs, fun W hW hP => (hg.2.2 W hW hP).comp (isLocalAlong_of_isIso hW j.hom)⟩

/-- A vertex with strongly initial image gives a left anodyne map from the point. -/
theorem leftAnodyne_const_comp {X Y : SSet.{u}} (f : X ⟶ Y) (v : X _⦋0⦌)
    (h : InfinityCat.IsStronglyInitial (f.app (op ⦋0⦌) v)) :
    leftAnodyne ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ≫ f) := by
  rw [SSet.const_comp, ← SSet.yonedaEquiv_symm_zero]
  exact h.leftAnodyne

/-- For a group with one point over every algebra the projection of its classifying prestack to the
point is universal: the trivial torsor over the ground ring is initial on both sides. -/
theorem isClassifyingStack_point [CharZero k] {K : Type u} [CommRing K] [HopfAlgebra k K]
    (hK : ∀ R : CommAlgCat.{u} k, Subsingleton (HopfAlgebra.Points k K R)) :
    IsClassifyingStack k K (Z := Prestack.point k)
      (Over.homMk (classifyingPoints k K).hom (Category.comp_id _) :
        classifyingPoints k K ⟶ (Prestack.point k).obj) := by
  let o : (classifying (affineGroupFunctor k K)).obj := ⟨CommAlgCat.of k k, PUnit.unit⟩
  let v : (classifyingPoints k K).left _⦋0⦌ := nerveEquiv.symm o
  have hv : InfinityCat.IsStronglyInitial v := fun n σ hσ =>
    InfinityCat.nerve_boundary_extension_of_isInitial
    (IsInitial.ofUniqueHom (fun b => ⟨CommAlgCat.isInitialSelf.to b.base, 1, rfl⟩) fun b f =>
      ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.isInitialSelf.hom_ext _ _)
        ((hK b.base).elim _ _) : IsInitial o) n σ hσ
  have hb : InfinityCat.IsStronglyInitial ((classifyingPoints k K).hom.app _ v) :=
    (congrArg InfinityCat.IsStronglyInitial
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))).mpr
      (isStronglyInitial_ofAlgebraFunctor_self (k := k) (isEquivalence_toAnimated k))
  refine ⟨(Prestack.point k).property, Prestack.point.isDerivedStack k, fun W hW _ => ?_⟩
  let i : Over.mk (SSet.const v ≫ (classifyingPoints k K).hom) ⟶ classifyingPoints k K :=
    Over.homMk (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) rfl
  refine IsLocalAlong.of_comp_left (g := i) (isLocalAlong_of_leftAnodyne i hv.leftAnodyne hW)
    (isLocalAlong_of_leftAnodyne _ ?_ hW)
  exact leftAnodyne_const_comp _ v hb

variable (BG) in
/-- The zeroth power is the point. -/
def powerZeroIso : (Prestack.point k).obj ≅ (prestackPower BG 0).obj where
  hom := powerLift fun i : Fin 0 => i.elim0
  inv := Over.homMk (prestackPower BG 0).obj.hom (Category.comp_id _)
  hom_inv_id := Over.OverMorphism.ext (Over.w (powerLift fun i : Fin 0 => i.elim0))
  inv_hom_id := powerEval_hom_ext fun i => i.elim0

variable (BG) in
/-- The next power is the product with the power. -/
def powerSuccIso (m : ℕ) :
    baseProd BG.obj (prestackPower BG m).obj ≅ (prestackPower BG (m + 1)).obj where
  hom := powerLift (Fin.cons (baseProd.fst _ _) fun l => baseProd.snd _ _ ≫ powerEval BG m l)
  inv := baseProd.lift (powerEval BG (m + 1) 0) (powerLift fun l => powerEval BG (m + 1) l.succ)
  hom_inv_id := by
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · refine congrArg (fun g => g.left) (?_ : (_ ≫ baseProd.lift _ _) ≫ baseProd.fst _ _ =
        𝟙 _ ≫ baseProd.fst _ _)
      rw [Category.assoc, baseProd.lift_fst, powerLift_powerEval, Category.id_comp, Fin.cons_zero]
    · refine congrArg (fun g => g.left) (?_ : (_ ≫ baseProd.lift _ _) ≫ baseProd.snd _ _ =
        𝟙 _ ≫ baseProd.snd _ _)
      rw [Category.assoc, baseProd.lift_snd, Category.id_comp]
      refine powerEval_hom_ext fun l => ?_
      rw [Category.assoc, powerLift_powerEval, powerLift_powerEval, Fin.cons_succ]
  inv_hom_id := powerEval_hom_ext fun i => by
    rw [Category.assoc, powerLift_powerEval, Category.id_comp]
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [Fin.cons_zero, baseProd.lift_fst]
    · rw [Fin.cons_succ, ← Category.assoc, baseProd.lift_snd, powerLift_powerEval]

/-- **The power of a classifying stack is the classifying stack of a group with the points of
`Gᵐ`.** -/
theorem exists_isClassifyingStack_power [CharZero k] (hη : IsClassifyingStack k H η) (m : ℕ) :
    ∃ (K : Type u) (_ : CommRing K) (_ : HopfAlgebra k K)
      (e : affineGroupFunctor k K ≅ powerGroup k H m),
      IsClassifyingStack k K (Z := prestackPower BG m)
        (animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η m) := by
  induction m with
  | zero =>
    have h₀ := isClassifyingStack_point (k := k) (K := k) fun R =>
      (PowerGroup.pointsEquiv k k R).subsingleton
    refine ⟨k, inferInstance, inferInstance, pointsZeroIso, ?_⟩
    exact (congrArg (IsClassifyingStack k k (Z := prestackPower BG 0))
      (powerEval_hom_ext (b := (Over.homMk (classifyingPoints k k).hom (Category.comp_id _) :
        classifyingPoints k k ⟶ (Prestack.point k).obj) ≫ (powerZeroIso BG).hom)
        fun i => i.elim0)).mpr
        (isUniversalMapTo_comp_iso h₀ (powerZeroIso BG))
  | succ m ih =>
    obtain ⟨K, _, _, e, he⟩ := ih
    let π₁ := FDComod.includeLeftBialgHom k H K
    let π₂ := FDComod.includeRightBialgHom k H K
    refine ⟨H ⊗[k] K, inferInstance, inferInstance, pointsSuccIso e, ?_⟩
    refine (congrArg (IsClassifyingStack k (H ⊗[k] K) (Z := prestackPower BG (m + 1)))
      (powerEval_hom_ext (b := baseProd.lift (classifyingPointsMap π₁ ≫ η)
        (classifyingPointsMap π₂ ≫ animatedPointsMap (classifyingHom e.hom) ≫
          powerClassifyingMap η m) ≫ (powerSuccIso BG m).hom) fun i => ?_)).mpr ?_
    swap
    · exact isUniversalMapTo_comp_iso
        (isClassifyingStack_lift hη he (bijective_pointsPair_tensor K)) (powerSuccIso BG m)
    · rw [Category.assoc, Category.assoc, powerClassifyingMap_powerEval, powerSuccIso,
        powerLift_powerEval]
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, baseProd.lift_fst, ← Category.assoc]
        exact congrArg (· ≫ η) (Over.OverMorphism.ext rfl)
      · rw [Fin.cons_succ, ← Category.assoc (baseProd.lift _ _), baseProd.lift_snd,
          Category.assoc, Category.assoc, powerClassifyingMap_powerEval]
        simp only [← Category.assoc]
        exact congrArg (· ≫ η) (Over.OverMorphism.ext rfl)

end LanglandsTheory

end

import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.LanglandsStatement.LocalSystems.PointSmoothPoint

/-!
# Local systems on the point

On `Spec k` local systems are their values.  The point is the classifying stack of the trivial
group, and a point of a prestack over `k` extends to a map from it.

## Main results

* `LanglandsTheory.pointValue`, `LanglandsTheory.exists_section_pointValue`: the value.
* `LanglandsTheory.exists_isClassifyingStack_trivial`, `LanglandsTheory.exists_hom_point`: the point.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  MonoidalCategory CartesianMonoidalCategory Limits SSet InfinityCat
open InfinityCat (mappingFibration)
open LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable (k : Type u) [CommRing k]

instance : Fact (IsSemifree (groundAlgebra.{u} k)) :=
  ⟨isSemifree_groundAlgebra.{u} k⟩

/-- The point as a scheme over itself. -/
abbrev pointScheme : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) := Over.mk (𝟙 _)

/-- The value of a local system on the point. -/
def pointValue (Z : Prestack k) : (localSystems (pointScheme k) Z).obj ⟶ Z.obj :=
  have := isIso_schemeDeRham_proj k
  (Over.homMk (inv (pullback.fst (mappingFibration (schemeDeRham (pointScheme k)).obj Z.obj).hom
      (schemeDeRham (pointScheme k)).obj.hom)) (by
        rw [IsIso.inv_comp_eq]; exact pullback.condition.symm) :
    mappingFibration (schemeDeRham (pointScheme k)).obj Z.obj ⟶
      Over.mk (pullback.snd (mappingFibration (schemeDeRham (pointScheme k)).obj Z.obj).hom
          (schemeDeRham (pointScheme k)).obj.hom ≫ (schemeDeRham (pointScheme k)).obj.hom)) ≫
    mappingFibration.eval _ _

/-- Evaluation commutes with composition in the values. -/
theorem evalMap_postcomp {S : SSet.{u}} {N W W' : Over S} (g : W ⟶ W') :
    pullback.map (mappingFibration N W).hom N.hom (mappingFibration N W').hom N.hom
        (mappingFibration.postcomp N g).left (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Over.w]) (by simp) ≫ mappingFibration.evalMap N W' =
      mappingFibration.evalMap N W ≫ g.left := by
  ext n p
  let P := pullback.map (mappingFibration N W).hom N.hom (mappingFibration N W').hom N.hom
    (mappingFibration.postcomp N g).left (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, Over.w]) (by simp)
  have hP₁ : P ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (mappingFibration.postcomp N g).left :=
    pullback.lift_fst _ _ _
  have hP₂ : P ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hl : mappingFibration.pairLeft (P.app n p) =
      (mappingFibration.postcomp N g).left.app n (mappingFibration.pairLeft p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hP₁ n) p
  have hr : mappingFibration.pairRight (P.app n p) = mappingFibration.pairRight p :=
    congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app hP₂ n) p)
  refine (mappingFibration.evalSimplex_congr (h := mappingFibration.pairRight_hom _)
    (h' := mappingFibration.pairRight_hom p) hl hr).trans ?_
  exact SSet.yonedaEquiv_comp _ _

/-- Over a base equal to `N`, evaluation commutes with composition in the values. -/
theorem postcomp_inv_evalMap {S : SSet.{u}} {N W W' : Over S} (g : W ⟶ W')
    [IsIso (pullback.fst (mappingFibration N W).hom N.hom)]
    [IsIso (pullback.fst (mappingFibration N W').hom N.hom)] :
    (mappingFibration.postcomp N g).left ≫ inv (pullback.fst (mappingFibration N W').hom N.hom) ≫
        mappingFibration.evalMap N W' =
      (inv (pullback.fst (mappingFibration N W).hom N.hom) ≫ mappingFibration.evalMap N W) ≫
        g.left := by
  rw [Category.assoc, IsIso.eq_inv_comp, ← evalMap_postcomp g, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ mappingFibration.evalMap N W') ?_
  rw [IsIso.comp_inv_eq]
  exact (pullback.lift_fst _ _ _).symm

/-- The value is evaluation at the only point. -/
theorem pointValue_left (Z : Prestack k) :
    haveI := isIso_schemeDeRham_proj k
    (pointValue k Z).left =
      inv (pullback.fst (mappingFibration (schemeDeRham (pointScheme k)).obj Z.obj).hom
          (schemeDeRham (pointScheme k)).obj.hom) ≫
        mappingFibration.evalMap (schemeDeRham (pointScheme k)).obj Z.obj :=
  rfl

variable {k} in
/-- The value commutes with maps of the values. -/
theorem postcomp_pointValue {Z' Z : Prestack k} (f : Z' ⟶ Z) :
    (mappingFibration.postcomp (schemeDeRham (pointScheme k)).obj f.hom).left ≫
      (pointValue k Z).left = (pointValue k Z').left ≫ f.hom.left := by
  have := isIso_schemeDeRham_proj k
  rw [pointValue_left, pointValue_left]
  exact postcomp_inv_evalMap f.hom

/-- Local systems on the point are their values. -/
theorem exists_section_pointValue (Z : Prestack k) :
    ∃ τ : Z.obj ⟶ (localSystems (pointScheme k) Z).obj,
      τ.left ≫ (pointValue k Z).left = 𝟙 _ ∧
      InfinityCat.AreNaturallyEquivalentOver (localSystems (pointScheme k) Z).obj.hom
        (pointValue k Z ≫ τ).left (𝟙 _) ∧
      InfinityCat.IsEquivalence τ.left := by
  let N := (schemeDeRham (pointScheme k)).obj
  let W := Z.obj
  let M := mappingFibration N W
  have : IsIso N.hom := isIso_schemeDeRham_proj k
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst N W Z.property
  let ev : M ⟶ W := pointValue k Z
  have h1 : τ.left ≫ ev.left = 𝟙 _ := by
    rw [← cancel_epi (pullback.fst W.hom N.hom), Category.comp_id]
    refine Eq.trans ?_ hτ
    rw [← Category.assoc]
    change _ ≫ inv (pullback.fst M.hom N.hom) ≫ _ = _
    rw [← Category.assoc]
    refine congrArg (· ≫ (mappingFibration.eval N W).left) ?_
    rw [IsIso.comp_inv_eq]
    exact (pullback.lift_fst _ _ _).symm
  have e1 : ∀ {T : Over (animatedAlgebras k)} (g : T ⟶ M),
      (mappingFibration.uncurry g).left = pullback.fst T.hom N.hom ≫ (g ≫ ev).left := by
    intro T g
    change pullback.lift _ _ _ ≫ _ = pullback.fst T.hom N.hom ≫ g.left ≫ inv _ ≫ _
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ mappingFibration.evalMap N W) ?_
    rw [IsIso.eq_comp_inv]
    exact pullback.lift_fst _ _ _
  have h2 : InfinityCat.AreNaturallyEquivalentOver (localSystems (pointScheme k) Z).obj.hom
      (ev ≫ τ).left (𝟙 M : M ⟶ M).left := by
    refine InfinityCat.mappingFibration.areNaturallyEquivalentOver_of_uncurry
        (localSystems (pointScheme k) Z).property Z.property ?_
    have e : (mappingFibration.uncurry (ev ≫ τ)).left = (mappingFibration.uncurry (𝟙 M)).left := by
      rw [e1, e1]
      simp only [Over.comp_left, Category.assoc, h1, Category.comp_id, Category.id_comp]
    exact e ▸ InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl (q := W.hom) _
  have : Quasicategory Z.points := SSet.quasicategory_of_innerFibration Z.proj
  refine ⟨τ, h1, h2, this, ?_, ev.left, ?_, h2.areNaturallyEquivalent⟩
  · have := (localSystems (pointScheme k) Z).property.innerFibration
    exact SSet.quasicategory_of_innerFibration (localSystems (pointScheme k) Z).proj
  · exact (congrArg (InfinityCat.AreNaturallyEquivalent (𝟙 Z.points)) h1).mpr
      (InfinityCat.areNaturallyEquivalent_refl _)

/-- An edge between values lifts to an edge into a point over the same edge of the base. -/
theorem exists_edge_of_value {S : SSet.{u}} {W M : Over S} [SSet.InnerFibration M.hom]
    {ev : M ⟶ W} {τ : W ⟶ M}
    (h : InfinityCat.AreNaturallyEquivalentOver M.hom (ev ≫ τ).left (𝟙 M.left))
    {x : W.left _⦋0⦌} {w : M.left _⦋0⦌} (E₀ : SSet.Edge x (ev.left.app _ w)) :
    ∃ E : SSet.Edge (τ.left.app _ x) w, M.hom.app _ E.edge = W.hom.app _ E₀.edge := by
  obtain ⟨-, H, h₀, h₁, hq, -⟩ := h
  let v := τ.left.app _ (ev.left.app _ w)
  let E₁ : SSet.Edge v w := (InfinityCat.MapEdge.component H h₀ h₁ w).ofEq rfl rfl
  have hv : M.hom.app _ v = M.hom.app _ w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w τ) (op ⦋0⦌)) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ev) (op ⦋0⦌)) w)
  have hE₁ : M.hom.app _ E₁.edge = S.σ 0 (M.hom.app _ v) := InfinityCat.app_component_eq hq w
  obtain ⟨E, hE, -⟩ := InfinityCat.exists_compStruct_over (q := M.hom) (E₀.map τ.left) E₁
    (h := ((E₀.map τ.left).map M.hom).ofEq rfl hv)
    ((SSet.Edge.CompStruct.compId ((E₀.map τ.left).map M.hom)).ofEq rfl
      ((SSet.Edge.id_edge _).trans hE₁.symm) rfl)
  exact ⟨E, hE.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w τ) (op ⦋1⦌)) E₀.edge)⟩

/-- Equal composites have equal values. -/
theorem app_app_eq_of_square_comp {A B B' C : SSet.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ B'}
    {d : B' ⟶ C} (h : a ≫ b = c ≫ d) (x : A _⦋0⦌) :
    b.app _ (a.app _ x) = d.app _ (c.app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

/-- A map over the base preserves the vertex below. -/
theorem hom_app_left {S : SSet.{u}} {M W : Over S} (g : M ⟶ W) (x : M.left _⦋0⦌) :
    W.hom.app _ (g.left.app _ x) = M.hom.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) (op ⦋0⦌)) x

/-- An edge out of the image of the value of a point gives one out of the point. -/
theorem exists_edge_of_section {S : SSet.{u}} {W M : Over S} [SSet.InnerFibration M.hom]
    {ev : M ⟶ W} {τ : W ⟶ M}
    (hq : IsCoCartesianFibration M.hom)
    (h : InfinityCat.AreNaturallyEquivalentOver M.hom (ev ≫ τ).left (𝟙 M.left))
    (v : M.left _⦋0⦌) {w : M.left _⦋0⦌} (E : SSet.Edge (τ.left.app _ (ev.left.app _ v)) w) :
    ∃ E' : SSet.Edge v w, M.hom.app _ E'.edge = M.hom.app _ E.edge := by
  obtain ⟨-, J, J₀, J₁, hJ, -⟩ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq h
  let c : SSet.Edge v (τ.left.app _ (ev.left.app _ v)) :=
    (InfinityCat.MapEdge.component J J₀ J₁ v).ofEq rfl rfl
  have hc : M.hom.app _ c.edge = S.σ 0 (M.hom.app _ v) := InfinityCat.app_component_eq hJ v
  have hv : M.hom.app _ (τ.left.app _ (ev.left.app _ v)) = M.hom.app _ v :=
    (hom_app_left τ _).trans (hom_app_left ev v)
  obtain ⟨E', hE', -⟩ := InfinityCat.exists_compStruct_over (q := M.hom) c E
    (h := (E.map M.hom).ofEq hv rfl)
    ((SSet.Edge.CompStruct.idComp ((E.map M.hom).ofEq hv rfl)).ofEq
      ((SSet.Edge.id_edge _).trans hc.symm) rfl rfl)
  exact ⟨E', hE'⟩

variable {k} [Algebra ℚ k]

variable (k) in
/-- The animated algebra of the ground dg algebra. -/
abbrev groundAnimated : (animatedAlgebras k) _⦋0⦌ :=
  (toAnimated k).app _ (algebraVertex (groundSemifree k))

omit [Algebra ℚ k] in
/-- The classifying prestack of the trivial group maps to the point, and every left fibration is
local along the map. -/
theorem isLocalAlong_classifyingPoints_trivial {W : Over (animatedAlgebras k)}
    (hW : SSet.leftFibrations W.hom) :
    SSet.IsLocalAlong (Over.homMk (classifyingPoints k k).hom (Category.comp_id _) :
      classifyingPoints k k ⟶ (Prestack.point k).obj) W := by
  have := animatedAlgebras.quasicategory k
  have hsub : ∀ R : CommAlgCat.{u} k, Subsingleton (HopfAlgebra.Points k k R) := fun R =>
    ⟨fun f g => Units.ext (WithConv.ofConv_injective
      (Subsingleton.elim (α := k →ₐ[k] R) _ _))⟩
  let z : (ClassicalPrestack.classifying (affineGroupFunctor k k)).obj :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  have hz : IsInitial z := IsInitial.ofUniqueHom
    (fun b => ⟨CommAlgCat.ofHom (Algebra.ofId k b.base), 1, rfl⟩)
    fun b f => ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (Subsingleton.elim _ _)) ((hsub b.base).elim _ _)
  let v : Δ[0] ⟶ (classifyingPoints k k).left := SSet.const (ComposableArrows.mk₀ z)
  refine SSet.isLocalAlong_of_comp_leftAnodyne
    (P := Over.mk (v ≫ (classifyingPoints k k).hom)) (Over.homMk v rfl) _
    (leftAnodyne_const_of_isInitial hz) ?_ hW
  change leftAnodyne (v ≫ (classifyingPoints k k).hom)
  rw [show v ≫ (classifyingPoints k k).hom =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) from
    (SSet.const_comp _ _).trans (congrArg SSet.const
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))),
    ← SSet.yonedaEquiv_symm_zero]
  exact (isStronglyInitial_ofAlgebraFunctor_ground k).leftAnodyne

omit [Algebra ℚ k] in
/-- The point is the classifying stack of the trivial group. -/
theorem exists_isClassifyingStack_trivial :
    ∃ η : classifyingPoints k k ⟶ (Prestack.point k).obj, IsClassifyingStack k k η :=
  ⟨_, (Prestack.point k).property, Prestack.point.isDerivedStack k,
    fun _ hW _ => isLocalAlong_classifyingPoints_trivial hW⟩

/-- A point of a prestack over the ground ring extends to a map from the point. -/
theorem exists_hom_point {Z : Prestack k} (x : Z.points _⦋0⦌)
    (hx : Z.proj.app _ x = groundAnimated k) :
    ∃ f : Prestack.point k ⟶ Z, f.hom.left.app _ (groundAnimated k) = x := by
  have := animatedAlgebras.quasicategory k
  have hg : leftAnodyne (SSet.const (groundAnimated k) : Δ[0] ⟶ animatedAlgebras k) := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact (isStronglyInitial_toAnimated_ground k).leftAnodyne
  have : HasLiftingProperty (SSet.const (groundAnimated k) : Δ[0] ⟶ animatedAlgebras k) Z.proj :=
    hg _ Z.property
  have sq : CommSq (SSet.const x : Δ[0] ⟶ Z.points) (SSet.const (groundAnimated k)) Z.proj
      (𝟙 (animatedAlgebras k)) :=
    ⟨by rw [SSet.const_comp, Category.comp_id, hx]⟩
  refine ⟨ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right), ?_⟩
  have h := congrArg SSet.yonedaEquiv sq.fac_left
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h

end LanglandsTheory

end

/-
Witnesses of composition that detect the loop of one turn.
-/
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Circle
import Canon.Lemmas.FusionFieldTheory.Rotation.OrbitTransport
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HomotopyClassComponents
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Detection of the loop of one turn by composites

Three maps out of a space of witnesses, to the first sides, the second sides and the composites,
detect the turn at a first side `a` and a second side `b` when a family of witnesses over the
rotations of the plane with first side in the component of `a`, second sides homotopic to the
constant `b` and null composites has a first side along which the loop of one turn bounds. The
property passes along weak equivalences of Kan complexes and pulls back along component
inclusions. For the witnesses of composition of a simplicial space this makes it invariant under
levelwise weak equivalences and inclusions of components.

## Main definitions

* `FusionFieldTheory.RotationSphere.IsNullTurn f`: the loop of one turn bounds along `f`.
* `FusionFieldTheory.RotationSphere.DetectsTurn`: the detection property.

## Main results

* `FusionFieldTheory.RotationSphere.isNullTurn_iff`: the triangle form.
* `FusionFieldTheory.RotationSphere.DetectsTurn.of_map`,
  `FusionFieldTheory.RotationSphere.DetectsTurn.map`: the two transfers.
* `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.of_componentInclusion`,
  `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.map_componentInclusion`,
  `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.of_isWeakEquivalence`,
  `FusionFieldTheory.RotationSphere.CompositionDetectsTurn.map_isWeakEquivalence`: the transfers
  along maps of simplicial spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord Matrix
    CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {W A B C W' A' B' C' : SSet.{0}}

/-- The loop of one turn bounds a triangle along `f`. -/
def IsNullTurn (f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ A) : Prop :=
  ∃ s : Δ[2] ⟶ A, ∂Δ[2].ι ≫ s = turnBoundary 1 ≫ f

/-- The edges of the image of the loop of one turn. -/
theorem yonedaEquiv_turnBoundary_comp (f : (ContinuousMap.yonedaPresheaf extSimplexTop
    (rotationGroup 2)) ⟶ A) (k : Fin 3) :
    SSet.yonedaEquiv (SSet.boundary.ι k ≫ turnBoundary 1 ≫ f) =
      if k = 1 then f.app _ rotationLoop else A.σ 0 (f.app _ (oneApp ((ContinuousMap.yonedaPresheaf
          extSimplexTop (rotationGroup 2))) _)) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_turnBoundary]
  split_ifs with hk
  · subst hk
    refine congrArg (f.app _) (ContinuousMap.ext fun t : ExtSimplex 1 => ?_)
    change turn _ = turn (t.1 1)
    rw [Int.cast_one, one_mul]
  · refine Eq.trans ?_ (NatTrans.naturality_apply f (SimplexCategory.σ (0 : Fin 1)).op _)
    refine congrArg (f.app _) (ContinuousMap.ext fun t => ?_)
    change turn _ = 1
    exact turn_zero

/-- The loop of one turn bounds along `f` exactly when its image bounds a triangle with the
other two sides constant. -/
theorem isNullTurn_iff (f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ A) :
    IsNullTurn f ↔ ∃ s : A _⦋2⦌, A.δ 0 s = A.σ 0 (f.app _ (oneApp ((ContinuousMap.yonedaPresheaf
        extSimplexTop (rotationGroup 2))) _)) ∧
      A.δ 1 s = f.app _ rotationLoop ∧ A.δ 2 s = A.σ 0 (f.app _ (oneApp
          ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))) _)) := by
  have key : ∀ (s : Δ[2] ⟶ A) (k : Fin 3), SSet.yonedaEquiv (SSet.boundary.ι k ≫ ∂Δ[2].ι ≫ s) =
      A.δ k (SSet.yonedaEquiv s) := fun s k => by
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
  constructor
  · rintro ⟨s, hs⟩
    have h : ∀ k, A.δ k (SSet.yonedaEquiv s) = _ := fun k =>
      (key s k).symm.trans ((congrArg (fun t => SSet.yonedaEquiv (SSet.boundary.ι k ≫ t)) hs).trans
        (yonedaEquiv_turnBoundary_comp f k))
    exact ⟨_, (h 0).trans (if_neg (by decide)), (h 1).trans (if_pos rfl),
      (h 2).trans (if_neg (by decide))⟩
  · rintro ⟨s, h₀, h₁, h₂⟩
    refine ⟨SSet.yonedaEquiv.symm s, SSet.boundary.hom_ext fun k => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [key, Equiv.apply_symm_apply, yonedaEquiv_turnBoundary_comp]
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂

/-- The loop bounds along homotopic maps alike. -/
theorem IsNullTurn.of_mk_eq [SSet.KanComplex A] {f g : (ContinuousMap.yonedaPresheaf extSimplexTop
    (rotationGroup 2)) ⟶ A} (h : IsNullTurn f)
    (e : HomotopyClass.mk f = HomotopyClass.mk g) : IsNullTurn g :=
  (exists_comp_eq_of_homotopyClass_eq _ (HomotopyClass.mk_comp_congr_right _ e)).1 h

/-- The loop bounds along a composite when it does along the first map. -/
theorem IsNullTurn.comp {f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ A} (h
    : IsNullTurn f) (p : A ⟶ A') : IsNullTurn (f ≫ p) :=
  let ⟨s, hs⟩ := h
  ⟨s ≫ p, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hs).trans (Category.assoc _ _ _))⟩

/-- A weak equivalence of Kan complexes reflects bounding loops. -/
theorem IsNullTurn.of_comp [SSet.KanComplex A] [SSet.KanComplex A'] {p : A ⟶ A'}
    (hp : IsWeakEquivalence p) {f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2))
        ⟶ A} (h : IsNullTurn (f ≫ p)) : IsNullTurn f :=
  exists_filler_of_comp _ hp _ (by simpa [IsNullTurn] using h)

/-- A component inclusion reflects bounding loops. -/
theorem IsNullTurn.of_comp_componentInclusion {p : A ⟶ A'} (hp : IsComponentInclusion p)
    {f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ A} (h : IsNullTurn (f ≫
        p)) : IsNullTurn f := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := hp.exists_lift s fun v => by
    have hmem : v ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 2 (by omega)]
    exact ⟨(turnBoundary 1 ≫ f).app _ ⟨v, hmem⟩,
      (congrArg (fun k => k.app (op ⦋0⦌) ⟨v, hmem⟩)
        (hs.trans (Category.assoc _ _ _).symm)).symm⟩
  have := hp.mono
  exact ⟨t, (cancel_mono p).1 (by rw [Category.assoc, ht, hs, Category.assoc])⟩

/-- Constant maps at vertices of one component are homotopic. -/
theorem mk_const_eq_of_π₀_eq [SSet.KanComplex A] {X : SSet.{0}} {x y : A _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (SSet.const x : X ⟶ A) = HomotopyClass.mk (SSet.const y) :=
  let ⟨q, h₀, h₁⟩ := Rotation.exists_homotopy_const_of_π₀ (G := X) h
  HomotopyClass.mk_eq_of_homotopy
    { h := q, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }

/-- `p₁`, `p₂`, `p₃` detect the turn at `a` and `b`: along the first sides of witnesses with
second sides homotopic to `b`, null composites and first side at the unit in the component of
`a`, the loop of one turn bounds. -/
def DetectsTurn (p₁ : W ⟶ A) (p₂ : W ⟶ B) (p₃ : W ⟶ C) (a : A _⦋0⦌) (b : B _⦋0⦌) : Prop :=
  ∀ (w : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ W) (c : C _⦋0⦌),
    SSet.π₀.mk ((w ≫ p₁).app _ (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup
        2))) _)) = SSet.π₀.mk a →
    HomotopyClass.mk (w ≫ p₂) = HomotopyClass.mk (SSet.const b) →
    HomotopyClass.mk (w ≫ p₃) = HomotopyClass.mk (SSet.const c) → IsNullTurn (w ≫ p₁)

variable {p₁ : W ⟶ A} {p₂ : W ⟶ B} {p₃ : W ⟶ C} {a : A _⦋0⦌} {b : B _⦋0⦌}
  {p₁' : W' ⟶ A'} {p₂' : W' ⟶ B'} {p₃' : W' ⟶ C'}

/-- Detection depends on the components of the two sides only. -/
theorem DetectsTurn.congr [SSet.KanComplex B] (h : DetectsTurn p₁ p₂ p₃ a b) {a' : A _⦋0⦌}
    {b' : B _⦋0⦌} (ha : SSet.π₀.mk a' = SSet.π₀.mk a) (hb : SSet.π₀.mk b' = SSet.π₀.mk b) :
    DetectsTurn p₁ p₂ p₃ a' b' :=
  fun w c h₁ h₂ h₃ => h w c (h₁.trans ha) (h₂.trans (mk_const_eq_of_π₀_eq hb)) h₃

/-- **Detection pulls back** along maps of witnesses when that of first sides reflects bounding
loops. -/
theorem DetectsTurn.of_map {gW : W ⟶ W'} {gA : A ⟶ A'} {gB : B ⟶ B'} {gC : C ⟶ C'}
    (h : DetectsTurn p₁' p₂' p₃' (gA.app _ a) (gB.app _ b)) (h₁ : gW ≫ p₁' = p₁ ≫ gA)
    (h₂ : gW ≫ p₂' = p₂ ≫ gB) (h₃ : gW ≫ p₃' = p₃ ≫ gC)
    (hA : ∀ f : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ A, IsNullTurn (f ≫
        gA) → IsNullTurn f) :
    DetectsTurn p₁ p₂ p₃ a b := by
  intro w c ha hb hc
  have e₁ : (w ≫ gW) ≫ p₁' = (w ≫ p₁) ≫ gA := by simp only [Category.assoc, h₁]
  refine hA _ (e₁ ▸ h (w ≫ gW) (gC.app _ c) ?_ ?_ ?_)
  · rw [e₁]
    exact (SSet.mapπ₀_mk gA _).symm.trans ((congrArg _ ha).trans (SSet.mapπ₀_mk gA _))
  · rw [Category.assoc, h₂, ← Category.assoc, HomotopyClass.mk_comp_congr_left hb gB,
      SSet.const_comp]
  · rw [Category.assoc, h₃, ← Category.assoc, HomotopyClass.mk_comp_congr_left hc gC,
      SSet.const_comp]

/-- **Detection passes forward** along weak equivalences. -/
theorem DetectsTurn.map [SSet.KanComplex W] [SSet.KanComplex W'] [SSet.KanComplex A]
    [SSet.KanComplex A'] [SSet.KanComplex B] [SSet.KanComplex B'] [SSet.KanComplex C]
    [SSet.KanComplex C'] (h : DetectsTurn p₁ p₂ p₃ a b) {gW : W ⟶ W'} {gA : A ⟶ A'}
    {gB : B ⟶ B'} {gC : C ⟶ C'} (hW : IsWeakEquivalence gW) (hA : IsWeakEquivalence gA)
    (hB : IsWeakEquivalence gB) (hC : IsWeakEquivalence gC) (h₁ : gW ≫ p₁' = p₁ ≫ gA)
    (h₂ : gW ≫ p₂' = p₂ ≫ gB) (h₃ : gW ≫ p₃' = p₃ ≫ gC) :
    DetectsTurn p₁' p₂' p₃' (gA.app _ a) (gB.app _ b) := by
  intro w' c' ha hb hc
  obtain ⟨r, -, hr⟩ := hW.exists_homotopyInverse
  have hw : HomotopyClass.mk ((w' ≫ r) ≫ gW) = HomotopyClass.mk w' := by
    simpa using HomotopyClass.mk_comp_congr_right w' hr
  have push : ∀ {P P' : SSet.{0}} {p : W ⟶ P} {p' : W' ⟶ P'} {g : P ⟶ P'},
      gW ≫ p' = p ≫ g →
      HomotopyClass.mk (((w' ≫ r) ≫ p) ≫ g) = HomotopyClass.mk (w' ≫ p') := fun {_ _ p p' g} e => by
    rw [Category.assoc, ← e, ← Category.assoc]
    exact HomotopyClass.mk_comp_congr_left hw p'
  obtain ⟨gB', hgB, -⟩ := hB.exists_homotopyInverse
  obtain ⟨gC', hgC, -⟩ := hC.exists_homotopyInverse
  have back : ∀ {P P' : SSet.{0}} [SSet.KanComplex P] {g : P ⟶ P'} {g' : P' ⟶ P},
      HomotopyClass.mk (g ≫ g') = HomotopyClass.mk (𝟙 P) → ∀ {f : (ContinuousMap.yonedaPresheaf
          extSimplexTop (rotationGroup 2)) ⟶ P} {x' : P' _⦋0⦌},
      HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (SSet.const x') →
        HomotopyClass.mk f = HomotopyClass.mk (SSet.const (g'.app _ x')) :=
    fun {_ _ _ g g'} hg {f x'} e => by
      rw [← SSet.const_comp, ← HomotopyClass.mk_comp_congr_left e g', Category.assoc]
      simpa using (HomotopyClass.mk_comp_congr_right f hg).symm
  refine ((h (w' ≫ r) (gC'.app _ c') ?_ ?_ (back hgC ((push h₃).trans hc))).comp gA).of_mk_eq
    (push h₁)
  · refine hA.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (π₀_mk_app_eq_of_mk_eq (push h₁) _).trans ha
  · refine (back hgB ((push h₂).trans hb)).trans (mk_const_eq_of_π₀_eq ?_)
    exact (π₀_mk_app_eq_of_mk_eq hgB b).trans rfl

section Composition

variable {X Y : SimplicialObject SSet.{0}} {x y z : (X _⦋0⦌) _⦋0⦌}

/-- Composition in `X` of arrows from `x` to `y` and from `y` to `z` detects the turn at `f`
and `g`. -/
abbrev CompositionDetectsTurn (f : (mapSpace X x y) _⦋0⦌) (g : (mapSpace X y z) _⦋0⦌) : Prop :=
  DetectsTurn (compSpace.first X x y z) (compSpace.second X x y z) (compSpace.composite X x y z)
    f g

/-- The spaces of arrows and of witnesses of a levelwise Kan simplicial space are Kan. -/
theorem kanComplex_mapSpace_and_compSpace (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (x y z : (X _⦋0⦌) _⦋0⦌) :
    SSet.KanComplex (mapSpace X x y) ∧ SSet.KanComplex (compSpace X x y z) :=
  have := hX 0
  have := hX 1
  have := hX 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{0}
  ⟨kanComplex_hoPullback _ _, kanComplex_hoPullback _ _⟩

variable {φ : X ⟶ Y} {f : (mapSpace X x y) _⦋0⦌} {g : (mapSpace X y z) _⦋0⦌}

/-- Detection pulls back along a map that is a component inclusion on objects and arrows. -/
theorem CompositionDetectsTurn.of_componentInclusion
    (h : CompositionDetectsTurn ((mapSpace.map φ x y).app _ f) ((mapSpace.map φ y z).app _ g))
    (h0 : IsComponentInclusion (φ.app (op ⦋0⦌))) (h1 : IsComponentInclusion (φ.app (op ⦋1⦌))) :
    CompositionDetectsTurn f g :=
  DetectsTurn.of_map h (compSpace.map_first φ x y z) (compSpace.map_second φ x y z)
    (compSpace.map_composite φ x y z) fun _ hk => hk.of_comp_componentInclusion
      (h1.hoPullback_map (.of_isIso (𝟙 _)) (h0.tensorHom h0) _ _)

/-- Detection pulls back along a levelwise weak equivalence. -/
theorem CompositionDetectsTurn.of_isWeakEquivalence
    (h : CompositionDetectsTurn ((mapSpace.map φ x y).app _ f) ((mapSpace.map φ y z).app _ g))
    (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))) (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌)) : CompositionDetectsTurn f g :=
  have := (kanComplex_mapSpace_and_compSpace hX x y z).1
  have := (kanComplex_mapSpace_and_compSpace hY ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) z)).1
  DetectsTurn.of_map h (compSpace.map_first φ x y z) (compSpace.map_second φ x y z)
    (compSpace.map_composite φ x y z) fun _ hk =>
      hk.of_comp (isWeakEquivalence_mapSpace_map φ hφ hX hY x y)

/-- Detection passes forward along a levelwise weak equivalence. -/
theorem CompositionDetectsTurn.map_isWeakEquivalence (h : CompositionDetectsTurn f g)
    (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))) (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌)) :
    CompositionDetectsTurn ((mapSpace.map φ x y).app _ f) ((mapSpace.map φ y z).app _ g) := by
  let φ₀ := (φ.app (op ⦋0⦌)).app (op ⦋0⦌)
  have := (kanComplex_mapSpace_and_compSpace hX x y z).1
  have := (kanComplex_mapSpace_and_compSpace hX x y z).2
  have := (kanComplex_mapSpace_and_compSpace hX y z z).1
  have := (kanComplex_mapSpace_and_compSpace hX x z z).1
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ x) (φ₀ y) (φ₀ z)).1
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ x) (φ₀ y) (φ₀ z)).2
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ y) (φ₀ z) (φ₀ z)).1
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ x) (φ₀ z) (φ₀ z)).1
  exact DetectsTurn.map h (isWeakEquivalence_compSpace_map φ hφ hX hY x y z)
    (isWeakEquivalence_mapSpace_map φ hφ hX hY x y) (isWeakEquivalence_mapSpace_map φ hφ hX hY y z)
    (isWeakEquivalence_mapSpace_map φ hφ hX hY x z) (compSpace.map_first φ x y z)
    (compSpace.map_second φ x y z) (compSpace.map_composite φ x y z)

/-- Detection passes forward along a component inclusion on objects, arrows and triangles that
contains every arrow and triangle over its objects. -/
theorem CompositionDetectsTurn.map_componentInclusion (h : CompositionDetectsTurn f g)
    (h0 : IsComponentInclusion (φ.app (op ⦋0⦌))) (h1 : IsComponentInclusion (φ.app (op ⦋1⦌)))
    (h2 : IsComponentInclusion (φ.app (op ⦋2⦌)))
    (hcart : ∀ (m : ℕ) (e : (Y _⦋m⦌) _⦋0⦌), (∀ i : Fin (m + 1),
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) e ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) →
      e ∈ Set.range ((φ.app (op ⦋m⦌)).app (op ⦋0⦌)))
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌)) :
    CompositionDetectsTurn ((mapSpace.map φ x y).app _ f) ((mapSpace.map φ y z).app _ g) := by
  let φ₀ := (φ.app (op ⦋0⦌)).app (op ⦋0⦌)
  have := (kanComplex_mapSpace_and_compSpace hX x y z).1
  have := (kanComplex_mapSpace_and_compSpace hX x y z).2
  have := (kanComplex_mapSpace_and_compSpace hX y z z).1
  have := (kanComplex_mapSpace_and_compSpace hX x z z).1
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ x) (φ₀ y) (φ₀ z)).1
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ x) (φ₀ y) (φ₀ z)).2
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ y) (φ₀ z) (φ₀ z)).1
  have := (kanComplex_mapSpace_and_compSpace hY (φ₀ x) (φ₀ z) (φ₀ z)).1
  have hmap : ∀ p q, IsWeakEquivalence (mapSpace.map φ p q) :=
    isWeakEquivalence_mapSpace_map_of_componentInclusion φ h0 h1 fun e h₀ h₁ =>
      hcart 1 e fun i => by fin_cases i <;> assumption
  have : IsIso (compSpace.map φ x y z) :=
    h2.isIso_hoPullback_map (.of_isIso (𝟙 _)) (h0.tensorHom (h0.tensorHom h0)) _ _
      (fun p => ⟨p, rfl⟩) fun e ⟨⟨a, b, c⟩, e'⟩ => hcart 2 e fun i => by
        fin_cases i
        exacts [⟨a, congrArg Prod.fst e'⟩, ⟨b, congrArg (fun t => t.2.1) e'⟩,
          ⟨c, congrArg (fun t => t.2.2) e'⟩]
  exact DetectsTurn.map h (isWeakEquivalence_of_isIso _) (hmap x y) (hmap y z) (hmap x z)
    (compSpace.map_first φ x y z) (compSpace.map_second φ x y z) (compSpace.map_composite φ x y z)

end Composition

end FusionFieldTheory.RotationSphere

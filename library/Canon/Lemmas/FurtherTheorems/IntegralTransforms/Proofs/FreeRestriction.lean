import Canon.Bridge.Proofs.InfinityCat.LinearTransform.GeneratedEquivalence
import Canon.Lemmas.InfinityCat.Stable.RotationSquare
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.RestrictedAdjunction

/-!
# Restriction to full parts is fully faithful out of free linear functors

For a linear adjunction that restricts to full parts, maps out of the linear functor that it makes
from a value are found on the parts, since on both sides they are maps out of this value.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_isUniversalArrow_linearRestriction`
* `FurtherTheorems.IntegralTransforms.isHomotopyEquivalence_mapSpaceMap_free`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

/-- Universal arrows to restriction along a left adjoint over the base, between subcomplexes known
to consist of the sections with the properties. -/
theorem exists_isUniversalArrow_restrictionOfEq {B E : SSet.{u}} {π : E ⟶ B} [InnerFibration π]
    {M₀ N₀ : SSet.QCat.{u}} {m₀ : M₀.obj ⟶ B} {n₀ : N₀.obj ⟶ B} {F : M₀ ⟶ N₀} {G : N₀ ⟶ M₀}
    {adj : InfinityCat.Adjunction F G} {P : (M₀.obj ⟶ E) → Prop} {Q : (N₀.obj ⟶ E) → Prop}
    (hadj : adj.IsOver m₀ n₀) (hF : ∀ H, H ≫ π = n₀ → Q H → P (F.hom ≫ H))
    (hG : ∀ H, H ≫ π = m₀ → P H → Q (G.hom ≫ H))
    {U : ((ihom M₀.obj).obj E).Subcomplex} {V : ((ihom N₀.obj).obj E).Subcomplex}
    (hU : U = sectionsWith π m₀ P) (hV : V = sectionsWith π n₀ Q)
    (a : Subcomplex.range (V.ι ≫ (MonoidalClosed.pre F.hom).app E) ≤ U)
    (b : Subcomplex.range (U.ι ≫ (MonoidalClosed.pre G.hom).app E) ≤ V)
    (x : (U : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x ((Subcomplex.lift _ a).app _ ((Subcomplex.lift _ b).app _ x)),
      IsUniversalArrow (Subcomplex.lift _ a) e ∧
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge ≫ U.ι) =
          adj.unit ≫ (homVertexEquiv M₀.obj E).symm x.1 := by
  subst hU hV
  exact hadj.exists_isUniversalArrow_restriction hF hG x

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : N ⟶ A} [InnerFibration s]
  {M₀ M : SSet.QCat.{u}} {r₀ : M₀.obj ⟶ A} {r : M.obj ⟶ A} {F : M₀ ⟶ M} {G : M ⟶ M₀}
  {adj : InfinityCat.Adjunction F G}

/-- **Universal arrows to restriction along a linear left adjoint.**  Their values at the objects
are the values of the linear functor at the unit. -/
theorem exists_isUniversalArrow_linearRestriction (hadj : IsLinearAdjunction p r₀ r adj)
    {P : (M₀.obj ⟶ N) → Prop} {Q : (M.obj ⟶ N) → Prop}
    (hF : ∀ H, IsLinearFunctor p r s H → Q H → P (F.hom ≫ H))
    (hG : ∀ H, IsLinearFunctor p r₀ s H → P H → Q (G.hom ≫ H))
    (x : (linearFunctorsOn p r₀ s P : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x ((linearRestriction hadj.1 hF).app _ ((linearRestriction hadj.2.1 hG).app _ x)),
      IsUniversalArrow (linearRestriction hadj.1 hF) e ∧
        ∀ k : M₀.obj _⦋0⦌, (SSet.evalAt N k).app _ e.edge.1 =
          ((homVertexEquiv M₀.obj N).symm x.1).app _
            (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.unit)) := by
  obtain ⟨e, he, hu⟩ := exists_isUniversalArrow_restrictionOfEq hadj.isOver
    (fun H _ hH => ⟨hadj.1.comp hH.1, hF H hH.1 hH.2⟩)
    (fun H _ hH => ⟨hadj.2.1.comp hH.1, hG H hH.1 hH.2⟩) (linearFunctorsOn_eq P)
    (linearFunctorsOn_eq Q) (range_linearRestriction_le hadj.1 hF)
    (range_linearRestriction_le hadj.2.1 hG) x
  refine ⟨e, he, fun k => ?_⟩
  have h : e.edge.1 = SSet.yonedaEquiv (MonoidalClosed.curry (adj.unit ≫
      (homVertexEquiv M₀.obj N).symm x.1)) := by
    rw [← hu, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine (congrArg ((SSet.evalAt N k).app _) h).trans
    ((evalAt_app_yonedaEquiv_curry _ k).trans ?_)
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

omit [InnerFibration s] in
/-- A functor over a base is fully faithful out of an object at which one edge is universal both for
its target and for its source. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_edge_eq {X Y Z : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory Z] {R : X ⟶ Y} {q : Y ⟶ Z} {q' : X ⟶ Z} (hq : R ≫ q = q')
    {a : X _⦋0⦌} {d : Y _⦋0⦌} (hd : R.app _ a = d) {z z' : Z _⦋0⦌} {η : Edge z (q.app _ d)}
    (hη : IsUniversalArrow q η) {η' : Edge z' (q'.app _ a)} (hη' : IsUniversalArrow q' η')
    (h : η.edge = η'.edge) (y : X _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R a y) := by
  subst hq hd
  obtain rfl : z = z' := by rw [← η.src_eq, h, η'.src_eq]
  obtain rfl : η = η' := Edge.ext h
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap (η := η) (η' := η) rfl hη hη' y

variable {P₀ : Set (M₀.obj _⦋0⦌)} {P : Set (M.obj _⦋0⦌)}

omit [InnerFibration s] in
/-- The inclusion of a full part closed under the ends of coCartesian edges is linear. -/
theorem isLinearFunctor_fullSubcomplex_ι (hr : IsCoCartesianFibration (r ≫ p))
    (hP : IsPushforwardClosed (r ≫ p) P) :
    IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r) r
      (InfinityCat.fullSubcomplex M.obj P).ι :=
  have := quasicategory_nDelta_one.{u}
  ⟨rfl, fun e he => isCoCartesianEdge_of_fullSubfamily hr hP (by rwa [Category.assoc] at he)⟩

/-- **Restriction to a full part is fully faithful out of free linear functors.**  Here `F ⊣ G` is
a linear adjunction that restricts to full parts, and evaluation of linear functors at an object of
the first part is an equivalence before and after restriction. -/
theorem isHomotopyEquivalence_mapSpaceMap_free (hN : IsLeftTensored p s)
    (hr₀ : IsCoCartesianFibration (r₀ ≫ p)) (hr : IsCoCartesianFibration (r ≫ p))
    (hP₀ : IsPushforwardClosed (r₀ ≫ p) P₀) (hP : IsPushforwardClosed (r ≫ p) P)
    (hadj : IsLinearAdjunction p r₀ r adj) (hF : ∀ x ∈ P₀, F.hom.app _ x ∈ P)
    (hG : ∀ y ∈ P, G.hom.app _ y ∈ P₀) {Q : (M.obj ⟶ N) → Prop}
    (hQ : ∀ H : M₀.obj ⟶ N, IsLinearFunctor p r₀ s H → Q (G.hom ≫ H))
    {u₀ : (tensoredUnderlying p r₀ : SSet.{u}) _⦋0⦌}
    {u₁ : (tensoredUnderlying p ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) : SSet.{u}) _⦋0⦌}
    (hu : u₁.1.1 = u₀.1)
    (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
    (hev' : IsEquivalence (linearFunctorsUnderlying p
      ((InfinityCat.fullSubcomplex M₀.obj P₀).ι ≫ r₀) s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₁))
    (x : (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) _⦋0⦌)
    (y : (linearFunctorsOn p r s Q : SSet.{u}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
      (linearRestriction (s := s) (P := fun _ => True) (Q := Q)
        (isLinearFunctor_fullSubcomplex_ι hr hP) fun _ _ _ => trivial)
      ((linearRestriction (P := Q) (Q := fun _ => True) hadj.2.1
        fun H hH _ => hQ H hH).app _ x) y) := by
  obtain ⟨F', G', adj', hF', hG', hη', -, hadj'⟩ :=
    exists_restricted_linearAdjunction hr₀ hr hP₀ hP hadj hF hG
  have := hN.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
  let i₀ := (InfinityCat.fullSubcomplex M₀.obj P₀).ι
  let i := (InfinityCat.fullSubcomplex M.obj P).ι
  let R₀ := linearRestriction (s := s) (P := fun _ => True) (Q := fun _ => True)
    (isLinearFunctor_fullSubcomplex_ι hr₀ hP₀) fun _ _ _ => trivial
  obtain ⟨η, hη, hηv⟩ := exists_isUniversalArrow_linearRestriction (P := fun _ => True) (Q := Q)
    hadj (fun _ _ _ => trivial) (fun H hH _ => hQ H hH) x
  obtain ⟨θ, hθ, hθv⟩ := exists_isUniversalArrow_linearRestriction (s := s) (P := fun _ => True)
    (Q := fun _ => True) hadj' (fun _ _ _ => trivial) (fun _ _ _ => trivial) (R₀.app _ x)
  refine isHomotopyEquivalence_mapSpaceMap_of_edge_eq ?_ ?_ (hθ.map_of_isEquivalence hev')
    (hη.map_of_isEquivalence hev) ?_ y
  · rw [← cancel_mono (tensoredUnderlying p s).ι]
    have h₁ := linearFunctorsUnderlying_evalAt_ι (p := p) (r := i₀ ≫ r₀) (s := s)
      (P := fun _ => True) u₁
    have h₂ := linearFunctorsUnderlying_evalAt_ι (p := p) (r := r₀) (s := s)
      (P := fun _ => True) u₀
    rw [Category.assoc, Category.assoc, h₁, Category.assoc, h₂, linearRestriction_ι_assoc,
      linearRestriction_ι_assoc, linearRestriction_ι_assoc, SSet.pre_app_comp_evalAt,
      SSet.pre_app_comp_evalAt, SSet.pre_app_comp_evalAt]
    refine congrArg (fun z => _ ≫ SSet.evalAt N z) ?_
    refine (congrArg (fun φ => φ.app _ u₁.1) hF').trans ?_
    exact congrArg (F.hom.app _) hu
  · have h : linearRestriction (s := s) (P := Q) (Q := fun _ => True) hadj.2.1
        (fun H hH _ => hQ H hH) ≫ linearRestriction (s := s) (P := fun _ => True) (Q := Q)
          (isLinearFunctor_fullSubcomplex_ι hr hP) (fun _ _ _ => trivial) =
        R₀ ≫ linearRestriction (s := s) (P := fun _ => True) (Q := fun _ => True) hadj'.2.1
          (fun _ _ _ => trivial) := by
      rw [← cancel_mono (linearFunctorsOn p (i ≫ r) s fun _ => True).ι, Category.assoc,
        Category.assoc, linearRestriction_ι, linearRestriction_ι, linearRestriction_ι_assoc,
        linearRestriction_ι_assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
        ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, hG']
    exact congrArg (fun φ => φ.app _ x) h
  · refine Subtype.ext ?_
    have h₁ : ((θ.map (linearFunctorsUnderlying p (i₀ ≫ r₀) s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₁)).edge).1 =
          (SSet.evalAt N u₁.1).app _ θ.edge.1 := by
      change (((linearFunctorsUnderlying p (i₀ ≫ r₀) s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₁) ≫
          (tensoredUnderlying p s).ι).app _ θ.edge) = _
      rw [linearFunctorsUnderlying_evalAt_ι, NatTrans.comp_app_apply]
      rfl
    have h₂ : ((η.map (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀)).edge).1 =
          (SSet.evalAt N u₀.1).app _ η.edge.1 := by
      change (((linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀) ≫
          (tensoredUnderlying p s).ι).app _ η.edge) = _
      rw [linearFunctorsUnderlying_evalAt_ι, NatTrans.comp_app_apply]
      rfl
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    refine (hθv u₁.1).trans (Eq.trans ?_ (hηv u₀.1).symm)
    have h₃ : (homVertexEquiv (fullPart M₀ P₀).obj N).symm (R₀.app _ x).1 =
        i₀ ≫ (homVertexEquiv M₀.obj N).symm x.1 := rfl
    rw [h₃, NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp, Category.assoc, hη',
      lift_whiskerRight_assoc, const_comp]
    exact congrArg (fun z => ((homVertexEquiv M₀.obj N).symm x.1).app _
      (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ adj.unit))) hu

end FurtherTheorems.IntegralTransforms

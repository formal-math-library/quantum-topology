import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.AssociativeFunctor
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.FurtherTheory.QCModule.FreeSheaves
import Canon.Lemmas.FurtherTheory.QCModule.ActionValues
import Canon.Lemmas.FurtherTheory.QCModule.ModuleObjects
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.ReversedMonoidal
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored
import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCPullbackMonoidal

/-!
# The action of free sheaves on free sheaves

For a map `f : X ⟶ Y` of prestacks the sheaves on `Y` act on those on `X` from the left and from
the right.  The free sheaf on a set takes the free sheaf on another set to the free sheaf on the
product.  Both sides are treated together: a right action is a left one after the reversal `ρ` of
the base `N(Δᵒᵖ)`, which exchanges the two entries of a pair.

## Main results

* `FurtherTheory.QCModule.exists_freeSheaf_value`: values of the action.
* `FurtherTheory.QCModule.exists_freeSheaf_action`: the action functors on free sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheory.QCModule

variable {k : Type u} [CommRing k]

/-- A coCartesian edge over pointed sets lifts along the cut functor. -/
theorem exists_associative_lift {V : SSet.{u}} {q : V ⟶ NFin.{u}} {e : V _⦋1⦌}
    (he : IsCoCartesianEdge q e) (g : (NDelta.{u} 1) _⦋1⦌)
    (h : q.app _ e = (NDelta.cut.{u} 1).app _ g) :
    ∃ e' : (associativeMonoidalTotal q) _⦋1⦌, (pullback.fst q (NDelta.cut.{u} 1)).app _ e' = e ∧
      (associativeMonoidal q).app _ e' = g ∧ IsCoCartesianEdge (associativeMonoidal q) e' := by
  obtain ⟨e', h₁, h₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))
    e g h
  exact ⟨e', h₁, h₂, IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q _) (h₁.symm ▸ he)⟩

/-- Forgetting the last vertex of `[2]` keeps the first of two entries. -/
theorem cut_markedArrow : (NDelta.cut.{u} 1).app _
    (ihomEdge (NDelta.markedArrow.{u}.app _ (NDelta.corolla 1))) =
      (nerve.edgeMk (FinPtd.rho.{u} 2 0)).edge := by
  rw [NDelta.corolla, ihomEdge_markedArrow]
  refine (CategoryTheory.nerveMap_app_mk₁ _ _).trans
    (congrArg ComposableArrows.mk₁ ?_)
  funext j
  fin_cases j <;> rfl

/-- The last vertex of `[1]`, with a last vertex added, keeps the second of two entries. -/
theorem cut_addMarked_last : (NDelta.cut.{u} 1).app _ (NDelta.addMarked.{u}.app _
    (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge) =
      (nerve.edgeMk (FinPtd.rho.{u} 2 1)).edge := by
  refine (congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ _)).trans
    ((CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext j
  fin_cases j <;> rfl

/-- The first vertex of `[1]`, with a last vertex added, joins two entries. -/
theorem cut_addMarked_first : (NDelta.cut.{u} 1).app _ (NDelta.addMarked.{u}.app _
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge) =
      (nerve.edgeMk (C := FinPtd.{u}) (x := FinPtd.of 2) (y := FinPtd.of 1)
        fun _ : Fin 2 => some (0 : Fin 1)).edge := by
  refine (congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ _)).trans
    ((CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext j
  fin_cases j <;> rfl

/-- Reversed, forgetting the last vertex of `[2]` keeps the second of two entries. -/
theorem cut_reverse_markedArrow : (NDelta.cut.{u} 1).app _ ((NDelta.reverse 1).app _
    (ihomEdge (NDelta.markedArrow.{u}.app _ (NDelta.corolla 1)))) =
      (nerve.edgeMk (FinPtd.rho.{u} 2 1)).edge := by
  rw [NDelta.corolla, ihomEdge_markedArrow]
  refine (congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ _)).trans
    ((CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext j
  fin_cases j <;> rfl

/-- Reversed, the last vertex of `[1]` with a last vertex added keeps the first of two entries. -/
theorem cut_reverse_addMarked_last : (NDelta.cut.{u} 1).app _ ((NDelta.reverse 1).app _
    (NDelta.addMarked.{u}.app _ (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge)) =
      (nerve.edgeMk (FinPtd.rho.{u} 2 0)).edge := by
  refine (congrArg _ ((congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ _)).trans
    (CategoryTheory.nerveMap_app_mk₁ _ _))).trans
      ((CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext j
  fin_cases j <;> rfl

/-- Reversed, the first vertex of `[1]` with a last vertex added joins two entries. -/
theorem cut_reverse_addMarked_first : (NDelta.cut.{u} 1).app _ ((NDelta.reverse 1).app _
    (NDelta.addMarked.{u}.app _ (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge)) =
      (nerve.edgeMk (C := FinPtd.{u}) (x := FinPtd.of 2) (y := FinPtd.of 1)
        fun _ : Fin 2 => some (0 : Fin 1)).edge := by
  refine (congrArg _ ((congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ _)).trans
    (CategoryTheory.nerveMap_app_mk₁ _ _))).trans
      ((CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext j
  fin_cases j <;> rfl

variable {X Y : Prestack k}

/-- The monoidal functor underlying the pullback of sheaves. -/
abbrev pullbackFunctor (f : X ⟶ Y) :
    associativeMonoidalTotal (qcProj Y) ⟶ associativeMonoidalTotal (qcProj X) :=
  associativeFunctor (qcPullback f) (qcPullback_proj f)

/-- Pullback takes the free sheaf on a set to the free sheaf on the set. -/
theorem fst_pullbackFunctor (f : X ⟶ Y) {a : (associativeMonoidalTotal (qcProj Y)) _⦋0⦌}
    {σ : Type u} (ha : (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _ a =
      (freeSheaf σ Y).1) :
    (pullback.fst (qcProj X) (NDelta.cut.{u + 1} 1)).app _ ((pullbackFunctor f).app _ a) =
      (freeSheaf σ X).1 := by
  rw [← NatTrans.comp_app_apply, pullbackFunctor, associativeFunctor, pullback.lift_fst,
    NatTrans.comp_app_apply, ha]
  exact IntegralKernel.qcPullback_freeSheaf σ f

/-- An isomorphism `ρ` of the base *reads* a pair with the scalar at `i` and the marked entry at
`j`: there are edges that keep the `i`-th entry, keep the `j`-th one and join the two, and `ρ`
carries them to those that forget the marked entry, keep it alone and let the scalar act. -/
structure IsReading (ρ : NDelta.{u + 1} 1 ⟶ NDelta 1) (i j : Fin 2) : Prop where
  /-- The map is invertible. -/
  isIso : IsIso ρ
  /-- The map fixes the corolla. -/
  app_corolla : ρ.app _ (NDelta.corolla 1) = NDelta.corolla 1
  /-- The edge that keeps the scalar. -/
  exists_scalar : ∃ g, ρ.app _ g = ihomEdge (NDelta.markedArrow.{u + 1}.app _ (NDelta.corolla 1)) ∧
    (NDelta.cut.{u + 1} 1).app _ g = (nerve.edgeMk (FinPtd.rho.{u + 1} 2 i)).edge
  /-- The edge that keeps the marked entry. -/
  exists_marked : ∃ g, ρ.app _ g = NDelta.addMarked.{u + 1}.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (0 : Fin 2))).edge ∧
    (NDelta.cut.{u + 1} 1).app _ g = (nerve.edgeMk (FinPtd.rho.{u + 1} 2 j)).edge
  /-- The edge that joins the two. -/
  exists_product : ∃ g, ρ.app _ g = NDelta.addMarked.{u + 1}.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (1 : Fin 2))).edge ∧
    (NDelta.cut.{u + 1} 1).app _ g = (nerve.edgeMk FreeSheafProduct.fold.{u}).edge

/-- On the left the scalar comes first. -/
theorem isReading_id : IsReading.{u} (𝟙 _) 0 1 :=
  ⟨inferInstance, rfl, ⟨_, rfl, cut_markedArrow⟩, ⟨_, rfl, cut_addMarked_last⟩,
    ⟨_, rfl, cut_addMarked_first⟩⟩

/-- On the right the scalar comes last. -/
theorem isReading_reverse : IsReading.{u} (NDelta.reverse 1) 1 0 := by
  have h : ∀ {n : ℕ} (g : (NDelta.{u + 1} 1) _⦋n⦌),
      (NDelta.reverse 1).app _ ((NDelta.reverse 1).app _ g) = g := fun g => by
    rw [← NatTrans.comp_app_apply, NDelta.reverse_reverse]
    rfl
  exact ⟨inferInstance, NDelta.reverse_app_pt _, ⟨_, h _, cut_reverse_markedArrow⟩,
    ⟨_, h _, cut_reverse_addMarked_last⟩, ⟨_, h _, cut_reverse_addMarked_first⟩⟩

/-- An object of the monoidal infinity-category of sheaves is a tuple of sheaves and an object of
the base, which may be read through an isomorphism. -/
theorem eq_of_fst_eq {Z : Prestack k} {p : associativeMonoidalTotal (qcProj Z) ⟶ NDelta.{u + 1} 1}
    {ρ : NDelta.{u + 1} 1 ⟶ NDelta 1} [IsIso ρ] (hρ : associativeMonoidal (qcProj Z) ≫ ρ = p)
    {a b : (associativeMonoidalTotal (qcProj Z)) _⦋0⦌}
    (h : (pullback.fst (qcProj Z) (NDelta.cut.{u + 1} 1)).app _ a =
      (pullback.fst (qcProj Z) (NDelta.cut.{u + 1} 1)).app _ b)
    (h' : p.app _ a = p.app _ b) : a = b :=
  app_ext_of_isPullback (IsPullback.of_hasPullback _ _) h (by
    have := congrArg ((inv ρ).app (op ⦋0⦌)) h'
    simp only [← hρ, ← NatTrans.comp_app_apply, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id] at this
    exact this)

section Value

variable (f : X ⟶ Y) {p : associativeMonoidalTotal (qcProj Y) ⟶ NDelta.{u + 1} 1}
  {q : associativeMonoidalTotal (qcProj X) ⟶ NDelta.{u + 1} 1} {ρ : NDelta.{u + 1} 1 ⟶ NDelta 1}
  {i j : Fin 2}

/-- **Values of the action.**  Let `p` and `q` be the monoidal infinity-categories of sheaves,
followed by a map `ρ` that reads pairs with the scalar at `i` and the marked entry at `j`.  Then
the free sheaf on the `i`-th of two sets takes the free sheaf on the `j`-th one to the free sheaf
on the product. -/
theorem exists_freeSheaf_value (hρ : IsReading ρ i j) (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q (pullbackFunctor f))
    (hρq : associativeMonoidal (qcProj X) ≫ ρ = q) (hρp : associativeMonoidal (qcProj Y) ≫ ρ = p)
    {m d : (fibre (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f) ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u + 1}) ⟶
        tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f))}
    (hm : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f) ≫ p)
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) m)
    (hd : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f) ≫ p)
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) d) :
    ∃ U : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) :
        SSet.{u + 1}) ⟶ QC X, InfinityCat.IsEquivalence U ∧ ∀ σ τ : Type u, ∃ z,
      (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _
        ((leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)).app _ z.1) =
          (freeSheaf (FreeSheafProduct.factors σ τ i) Y).1 ∧
      (QC X : SSet.{u + 1}).VertexIso (U.app _ (m.app _ z))
        (freeSheaf (FreeSheafProduct.factors σ τ j) X) ∧
      (QC X : SSet.{u + 1}).VertexIso (U.app _ (d.app _ z)) (freeSheaf (σ × τ) X) := by
  obtain ⟨S, hS, hSe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hq hf.1
  obtain ⟨_, hρc, ⟨g₀, hg₀, hc₀⟩, ⟨g₁, hg₁, hc₁⟩, g₂, hg₂, hc₂⟩ := hρ
  have sq : IsPullback (𝟙 _) (associativeMonoidal (qcProj X)) q ρ :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hρq]⟩
  have hc : ∀ e, IsCoCartesianEdge (associativeMonoidal (qcProj X)) e → IsCoCartesianEdge q e :=
    fun e he => IsCoCartesianEdge.of_isPullback (t := 𝟙 _) (g := inv ρ)
      (IsPullback.of_horiz_isIso ⟨by rw [← hρq]; simp⟩) he
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq hρc
  have := isIso_associativeUnderlying (qcProj X)
  have := quasicategory_nDelta_one.{u + 1}
  have hκ : (e.inv ≫ associativeUnderlying (qcProj X)) ≫ (QC X).ι =
      (deltaUnderlying 1 q).ι ≫ pullback.fst _ _ := by
    rw [Category.assoc, Iso.inv_comp_eq, ← Category.assoc, he, Category.comp_id]
    exact Subcomplex.lift_ι _ _
  have hqX := hq.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u + 1}) := quasicategory_fibre q _
  refine ⟨S ≫ e.inv ≫ associativeUnderlying (qcProj X), hSe.comp (isEquivalence_of_isIso _),
    fun σ τ => ?_⟩
  obtain ⟨e₀, he₀, hs₀, ht₀, hc₀'⟩ :=
    exists_isCoCartesianEdge_member (FreeSheafProduct.factors σ τ) i X
  obtain ⟨e₁, he₁, hs₁, ht₁, hc₁'⟩ :=
    exists_isCoCartesianEdge_member (FreeSheafProduct.factors σ τ) j X
  obtain ⟨e₂, he₂, hs₂, ht₂, hc₂'⟩ :=
    FreeSheafProduct.exists_isCoCartesianEdge_freeSheaves_product σ τ X
  obtain ⟨l₀, hl₀, hl₀', hl₀c⟩ := exists_associative_lift hc₀' g₀ (he₀.trans hc₀.symm)
  obtain ⟨l₁, hl₁, hl₁', hl₁c⟩ := exists_associative_lift hc₁' g₁ (he₁.trans hc₁.symm)
  obtain ⟨l₂, hl₂, hl₂', hl₂c⟩ := exists_associative_lift hc₂' g₂ (he₂.trans hc₂.symm)
  obtain ⟨a, ha, ha'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (qcProj Y)
    (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌)
    (freeSheaf (FreeSheafProduct.factors σ τ i) Y).1 (NDelta.corolla 1)
    (((vertex_mem_fibre_iff _ _ _).1 (freeSheaf _ Y).2).trans (NDelta.cut_corolla 1).symm)
  have hpa : p.app _ a = NDelta.corolla 1 := by
    rw [← hρp, NatTrans.comp_app_apply]
    exact (congrArg _ ha').trans hρc
  have hq₀ : q.app _ l₀ = ihomEdge (NDelta.markedArrow.{u + 1}.app _ (NDelta.corolla 1)) := by
    rw [← hρq, NatTrans.comp_app_apply, hl₀', hg₀]
  have hq₁ : q.app _ l₁ = NDelta.addMarked.{u + 1}.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (0 : Fin 2))).edge := by
    rw [← hρq, NatTrans.comp_app_apply, hl₁', hg₁]
  have hq₂ : q.app _ l₂ = NDelta.addMarked.{u + 1}.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (1 : Fin 2))).edge := by
    rw [← hρq, NatTrans.comp_app_apply, hl₂', hg₂]
  have hb : ∀ i : Fin 2, (NDelta.{u + 1} 1).δ 1 (NDelta.addMarked.{u + 1}.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).edge) =
        (NDelta.{u + 1} 1).δ 1
          (ihomEdge (NDelta.markedArrow.{u + 1}.app _ (NDelta.corolla 1))) := fun i => by
    rw [NDelta.corolla, ihomEdge_markedArrow]
    refine (congrArg ((NDelta.{u + 1} 1).δ 1) (CategoryTheory.nerveMap_app_mk₁ _ _)).trans ?_
    exact ComposableArrows.ext₀ rfl
  have ht : ∀ i : Fin 2, (NDelta.{u + 1} 1).δ 0 (NDelta.addMarked.{u + 1}.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).edge) = NDelta.corolla 1 :=
    fun i => by
    refine (congrArg ((NDelta.{u + 1} 1).δ 0) (CategoryTheory.nerveMap_app_mk₁ _ _)).trans ?_
    exact ComposableArrows.ext₀ rfl
  have hv : ∀ {ν : Type u} (c : (deltaUnderlying 1 q : SSet.{u + 1}) _⦋0⦌),
      (pullback.fst (qcProj X) (NDelta.cut.{u + 1} 1)).app _ c.1 = (freeSheaf ν X).1 →
        (e.inv ≫ associativeUnderlying (qcProj X)).app _ c = freeSheaf ν X := fun c h =>
    Subtype.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) c) hκ).trans h)
  let c₁ : (deltaUnderlying 1 q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fibre_iff _ _ _).2 (by rw [δ_naturality_apply _ _ l₁, hq₁, ht])⟩
  let c₂ : (deltaUnderlying 1 q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fibre_iff _ _ _).2 (by rw [δ_naturality_apply _ _ l₂, hq₂, ht])⟩
  obtain ⟨z, hz, hz₁, hz₂⟩ := ModuleObjects.exists_action_value hp.isCoCartesianFibration
    hq.isCoCartesianFibration hf hm hd hS hpa (hc _ hl₀c) (hc _ hl₁c) (hc _ hl₂c)
    (eq_of_fst_eq hρq (by rw [δ_naturality_apply, δ_naturality_apply, hl₁, hl₀, hs₁, hs₀])
      (by rw [δ_naturality_apply, δ_naturality_apply, hq₁, hq₀, hb]))
    (eq_of_fst_eq hρq (by rw [δ_naturality_apply, δ_naturality_apply, hl₂, hl₀, hs₂, hs₀])
      (by rw [δ_naturality_apply, δ_naturality_apply, hq₂, hq₀, hb]))
    (eq_of_fst_eq hρq (by rw [δ_naturality_apply, hl₀, ht₀, fst_pullbackFunctor f ha])
      (by
        rw [δ_naturality_apply, hq₀, ← NatTrans.comp_app_apply _ q, hf.1, hpa, NDelta.corolla,
          ihomEdge_markedArrow]
        exact ComposableArrows.ext₀ rfl)) hq₀ hq₁ hq₂ (c₁ := c₁) (c₂ := c₂) rfl rfl
  refine ⟨z, by rw [hz, ha], ?_, ?_⟩
  · exact hv c₁ ((δ_naturality_apply _ _ _).trans (by rw [hl₁, ht₁])) ▸
      nonempty_hoIso_map (e.inv ≫ associativeUnderlying (qcProj X)) hz₁
  · exact hv c₂ ((δ_naturality_apply _ _ _).trans (by rw [hl₂, ht₂])) ▸
      nonempty_hoIso_map (e.inv ≫ associativeUnderlying (qcProj X)) hz₂

/-- **The action on free sheaves.**  In the situation of `exists_freeSheaf_value` every action
functor takes a free sheaf on the `i`-th of two sets and one on the `j`-th to the free sheaf on
the product. -/
theorem exists_freeSheaf_action (hρ : IsReading ρ i j) (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q (pullbackFunctor f))
    (hρq : associativeMonoidal (qcProj X) ≫ ρ = q) (hρp : associativeMonoidal (qcProj Y) ≫ ρ = p)
    {T : (deltaUnderlying 1 p : SSet.{u + 1}) ⊗
      (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) : SSet.{u + 1}) ⟶
        (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) : SSet.{u + 1})}
    (hT : IsActionFunctor p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) T) :
    ∃ U : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) :
        SSet.{u + 1}) ⟶ QC X, InfinityCat.IsEquivalence U ∧ ∀ (σ τ : Type u) a x,
      (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)).app _ a.1 =
          (freeSheaf (FreeSheafProduct.factors σ τ i) Y).1 →
      (QC X : SSet.{u + 1}).VertexIso (U.app _ x) (freeSheaf (FreeSheafProduct.factors σ τ j) X) →
      (QC X : SSet.{u + 1}).VertexIso (U.app _ (T.app _ (a, x))) (freeSheaf (σ × τ) X) := by
  obtain ⟨F, D, hF, hD, hFD⟩ := hT
  obtain ⟨U, hU, hv⟩ := exists_freeSheaf_value f hρ hp hq hf hρq hρp hF hD
  have := hρ.isIso
  refine ⟨U, hU, fun σ τ a x ha hx => ?_⟩
  obtain ⟨z, hz, hz₁, hz₂⟩ := hv σ τ
  have := hp.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  have hM := hf.isCoCartesianFibration_module hp.isCoCartesianFibration hq.isCoCartesianFibration
  have := hM.1
  have hQ : ∀ I, Quasicategory (fibre (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f) ≫ p)
      (NDelta.pt I) : SSet.{u + 1}) := fun I => quasicategory_fibre _ _
  have := hQ fun _ => ⦋1⦌
  have : Quasicategory (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) :
    SSet.{u + 1}) := hQ fun _ => ⦋0⦌
  have hpa : p.app _ a.1 = p.app _ ((leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)).app _
      z.1) := by
    rw [← NatTrans.comp_app_apply _ p, (vertex_mem_fibre_iff _ _ _).1 a.2,
      (vertex_mem_fibre_iff _ _ _).1 z.2]
    rfl
  obtain rfl : a = (fibreMap (leftModuleOfFunctor.toAlgebra q (pullbackFunctor f)) rfl _).app _ z :=
    Subtype.ext (eq_of_fst_eq hρp (ha.trans hz.symm) hpa)
  have hxz := ModuleObjects.vertexIso_of_isEquivalence hU ⟨hx.some ≪≫ hz₁.some.symm⟩
  obtain ⟨i₁⟩ := nonempty_hoIso_map U (ModuleObjects.vertexIso_app hFD z)
  obtain ⟨i₂⟩ := nonempty_hoIso_map U (ModuleObjects.vertexIso_app_pair T _ hxz)
  exact ⟨i₂ ≪≫ i₁.symm ≪≫ hz₂.some⟩

end Value

end FurtherTheory.QCModule

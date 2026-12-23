import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianFibration
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Left modules are coCartesian fibred over algebras

If every edge of the base of a Cartesian fibration has a Cartesian transformation whose functor
of fibres has a left adjoint, the fibration is coCartesian as well.  For left modules in a
presentable infinity-category restriction of scalars preserves small limits and colimits, so has
a left adjoint (Lurie, *Higher algebra*, Corollary 4.2.3.7 and Remark 4.2.3.8; *Higher topos
theory*, Proposition 5.5.3.3).

## Main results

* `InfinityCat.isCoCartesianFibration_of_leftAdjoints`
* `InfinityCat.IsLeftTensored.isCoCartesianFibration_leftModulesToAlgebras`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A map is a coCartesian fibration when its double opposite is. -/
theorem isCoCartesianFibration_of_op_op
    (hp : IsCoCartesianFibration (opFunctor.map (opFunctor.map p))) : IsCoCartesianFibration p :=
  IsCoCartesianFibration.of_isPullback (t := opFunctorCompOpFunctorIso.inv.app X)
    (g := opFunctorCompOpFunctorIso.inv.app S)
    (IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.inv.naturality p).symm⟩) hp

/-- A Cartesian transformation is associated to the opposite edge, between the opposites of the
fibres. -/
theorem isAssociatedFunctor_op {a b : S _⦋0⦌} (f : Edge a b)
    {G : (fibre p b : SSet.{u}) ⟶ fibre p a} (h : (fibre p b : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hh : h ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (h₀ : ι₀ ≫ h = G ≫ (fibre p a).ι) (h₁ : ι₁ ≫ h = (fibre p b).ι)
    (hc : ∀ k, SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    IsAssociatedFunctor (opFunctor.map p) (opEdge f)
      ((fibreOpIso p b).inv ≫ opFunctor.map G ≫ (fibreOpIso p a).hom) := by
  refine ⟨((fibreOpIso p b).inv ▷ Δ[1]) ≫ opCylinder _ ≫ opFunctor.map h, ⟨?_, fun k => ?_⟩,
    ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, hh, Functor.map_comp]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine congrArg (fun g => S.map g f.edge) (Quiver.Hom.unop_inj ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k' : (fibre p b : SSet.{u}) _⦋0⦌,
        (fibreOpIso p b).hom.app _ (opObjEquiv.symm k') = k :=
      ⟨opObjEquiv ((fibreOpIso p b).inv.app _ k), congrArg (fun φ => φ.app _ k)
        (fibreOpIso p b).inv_hom_id⟩
    refine cast (congrArg (IsCoCartesianEdge (opFunctor.map p)) ?_)
      (isCoCartesianEdge_op_of_isCartesianEdge (hc k))
    refine congrArg (fun z => opObjEquiv.symm (h.app _ z)) (Prod.ext ?_ ?_)
    · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (fibre p b : SSet.{u}).map φ.op k)
        (Subsingleton.elim _ _)
    · exact asOrderHom_injective fun l => by fin_cases l <;> rfl
  · rw [← Category.assoc, show ι₀ ≫ ((fibreOpIso p b).inv ▷ Δ[1]) =
        (fibreOpIso p b).inv ≫ ι₀ from ι₀_comp _, Category.assoc,
      reassoc_of% ι₀_opCylinder, ← Functor.map_comp, h₁]
    rfl
  · rw [← Category.assoc, show ι₁ ≫ ((fibreOpIso p b).inv ▷ Δ[1]) =
        (fibreOpIso p b).inv ≫ ι₁ from ι₁_comp _, Category.assoc,
      reassoc_of% ι₁_opCylinder, ← Functor.map_comp, h₀, Functor.map_comp]
    rfl

/-- **A Cartesian fibration whose functors of fibres have left adjoints is coCartesian.** -/
theorem isCoCartesianFibration_of_leftAdjoints [Quasicategory S]
    (hp : IsCoCartesianFibration (opFunctor.map p))
    (hadj : ∀ ⦃a b : S _⦋0⦌⦄ (f : Edge a b), ∃ (hA : Quasicategory (fibre p a : SSet.{u}))
      (hB : Quasicategory (fibre p b : SSet.{u}))
      (G : (⟨_, hB⟩ : SSet.QCat.{u}) ⟶ ⟨_, hA⟩) (L : (⟨_, hA⟩ : SSet.QCat.{u}) ⟶ ⟨_, hB⟩)
      (h : (fibre p b : SSet.{u}) ⊗ Δ[1] ⟶ X),
      h ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
        ι₀ ≫ h = G.hom ≫ (fibre p a).ι ∧ ι₁ ≫ h = (fibre p b).ι ∧
        (∀ k, SSet.IsCartesianEdge p
          (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) ∧
        Nonempty (Adjunction L G)) :
    IsCoCartesianFibration p := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  refine isCoCartesianFibration_of_op_op (isCoCartesianFibration_op_of_adjunctions hp ?_)
  intro s t e
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective s
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := exists_opEdge_eq e
  obtain ⟨hA, hB, G, L, h, hh, h₀, h₁, hc, ⟨adj⟩⟩ := hadj f
  have hA' : Quasicategory (fibre (opFunctor.map p) (opObjEquiv.symm a) : SSet.{u}) :=
    haveI : Quasicategory (fibre p a : SSet.{u}) := hA
    have := SSet.JoyalHorn.quasicategory_op (S := (fibre p a : SSet.{u}))
    quasicategory_of_iso (fibreOpIso p a)
  have hB' : Quasicategory (fibre (opFunctor.map p) (opObjEquiv.symm b) : SSet.{u}) :=
    haveI : Quasicategory (fibre p b : SSet.{u}) := hB
    have := SSet.JoyalHorn.quasicategory_op (S := (fibre p b : SSet.{u}))
    quasicategory_of_iso (fibreOpIso p b)
  exact ⟨hB', hA', _, ObjectProperty.homMk
      ((fibreOpIso p a).inv ≫ opFunctor.map L.hom ≫ (fibreOpIso p b).hom),
    isAssociatedFunctor_op f h hh h₀ h₁ hc,
    Adjunction.nonempty_iso_comp (A' := ⟨_, hB'⟩) (B' := ⟨_, hA'⟩) (fibreOpIso p b).symm
      (fibreOpIso p a) adj.op rfl rfl⟩

variable {A M : SSet.{u}} {q : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **Left modules are coCartesian fibred over algebras**, when the modules over each algebra
form a presentable infinity-category and restrictions preserve small limits and colimits. -/
theorem IsLeftTensored.isCoCartesianFibration_leftModulesToAlgebras
    (hE : IsLeftTensored q r)
    (hfib : ∀ a : (algebraObjects q) _⦋0⦌, ∃ _ : Quasicategory (leftModulesOver q r a),
      IsPresentable.{w} (leftModulesOver q r a))
    (hres : ∀ {a b : (algebraObjects q) _⦋0⦌} (f : Edge a b)
      (G : leftModulesOver q r b ⟶ leftModulesOver q r a), IsRestrictionOfScalars f G →
        PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G) :
    IsCoCartesianFibration (leftModulesToAlgebras q r) := by
  have := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have := quasicategory_algebraObjects (p := q)
  refine isCoCartesianFibration_of_leftAdjoints
    hE.isCoCartesianFibration_op_leftModulesToAlgebras fun a b f => ?_
  obtain ⟨G, hG⟩ := hE.exists_isRestrictionOfScalars f
  obtain ⟨hl, hc⟩ := hres f G hG
  obtain ⟨hA, hPa⟩ := hfib a
  obtain ⟨hB, hPb⟩ := hfib b
  obtain ⟨L, hL⟩ := (InfinityFoundations.exists_leftAdjoint_iff hPb hPa G).2
    ⟨hl, Cardinal.aleph0, Cardinal.isRegular_aleph0, fun K hK d c _ h => hc K hK d c h⟩
  obtain ⟨h, hh, h₀, h₁, hi⟩ := hG
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ q
  have : InnerFibration π := hE.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying q r : SSet.{u}) := quasicategory_fibre π _
  exact ⟨hA, hB, ObjectProperty.homMk G, ObjectProperty.homMk L, h, hh, h₀, h₁,
    fun k => hE.isCartesianEdge_of_isInvertibleEdge (by
      have := (isInvertibleEdge_iff_edge _).1 (hi k)
      rwa [← Category.assoc, SSet.yonedaEquiv_comp] at this),
    IsLeftAdjoint.nonempty_adjunction hL⟩

end InfinityCat

import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison

/-!
# The comparison maps of the adjoints of a linear functor are unique

A comparison map `a ⊗ G n ⟶ G (a ⊗ n)` of a right adjoint `G` of a linear functor is read off from
edges that exhibit the two products, and so is a comparison map `L (a ⊗ n) ⟶ a ⊗ L n` of a left
adjoint `L`.  Other edges lead to an isomorphic arrow of the homotopy category: the comparison maps
do not depend on choices.

See more: Lurie, *Higher Algebra*, 7.3.2.9.

## Main results

* `InfinityCat.IsRightAdjointComparison.nonempty_rightComparison_iso`: for a right adjoint.
* `InfinityCat.IsLeftAdjointComparison.nonempty_leftComparison_iso`: for a left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction

namespace InfinityCat

/-- An edge with named ends gives the same arrow of the homotopy category as the bare edge. -/
theorem arrow_homMk_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Arrow.mk (HomotopyCategory.homMk (Edge.mk' e.edge).toTruncated) =
      Arrow.mk (HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨e, rfl, rfl⟩ := e
  rfl

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}
  [hM₀ : Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [hN₀ : Quasicategory (tensoredUnderlying p r' : SSet.{u})]

/-- The transpose of a comparison map of a right adjoint is, up to isomorphisms, the arrow that the
counit induces on the products with `a`. -/
theorem IsRightAdjointComparison.exists_iso_right_transpose {hF : IsLinearFunctor p r r' F}
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) G)
    {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} {n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌}
    {ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌}
    (h : IsRightAdjointComparison hF G.hom adj.counit a n ψ) :
    ∃ (y : ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory)
      (z : ((truncation 2).obj (tensoredUnderlying p r' : SSet.{u})).HomotopyCategory)
      (e : y ⟶ (HoCat.functor G).obj z)
      (β : (fibreHo p r 0).obj y ≅ hM.isTensored_homotopy.valueFiber (objectWord p a)
        ((fibreHo p r 0).obj ((HoCat.functor G).obj (HomotopyCategory.mk n))))
      (β' : (fibreHo p r' 0).obj z ≅ hN.isTensored_homotopy.valueFiber (objectWord p a)
        ((fibreHo p r' 0).obj (HomotopyCategory.mk n))),
      Arrow.mk e = Arrow.mk (HomotopyCategory.homMk (Edge.mk' ψ).toTruncated) ∧
        (fibreHo p r' 0).map ((adj.homotopyCategoryAdjunction.homEquiv y z).symm e) ≫ β'.hom =
          (hF.homotopyLinearHom hM hN).fibreFunctor.map β.hom ≫
            (hF.homotopyLinearHom hM hN).comp hM.isTensored_homotopy hN.isTensored_homotopy
              (objectWord p a) _ ≫
            valueMap hN.isTensored_homotopy (𝟙 (objectWord p a)) ((fibreHo p r' 0).map
              (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk n))) := by
  obtain ⟨x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', rfl, hεn, hεz, hs, hs', hv,
    ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩, ⟨s₅⟩⟩ := h
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  let ah := adj.homotopyCategoryAdjunction
  have counit_eq : ∀ (k : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
      (εk : Edge (hF.underlying.app _ (G.hom.app _ k)) k),
      εk.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.counit) →
        ah.counit.app (HomotopyCategory.mk k) = HomotopyCategory.homMk εk.toTruncated :=
    fun k εk hk => congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
      (Edge.ext hk.symm)
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs.toBaseHo_obj rfl
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs'.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs'.toBaseHo_obj rfl
  have hV : (toBaseHo r').map (HomotopyCategory.homMk v.toTruncated) ≫
      (eqToIso hs'.toBaseHo_obj).hom =
        (hF.homotopyLinearHom hM hN).overIso.hom.app _ ≫ (eqToIso hs.toBaseHo_obj).hom := by
    obtain ⟨hxy, hxy'⟩ := toBaseHo_map_eq_eqToHom r' v hv
    obtain ⟨hx₀, hov⟩ : ∃ h, (hF.homotopyLinearHom hM hN).overIso.hom.app
        (HomotopyCategory.mk x) = eqToHom h :=
      ⟨_, eqToHom_app ((toBaseHo_comp F r').symm.trans (congrArg toBaseHo hF.1)) _⟩
    exact (congrArg (· ≫ _) hxy').trans
      ((eqToHom_trans hxy hs'.toBaseHo_obj).trans
        ((congrArg (· ≫ _) hov).trans (eqToHom_trans hx₀ hs.toBaseHo_obj)).symm)
  let π₀ : HomotopyCategory.mk x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj
      ((HoCat.functor G).obj (HomotopyCategory.mk n))) :=
    HomotopyCategory.homMk π.toTruncated
  let c₀ : HomotopyCategory.mk x ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj (HomotopyCategory.mk y)) :=
    HomotopyCategory.homMk c.toTruncated
  let π₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n)) :=
    HomotopyCategory.homMk π'.toTruncated
  let c₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk z)) :=
    HomotopyCategory.homMk c'.toTruncated
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀ :=
    hs.isStronglyCocartesian_fst
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀ :=
    hs.isStronglyCocartesian_snd
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀' :=
    hs'.isStronglyCocartesian_fst
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀' :=
    hs'.isStronglyCocartesian_snd
  let e₀ : (HomotopyCategory.mk y : ((truncation 2).obj
      (tensoredUnderlying p r : SSet.{u})).HomotopyCategory) ⟶
      (HoCat.functor G).obj (HomotopyCategory.mk z) := HomotopyCategory.homMk e.toTruncated
  obtain ⟨β, β', hβ⟩ := (hF.homotopyLinearHom hM hN).exists_iso_of_spans_hom
    hM.isTensored_homotopy (objectWord p a) hN.isTensored_homotopy
    (eqToIso hs.toBaseHo_obj) (eqToIso hs'.toBaseHo_obj) π₀ c₀ π₀' c₀'
    (HomotopyCategory.homMk v.toTruncated) hV
    ((fibreHo p r' 0).map (ah.counit.app (HomotopyCategory.mk n)))
    ((fibreHo p r' 0).map (HomotopyCategory.homMk θ.toTruncated)) (by
      rw [counit_eq n εn hεn]
      exact (HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
        (HomotopyCategory.homMk_comp_homMk s₂.toTruncated).symm)
    ((HomotopyCategory.homMk_comp_homMk s₃.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₄.toTruncated).symm)
  refine ⟨HomotopyCategory.mk y, HomotopyCategory.mk z, e₀, β, β', (arrow_homMk_edge e).symm, ?_⟩
  refine Eq.trans (congrArg (fun t => (fibreHo p r' 0).map t ≫ β'.hom) ?_) hβ
  refine (ah.homEquiv_counit _ _ _).trans ((congrArg (_ ≫ ·) (counit_eq z εz hεz)).trans ?_)
  exact HomotopyCategory.homMk_comp_homMk s₅.toTruncated

/-- The linear functor on objects of the homotopy categories and on the fibres agree on arrows. -/
theorem IsLinearFunctor.fibreFunctor_map_fibreHo (hF : IsLinearFunctor p r r' F)
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {a b : ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory} (g : a ⟶ b) :
    (hF.homotopyLinearHom hM hN).fibreFunctor.map ((fibreHo p r 0).map g) =
      (fibreHo p r' 0).map ((HoCat.functor (ObjectProperty.homMk hF.underlying :
        (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩)).map g) := by
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  exact ((Functor.congr_hom (hF.fibreHo_comp_fibreFunctor hM hN 0) g).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- **The comparison map of a right adjoint is unique**: any two comparison maps from `a ⊗ G n` to
`G (a ⊗ n)` are isomorphic as arrows of the homotopy category. -/
theorem IsRightAdjointComparison.nonempty_rightComparison_iso {hF : IsLinearFunctor p r r' F}
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩) G)
    {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} {n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌}
    {ψ ψ' : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌}
    (h : IsRightAdjointComparison hF G.hom adj.counit a n ψ)
    (h' : IsRightAdjointComparison hF G.hom adj.counit a n ψ') :
    Nonempty (Arrow.mk (HomotopyCategory.homMk (Edge.mk' ψ).toTruncated) ≅
      Arrow.mk (HomotopyCategory.homMk (Edge.mk' ψ').toTruncated)) := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  obtain ⟨y, z, e, β, β', he, hβ⟩ := h.exists_iso_right_transpose hM hN adj
  obtain ⟨y₁, z₁, e₁, γ, γ', he₁, hγ⟩ := h'.exists_iso_right_transpose hM hN adj
  rw [← he, ← he₁]
  let i : y ≅ y₁ := (fibreHo p r 0).preimageIso (β ≪≫ γ.symm)
  let j : z ≅ z₁ := (fibreHo p r' 0).preimageIso (β' ≪≫ γ'.symm)
  have hi : (fibreHo p r 0).map i.hom = β.hom ≫ γ.inv := (fibreHo p r 0).map_preimage _
  have hj : (fibreHo p r' 0).map j.hom = β'.hom ≫ γ'.inv := (fibreHo p r' 0).map_preimage _
  have key : i.hom ≫ e₁ = e ≫ (HoCat.functor G).map j.hom := by
    refine (adj.homotopyCategoryAdjunction.homEquiv _ _).symm.injective ?_
    refine (adj.homotopyCategoryAdjunction.homEquiv_naturality_left_symm _ _).trans
      (Eq.trans ?_ (adj.homotopyCategoryAdjunction.homEquiv_naturality_right_symm _ _).symm)
    refine (fibreHo p r' 0).map_injective ?_
    refine ((fibreHo p r' 0).map_comp _ _).trans (Eq.trans ?_ ((fibreHo p r' 0).map_comp _ _).symm)
    rw [hj, ← cancel_mono γ'.hom, Category.assoc, hγ, Category.assoc, Category.assoc,
      γ'.inv_hom_id, Category.comp_id, hβ, ← hF.fibreFunctor_map_fibreHo hM hN, hi]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine ((hF.homotopyLinearHom hM hN).fibreFunctor.map_comp _ _).symm.trans (congrArg _ ?_)
    rw [Category.assoc, γ.inv_hom_id, Category.comp_id]
  exact ⟨Arrow.isoMk i ((HoCat.functor G).mapIso j) key⟩

/-- The transpose of a comparison map of a left adjoint is, up to isomorphisms, the arrow that the
unit induces on the products with `a`. -/
theorem IsLeftAdjointComparison.exists_iso_left_transpose {hF : IsLinearFunctor p r r' F}
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {L : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction L
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩))
    {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} {n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌}
    {ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌}
    (h : IsLeftAdjointComparison hF L.hom adj.unit a n ψ) :
    ∃ (y : ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory)
      (z : ((truncation 2).obj (tensoredUnderlying p r' : SSet.{u})).HomotopyCategory)
      (e : (HoCat.functor L).obj z ⟶ y)
      (β : (fibreHo p r 0).obj y ≅ hM.isTensored_homotopy.valueFiber (objectWord p a)
        ((fibreHo p r 0).obj ((HoCat.functor L).obj (HomotopyCategory.mk n))))
      (β' : (fibreHo p r' 0).obj z ≅ hN.isTensored_homotopy.valueFiber (objectWord p a)
        ((fibreHo p r' 0).obj (HomotopyCategory.mk n))),
      Arrow.mk e = Arrow.mk (HomotopyCategory.homMk (Edge.mk' ψ).toTruncated) ∧
        (fibreHo p r' 0).map (adj.homotopyCategoryAdjunction.homEquiv z y e) ≫
            (hF.homotopyLinearHom hM hN).fibreFunctor.map β.hom ≫
              (hF.homotopyLinearHom hM hN).comp hM.isTensored_homotopy hN.isTensored_homotopy
                (objectWord p a) _ =
          β'.hom ≫ valueMap hN.isTensored_homotopy (𝟙 (objectWord p a)) ((fibreHo p r' 0).map
            (adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk n))) := by
  obtain ⟨x, x', y, z, π, c, π', c', v, ηn, ηz, θ, e, d, d', rfl, hηn, hηz, hs, hs', hv,
    ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩, ⟨s₅⟩⟩ := h
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  let ah := adj.homotopyCategoryAdjunction
  have unit_eq : ∀ (k : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
      (ηk : Edge k (hF.underlying.app _ (L.hom.app _ k))),
      ηk.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.unit) →
        ah.unit.app (HomotopyCategory.mk k) = HomotopyCategory.homMk ηk.toTruncated :=
    fun k ηk hk => congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated)
      (Edge.ext hk.symm)
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs.toBaseHo_obj rfl
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (eqToIso hs'.toBaseHo_obj).hom :=
    IsHomLift.eqToHom_codomain_lift_id hs'.toBaseHo_obj rfl
  have hV : (toBaseHo r').map (show HomotopyCategory.mk x' ⟶
        (hF.homotopyLinearHom hM hN).toFunctor.obj (HomotopyCategory.mk x) from
          HomotopyCategory.homMk v.toTruncated) ≫
      (hF.homotopyLinearHom hM hN).overIso.hom.app _ ≫ (eqToIso hs.toBaseHo_obj).hom =
        (eqToIso hs'.toBaseHo_obj).hom := by
    obtain ⟨hxy, hxy'⟩ := toBaseHo_map_eq_eqToHom r' v hv
    obtain ⟨hx₀, hov⟩ : ∃ h, (hF.homotopyLinearHom hM hN).overIso.hom.app
        (HomotopyCategory.mk x) = eqToHom h :=
      ⟨_, eqToHom_app ((toBaseHo_comp F r').symm.trans (congrArg toBaseHo hF.1)) _⟩
    exact (congrArg₂ (· ≫ ·) hxy' ((congrArg (· ≫ (eqToIso hs.toBaseHo_obj).hom) hov).trans
      (eqToHom_trans hx₀ hs.toBaseHo_obj))).trans (eqToHom_trans _ _)
  let π₀ : HomotopyCategory.mk x ⟶ Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj
      ((HoCat.functor L).obj (HomotopyCategory.mk n))) :=
    HomotopyCategory.homMk π.toTruncated
  let c₀ : HomotopyCategory.mk x ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r 0).obj (HomotopyCategory.mk y)) :=
    HomotopyCategory.homMk c.toTruncated
  let π₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n)) :=
    HomotopyCategory.homMk π'.toTruncated
  let c₀' : HomotopyCategory.mk x' ⟶
      Functor.Fiber.fiberInclusion.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk z)) :=
    HomotopyCategory.homMk c'.toTruncated
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀ :=
    hs.isStronglyCocartesian_fst
  have : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀ :=
    hs.isStronglyCocartesian_snd
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀' :=
    hs'.isStronglyCocartesian_fst
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀' :=
    hs'.isStronglyCocartesian_snd
  let e₀ : (HoCat.functor L).obj (HomotopyCategory.mk z) ⟶ (HomotopyCategory.mk y :
      ((truncation 2).obj (tensoredUnderlying p r : SSet.{u})).HomotopyCategory) :=
    HomotopyCategory.homMk e.toTruncated
  obtain ⟨β, β', hβ⟩ := (hF.homotopyLinearHom hM hN).exists_iso_of_spans_inv
    hM.isTensored_homotopy (objectWord p a) hN.isTensored_homotopy
    (eqToIso hs.toBaseHo_obj) (eqToIso hs'.toBaseHo_obj) π₀ c₀ π₀' c₀'
    (HomotopyCategory.homMk v.toTruncated) hV
    ((fibreHo p r' 0).map (ah.unit.app (HomotopyCategory.mk n)))
    ((fibreHo p r' 0).map (HomotopyCategory.homMk θ.toTruncated)) (by
      rw [unit_eq n ηn hηn]
      exact (HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
        (HomotopyCategory.homMk_comp_homMk s₂.toTruncated).symm)
    ((HomotopyCategory.homMk_comp_homMk s₃.toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk s₄.toTruncated).symm)
  refine ⟨HomotopyCategory.mk y, HomotopyCategory.mk z, e₀, β, β', (arrow_homMk_edge e).symm, ?_⟩
  refine Eq.trans (congrArg (fun t => (fibreHo p r' 0).map t ≫ _) ?_) hβ
  refine (ah.homEquiv_unit _ _ _).trans ((congrArg (· ≫ _) (unit_eq z ηz hηz)).trans ?_)
  exact HomotopyCategory.homMk_comp_homMk s₅.toTruncated

/-- **The comparison map of a left adjoint is unique**: any two comparison maps from `L (a ⊗ n)` to
`a ⊗ L n` are isomorphic as arrows of the homotopy category. -/
theorem IsLeftAdjointComparison.nonempty_leftComparison_iso {hF : IsLinearFunctor p r r' F}
    (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {L : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction L
      (ObjectProperty.homMk hF.underlying : (⟨_, hM₀⟩ : QCat.{u}) ⟶ ⟨_, hN₀⟩))
    {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} {n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌}
    {ψ ψ' : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌}
    (h : IsLeftAdjointComparison hF L.hom adj.unit a n ψ)
    (h' : IsLeftAdjointComparison hF L.hom adj.unit a n ψ') :
    Nonempty (Arrow.mk (HomotopyCategory.homMk (Edge.mk' ψ).toTruncated) ≅
      Arrow.mk (HomotopyCategory.homMk (Edge.mk' ψ').toTruncated)) := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  obtain ⟨y, z, e, β, β', he, hβ⟩ := h.exists_iso_left_transpose hM hN adj
  obtain ⟨y₁, z₁, e₁, γ, γ', he₁, hγ⟩ := h'.exists_iso_left_transpose hM hN adj
  rw [← he, ← he₁]
  let i : y ≅ y₁ := (fibreHo p r 0).preimageIso (β ≪≫ γ.symm)
  let j : z ≅ z₁ := (fibreHo p r' 0).preimageIso (β' ≪≫ γ'.symm)
  have hi : (fibreHo p r 0).map i.hom = β.hom ≫ γ.inv := (fibreHo p r 0).map_preimage _
  have hj : (fibreHo p r' 0).map j.hom = β'.hom ≫ γ'.inv := (fibreHo p r' 0).map_preimage _
  have key : (HoCat.functor L).map j.hom ≫ e₁ = e ≫ i.hom := by
    refine (adj.homotopyCategoryAdjunction.homEquiv _ _).injective ?_
    refine (adj.homotopyCategoryAdjunction.homEquiv_naturality_left _ _).trans
      (Eq.trans ?_ (adj.homotopyCategoryAdjunction.homEquiv_naturality_right _ _).symm)
    refine (fibreHo p r' 0).map_injective ?_
    refine ((fibreHo p r' 0).map_comp _ _).trans (Eq.trans ?_ ((fibreHo p r' 0).map_comp _ _).symm)
    let H := hF.homotopyLinearHom hM hN
    let T := H.comp hM.isTensored_homotopy hN.isTensored_homotopy (objectWord p a)
      ((fibreHo p r 0).obj ((HoCat.functor L).obj (HomotopyCategory.mk n)))
    have hT : IsIso T := H.isIso_comp _ _ _ _
    rw [hj, ← hF.fibreFunctor_map_fibreHo hM hN, hi]
    refine (cancel_mono (H.fibreFunctor.map γ.hom ≫ T)).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hγ).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (β'.hom ≫ ·) (γ'.inv_hom_id_assoc _))).trans
      (hβ.symm.trans ?_)
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
    refine Eq.trans (congrArg (· ≫ T) ?_) (Category.assoc _ _ _)
    refine (congrArg H.fibreFunctor.map ?_).trans (H.fibreFunctor.map_comp _ _)
    rw [Category.assoc, γ.inv_hom_id, Category.comp_id]
  exact ⟨Arrow.isoMk ((HoCat.functor L).mapIso j) i key⟩

end InfinityCat

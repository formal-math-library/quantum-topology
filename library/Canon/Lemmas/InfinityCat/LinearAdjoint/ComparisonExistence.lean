import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan

/-!
# Existence of comparison maps

An adjunction of the underlying functor of a linear functor has comparison maps at every pair of
objects: the counit at `n` induces an arrow between the sources of two action spans over the
identity of `a`, and its value on `a ⊗ n` transposes to the comparison (Lurie, *Higher algebra*,
7.3.2.8).

## Main results

* `InfinityCat.IsLinearFunctor.exists_isRightAdjointComparison`: right adjoints.
* `InfinityCat.IsLinearFunctor.exists_isLeftAdjointComparison`: left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}
  [hM₀ : Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [hN₀ : Quasicategory (tensoredUnderlying p r' : SSet.{u})]
  (hF : IsLinearFunctor p r r' F) (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')

include hN

omit hN₀ in
/-- Into the source of a cocartesian arrow over the marked vertex with a source over `a`, an arrow
that lifts that vertex is induced by an edge over the identity of `a`. -/
theorem IsLeftTensored.exists_edge_to [Quasicategory A] [Quasicategory N]
    {a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} {x₁ x' n₁ : N _⦋0⦌} (π' : Edge x' n₁)
    (hx₁ : r'.app _ x₁ = a.1) (hx' : r'.app _ x' = a.1)
    (hπ' : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t
      (HomotopyCategory.homMk π'.toTruncated))
    (g : HomotopyCategory.mk (V := (truncation 2).obj N) x₁ ⟶ HomotopyCategory.mk n₁)
    (hg : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (objectWord p a).t g) :
    ∃ v : Edge x₁ x', r'.app _ v.edge = (Edge.id a.1).edge ∧
      (toBaseHo r' ⋙ baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
        (HomotopyCategory.homMk v.toTruncated) ∧
      HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk π'.toTruncated = g := by
  have h : (toBaseHo r').obj (HomotopyCategory.mk x₁) = (toBaseHo r').obj (HomotopyCategory.mk x') :=
    congrArg HomotopyCategory.mk (hx₁.trans hx'.symm)
  have hl : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj)) (eqToHom h) :=
    IsHomLift.eqToHom_codomain_lift_id h
      (congrArg (baseFunctor p).obj (congrArg HomotopyCategory.mk hx'))
  obtain ⟨V, ⟨hV, hVπ⟩, -⟩ := hN.isTensored_homotopy.existsUnique_lift (objectWord p a).t
    (objectWord p a).mem (HomotopyCategory.homMk π'.toTruncated) hπ'
    (𝟙 _) (eqToHom h) g hl (by rwa [Category.id_comp])
  obtain ⟨v₀, rfl⟩ := TwoCells.exists_homMk_eq V
  have : InnerFibration r' := hN.isIsofibration.2.2.1
  obtain ⟨v, hv, hv₀⟩ := exists_edge_over_id (q := r') v₀ hx₁ hx' hV
  refine ⟨v, hv, ?_, hv₀ ▸ hVπ⟩
  rw [hv₀]
  have : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      ((toBaseHo r').map (HomotopyCategory.homMk v₀.toTruncated)) := by rw [hV]; exact hl
  exact isHomLift_of_map _ _

include hM

/-- An adjunction of the underlying functor of a linear functor has comparison maps
`a ⊗ G n ⟶ G (a ⊗ n)`. -/
theorem IsLinearFunctor.exists_isRightAdjointComparison
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk hF.underlying) G)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌) :
    ∃ ψ, IsRightAdjointComparison hF G.hom adj.counit a n ψ := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := hM.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let H := hF.homotopyLinearHom hM hN
  let E' := fibreHo p r' 0
  obtain ⟨x, y, π, c, hs⟩ := hM.exists_isActionSpan a (G.hom.app _ n)
  obtain ⟨x', z, π', c', hs'⟩ := hN.exists_isActionSpan a n
  let εn : Edge (hF.underlying.app _ (G.hom.app _ n)) n :=
    component adj.counit adj.ι₀_counit adj.ι₁_counit n
  let εz : Edge (hF.underlying.app _ (G.hom.app _ z)) z :=
    component adj.counit adj.ι₀_counit adj.ι₁_counit z
  have hπF : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t
      (HomotopyCategory.homMk (π.map F).toTruncated) :=
    H.map_cocartesian _ _ hs.isStronglyCocartesian_fst
  have hcF : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s
      (HomotopyCategory.homMk (c.map F).toTruncated) :=
    H.map_cocartesian _ _ hs.isStronglyCocartesian_snd
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (π.map F).toTruncated ≫
    HomotopyCategory.homMk (εn.map (tensoredUnderlying p r').ι).toTruncated)
  have hεn : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0))
      (HomotopyCategory.homMk (εn.map (tensoredUnderlying p r').ι).toTruncated) :=
    (E'.map (HomotopyCategory.homMk εn.toTruncated)).2
  obtain ⟨v, hv, hvl, hvπ⟩ := hN.exists_edge_to π' (x₁ := F.app _ x) (a := a)
    ((congrArg (fun f => f.app _ x) hF.1).trans hs.1) hs'.1 hs'.isStronglyCocartesian_fst
    (HomotopyCategory.homMk d.toTruncated)
    (by
      rw [← Category.comp_id (objectWord p a).t]
      erw [hd]
      exact @IsHomLift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hπF.toIsHomLift hεn)
  have hvc : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (objectWord p a).s
      (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated) := by
    rw [← Category.id_comp (objectWord p a).s]
    have := hs'.isStronglyCocartesian_snd.toIsHomLift
    infer_instance
  let φ := Functor.IsStronglyCocartesian.map (toBaseHo r' ⋙ baseFunctor p) (objectWord p a).s
    (HomotopyCategory.homMk (c.map F).toTruncated) (g := 𝟙 (ordinal 0))
    (Category.comp_id _).symm
    (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated)
  have hφ : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0)) φ := inferInstance
  obtain ⟨θm, hθm⟩ := E'.map_surjective
    (show E'.obj (HomotopyCategory.mk (hF.underlying.app _ y)) ⟶ E'.obj (HomotopyCategory.mk z)
      from ⟨φ, hφ⟩)
  obtain ⟨θ, rfl⟩ := TwoCells.exists_homMk_eq θm
  obtain ⟨d', hd'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated)
  have hθ : HomotopyCategory.homMk (c.map F).toTruncated ≫
      HomotopyCategory.homMk (θ.map (tensoredUnderlying p r').ι).toTruncated =
        HomotopyCategory.homMk d'.toTruncated :=
    ((congrArg (fun f => _ ≫ f.1) hθm).trans
      (Functor.IsStronglyCocartesian.fac (toBaseHo r' ⋙ baseFunctor p) (objectWord p a).s
        (HomotopyCategory.homMk (c.map F).toTruncated) (Category.comp_id _).symm
        (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated))).trans
      hd'.symm
  let ah := adj.homotopyCategoryAdjunction
  let θh : HomotopyCategory.mk (V := (truncation 2).obj (tensoredUnderlying p r' : SSet.{u}))
      (hF.underlying.app _ y) ⟶ HomotopyCategory.mk z := HomotopyCategory.homMk θ.toTruncated
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (ah.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk z) θh)
  have hεz : ah.counit.app (HomotopyCategory.mk z) = HomotopyCategory.homMk εz.toTruncated :=
    congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (Edge.ext rfl)
  refine ⟨e.edge, x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', rfl, rfl, rfl, hs, hs', hv,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hd.symm,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hvπ,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hθ,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hd'.symm,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  have key := (ah.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk z)).symm_apply_apply θh
  rw [← he] at key
  refine Eq.trans ?_ ((ah.homEquiv_counit _ _ _).symm.trans key)
  exact congrArg (_ ≫ ·) hεz.symm

/-- An adjunction of the underlying functor of a linear functor has comparison maps
`L (a ⊗ n) ⟶ a ⊗ L n`. -/
theorem IsLinearFunctor.exists_isLeftAdjointComparison
    {L : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction L (ObjectProperty.homMk hF.underlying))
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌) :
    ∃ ψ, IsLeftAdjointComparison hF L.hom adj.unit a n ψ := by
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := hM.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let H := hF.homotopyLinearHom hM hN
  let E' := fibreHo p r' 0
  obtain ⟨x, y, π, c, hs⟩ := hM.exists_isActionSpan a (L.hom.app _ n)
  obtain ⟨x', z, π', c', hs'⟩ := hN.exists_isActionSpan a n
  let ηn : Edge n (hF.underlying.app _ (L.hom.app _ n)) :=
    component adj.unit adj.ι₀_unit adj.ι₁_unit n
  let ηz : Edge z (hF.underlying.app _ (L.hom.app _ z)) :=
    component adj.unit adj.ι₀_unit adj.ι₁_unit z
  have hπF : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t
      (HomotopyCategory.homMk (π.map F).toTruncated) :=
    H.map_cocartesian _ _ hs.isStronglyCocartesian_fst
  have hcF : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s
      (HomotopyCategory.homMk (c.map F).toTruncated) :=
    H.map_cocartesian _ _ hs.isStronglyCocartesian_snd
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk π'.toTruncated ≫
    HomotopyCategory.homMk (ηn.map (tensoredUnderlying p r').ι).toTruncated)
  have hηn : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0))
      (HomotopyCategory.homMk (ηn.map (tensoredUnderlying p r').ι).toTruncated) :=
    (E'.map (HomotopyCategory.homMk ηn.toTruncated)).2
  obtain ⟨v, hv, hvl, hvπ⟩ := hN.exists_edge_to (π.map F) (x₁ := x') (a := a) hs'.1
    ((congrArg (fun f => f.app _ x) hF.1).trans hs.1) hπF (HomotopyCategory.homMk d.toTruncated)
    (by
      rw [← Category.comp_id (objectWord p a).t]
      erw [hd]
      exact @IsHomLift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hs'.isStronglyCocartesian_fst.toIsHomLift hηn)
  have hvc : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (objectWord p a).s
      (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk (c.map F).toTruncated) := by
    rw [← Category.id_comp (objectWord p a).s]
    have := hcF.toIsHomLift
    infer_instance
  have := hs'.isStronglyCocartesian_snd
  let φ := Functor.IsStronglyCocartesian.map (toBaseHo r' ⋙ baseFunctor p) (objectWord p a).s
    (HomotopyCategory.homMk c'.toTruncated) (g := 𝟙 (ordinal 0))
    (Category.comp_id _).symm
    (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk (c.map F).toTruncated)
  have hφ : (toBaseHo r' ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0)) φ := inferInstance
  obtain ⟨θm, hθm⟩ := E'.map_surjective
    (show E'.obj (HomotopyCategory.mk z) ⟶ E'.obj (HomotopyCategory.mk (hF.underlying.app _ y))
      from ⟨φ, hφ⟩)
  obtain ⟨θ, rfl⟩ := TwoCells.exists_homMk_eq θm
  obtain ⟨d', hd'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk (c.map F).toTruncated)
  have hθ : HomotopyCategory.homMk c'.toTruncated ≫
      HomotopyCategory.homMk (θ.map (tensoredUnderlying p r').ι).toTruncated =
        HomotopyCategory.homMk d'.toTruncated :=
    ((congrArg (fun f => _ ≫ f.1) hθm).trans
      (Functor.IsStronglyCocartesian.fac (toBaseHo r' ⋙ baseFunctor p) (objectWord p a).s
        (HomotopyCategory.homMk c'.toTruncated) (Category.comp_id _).symm
        (HomotopyCategory.homMk v.toTruncated ≫
          HomotopyCategory.homMk (c.map F).toTruncated))).trans hd'.symm
  let ah := adj.homotopyCategoryAdjunction
  let θh : HomotopyCategory.mk (V := (truncation 2).obj (tensoredUnderlying p r' : SSet.{u})) z ⟶
      HomotopyCategory.mk (hF.underlying.app _ y) := HomotopyCategory.homMk θ.toTruncated
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    ((ah.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).symm θh)
  have hηz : ah.unit.app (HomotopyCategory.mk z) = HomotopyCategory.homMk ηz.toTruncated :=
    congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (Edge.ext rfl)
  refine ⟨e.edge, x, x', y, z, π, c, π', c', v, ηn, ηz, θ, e, d, d', rfl, rfl, rfl, hs, hs', hv,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hd.symm,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hvπ,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hθ,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hd'.symm,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  have key := (ah.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).apply_symm_apply θh
  rw [← he] at key
  refine Eq.trans ?_ ((ah.homEquiv_unit _ _ _).symm.trans key)
  exact congrArg (· ≫ _) hηz.symm

end InfinityCat

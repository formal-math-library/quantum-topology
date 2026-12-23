import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeRankOne
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.GeneratedEquivalence
import Canon.Lemmas.FurtherTheory.IntegralTransform.FinalArrows
import Canon.Lemmas.FurtherTheory.LinearFunctors.LinearSection
import Canon.Lemmas.FurtherTheory.LinearFunctors.ValueTransformation
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.EquivalentValues
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullModule
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.TransportedFunctors

/-!
# Linear functors out of a part of the unit module

A linear functor out of a monoidal infinity-category, as a module over itself, is determined by its
value at a unit.  This holds for linear functors out of a full monoidal part as well.

## Main results

* `FurtherTheorems.IntegralTransforms.isEquivalence_evalAt_of_isMonoidalUnit`
* `FurtherTheorems.IntegralTransforms.isMonoidalUnit_of_isFullInclusion`
* `FurtherTheorems.IntegralTransforms.isEquivalence_evalAt_of_isFullInclusion`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor
open FurtherTheory.IntegralTransform (isMonoidalFunctor_comp)

namespace FurtherTheorems.IntegralTransforms

variable {A A' C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1}
  {q : C ⟶ NDelta.{u} 1} {g : A ⟶ C} {i : A' ⟶ A}

/-- Any two units of a monoidal infinity-category are equivalent as objects of the module that it
is over itself. -/
theorem nonempty_iso_of_isMonoidalUnit (hp : IsDeltaMonoidal 1 p)
    {u₀ u₁ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (h₀ : IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₀))
    (h₁ : IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₁)) :
    Nonempty (hoObj u₀ ≅ hoObj u₁) := by
  have hS : IsEquivalence (fibreSource (IsMonoidalFunctor.id p).1 0 :
      (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⟶ deltaUnderlying 1 p) :=
    FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp hp (IsMonoidalFunctor.id p).1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := hS.2.1
  obtain ⟨e, he⟩ := FoundationalLemmas.MonoidalTensor.exists_isInvertibleEdge_of_isMonoidalUnit h₀ h₁
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  exact nonempty_iso_of_isEquivalence hS (@asIso _ _ _ _ _ this)

/-- The source of an object that is the value of an associated functor is a unit. -/
theorem isMonoidalUnit_of_isAssociatedFunctor (hp : IsDeltaMonoidal 1 p)
    {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1) :
    IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₀) := by
  have e : (fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₀ = U.app _ y := Subtype.ext hu
  exact e ▸ ⟨hp, U, y, Edge.id _, hU, isInvertibleEdge_id _⟩

/-- Evaluation of linear functors at any unit is an equivalence. -/
theorem isEquivalence_evalAt_of_isMonoidalUnit (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hg : IsMonoidalFunctor p q g)
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hu : IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₀)) :
    IsEquivalence (linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra q g) (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p (toAlgebra q g) : SSet.{u}) u₀) := by
  obtain ⟨U, y, u₁, hU, hu₁⟩ := hp.exists_unit_underlying
  have := (FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp hp
    (IsMonoidalFunctor.id p).1).1
  obtain ⟨j⟩ := nonempty_iso_of_isMonoidalUnit hp (isMonoidalUnit_of_isAssociatedFunctor hp hU hu₁)
    hu
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso j
  exact FurtherTheory.UnitValue.isEquivalence_comp_evalAt he
    (hg.isEquivalence_evalAt_unit hp hq hU hu₁)

/-- An object of a full monoidal part that is a unit in the whole is a unit. -/
theorem isMonoidalUnit_of_isFullInclusion (hi : IsFullInclusion i) (hp' : IsDeltaMonoidal 1 p')
    (hp : IsDeltaMonoidal 1 p) (hm : IsMonoidalFunctor p' p i)
    {x : (deltaUnderlying 1 p' : SSet.{u}) _⦋0⦌}
    (hx : IsMonoidalUnit p ((fibreMap i hm.1 (NDelta.corolla 1)).app _ x)) :
    IsMonoidalUnit p' x := by
  obtain ⟨a, ha⟩ := FurtherTheory.UnitValue.exists_unit hp'
  have := hp.isCoCartesianFibration.1
  have := hp'.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 p' : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨e, he⟩ := FoundationalLemmas.MonoidalTensor.exists_isInvertibleEdge_of_isMonoidalUnit
    (FurtherTheory.UnitValue.isMonoidalUnit_fibreMap hp hm ha) hx
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  obtain ⟨j⟩ := nonempty_iso_of_isFullInclusion (isFullInclusion_fibreMap hi hm.1 _)
    (@asIso _ _ _ _ _ this)
  obtain ⟨e', he'⟩ := exists_isInvertibleEdge_of_iso j
  exact FoundationalLemmas.MonoidalTensor.isMonoidalUnit_of_isInvertibleEdge ha he'

/-- A map of modules that keeps the edges of families keeps their sources. -/
theorem source_comp_of_arrow_comp {D D' E E' : SSet.{u}} {d : D ⟶ NDelta.{u} 1}
    {d' : D' ⟶ NDelta.{u} 1} {h : E ⟶ D} {h' : E' ⟶ D'} {j : D' ⟶ D}
    {S : leftModuleOfFunctor d' h' ⟶ leftModuleOfFunctor d h}
    (hS : S ≫ arrow d h = arrow d' h' ≫ (ihom (Δ[1] : SSet.{u})).map j) :
    S ≫ source d h = source d' h' ≫ j := by
  have h₀ := congrArg (· ≫ arrowEnd D 0) hS
  simp only [Category.assoc, map_arrowEnd] at h₀
  exact h₀

/-- A module over `A` and its restriction to a part `A'` of the scalars have the same objects. -/
theorem isEquivalence_fibreMap_restrictedScalars (hp : IsDeltaMonoidal 1 p)
    (hp' : IsDeltaMonoidal 1 p') (hq : IsDeltaMonoidal 1 q) (hm : IsMonoidalFunctor p' p i)
    (hg : IsMonoidalFunctor p q g)
    {b : leftModuleOfFunctor q (i ≫ g) ⟶ leftModuleOfFunctor q g}
    (hb : b ≫ toAlgebra q g ≫ p = toAlgebra q (i ≫ g) ≫ p')
    (hb' : b ≫ source q g = source q (i ≫ g)) :
    IsEquivalence (fibreMap b hb (NDelta.pt fun _ => ⦋0⦌)) := by
  have hgp : g ≫ q = p := hg.1
  have hig : (i ≫ g) ≫ q = p' := (isMonoidalFunctor_comp hm hg).1
  have h := FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp hq hgp
  have h' := FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp' hq hig
  have e : fibreMap b hb (NDelta.pt fun _ => ⦋0⦌) ≫ FurtherTheory.ModuleAlong.fibreSource hgp 0 =
      FurtherTheory.ModuleAlong.fibreSource hig 0 := by
    have hι : fibreMap b hb (NDelta.pt fun _ => ⦋0⦌) ≫ (fibre _ _).ι = (fibre _ _).ι ≫ b :=
      Subcomplex.lift_ι _ _
    rw [← cancel_mono (fibre q (NDelta.pt fun _ : Fin 1 => ⦋0 + 1⦌)).ι, Category.assoc,
      FurtherTheory.ModuleAlong.fibreSource_ι, FurtherTheory.ModuleAlong.fibreSource_ι,
      reassoc_of% hι, hb']
  have := h'.1
  exact h.of_comp_right (e ▸ h')

/-- The units of the module that a monoidal infinity-category is over itself lie in the module of a
full monoidal part. -/
theorem exists_app_eq_of_isMonoidalUnit (hp : IsDeltaMonoidal 1 p) (hp' : IsDeltaMonoidal 1 p')
    (hm : IsMonoidalFunctor p' p i)
    {S₀ : leftModuleOfFunctor p' (𝟙 A') ⟶ leftModuleOfFunctor p (𝟙 A)}
    (h₁ : S₀ ≫ toAlgebra p (𝟙 A) = toAlgebra p' (𝟙 A') ≫ i)
    (h₂ : S₀ ≫ arrow p (𝟙 A) = arrow p' (𝟙 A') ≫ (ihom (Δ[1] : SSet.{u})).map i)
    (hP₀ : IsPushforwardClosed (toAlgebra p (𝟙 A) ≫ p) (Set.range (S₀.app (op ⦋0⦌))))
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hu₀ : IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₀)) :
    ∃ m, S₀.app _ m = u₀.1 := by
  obtain ⟨a, ha⟩ := FurtherTheory.UnitValue.exists_unit hp'
  have hSp : S₀ ≫ toAlgebra p (𝟙 A) ≫ p = toAlgebra p' (𝟙 A') ≫ p' := by
    rw [reassoc_of% h₁, hm.1]
  have hs : S₀ ≫ source p (𝟙 A) = source p' (𝟙 A') ≫ i := source_comp_of_arrow_comp h₂
  have ha' : IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _
      ((fibreMap S₀ hSp (NDelta.pt fun _ => ⦋0⦌)).app _ a)) := by
    refine (congrArg (IsMonoidalUnit p) (Subtype.ext ?_)).mpr
      (FurtherTheory.UnitValue.isMonoidalUnit_fibreMap hp hm ha)
    exact congrArg (fun φ => φ.app _ a.1) hs
  obtain ⟨j⟩ := nonempty_iso_of_isMonoidalUnit hp ha' hu₀
  have hM := ((IsMonoidalFunctor.id p).isLeftTensored_module hp hp).isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hM.1
  have := quasicategory_of_innerFibration (toAlgebra p (𝟙 A) ≫ p)
  exact mem_of_isPushforwardClosed hM.1 hP₀ ((hoFunctor.map (fibre _ _).ι).toFunctor.mapIso j)
    ⟨_, rfl⟩

/-- **Linear functors out of a full monoidal part** are determined by the value at a unit. -/
theorem isEquivalence_evalAt_of_isFullInclusion (hi : IsFullInclusion i) (hp : IsDeltaMonoidal 1 p)
    (hp' : IsDeltaMonoidal 1 p') (hq : IsDeltaMonoidal 1 q) (hm : IsMonoidalFunctor p' p i)
    (hg : IsMonoidalFunctor p q g)
    {S₀ : leftModuleOfFunctor p' (𝟙 A') ⟶ leftModuleOfFunctor p (𝟙 A)}
    (h₁ : S₀ ≫ toAlgebra p (𝟙 A) = toAlgebra p' (𝟙 A') ≫ i)
    (h₂ : S₀ ≫ arrow p (𝟙 A) = arrow p' (𝟙 A') ≫ (ihom (Δ[1] : SSet.{u})).map i)
    {P₀ : Set ((leftModuleOfFunctor p (𝟙 A)) _⦋0⦌)} (hP₀ : ∀ m, m ∈ P₀ ↔ ∃ m', S₀.app _ m' = m)
    {u₁ : (tensoredUnderlying p ((InfinityCat.fullSubcomplex _ P₀).ι ≫ toAlgebra p (𝟙 A)) :
      SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌} (hu : u₁.1.1 = u₀.1)
    (hu₀ : IsMonoidalUnit p ((fibreSource (IsMonoidalFunctor.id p).1 0).app _ u₀)) :
    IsEquivalence (linearFunctorsUnderlying p ((InfinityCat.fullSubcomplex _ P₀).ι ≫
        toAlgebra p (𝟙 A)) (toAlgebra q g) (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p (toAlgebra q g) : SSet.{u}) u₁) := by
  obtain ⟨hS, -⟩ := isFullInclusion_module hi hi hm ((Category.id_comp i).trans
    (Category.comp_id i).symm) h₁ h₂
  obtain ⟨θ, hθ⟩ := exists_iso_fullSubcomplex hS hP₀
  have hid : IsFullInclusion (𝟙 C) := ⟨inferInstance, fun f _ => ⟨f, Category.comp_id f⟩⟩
  obtain ⟨b, hb₁, hb₂⟩ := FurtherTheory.exists_moduleMap (F := i ≫ g) (F' := g) (φ := i)
    (IsMonoidalFunctor.id q) (Category.comp_id _)
  obtain ⟨hb, -⟩ := isFullInclusion_module hi hid (IsMonoidalFunctor.id q) (Category.comp_id _)
    hb₁ hb₂
  have hb₃ : b ≫ source q g = source q (i ≫ g) :=
    (source_comp_of_arrow_comp hb₂).trans (Category.comp_id _)
  replace hb₂ : b ≫ arrow q g = arrow q (i ≫ g) := hb₂.trans (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id])
  have hig := isMonoidalFunctor_comp hm hg
  have hbc : ∀ e, IsCoCartesianEdge (toAlgebra q (i ≫ g) ≫ p') e →
      IsCoCartesianEdge (toAlgebra q g ≫ p) (b.app _ e) := fun e he => by
    obtain ⟨he₁, he₂⟩ := (hig.isCoCartesianEdge_module_iff hp'.isCoCartesianFibration
      hq.isCoCartesianFibration e).1 he
    refine (hg.isCoCartesianEdge_module_iff hp.isCoCartesianFibration
      hq.isCoCartesianFibration _).2 ⟨?_, ?_⟩
    · exact (congrArg (fun φ => IsCoCartesianEdge p (φ.app _ e)) hb₁).mpr (hm.2 _ he₁)
    · exact (congrArg (fun φ => IsCoCartesianEdge q (φ.app _ e)) hb₃).mpr he₂
  have hθk : θ.hom ≫ (InfinityCat.fullSubcomplex _ P₀).ι ≫ toAlgebra p (𝟙 A) =
      toAlgebra p' (𝟙 A') ≫ i := by
    rw [reassoc_of% hθ, h₁]
  have := hi.mono
  obtain ⟨J, hJ, hJι⟩ := exists_transportedFunctors hm.1 hb hb₁ hbc hθk fun _ => True
  have := isIso_transportedFunctors hm.1 hb (FurtherTheory.isPullback_moduleMap rfl hb₁ hb₂) hθk hJ
    hJι
  have hS₀ : S₀ ≫ source p (𝟙 A) = source p' (𝟙 A') ≫ i := source_comp_of_arrow_comp h₂
  have hSp : S₀ ≫ toAlgebra p (𝟙 A) ≫ p = toAlgebra p' (𝟙 A') ≫ p' := by
    rw [reassoc_of% h₁, hm.1]
  have hinv : S₀.app _ (θ.inv.app _ u₁.1) = u₀.1 := by
    rw [← hu, ← hθ, NatTrans.comp_app_apply, Iso.inv_hom_id_app_apply]
    rfl
  let u₂ : (tensoredUnderlying p' (toAlgebra p' (𝟙 A')) : SSet.{u}) _⦋0⦌ :=
    ⟨θ.inv.app _ u₁.1, (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _
      (θ.inv.app _ u₁.1)) hSp).symm.trans ((congrArg ((toAlgebra p (𝟙 A) ≫ p).app _) hinv).trans
        ((vertex_mem_fibre_iff _ _ _).1 u₀.2)))⟩
  have hu₂ : IsMonoidalUnit p' ((fibreSource (IsMonoidalFunctor.id p').1 0).app _ u₂) := by
    refine isMonoidalUnit_of_isFullInclusion hi hp' hp hm ?_
    refine (congrArg (IsMonoidalUnit p) (Subtype.ext ?_)).mpr hu₀
    exact (congrArg (fun φ => φ.app _ u₂.1) hS₀).symm.trans (congrArg ((source p (𝟙 A)).app _) hinv)
  have hbp : b ≫ toAlgebra q g ≫ p = toAlgebra q (i ≫ g) ≫ p' := by
    rw [reassoc_of% hb₁, hm.1]
  have e : J ≫ linearFunctorsUnderlying p ((InfinityCat.fullSubcomplex _ P₀).ι ≫
        toAlgebra p (𝟙 A)) (toAlgebra q g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p (toAlgebra q g) : SSet.{u}) u₁ =
      (linearFunctorsUnderlying p' (toAlgebra p' (𝟙 A')) (toAlgebra q (i ≫ g)) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p' (toAlgebra q (i ≫ g)) : SSet.{u}) u₂) ≫
          fibreMap b hbp _ := by
    have hι : fibreMap b hbp (NDelta.pt fun _ => ⦋0⦌) ≫ (tensoredUnderlying p _).ι =
        (tensoredUnderlying p' _).ι ≫ b := Subcomplex.lift_ι _ _
    rw [← cancel_mono (tensoredUnderlying p (toAlgebra q g)).ι]
    have h₃ := linearFunctorsUnderlying_evalAt_ι (p := p) (s := toAlgebra q g)
      (P := fun _ => True) u₁
    have h₄ := linearFunctorsUnderlying_evalAt_ι (p := p') (s := toAlgebra q (i ≫ g))
      (P := fun _ => True) u₂
    rw [Category.assoc, h₃, reassoc_of% hJι, SSet.pre_app_comp_evalAt,
      SSet.NerveCube.ihom_map_evalAt, Category.assoc, hι, Category.assoc,
      reassoc_of% h₄]
  have h := (isEquivalence_evalAt_of_isMonoidalUnit hp' hq hig hu₂).comp
    (isEquivalence_fibreMap_restrictedScalars hp hp' hq hm hg hbp hb₃)
  have := h.1
  exact (isEquivalence_of_isIso J).of_comp_left (e ▸ h)

end FurtherTheorems.IntegralTransforms

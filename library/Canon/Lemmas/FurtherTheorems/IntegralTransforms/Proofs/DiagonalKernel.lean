import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Enveloping
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.UnitTensor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.LinearFunctors
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect

/-!
# The sheaf of the diagonal and the identity functor

Among the colimit-preserving linear endofunctors of the sheaves on a perfect stack `X`, the identity
is the integral transform of the structure sheaf of the diagonal.  So the identity is a compact
object of these functors as soon as that sheaf is compact, as it is for a smooth stack.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_isCardinalCompact_id`: if some equivalence is compact
  among the linear functors, so is the identity of its source.
* `FurtherTheorems.IntegralTransforms.isEquivalence_underlying_unit`: the transform of a unit object,
  for monoidal functors that are equivalences, is an equivalence.
* `FurtherTheorems.IntegralTransforms.exists_isCardinalCompact_id_qc`: the identity functor of the
  sheaves on a perfect stack is compact if the sheaf of the diagonal is.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel
open FurtherTheory.IntegralTransform (underlyingFunctor underlyingFunctor_ι
  areNaturallyEquivalent_formula)

namespace FurtherTheorems.IntegralTransforms

section Identity

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : N ⟶ A}

/-- If a colimit-preserving linear functor is an equivalence and a compact object of the
infinity-category of such functors, then the identity of its source is compact. -/
theorem exists_isCardinalCompact_id (hr : IsLeftTensored p r) (hs : IsLeftTensored p s)
    {κ : Cardinal.{w}} {v : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌}
    (hv : SSet.IsCardinalCompact.{w} κ v) {F : M ⟶ N} (hF : IsLinearFunctor p r s F)
    (hvF : v.1 = homVertexEquiv M N F) (he : InfinityCat.IsEquivalence hF.underlying) :
    ∃ i : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) _⦋0⦌,
      i.1 = homVertexEquiv M M (𝟙 M) ∧ SSet.IsCardinalCompact.{w} κ i := by
  have hid := isLinearFunctor_id p r
  have hr₀ := he.1
  have hs₀ := he.2.1
  have hFc := he.preservesSmallColimits.{w}
  have hidc : SSet.PreservesSmallColimits.{w} hid.underlying := by
    have e : hid.underlying = 𝟙 _ := (cancel_mono (tensoredUnderlying p r).ι).1 rfl
    rw [e]
    exact (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits
  let i : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv M M (𝟙 M), (vertex_mem_linearFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply]), (vertex_mem_fullSubcomplex_iff _).2 (by
        change ∃ h : IsLinearFunctor p r r ((homVertexEquiv M M).symm _), _
        rw [Equiv.symm_apply_apply]
        exact ⟨hid, hidc⟩)⟩
  have e : (cocontinuousPostcomposition (r := r) hF hFc).app _ i = v := by
    refine Subtype.ext ((homVertexEquiv M N).symm.injective ?_)
    refine (homVertexEquiv_symm_ihom_map F i.1).trans ?_
    change (homVertexEquiv M M).symm (homVertexEquiv M M (𝟙 M)) ≫ F = _
    rw [hvF, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.id_comp]
  refine ⟨i, rfl, ?_⟩
  rw [← (hF.isEquivalence_cocontinuousPostcomposition hr hs he hr.isCoCartesianFibration
    hFc).isCardinalCompact_iff, e]
  exact hv

/-- Naturally equivalent functors have compact values together. -/
theorem isCardinalCompact_of_areNaturallyEquivalent [Quasicategory N] {F G : M ⟶ N}
    (h : AreNaturallyEquivalent F G) {κ : Cardinal.{w}} {x : M _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} κ (F.app _ x)) :
    SSet.IsCardinalCompact.{w} κ (G.app _ x) := by
  obtain ⟨e, he⟩ := h.exists_edge x
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  exact isCardinalCompact_of_retract
    (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm.retract hx

end Identity

section Unit

attribute [local instance] TwoCells.homCategoryQCat

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}
  {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} p
    (leftModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)}
  {U : (fibre qE (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 qE : SSet.{u})}

/-- The transform of a unit object, for monoidal functors that are equivalences on underlying
infinity-categories, is an equivalence. -/
theorem isEquivalence_underlying_unit (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (hBe : InfinityCat.IsEquivalence (fibreMap hB hΦ.2.2.1.1 (NDelta.corolla 1)))
    (hCe : InfinityCat.IsEquivalence (fibreMap hC h (NDelta.corolla 1)))
    (hU : IsAssociatedFunctor qE (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (y : (fibre qE (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌)
    {F : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qC g}
    (hF : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) F)
    (hΦF : (Φ.app _ (U.app _ y)).1 = homVertexEquiv _ _ F) :
    InfinityCat.IsEquivalence hF.underlying := by
  obtain ⟨T, hT⟩ := hqE.exists_isMonoidalProduct
  have hC₀ := hCe.1
  have hE₀ := hCe.2.1
  have exists_source : ∀ {D : SSet.{u}} {q : D ⟶ NDelta.{u} 1} {c : A ⟶ D}, IsDeltaMonoidal 1 q →
      c ≫ q = p → ∃ S : (tensoredUnderlying p (toAlgebra q c) : SSet.{u}) ⟶ deltaUnderlying 1 q,
        InfinityCat.IsEquivalence S ∧
          S ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying p _).ι ≫ source q c := fun hq hc =>
    ⟨_, FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp hq hc,
      FurtherTheory.ModuleAlong.fibreSource_ι hc 0⟩
  obtain ⟨SB, hSB, hSBι⟩ := exists_source hqB hΦ.1.1
  obtain ⟨SC, hSC, hSCι⟩ := exists_source hqC hΦ.2.1.1
  obtain ⟨R, ⟨adj⟩, -, ⟨i⟩, -⟩ := exists_adjoints_of_isEquivalence
    (C := ⟨_, hC₀⟩) (D := ⟨_, hE₀⟩) (Φ := ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1)))
    hCe
  obtain ⟨adj'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj⟩
  have hR : InfinityCat.IsEquivalence R.hom := hCe.of_comp_left
    ((isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
      (@areNaturallyEquivalent_of_isIso _ _ _ _ i.hom ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩))
  have key := areNaturallyEquivalent_formula hΦ hT hSBι hSCι adj'
  have hG := hSB.comp hBe
  generalize SB ≫ fibreMap hB hΦ.2.2.1.1 (NDelta.corolla 1) = G at key hG
  -- the transform at the unit, on underlying infinity-categories
  let u₀ := U.app _ y
  have e₁ : hF.underlying = lift (𝟙 _) (SSet.const u₀) ≫ underlyingFunctor Φ := by
    have e₀ : lift (𝟙 (leftModuleOfFunctor qB f)) (SSet.const u₀) ≫
        MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) = F := by
      rw [← homVertexEquiv_symm_family]
      exact (congrArg (homVertexEquiv _ _).symm hΦF).trans (Equiv.symm_apply_apply _ _)
    have e₃ : lift (tensoredUnderlying p (toAlgebra qB f)).ι (SSet.const u₀) =
        (tensoredUnderlying p (toAlgebra qB f)).ι ≫ lift (𝟙 _) (SSet.const u₀) := by
      rw [comp_lift, Category.comp_id, comp_const]
    rw [← cancel_mono (tensoredUnderlying p (toAlgebra qC g)).ι, Category.assoc,
      underlyingFunctor_ι, lift_whiskerRight_assoc, Category.id_comp, e₃, Category.assoc, e₀,
      IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  have e₂ : AreNaturallyEquivalent (lift (𝟙 _) (SSet.const u₀) ≫ T) (𝟙 _) := by
    have := AreEquivalentMaps.areNaturallyEquivalent
      (hT.areEquivalentMaps_unit_right hU (SSet.const y))
    rwa [SSet.const_comp] at this
  have key' := key.comp_left (lift (𝟙 _) (SSet.const u₀))
  rw [← Category.assoc, ← e₁, lift_whiskerRight_assoc, Category.id_comp] at key'
  refine hSC.of_comp_right (((hG.comp hR).of_areNaturallyEquivalent ?_).of_areNaturallyEquivalent
    key'.symm)
  refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp ((e₂.comp_left G).comp_right R.hom).symm
  · rw [Category.comp_id]
  · rw [← Category.assoc, comp_lift, Category.comp_id, comp_const, Category.assoc]

end Unit

variable {k : Type u} [CommRing k] {X : Prestack k}

/-- The diagonal followed by the map to the path replacement takes constant paths. -/
theorem diagonalOverGround_toPathReplacement (X : Prestack k) :
    diagonalOverGround X ≫ fibreProduct.toPathReplacement (toPoint X) (toPoint X) =
      pathReplacement.incl (toPoint X) := by
  rw [show pathReplacement.incl (toPoint X) = fibreProduct.lift (toPoint X) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl,
    show diagonalOverGround X = fibreProduct.lift (𝟙 X) (𝟙 X) rfl from rfl]
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
      fibreProduct.lift_fst, Category.id_comp]
  · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
      fibreProduct.lift_snd]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc]
    rw [fibreProduct.toPathReplacement_path, fibreProduct.lift_path, fibreProduct.lift_path]
    rfl

/-- **The identity functor is compact.**  If the pushforward of the structure sheaf of a perfect
stack `X` along the diagonal is a compact sheaf on `X ×_k X`, then the identity is a compact object
of the colimit-preserving linear endofunctors of the sheaves on `X`. -/
theorem exists_isCardinalCompact_id_qc (hX : IsDerivedStack X.obj ∧ IsPerfectQC X)
    {G : (deltaUnderlying 1 (associativeMonoidal (qcProj X)) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal
        (qcProj (fibreProduct (toPoint X) (toPoint X)))) : SSet.{u + 1})}
    (hG : IsPushforward (diagonalOverGround X) G)
    {U : (fibre (associativeMonoidal (qcProj X)) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj X)) : SSet.{u + 1})}
    (hU : IsAssociatedFunctor (associativeMonoidal (qcProj X))
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (y : (fibre (associativeMonoidal (qcProj X)) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) _⦋0⦌)
    (hc : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (G.app _ (U.app _ y))) :
    ∃ i : (linearQC (toPoint X) (toPoint X) : SSet.{u + 1}) _⦋0⦌,
      i.1 = homVertexEquiv _ _ (𝟙 _) ∧ SSet.IsCardinalCompact.{u} Cardinal.aleph0 i := by
  have hpt : IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
    ⟨point.isDerivedStack k, FurtherTheory.isPerfectQC_point k⟩
  obtain ⟨⟨-, hincl⟩, ⟨Φ, hΦ⟩, hall⟩ := qc_fibreProduct_linearFunctors_proved hX hpt hX (toPoint X)
    (toPoint X)
  have hΦe := (hall Φ hΦ).1
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hP := isPerfectQC_pathReplacement_of_perfect hX.2 hpt.2 (toPoint X)
  have hW := isPerfectQC_fibreProduct hX.2 hpt.2 hX.2 (toPoint X) (toPoint X)
  let hδ := fun V : Prestack k => FurtherTheory.isDeltaMonoidal_qc V
  let hm := fun {V W : Prestack k} (e : V ⟶ W) => isMonoidalFunctor_qcMonoidalPullback hq e
  let hcc := fun {V W : Prestack k} (e : V ⟶ W) =>
    preservesSmallColimits_qcMonoidalPullback_of_commRing e
  let hp := fun {V : Prestack k} (hV : IsPerfectQC V) =>
    isPresentablySymmetricMonoidal_qc hq hmod hV.compact.1
  have := fun V : Prestack k => FurtherTheory.quasicategory_qc V
  obtain ⟨G₁, ⟨adj₁⟩, hG₁⟩ := exists_rightAdjoint_kernelPullback
    (fibreProduct.toPathReplacement (toPoint X) (toPoint X)) hW hP
  obtain ⟨G', ⟨adj⟩, hG'⟩ := exists_rightAdjoint_kernelPullback (diagonalOverGround X) hX.2 hW
  obtain ⟨Ψ, hΨ, hGΨ⟩ := exists_isIntegralTransform_pushforward
    (A := qcMonoidal hq (point k)) (C := qcMonoidal hq (pathReplacement (toPoint X)))
    (D := qcMonoidal hq (fibreProduct (toPoint X) (toPoint X))) (E := qcMonoidal hq X)
    hpt.2.compact.1 (fun x hx => (hpt.2.compact.2 x).1 hx) hW.compact.1
    (fun x hx => (hW.compact.2 x).1 hx)
    (hp hP) (hp hW) (hp hX.2) (hδ X) (hm _) (hm _) (hm _) (hm _) (hm _) (hcc _) (hcc _) (hcc _)
    adj₁ hG₁ adj hG' hΦ
    ((hm (fibreProduct.toPathReplacement (toPoint X) (toPoint X))).comp_proj
      (hm (diagonalOverGround X)))
  -- the transform of the structure sheaf of `X` is an equivalence
  have key : ∀ {V : Prestack k} {c : associativeMonoidalTotal (qcProj V) ⟶
      associativeMonoidalTotal (qcProj X)} (h : c ≫ associativeMonoidal (qcProj X) =
      associativeMonoidal (qcProj V)) (e : X ⟶ V), c = qcMonoidalPullback e →
      InfinityCat.IsEquivalence (kernelPullback e) →
      InfinityCat.IsEquivalence (fibreMap c h (NDelta.corolla 1)) := by
    rintro V _ h e rfl he
    exact he
  have hid : kernelPullback (𝟙 X) = 𝟙 _ := by
    rw [← cancel_mono (deltaUnderlying 1 (associativeMonoidal (qcProj X))).ι, kernelPullback,
      fibreMap, Subcomplex.lift_ι, qcMonoidalPullback_self, Category.comp_id, Category.id_comp]
  let v := Ψ.app _ (U.app _ y)
  have hF := (vertex_mem_linearFunctors_iff _).1 v.2.1
  have he := isEquivalence_underlying_unit (hδ (point k)) (hδ X) (hδ _) (hδ X) hΨ
    (key _ (𝟙 X) (by rw [← qcMonoidalPullback_comp, diagonalOverGround_fst])
      (by rw [hid]; exact isEquivalence_of_isIso _))
    (key _ (pathReplacement.incl (toPoint X))
      (by rw [← qcMonoidalPullback_comp, diagonalOverGround_toPathReplacement])
      (isEquivalence_fibreMap_qcMonoidalPullback hq _ hincl)) hU y hF
    (Equiv.apply_symm_apply _ _).symm
  -- it is the transform of the structure sheaf of the diagonal
  obtain ⟨_, _, ⟨adj'⟩⟩ := hG
  have : Quasicategory (linearQC (toPoint X) (pathReplacement.proj (toPoint X)) : SSet.{u + 1}) :=
    hΦe.2.1
  have hv : SSet.IsCardinalCompact.{u} Cardinal.aleph0 v :=
    isCardinalCompact_of_areNaturallyEquivalent
      (N := (linearQC (toPoint X) (pathReplacement.proj (toPoint X)) : SSet.{u + 1})) hGΨ
      ((hΦe.isCardinalCompact_iff _ _).2 (isCardinalCompact_of_areNaturallyEquivalent
        (adj'.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _)) hc))
  exact exists_isCardinalCompact_id
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor (hδ _) (hδ _) (hm _))
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor (hδ _) (hδ _) (hm _)) hv hF
    (Equiv.apply_symm_apply _ _).symm he

end FurtherTheorems.IntegralTransforms

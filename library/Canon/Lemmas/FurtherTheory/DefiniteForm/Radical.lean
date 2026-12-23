/-
The intersection form of a compact four-manifold is nondegenerate on the image of the relative
classes.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherTheory.DefiniteForm.Forget
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Radical

/-!
# The radical of the intersection form

Let `φ` be a relative cocycle of a compact oriented four-manifold `X` whose cup products with all
relative cocycles vanish on the fundamental class.  Then `φ` is the coboundary of a cochain of `X`.
Indeed `φ`, pulled back to the double of `X` by the fold, pairs to zero with every class of the
double: the two halves differ by the pairing of `φ` with a relative class.  So it vanishes by
Poincaré duality, and `X` is a retract of its double.

## Main results

* `FurtherTheory.relativeToAbsolute_mk_eq_zero_of_forall_cup`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherTheory

/-- **No radical**, for a filling. -/
theorem relativeToAbsolute_mk_eq_zero_of_bordism {L : BordismB.ClosedOrientedManifold 3}
    (Z : BordismB (BordismB.ClosedOrientedManifold.empty 3) L)
    {z : singularChain Z.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle Z.orientation z)
    (φ : relativeCocycles ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2)
    (h : ∀ ψ : relativeCocycles ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1) z = 0) :
    relativeToAbsolute ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2 (Submodule.Quotient.mk φ) =
      0 := by
  let D := BordismB.glue Z Z.reverse
  have hG : BordismB.IsGluing Z Z.reverse D _ _ := BordismB.isGluing_glue Z Z.reverse
  let f₁ : C(Z.carrier, D.carrier) := ⟨_, hG.continuous_left⟩
  let f₂ : C(Z.carrier, D.carrier) := ⟨BordismB.glueInr Z Z.reverse, hG.continuous_right⟩
  let r : C(D.carrier, Z.carrier) :=
    ⟨GluedSpace.desc (id : Z.carrier → Z.carrier) (id : Z.reverse.carrier → Z.carrier)
      (fun _ => rfl), GluedSpace.continuous_desc _ continuous_id continuous_id⟩
  have hr₁ : r.comp f₁ = ContinuousMap.id Z.carrier := ContinuousMap.ext fun _ => rfl
  have hr₂ : r.comp f₂ = ContinuousMap.id Z.carrier := ContinuousMap.ext fun _ => rfl
  have hb : (𝓡∂ 4).boundary Z.carrier = range Z.outEnd := by
    rw [boundary_eq_range_ends, range_eq_empty Z.inEnd, empty_union]
  have hf : ∀ x ∈ (𝓡∂ 4).boundary Z.carrier, f₁ x = f₂ x := by
    rw [hb]
    rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun hG.comp_outEnd_eq_comp_inEnd y
  obtain ⟨w₁, w₂, hw₁, hw₂, hD⟩ := exists_isFundamentalCycle_pieces hG
  have hbD : (𝓡∂ 4).boundary D.carrier = ∅ := by
    rw [boundary_eq_range_ends, range_eq_empty D.inEnd, range_eq_empty D.outEnd, empty_union]
  have hint : ∀ x : D.carrier, (𝓡∂ 4).IsInteriorPoint x := fun x =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hbD.le h
  have hO : IsOrientation fun (c : singularChain D.carrier 4) x =>
      Manifold.IsLocalCycleAt D.orientation c x :=
    Manifold.isOrientation_isLocalCycleAt D.orientation finrank_euclideanSpace_fin (by norm_num)
      hint
  have hpull : ∀ {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V))
      {θ : singularCochain V ℚ 2}, θ ∈ singularCocyclesB ℚ V ℚ 2 →
        singularCochainMap ℚ ℚ 2 f θ ∈ singularCocyclesB ℚ U ℚ 2 := fun f θ hθ =>
    mem_singularCocycles_iff.2 (by
      rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hθ, map_zero])
  have hφr := hpull r φ.2.2
  have key : cocycleClass hφr = 0 := by
    refine Oriented.eq_zero_of_selfPairing hO (by norm_num) (k := 2) rfl fun y => ?_
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
    refine (Oriented.selfPairing_mk_eq hO rfl hφr hψ isCompact_univ ?_
      ⟨?_, fun x _ => hD.2.2 x (hint x)⟩).trans ?_
    · rw [compl_univ]
      exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
    · rw [compl_univ, ← hbD]
      exact hD.2.1
    rw [← cochainCup_eq_cochainCupAux, map_add]
    let v (f : C(Z.carrier, D.carrier)) (w : singularChain Z.carrier (2 + 2)) : ℚ :=
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 (singularCochainMap ℚ ℚ 2 f ψ)) w
    have hval : ∀ f : C(Z.carrier, D.carrier), r.comp f = ContinuousMap.id Z.carrier → ∀ w,
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
          (singularCochainMap ℚ ℚ 2 r φ.1) ψ) (singularChainPush (2 + 2) f w) = v f w :=
      fun f hf w => by
        rw [← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCup,
          ← LinearMap.comp_apply (singularCochainMap ℚ ℚ 2 f), ← singularCochainMap_comp, hf,
          singularCochainMap_id, LinearMap.id_apply]
    refine (congrArg₂ (· + ·) (hval f₁ hr₁ w₁) (hval f₂ hr₂ w₂)).trans ?_
    -- the two halves differ by the pairing with a relative class
    have hrel : ∀ f : C(Z.carrier, D.carrier),
        cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 (singularCochainMap ℚ ℚ 2 f ψ) ∈
          relativeCocycles ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) (2 + 2) := fun f =>
      ⟨cochainCup_mem_relativeCochains_left _ 2 φ.2.1 _,
        cochainCup_mem_singularCocycles _ φ.2.2 (hpull f hψ)⟩
    have hw₂' : Manifold.IsFundamentalCycle (-Z.reverse.orientation) (-w₂) := hw₂.neg_orientation
    rw [show -Z.reverse.orientation = Z.orientation from
      Manifold.Orientation.neg_neg Z.orientation] at hw₂'
    have e₁ : v f₁ w₁ = v f₁ z := hw₁.linearCombination_eq_of_boundary hz ⟨_, hrel f₁⟩
    have e₂ : -v f₂ w₂ = v f₂ z :=
      (map_neg _ _).symm.trans (hw₂'.linearCombination_eq_of_boundary hz ⟨_, hrel f₂⟩)
    have hdiff : singularCochainMap ℚ ℚ 2 f₁ ψ - singularCochainMap ℚ ℚ 2 f₂ ψ ∈
        relativeCocycles ℚ Z.carrier ℚ ((𝓡∂ 4).boundary Z.carrier) 2 := by
      refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
        Submodule.sub_mem _ (hpull f₁ hψ) (hpull f₂ hψ)⟩
      rw [Pi.sub_apply, singularCochainMap_apply, singularCochainMap_apply, sub_eq_zero]
      exact congrArg ψ (SingularSimplex.ext_toMap fun t => hf _ (hσ t))
    have h₀ : v f₁ z - v f₂ z = 0 := by
      rw [← h ⟨_, hdiff⟩, map_sub, linearCombination_sub_cochain]
    linear_combination e₁ - e₂ + h₀
  obtain ⟨η, hη⟩ := (cocycleClass_eq_zero_iff hφr).1 key
  refine (relativeToAbsolute_mk_eq_zero_iff ℚ ℚ _ 2 φ).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨singularCochainMap ℚ ℚ 1 f₁ η,
      mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, ?_⟩)
  rw [← singularCochainMap_singularCoboundary]
  refine (congrArg (singularCochainMap ℚ ℚ 2 f₁) hη).trans ?_
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hr₁, singularCochainMap_id,
    LinearMap.id_apply]

/-- **A compact oriented four-manifold is a filling of its boundary**: what holds for every bordism
from the empty manifold holds for it. -/
theorem forall_of_forall_bordism
    {P : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (3 + 1)) X]
      [IsManifold (𝓡∂ (3 + 1)) ∞ X], Manifold.Orientation (𝓡∂ (3 + 1)) X → Prop}
    (h : ∀ (L : BordismB.ClosedOrientedManifold 3)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) L), P W.carrier W.orientation)
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) X] [IsManifold (𝓡∂ (3 + 1)) ∞ X]
    (oX : Manifold.Orientation (𝓡∂ (3 + 1)) X) : P X oX := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ (3 + 1)).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace (3 + 1) X
  have hcs : Manifold.BoundaryStatement.ChartsRestrict (n := 3 + 1) cs :=
    Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (3 + 1) X
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ (3 + 1)).boundary X) :=
    Manifold.BoundaryChart.isManifold_boundary (3 + 1) X
  have : CompactSpace ((𝓡∂ (3 + 1)).boundary X) :=
    isCompact_iff_compactSpace.1
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (3 + 1)) (M := X) (n := ∞) (by simp)).isCompact
  obtain ⟨oN, hbd⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal hcs oX
  have hval : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3 + 1) (M := X) cs hcs
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hbd.exists_collar_reverses hval
  exact h _ (Manifold.bordismOfCollar hc hci hc0 Subtype.range_coe hrev)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **No radical.**  A relative cocycle of a compact oriented four-manifold whose cup products with
all relative cocycles vanish on the fundamental class is a coboundary of the manifold. -/
theorem relativeToAbsolute_mk_eq_zero_of_forall_cup {z : singularChain X (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oX z)
    (φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2)
    (h : ∀ ψ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1) z = 0) :
    relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk φ) = 0 :=
  forall_of_forall_bordism
    (P := fun X _ _ _ oX => ∀ (z : singularChain X (2 + 2)), Manifold.IsFundamentalCycle oX z →
      ∀ φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2,
        (∀ ψ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2,
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 ψ.1) z = 0) →
        relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2 (Submodule.Quotient.mk φ) = 0)
    (fun _ W _ hz φ h => relativeToAbsolute_mk_eq_zero_of_bordism W hz φ h) X oX z hz φ h

end FurtherTheory

end

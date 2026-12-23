/-
The algebra of the maps that cobordisms induce on twisted instanton homology.
-/
import Canon.TopologicalTheories.Excision.Cobordism

/-!
# Induced maps on twisted instanton homology

For cobordism data whose chain maps are known, the induced maps follow by algebra: the identity
gives the identity, composites give composites, chain homotopic maps agree, and data without
counted instantons give zero, as do maps that do not respect cycles and boundaries.

## Main results

* `GaugeAnalysis.Excision.inducedMap_eq_id`, `GaugeAnalysis.Excision.inducedMap_eq_comp`: functoriality.
* `GaugeAnalysis.Excision.inducedMap_eq_of_homotopy`: chain homotopic maps agree.
* `GaugeAnalysis.Excision.chainMap_eq_zero`: no counted instanton gives zero.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff
open CategoryTheory
open FarTopology.Excision

variable {L L' L'' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {φ'' : AddSubgroup (signClasses L''.Y)}
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {c : TwistedFloerData L'' φ''}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [IsManifold (𝓡 4) ∞ W] {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S w : Set W}
  {ψ : AddSubgroup (signClasses W)}

/-- A chain map sends cycles to cycles and boundaries to boundaries. -/
theorem le_comap_of_isChainMap {f : a.Chain →+ b.Chain} (h : CobordismData.IsChainMap f) :
    a.differential.ker ≤ b.differential.ker.comap f ∧
      a.differential.range ≤ b.differential.range.comap f := by
  have hd : ∀ x, f (a.differential x) = b.differential (f x) := fun x => DFunLike.congr_fun h.1 x
  refine ⟨fun x hx => ?_, fun _ ⟨y, hy⟩ => ⟨f y, hy ▸ (hd y).symm⟩⟩
  show b.differential (f x) = 0
  rw [← hd, AddMonoidHom.mem_ker.1 hx, map_zero]

/-- The value on the class of a cycle. -/
theorem inducedMap_apply {X : CobordismData a b left right S w ψ}
    (h : a.differential.ker ≤ b.differential.ker.comap X.chainMap ∧
      a.differential.range ≤ b.differential.range.comap X.chainMap) (z : a.differential.ker) :
    X.inducedMap.hom (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (⟨X.chainMap z, h.1 z.2⟩ : b.differential.ker) := by
  rw [show X.inducedMap = _ from dif_pos h]
  rfl

/-- Maps that do not respect the cycles and boundaries induce zero. -/
theorem inducedMap_eq_zero_of_not {X : CobordismData a b left right S w ψ}
    (h : ¬ (a.differential.ker ≤ b.differential.ker.comap X.chainMap ∧
      a.differential.range ≤ b.differential.range.comap X.chainMap)) : X.inducedMap = 0 :=
  dif_neg h

/-- The identity of the chains induces the identity. -/
theorem inducedMap_eq_id {right : ℝ × L.Y → W} {X : CobordismData a a left right S w ψ}
    (h : X.chainMap = AddMonoidHom.id _) :
    CobordismData.IsChainMap X.chainMap ∧ X.inducedMap = 𝟙 a.homology := by
  have hc : CobordismData.IsChainMap X.chainMap := by
    rw [h]
    exact ⟨AddMonoidHom.ext fun _ => rfl, fun _ _ hx => hx⟩
  refine ⟨hc, AddCommGrpCat.hom_ext
    (QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun z => ?_))⟩
  show X.inducedMap.hom (QuotientAddGroup.mk z) = QuotientAddGroup.mk z
  rw [inducedMap_apply (le_comap_of_isChainMap hc)]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun h z.1))

/-- A composite of chain maps induces the composite. -/
theorem inducedMap_eq_comp {W' W'' : Type} [TopologicalSpace W']
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W'] [T2Space W'] [IsManifold (𝓡 4) ∞ W']
    [TopologicalSpace W''] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W''] [T2Space W'']
    [IsManifold (𝓡 4) ∞ W''] {left' : ℝ × L'.Y → W'} {right' : ℝ × L''.Y → W'} {S' w' : Set W'}
    {ψ' : AddSubgroup (signClasses W')} {left'' : ℝ × L.Y → W''} {right'' : ℝ × L''.Y → W''}
    {S'' w'' : Set W''} {ψ'' : AddSubgroup (signClasses W'')}
    {X : CobordismData a b left right S w ψ} {X' : CobordismData b c left' right' S' w' ψ'}
    {X'' : CobordismData a c left'' right'' S'' w'' ψ''}
    (hX : CobordismData.IsChainMap X.chainMap) (hX' : CobordismData.IsChainMap X'.chainMap)
    (h : X''.chainMap = X'.chainMap.comp X.chainMap) :
    CobordismData.IsChainMap X''.chainMap ∧ X''.inducedMap = X.inducedMap ≫ X'.inducedMap := by
  have hc : CobordismData.IsChainMap X''.chainMap := by
    refine ⟨AddMonoidHom.ext fun x => ?_, fun i x hx => ?_⟩
    · have e1 := DFunLike.congr_fun hX.1 x
      have e2 := DFunLike.congr_fun hX'.1 (X.chainMap x)
      simp only [AddMonoidHom.comp_apply] at e1 e2 ⊢
      rw [h, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e1, e2]
    · rw [h, AddMonoidHom.comp_apply]
      exact hX'.2 i _ (hX.2 i x hx)
  refine ⟨hc, AddCommGrpCat.hom_ext
    (QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun z => ?_))⟩
  show X''.inducedMap.hom (QuotientAddGroup.mk z) =
    X'.inducedMap.hom (X.inducedMap.hom (QuotientAddGroup.mk z))
  rw [inducedMap_apply (le_comap_of_isChainMap hc), inducedMap_apply (le_comap_of_isChainMap hX),
    inducedMap_apply (le_comap_of_isChainMap hX')]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun h z.1))

/-- Chain homotopic chain maps induce one map. -/
theorem inducedMap_eq_of_homotopy {W' : Type} [TopologicalSpace W']
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W'] [T2Space W'] [IsManifold (𝓡 4) ∞ W']
    {left' : ℝ × L.Y → W'} {right' : ℝ × L'.Y → W'} {S' w' : Set W'}
    {ψ' : AddSubgroup (signClasses W')} {X : CobordismData a b left right S w ψ}
    {X' : CobordismData a b left' right' S' w' ψ'}
    (hX : CobordismData.IsChainMap X.chainMap) (hX' : CobordismData.IsChainMap X'.chainMap)
    (k : a.Chain →+ b.Chain)
    (h : X'.chainMap - X.chainMap = b.differential.comp k + k.comp a.differential) :
    X'.inducedMap = X.inducedMap := by
  refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun z => ?_))
  show X'.inducedMap.hom (QuotientAddGroup.mk z) = X.inducedMap.hom (QuotientAddGroup.mk z)
  rw [inducedMap_apply (le_comap_of_isChainMap hX), inducedMap_apply (le_comap_of_isChainMap hX')]
  refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
  have e := DFunLike.congr_fun h z.1
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.mem_ker.1 z.2, map_zero, add_zero] at e
  exact ⟨k z, by rw [← e]; exact sub_eq_neg_add _ _⟩

/-- Without counted instantons the chain map is zero and so is the induced map. -/
theorem chainMap_eq_zero {X : CobordismData a b left right S w ψ}
    (h : ∀ p O q σ, X.IsCounted p O q σ → ¬ IsUnit σ) : X.chainMap = 0 ∧ X.inducedMap = 0 := by
  have hv : ∀ p, countValue TwistedFloerData.SamePoint X.IsCounted p = 0 := fun p => by
    refine finsum_eq_zero_of_forall_eq_zero fun O => dif_neg ?_
    rintro ⟨v, ⟨q, σ, hN, hu, -⟩, -⟩
    exact h p O q σ hN hu
  have h0 : X.chainMap = 0 := by
    refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun p n => ?_)
    have e : X.chainMap (SignedQuotient.point _ p) = 0 := by
      rw [CobordismData.chainMap,
        countHom_point (fun p q ε _ _ => by rw [hv, hv, smul_zero]), hv]
    show X.chainMap (QuotientAddGroup.mk (Finsupp.single p n)) = 0
    rw [show Finsupp.single p n = n • Finsupp.single p 1 by simp, QuotientAddGroup.mk_zsmul]
    show X.chainMap (n • SignedQuotient.point _ p) = 0
    rw [map_zsmul, e, smul_zero]
  refine ⟨h0, ?_⟩
  have hle : a.differential.ker ≤ b.differential.ker.comap X.chainMap ∧
      a.differential.range ≤ b.differential.range.comap X.chainMap :=
    ⟨fun x _ => by simp [h0], fun x _ => by simp [h0]⟩
  refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun z => ?_))
  show X.inducedMap.hom (QuotientAddGroup.mk z) = 0
  rw [inducedMap_apply hle]
  exact (QuotientAddGroup.eq_zero_iff _).2 (by simp [AddSubgroup.mem_addSubgroupOf, h0])

end GaugeAnalysis.Excision

end

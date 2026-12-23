/-
The least generator of the cores from a family with the same discs.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.RelatedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.BumpHomology
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.ThirdFamily

/-!
# The least generator of the cores from a related family

Let the family `V` bound the same discs as the cores of a frame.  The product with the unit of the
two families is bijective on the hat homology.  So if the triangles from a set of generators of the
lower circles and `V` lead to the least generator of the cores only, and some cycle on this set is
no boundary, then the least generator is a cycle that is no boundary.

## Main result

* `FurtherProofs.ContactClass.hasCoreClass_of_related`: the least generator.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real ENNReal Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {c : Fin d → Circle}

/-- **The least generator is a cycle and no boundary**, and some triangle joins it to a generator
of the set `G` of the related family. -/
theorem hasCoreClass_of_related [Fact (1 ≤ (3 : ℝ≥0∞))] {V : Fin d → Circle → S}
    (h : IsThirdFamily F n V)
    {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core} (hn : 0 < n) (hadm : (h.triple hw).IsAdmissible)
    (he : AreEquivalentFamilies (F.bumpPoint n 1) V F.core)
    (hc : IsCrossingTuple (range ∘ F.lower) F.core c)
    {G : Set ((h.triple hw).Generator 0 1)} {p : S}
    (hp : p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hpV : p ∉ circleSet V)
    (hG : ∀ Δ : MultiAnalyticData (h.triple hw), p ∈ Δ.marked →
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
        (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun P => P ∈ O →
          ∃ a : (h.triple hw).Generator 0 1 →₀ ZMod 2, (a.support : Set _) ⊆ G ∧
            ((h.triple hw).pair 0 1 (by decide)).hatDifferential P a = 0 ∧
            a ∉ LinearMap.range (((h.triple hw).pair 0 1 (by decide)).hatDifferential P))
    (ht : ∀ x ∈ G, ∀ y ∈ torsionGenerators (h.triple hw) ⟨0, one_pos⟩ 1 2,
      ∀ (v : (h.triple hw).Generator 0 2) (ψ : (h.triple hw).TriClass x y v),
      IsTriangleIndex (range ∘ (h.triple hw).curve 0) (range ∘ (h.triple hw).curve 1)
        (range ∘ (h.triple hw).curve 2) ψ 0 →
      IsTriangleMultiplicity ((h.triple hw).w ⟨0, one_pos⟩) ψ 0 →
      (∀ q ∉ ⋃ a, familySet (h.triple hw).curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k) →
      v.1 = SymmetricProductSpace.mk fun j => F.core j (c j)) :
    HasCoreClass F c n ∧ ∃ x ∈ G, ∃ y ∈ torsionGenerators (h.triple hw) ⟨0, one_pos⟩ 1 2,
      Nonempty ((h.triple hw).TriClass x y ⟨_, mk_mem_torus_iff.2 hc, mk_mem_torus _ c⟩) := by
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let M := F.bumpTriple n hw
  let M' := h.triple hw
  have : CompactSpace S := F.isOfType.compactSpace
  have hw' := F.bumpPoint_notMem (n := n) (j := 0) hn
  -- common data
  obtain ⟨B, U, g, hB, hreg, hU, J, hJ⟩ := MultiDiagram.exists_common_data (S := S)
    (κ := Bool) (n := fun _ => 3) (fun a => bif a then M.curve else M'.curve)
    (fun a => by cases a; exacts [M'.isCurveFamily_curve, M.isCurveFamily_curve])
    (fun a => by cases a; exacts [M'.exists_preconnected_cover, M.exists_preconnected_cover])
    (W := {F.bumpPoint n 0, F.bumpPoint n 1, p}) (by simp) (disjoint_left.2 fun q hq hq' => by
      have hqV : q ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core ∧
          q ∉ circleSet V := by
        rcases hq with rfl | rfl | rfl
        exacts [⟨hw', h.notMem 0 two_pos⟩, ⟨hw, h.notMem 1 one_lt_two⟩, ⟨hp, hpV⟩]
      simp only [mem_union, not_or] at hqV
      obtain ⟨a, hq'⟩ := mem_iUnion.1 hq'
      obtain ⟨i, hq'⟩ := mem_iUnion.1 hq'
      cases a <;> fin_cases i
      exacts [hqV.1.1.1 hq', hqV.2 hq', hqV.1.2 hq', hqV.1.1.1 hq', hqV.1.1.2 hq', hqV.1.2 hq'])
  let Δ : MultiAnalyticData M := ⟨B, U, g, ⟨J, fun i j => hJ true i true j⟩, hreg true,
    fun _ => hB (.inr (.inl rfl)), hU true⟩
  let Δ' : MultiAnalyticData M' := ⟨B, U, g, ⟨J, fun i j => hJ false i false j⟩, hreg false,
    fun _ => hB (.inr (.inl rfl)), hU false⟩
  obtain ⟨O, hO, hxO⟩ := hG Δ' (hB (.inr (.inr rfl)))
  obtain ⟨P, hPO, hP, hP'⟩ := (Δ'.pairData 0 1 h01).exists_generic_near_complexStructure
    ((Δ'.pairData 0 1 h01).holdsForGenericPath_forall (ι := Fin 2) (P := ![
      Δ'.IsRegularPath 3 0 1 h01, _]) fun a => by
      fin_cases a
      exacts [Δ'.holdsForGenericPath_isRegularPath h23 h3 h01, hxO]) hO
  obtain ⟨a, haG, ha, ha'⟩ := hP' 1 hPO
  -- the triangles lead to the least generator only
  let v₀ : M'.Generator 0 2 := ⟨_, mk_mem_torus_iff.2 hc, mk_mem_torus _ c⟩
  have key : ∀ R, Δ'.IsRegularPath 3 0 2 h02 R →
      (M'.pair 0 2 h02).hatDifferential R (Finsupp.single v₀ 1) = 0 ∧
      Finsupp.single v₀ 1 ∉ LinearMap.range ((M'.pair 0 2 h02).hatDifferential R) ∧
      ∃ x ∈ G, ∃ y ∈ torsionGenerators M' ⟨0, one_pos⟩ 1 2, Nonempty (M'.TriClass x y v₀) :=
    fun R hR => single_notMem_range_of_support_subset
      (fun v => ∃ x ∈ G, ∃ y ∈ torsionGenerators M' ⟨0, one_pos⟩ 1 2, Nonempty (M'.TriClass x y v))
      (exists_cycle_of_related (D := M') (i := 0) (j := 1) (l := 2) (m := ⟨0, one_pos⟩) (Δ := Δ')
        (hil := h02) rfl hadm h12 he (hP' 0) hR ha ha' fun x hx y hy v ψ h0 hm hpos =>
          ⟨Subtype.ext (ht x (haG hx) y hy v ψ h0 hm hpos), x, haG hx, y, hy, ⟨ψ⟩⟩)
  obtain ⟨V', hV', hVd, hVP⟩ := Δ'.holdsForGenericPath_isRegularPath h23 h3 h02
  refine ⟨⟨hw, Δ, v₀, hB (Or.inl rfl), rfl, univ,
    Filter.univ_mem, V', hV', hVd, fun R hR _ =>
      have h' := key _ (hVP R hR)
      ⟨h'.1, h'.2.1⟩⟩, ?_⟩
  obtain ⟨R, -, -, hR⟩ := (Δ'.pairData 0 2 h02).exists_generic_near_complexStructure
    (Δ'.holdsForGenericPath_isRegularPath h23 h3 h02) Filter.univ_mem
  exact (key R hR).2.2

end FurtherProofs.ContactClass

end

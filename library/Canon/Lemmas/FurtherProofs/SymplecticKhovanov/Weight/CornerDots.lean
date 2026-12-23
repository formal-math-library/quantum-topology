/-
Dots on the discs over a corner of the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotConditions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedCharts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionIndex

/-!
# Dots over a corner

A condition on the points of the total space may move with the place in the pair of planes.  If near
the corners of the bigon it is a condition on the points of the manifold, at a regular value, then
it is cut out transversally at the discs over these corners.

## Main results

* `SeidelSmith.IsComparison.isRegularAt_corner`
-/

open Set Metric HeegaardFloer FloerAnalysis Function
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {x y : X × PlanePair}
  {v : C(closedBall (0 : ℂ) 1, X × PlanePair)}

/-- **Dots over a corner** of the bigon are cut out transversally, if near the corners the condition
is one on the points of the manifold, at a regular value. -/
theorem IsComparison.isRegularAt_corner [T2Space X]
    (hC : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
    (hj : IsChartExtension (Fin d → ℂ) j) (hLV : IsStraightPair (d := d) L V)
    (hA : IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A)
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hp : 2 < p)
    (hp' : p ≠ ⊤) {O : Set X} {f : X → ℂ} (hO : ∀ x ∉ range j, x ∈ O ∧ f x = 0)
    {H₀ : PointCondition d M} {c₀ : ℂ}
    (hr : (H₀.comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue p (restingSet L)
      (movingSet (fun _ => id) V) (restrictPath (Prod.map j id) A) c₀)
    {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}
    (hH : ∀ b, ∀ᶠ ζ in 𝓝 (corners (true, b)), ∀ m, ((j m, ζ) ∈ H.source ↔ m ∈ H₀.source) ∧
      (m ∈ H₀.source → H.toFun (j m, ζ) - c = H₀.toFun m - c₀))
    (hv : IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y v)
    (hvH : v ∈ H.discs c ∩ cornerDiscs O f) :
    (∃ n : ℕ, (n : ℤ) = extend (Prod.map j id) (suspendedDegree fun _ => deg) 0 x -
        extend (Prod.map j id) (suspendedDegree fun _ => deg) 0 y ∧
      IsRegularOfIndex p (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y v n) ∧
        H.IsRegularAt p (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y v := by
  obtain ⟨hvH, ⟨b, hb⟩, hvf⟩ := hvH
  have hvr (z) : (v z).1 ∈ range j := not_not.1 fun h => hvf z (hO _ h)
  refine ⟨(hC.exists_isRegularOfIndex hj hLV hA hX hp hp' hv hvr).imp fun n hn =>
    ⟨hn.1, hn.2.1⟩, ?_⟩
  specialize hH b
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have hM : T2Space M := hj.isOpenEmbedding.isEmbedding.t2Space
  obtain ⟨i, hi⟩ : ∃ i : C(M × PlanePair, X × PlanePair), ⇑i = Prod.map j id :=
    ⟨⟨_, hj'.isOpenEmbedding.continuous⟩, rfl⟩
  rw [← image_restingSet, ← image_movingSet] at hv hA ⊢
  obtain ⟨x, -, rfl⟩ := hv.left_mem.1
  obtain ⟨y, -, rfl⟩ := hv.right_mem.1
  rw [← hi] at hv hA hj' hr hC ⊢
  obtain ⟨w, hw, rfl⟩ := exists_isDiscBetween_of_range hj' hj'.intertwinesPaths_restrictPath rfl rfl
    hv fun z => ⟨((hvr z).choose, (v z).2), hi ▸ Prod.ext (hvr z).choose_spec rfl⟩
  have hc : stripForm (i.comp w) PointCondition.centre = i (stripForm w PointCondition.centre) :=
    MaslovTransport.diskExtension_comp _ w _
  replace hvH : i (stripForm w PointCondition.centre) ∈ H.fibre c := hc ▸ hvH
  set q := stripForm w PointCondition.centre with hq
  have h2 : q.2 = corners (true, b) := by
    have h3 := StripPath.stripArc_eq_stripForm (i.comp w) PointCondition.centre.2
      ⟨_, PointCondition.centre_mem_strip.1⟩
    exact (congrArg Prod.snd (congrFun hi q).symm).trans
      ((congrArg Prod.snd (hc.symm.trans h3.symm)).trans (hb _))
  have hH' : ∀ᶠ q' in 𝓝 q, (i q' ∈ H.source ↔ q'.1 ∈ H₀.source) ∧
      (q'.1 ∈ H₀.source → H.toFun (i q') - c = H₀.toFun q'.1 - c₀) := by
    filter_upwards [continuous_snd.continuousAt.eventually (h2 ▸ hH)] with q' h3
    rw [hi]
    exact h3 q'.1
  have hq₀ := hH'.self_of_nhds.1.1 hvH.1
  refine (PointCondition.isRegularAt_comp_iff hj' (SymplecticKhovanov.isStraightPair_planes hLV) hA
    hC.isTamedPath hp hp' hw ?_).2 (hr _ _ w hw ⟨hq₀, ?_⟩)
  · let h₀ : PointCondition (d + (1 + 1)) (M × PlanePair) :=
      H₀.comap (contMDiff_fst.comp contMDiff_ofJoined)
    have h3 : H.toFun ∘ i =ᶠ[𝓝 q] fun q' => h₀.toFun q' + (c - c₀) := by
      filter_upwards [hH', h₀.isOpen_source.mem_nhds hq₀] with q' h3 h4
      change H.toFun (i q') = H₀.toFun q'.1 + (c - c₀)
      linear_combination h3.2 h4
    have h4 := hj'.mfderiv_comp ((H.contMDiffOn.contMDiffAt
      (H.isOpen_source.mem_nhds hvH.1)).mdifferentiableAt (by simp))
    have h5 := ((h₀.contMDiffOn.contMDiffAt (h₀.isOpen_source.mem_nhds hq₀)).mdifferentiableAt
      (by simp)).hasMFDerivAt.add (hasMFDerivAt_const (I := 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)) (c - c₀) q)
    exact h4.symm.trans (h3.mfderiv_eq.trans (h5.mfderiv.trans (add_zero _)))
  · have h3 := hH'.self_of_nhds.2 hq₀
    rw [show H.toFun (i q) = c from hvH.2, sub_self] at h3
    exact sub_eq_zero.1 h3.symm

end SeidelSmith

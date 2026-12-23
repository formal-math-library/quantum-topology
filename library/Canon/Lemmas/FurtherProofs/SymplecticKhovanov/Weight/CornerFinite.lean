/-
Finitely many discs over a corner satisfy a condition.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotConditions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices

/-!
# Discs over a corner with a dot

A condition on the points of the total space may be one on the points of the manifold over the
corners of the bigon.  If the value there is regular, then finitely many discs over these corners
are isolated by the condition, since they are discs of the manifold.

## Main results

* `SeidelSmith.IsComparison.finite_signedDiscs_cornerDiscs`: there are finitely many.
-/

open Set Metric HeegaardFloer FloerAnalysis Function
open EmbeddedKahler (IsCutOutWithIndex)
open FarFloer.Signs (liftBorder)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- **The index of a disc** of a manifold is that in an extension. -/
theorem _root_.Manifold.IsChartExtension.isCutOutWithIndex_comp {d : ℕ} {Z X : Type}
    [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)}
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Aα Aβ : Set Z} {Tα Tβ : Set X} (hj : IsChartExtension (Fin d → ℂ) j)
    (h : IsCrossedSection (trivialSplitting d) 0 j (fun _ => 0) K J Aα Aβ Tα Tβ) {x y : Z}
    {φ : WhitneyClass Aα Aβ x y} {w : C(closedBall (0 : ℂ) 1, Z)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K Aα Aβ x y φ) {n : ℕ} (hn : IsCutOutWithIndex K φ w n) :
    IsCutOutWithIndex J (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp w) n := by
  obtain ⟨r, b, hr, hmap, hl, hb₀, hb₁, hb⟩ := hn
  exact ⟨_, liftBorder (trivialSplitting d) b, h.isOver_crossedRep hr, fun p hp =>
    (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j w _).symm,
    isLinearization_crossedRep_trivialSplitting (hj.isLocalDiffeomorph _)
      hj.isOpenEmbedding.injective h.intertwinesPaths hw hr hmap hl, hb₀, hb₁,
    h.isFraming_liftBorder hb⟩

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}

/-- **Finitely many discs over a corner** satisfy a condition that is one on the points of the
manifold there, at a regular value. -/
theorem IsComparison.finite_signedDiscs_cornerDiscs
    (hA : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
    (hj : IsChartExtension (Fin d → ℂ) j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hAc : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A)
    (o : CoherentOrientation 𝒥 (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)))
    {O : Set X} {f : X → ℂ} (hO : ∀ x, x ∉ range j → x ∈ O ∧ f x = 0)
    {H : PointCondition d M} {c : ℂ} (hc : IsClosed (H.fibre c))
    (hr : (H.comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue p (restingSet L)
      (movingSet (fun _ => id) V) (restrictPath (Prod.map j id) A) c)
    {P : PointCondition (d + (1 + 1)) (X × PlanePair)} {c' : ℂ}
    (hP : ∀ b, ∀ m ∈ H.source, P.toFun (j m, corners (true, b)) - c' = H.toFun m - c)
    (hPH : ∀ b m, (j m, corners (true, b)) ∈ P.source ↔ m ∈ H.source) (x y) :
    Finite (SignedDiscs o A P.conditions (P.discs c' ∩ cornerDiscs O f) x y) := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  obtain ⟨i, hi⟩ : ∃ i : C(M × PlanePair, X × PlanePair), ⇑i = Prod.map j id :=
    ⟨⟨_, hj'.isOpenEmbedding.continuous⟩, rfl⟩
  obtain ⟨W, _, _, _, ι, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  have hK := hA.isTamedPath.1
  rw [← hi] at hj' hA hr hconf hK
  have hα : ⇑i '' restingSet L = restingSet (j '' L) := hi ▸ image_restingSet
  have hβ : ⇑i '' movingSet (fun _ => id) V = movingSet (fun _ => id) (j '' V) :=
    hi ▸ image_movingSet
  have hs := hj'.isCrossedSection (hj'.intertwinesPaths_restrictPath (A := A)) hα hβ
  let H' : PointCondition (d + (1 + 1)) (M × PlanePair) :=
    H.comap (contMDiff_fst.comp contMDiff_ofJoined)
  have key (t : SignedDiscs o A P.conditions (P.discs c' ∩ cornerDiscs O f) x y) :
      ∃ x₀ y₀ w, i x₀ = x ∧ i y₀ = y ∧ i.comp w = t.1.2 ∧
        IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) (restrictPath i A) x₀ y₀ w ∧
        stripForm w PointCondition.centre ∈ H'.fibre c ∧
        suspendedDegree (fun _ => deg) x₀ - suspendedDegree (fun _ => deg) y₀ = 2 := by
    obtain ⟨⟨φ, u⟩, ⟨⟨hu, ⟨b, hb⟩, hf⟩, hφ⟩, h0⟩ := t
    dsimp only at hu hb hf hφ h0
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, hx', rfl⟩ := hα.ge hx.1
    obtain ⟨y, hy', rfl⟩ := hα.ge hy.1
    obtain ⟨hd, rfl⟩ := (mem_moduliSpace_iff hAc hx hy).1 hφ
    have hrange (z) : u z ∈ range i := by
      obtain ⟨m, hm⟩ : (u z).1 ∈ range j := not_not.1 fun h => hf z (hO _ h)
      exact ⟨(m, (u z).2), hi ▸ Prod.ext hm rfl⟩
    obtain ⟨w, hw, rfl⟩ := exists_isDiscBetween_of_range hj' hj'.intertwinesPaths_restrictPath hα hβ
      hd hrange
    have hwm := (mem_moduliSpace_iff hK hw.left_mem hw.right_mem).2 ⟨hw, rfl⟩
    obtain ⟨⟨n, hn⟩, hn'⟩ := hA.hasIndices x hw.left_mem y hw.right_mem _ w hwm
    have h2 := (hj'.isCutOutWithIndex_comp hs hwm hn).index_eq hAc
      (hasCutSign_cutSign h0).2.choose_spec.2.isCutOutWithIndex
    refine ⟨x, y, w, rfl, rfl, rfl, hw, ?_, by rw [← hn' n hn, h2]; rfl⟩
    -- the centre lies over the corner
    set q := stripForm w PointCondition.centre
    have h3 : stripForm (i.comp w) PointCondition.centre = i q :=
      MaslovTransport.diskExtension_comp _ w _
    have h4 : (i q).2 = corners (true, b) := (congrArg Prod.snd ((StripPath.stripArc_eq_stripForm
      (i.comp w) _ ⟨_, PointCondition.centre_mem_strip.1⟩).trans h3)).symm.trans (hb _)
    have h5 : i q ∈ P.fibre c' := h3 ▸ hu
    rw [hi] at h4 h5
    rw [show Prod.map j id q = (j q.1, corners (true, b)) from Prod.ext rfl h4] at h5
    have h6 := (hPH b q.1).1 h5.1
    exact ⟨h6, sub_eq_zero.1 ((hP b _ h6).symm.trans (sub_eq_zero.2 h5.2))⟩
  rcases isEmpty_or_nonempty (SignedDiscs o A P.conditions (P.discs c' ∩ cornerDiscs O f) x y) with
    h | ⟨⟨t⟩⟩
  · infer_instance
  obtain ⟨x₀, y₀, w, hx, hy, -, -, -, hdeg⟩ := key t
  have hfin := hconf.finite_members hp hp' (hA.hasIndices.hasRegularDiscs
    hconf.tamedPath.complex.1 hconf.straight hconf.tamedPath hp hp') H' (hc.preimage continuous_fst)
      hr hdeg
  refine @Finite.of_injective _ _ (hfin.image i.comp).to_subtype (fun t => ⟨t.1.2, ?_⟩)
    fun t t' h => SignedDiscs.eq_of_eq (congrArg Subtype.val h)
  obtain ⟨x₁, y₁, w, hx', hy', hw, hd, hwc, -⟩ := key t
  obtain rfl := hj'.isOpenEmbedding.injective (hx'.trans hx.symm)
  obtain rfl := hj'.isOpenEmbedding.injective (hy'.trans hy.symm)
  exact ⟨w, ⟨hd, hwc⟩, hw⟩

end SeidelSmith

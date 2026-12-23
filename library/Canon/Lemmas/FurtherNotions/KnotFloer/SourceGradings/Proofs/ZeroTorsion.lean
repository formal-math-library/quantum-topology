/-
The cores and the wound family of a winding frame meet in torsion structures only.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfDegrees
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaGrading
import Canon.Lemmas.FurtherNotions.SteinFillable.Proofs.WoundTheta
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Triple

/-!
# Torsion between the cores and the wound family

If the regions of a pointed diagram without the basepoint are lenses in pairs, then a periodic
domain has opposite values on the two lenses of a pair.  So it has no Euler measure and no point
measure, and all generators have torsion.  This holds for the cores of a winding frame and its
wound family.

## Main results

* `FloerAnalysis.Isotopy.LensTable.isTorsionAt`: torsion of the generators.
* `FloerAnalysis.Surgery.WindingFrame.IsWoundProfile.eq_two_mul_of_core_wound`: the cores and the
  wound family.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis

/-- **All generators have torsion** if the regions without the basepoint are lenses in pairs. -/
theorem Isotopy.LensTable.isTorsionAt {D : PointedDiagram} (hk : D.k = 1) {n : ℕ}
    (T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (Fin n × Bool)
      ((Fin n × Bool) ⊕ Unit))
    (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hq' : ∀ j, T.quarter (.inr ()) j = none) (x : D.Generator) :
    FloerTheory.AbsoluteGrading.IsTorsionAt D x := by
  rw [FloerTheory.TorsionNonvanishing.isTorsionAt_iff hk]
  intro P hP
  have hconst := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  have heq := T.eqOn_spread hconst fun w hw => hP.2.1 w hw
  set v : Fin n × Bool → ℤ := fun c => regionValue P (T.region c)
  have hpair : ∀ i, pairValue v i = pairValue (0 : Fin n × Bool → ℤ) i := fun i => by
    have h := DomainBoundary.alternatingSum_eq_zero hP (T.crossing (.inl (i, true))).2
      (T.isCrossingChart (.inl (i, true)))
    simp only [CornerChart.alternatingSum] at h
    rw [heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 0),
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 1),
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 2),
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart _) 3)] at h
    simp only [T.spread_quadrantPoint] at h
    rw [(LensTable.quarterValue_sums hq v (i, true)).1, if_pos rfl, one_mul] at h
    exact h.trans (by simp [pairValue])
  have hne : ∀ c ∉ range (Sum.inl : Fin n × Bool → (Fin n × Bool) ⊕ Unit),
      ∀ j, T.quarter c j = none := by
    rintro (c | ⟨⟩) hc
    exacts [absurd ⟨c, rfl⟩ hc, hq']
  obtain ⟨hE, hX⟩ := LensTable.measures_eq Sum.inl_injective hq hne v 0 hpair
  have h0 : T.spread 0 = 0 := funext fun p => by
    rw [RegionTable.spread]
    split_ifs <;> rfl
  have h1 : pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) 0 = fun _ => 0 :=
    funext fun p => by simp [pointMeasureAt]
  rw [FloerTheory.TorsionNonvanishing.periodicIndex, eulerMeasure_congr heq, pointMeasure_congr heq,
    hE, hX x, h0, show eulerMeasure (range ∘ D.lower) (range ∘ D.upper) 0 = 0 by
      simp [eulerMeasure, regionValue],
    show pointMeasure (range ∘ D.lower) (range ∘ D.upper) 0 x.1 = 0 by
      rw [pointMeasure, h1]; simp]
  norm_num

namespace Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {F : WindingFrame S d} {δ : ℝ} {f : ℝ → ℝ} {w : S}

/-- **The cores and the wound family** meet in torsion structures, for a basepoint in the band of
the meridian: a class of disks from a point to itself has twice its multiplicity as Maslov
index. -/
theorem IsWoundProfile.eq_two_mul_of_core_wound [Nonempty S] (hf : F.IsWoundProfile δ f)
    (hws : w ∈ F.band F.μ '' {p | |p.2| < 1})
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core)
    {θ : SymmetricProductSpace S d} (hθ : θ ∈ torus (range ∘ F.core) ∩ torus (range ∘ F.wound f))
    {φ : WhitneyClass (torus (range ∘ F.core)) (torus (range ∘ F.wound f)) θ θ} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ F.core) (range ∘ F.wound f) φ μ)
    (hn : IsClassMultiplicity (range ∘ F.core) (range ∘ F.wound f) w φ n) : μ = 2 * n := by
  let D := (hf.triple hw).pair 1 2 (by decide)
  obtain ⟨m, T, -, hq, hq'⟩ := FurtherNotions.SteinFillable.exists_lensTable_wound_core hf.isShift hws
    fun h => hw (h.imp Or.inr id)
  have h := Isotopy.LensTable.isTorsionAt (D := D) rfl T hq hq' (Duality.dualGenerator D ⟨θ, hθ⟩) _
    ((Duality.hasDegreeDifference_dual_iff D ⟨θ, hθ⟩ ⟨θ, hθ⟩ _).1
      ⟨φ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩)
  simp only [maslovDifference, show D.k = 1 from rfl, Finset.sum_const, Finset.card_fin,
    one_smul] at h
  omega

end Surgery.WindingFrame

end FloerAnalysis

end

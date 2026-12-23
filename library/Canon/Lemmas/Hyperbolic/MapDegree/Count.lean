/-
The degree of a map to a hyperbolic manifold is the signed count of its ideal simplices.
-/
import Canon.Lemmas.Hyperbolic.MapDegree.Degree
import Canon.Lemmas.Hyperbolic.MapDegree.EdgeHomotopy
import Canon.Lemmas.Hyperbolic.MapDegree.Straight
import Canon.Lemmas.Hyperbolic.MapDegree.StraightClass

/-!
# The degree over a point and the ideal simplices

Let a map of an oriented glued space without its vertices to a hyperbolic manifold `M` have lifts
that go to ideal simplices and tend to their vertices. Over almost every point of `M` it has a
degree, which is the number of times that the ideal simplices cover the point, counted with
orientation.

## Main results

* `Hyperbolic.IdealizationData.ae_hasDegreeOver_coveringDegree`
* `Hyperbolic.IdealizationData.ae_coveringDegree_eq_one_iff`
-/

noncomputable section

open AlgebraicTopology Filter MeasureTheory FurtherNotions.IdealDegree Set Topology
open scoped OnePoint unitInterval

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : OrderedGluing}
  {ε : Fin K.numTet → ℤ} {f : K.Space → CuspCompactification Γ}

/-- **The degree over almost every point** is the number of times that the ideal simplices cover the
point, counted with orientation. -/
theorem IdealizationData.ae_hasDegreeOver_coveringDegree (hε : K.IsOrientation ε)
    (D : IdealizationData Γ K f)
    (hD : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t))
    (hl : ∀ t i, Tendsto (D.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (D.point t i))) :
    ∀ᵐ p : UpperHalfSpace, HasDegreeOver K ε f p (D.coveringDegree ε p) := by
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, D.regime.free, D.regime.properlyDiscontinuous, .refl _⟩
  obtain ⟨f', D', y, H, hpt, hlift, rfl, rfl, hH, hHc⟩ := D.exists_homotopy_edgeLift hD hl
  have horb (p q : UpperHalfSpace) :
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := Γ) q) =
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) ↔ q ∈ MulAction.orbit S.Γ p := by
    rw [eq_comm, CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff]
    exact ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩, fun ⟨γ, e⟩ => ⟨γ, γ.2, e⟩⟩
  filter_upwards [hHc, ae_all_iff.2 fun t => ae_exists_straight_homotopy S (D.distinct t) (y t)]
    with p hp hst s v hs hv hsv
  obtain rfl := hsv
  choose h ψ w P hh hw hP hpos hdet hcard using hst
  have hψ := fun t => ofSimplex_projectedSimplex_conePoint D.regime (fun i => ((hw t).1 i).1)
    (fun i => ((hw t).1 i).2) (hw t).2 hs hv (fun x => (horb (s v) _).trans (hP t x)) (hpos t)
    (hdet t)
  refine (OrderedGluing.hasClassOver_iff_of_homotopy (y := projectedSimplex Γ s v) hε hH hp).2 ?_
  have hmk : Continuous fun q : UpperHalfSpace =>
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := Γ) q) :=
    CuspCompactification.continuous_mk.comp CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous
  have key := OrderedGluing.hasClassOver_sum_of_homotopy hε (f := H 1) (y := projectedSimplex Γ s v)
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨trivial, hx⟩)
    (ψ := fun t => projectedSimplex Γ (ψ t))
    (h := fun t q => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (h t q)))
    (fun t => hmk.comp_continuousOn (hh t).1)
    (fun t u hu => by
      rw [(hh t).2.1 u hu, ← D'.lift_spec t u hu, hlift])
    (fun t u _ => congrArg _ (congrArg _ ((hh t).2.2.1 u)))
    (fun t => by
      convert (hh t).2.2.2.1 using 1
      ext q
      exact and_congr_right fun _ => horb (s v) _)
    (fun t q hq e => (hh t).2.2.2.2 q hq ((horb (s v) _).1 e))
    fun t i e => by
      obtain ⟨j, hj⟩ := exists_ne i
      have h1 := hpos t _ ((hP t _).1 ((horb (s v) _).1 e)) j
      simp [hj] at h1
  convert key using 1
  refine (map_sum (zmultiplesHom _ (simplexSign (fun u => (s u).coordinates) •
    relativeHomology.ofSimplex ℤ univ {projectedSimplex Γ s v}ᶜ (subset_univ _) 3
      (projectedSimplex Γ s))) _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [zmultiplesHom_apply, hψ, hcard, signedCount, sign_det_infinityVector _ (D.distinct t),
    ← idealSimplex_eq_sector, mul_assoc, mul_smul]
  rfl

/-- **The ideal simplices cover almost every point once** exactly when the map has degree one over
almost every point. -/
theorem IdealizationData.ae_coveringDegree_eq_one_iff (hε : K.IsOrientation ε)
    (D : IdealizationData Γ K f)
    (hD : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t))
    (hl : ∀ t i, Tendsto (D.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (D.point t i))) :
    (∀ᵐ p : UpperHalfSpace, D.coveringDegree ε p = 1) ↔
      ∀ᵐ p : UpperHalfSpace, HasDegreeOver K ε f p 1 :=
  eventually_congr ((D.ae_hasDegreeOver_coveringDegree hε hD hl).mono fun _ hp =>
    ⟨fun h => h ▸ hp, fun h => hp.eq D.regime h⟩)

end Hyperbolic

end

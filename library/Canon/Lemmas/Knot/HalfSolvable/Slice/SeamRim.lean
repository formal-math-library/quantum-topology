/-
The rim of the seam, the capping disc in a prescribed boundary parameter and the other arc.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.Pieces
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.Topology.RadialExtension

/-!
# The rim of the seam and what completes it

The seam is the product of the cut surface with an interval, so its rim lies over the level circle
or over the ends.  The standard surface is completed by a disc whose boundary runs as any given
parameter of the level circle, and the circle by an arc outside the one of the seam.

## Main definitions and results

* `Knot.HalfSolvable.mem_rim_seamPiece`: the rim.
* `Knot.HalfSolvable.exists_capDisc`: the disc.
* `Knot.HalfSolvable.outerArc`: the arc.
-/

open Set Metric Topology Real
open Surface (StandardCut.carrier StandardCut.level)

noncomputable section

namespace Knot.HalfSolvable

/-- The boundary of the cut surface is the level circle. -/
theorem mem_boundary_cutCarrier {g : ℕ} {x : StandardCut.carrier g} :
    x ∈ TopManifold.boundary 2 (StandardCut.carrier g) ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = StandardCut.level g := by
  rw [← Surface.StandardCut.not_isPlanarAt_carrier_iff]
  refine ⟨fun hb ⟨φ, hφ⟩ => TopManifold.notMem_boundary_of_mem_source φ hφ hb, fun hx => ?_⟩
  by_contra hb
  rcases ((Surface.StandardCut.isOfType_carrier g).isTopologicalManifold).2.2 x with
    ⟨φ, hφ⟩ | ⟨_, Φ, hΦ, h0⟩
  · exact hx ⟨φ, hφ⟩
  · exact hb ⟨Φ, hΦ, h0⟩

/-- The boundary of the interval consists of its ends. -/
theorem mem_boundary_interval {t : Icc (-1 : ℝ) 1} :
    t ∈ TopManifold.boundary 1 (Icc (-1 : ℝ) 1) ↔ (t : ℝ) = -1 ∨ (t : ℝ) = 1 := by
  rw [TopManifold.boundary_of_flatSide exists_chart_line
    (TopManifold.isFlatSideAt_Icc (by norm_num)), frontier_Icc (by norm_num)]
  simp

/-- **The rim of the seam** lies over the level circle or over the ends of the interval. -/
theorem mem_rim_seamPiece {g : ℕ} {q : seamPiece g} :
    q ∈ (seamPiece g).rim ↔
      q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g) ∨ (q.2 : ℝ) = -1 ∨ (q.2 : ℝ) = 1 := by
  have hC := (Surface.StandardCut.isOfType_carrier g).isTopologicalManifold
  have hI : TopManifold.IsTopologicalManifold 1 (Icc (-1 : ℝ) 1) :=
    TopManifold.isTopologicalManifold_of_flatSide exists_chart_line
      (TopManifold.isFlatSideAt_Icc (by norm_num))
  exact (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (hC.exists_halfSpace_chart q.1)
    (hI.exists_halfSpace_chart q.2)).trans (or_congr Iff.rfl mem_boundary_interval)

/-- **The capping disc in a given parameter of the level circle.** -/
theorem exists_capDisc {g : ℕ} (ψ : Circle ≃ₜ TopManifold.boundary 2 (StandardCut.carrier g)) :
    ∃ δ : C(closedBall (0 : ℂ) 1, Surface.standard g), Function.Injective δ ∧
      range δ = {q : Surface.standard g | StandardCut.level g ≤ (q : EuclideanSpace ℝ (Fin 3)) 0} ∧
      ∀ z, (δ (SolidTorusExtension.circleToDisc z) : EuclideanSpace ℝ (Fin 3)) =
        ((ψ z).1 : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨D, hD, -, hclosed, hsphere⟩ := Surface.StandardCut.exists_isOpenEmbedding_cap g
  let E := Manifold3.complexClosedBallHomeomorph
  let D' : closedBall (0 : ℂ) 1 → Surface.standard g := fun u => D (E u)
  have hD' : IsEmbedding D' :=
    hD.isEmbedding.comp (IsEmbedding.subtypeVal.comp E.isEmbedding)
  have hlevel : ∀ u, (D' u : EuclideanSpace ℝ (Fin 3)) 0 = StandardCut.level g ↔ ‖(u : ℂ)‖ = 1 :=
    fun u => by
    have h := Set.ext_iff.1 hsphere (D' u)
    rw [hD.injective.mem_set_image, mem_sphere_zero_iff_norm] at h
    exact h.symm.trans (iff_of_eq (congrArg (· = 1)
      (Complex.norm_closedBallHomeomorphEuclidean u)))
  have hrange : range D' =
      {q : Surface.standard g | StandardCut.level g ≤ (q : EuclideanSpace ℝ (Fin 3)) 0} := by
    rw [← hclosed]
    ext q
    exact ⟨fun ⟨u, hu⟩ => ⟨E u, (E u).2, hu⟩,
      fun ⟨v, hv, hvq⟩ => ⟨E.symm ⟨v, hv⟩, by simp only [D', E.apply_symm_apply]; exact hvq⟩⟩
  -- the parameter, seen on the sphere of the disc
  have hval : Continuous fun z : sphere (0 : ℂ) 1 => (⟨z, z.2⟩ : Circle) :=
    continuous_subtype_val.subtype_mk _
  have hmem : ∀ z : sphere (0 : ℂ) 1, ∃ u : sphere (0 : ℂ) 1,
      D' ⟨u, sphere_subset_closedBall u.2⟩ =
        ⟨(ψ ⟨z, z.2⟩).1, (ψ ⟨z, z.2⟩).1.2.1⟩ := by
    intro z
    have hz := mem_boundary_cutCarrier.1 (ψ ⟨z, z.2⟩).2
    obtain ⟨u, hu⟩ := hrange.symm.subset
      (show (⟨(ψ ⟨z, z.2⟩).1, (ψ ⟨z, z.2⟩).1.2.1⟩ : Surface.standard g) ∈ _ from hz.ge)
    exact ⟨⟨u, mem_sphere_zero_iff_norm.2 ((hlevel u).1 (by rw [hu]; exact hz))⟩, hu⟩
  choose f hf using hmem
  have hfc : Continuous f := by
    refine IsEmbedding.subtypeVal.continuous_iff.2 ?_
    have h1 : IsEmbedding fun u : sphere (0 : ℂ) 1 => D' ⟨u, sphere_subset_closedBall u.2⟩ :=
      hD'.comp (IsEmbedding.inclusion sphere_subset_closedBall)
    exact continuous_subtype_val.comp (h1.continuous_iff.2
      (((continuous_subtype_val.comp (continuous_subtype_val.comp
        (ψ.continuous.comp hval))).subtype_mk _).congr fun z => (hf z).symm))
  have hfb : Function.Bijective f := by
    refine ⟨fun z w h => ?_, fun u => ?_⟩
    · have := (hf z).symm.trans ((congrArg (fun v : sphere (0 : ℂ) 1 =>
        D' ⟨v, sphere_subset_closedBall v.2⟩) h).trans (hf w))
      have h2 := ψ.injective (Subtype.ext (Subtype.ext (congrArg
        (fun a : Surface.standard g => (a : EuclideanSpace ℝ (Fin 3))) this)))
      exact Subtype.ext (congrArg Subtype.val h2)
    · have hu := (hlevel ⟨u, sphere_subset_closedBall u.2⟩).2 (mem_sphere_zero_iff_norm.1 u.2)
      let a : StandardCut.carrier g := ⟨D' ⟨u, sphere_subset_closedBall u.2⟩, (D' _).2, hu.le⟩
      let z : Circle := ψ.symm ⟨a, mem_boundary_cutCarrier.2 hu⟩
      refine ⟨⟨z, z.2⟩, ?_⟩
      suffices he : D' ⟨f ⟨z, z.2⟩, sphere_subset_closedBall (f ⟨z, z.2⟩).2⟩ =
          D' ⟨u, sphere_subset_closedBall u.2⟩ from
        Subtype.ext (congrArg (fun v : closedBall (0 : ℂ) 1 => (v : ℂ)) (hD'.injective he) :)
      rw [hf]
      exact Subtype.ext (congrArg (fun b : TopManifold.boundary 2 (StandardCut.carrier g) =>
        (b.1 : EuclideanSpace ℝ (Fin 3))) (ψ.apply_symm_apply _))
  let fh : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  let R := Homeomorph.radialExtensionClosedBall fh
  refine ⟨⟨fun u => D' (R u), hD'.continuous.comp R.continuous⟩, hD'.injective.comp R.injective,
    ?_, fun z => ?_⟩
  · rw [← hrange, ContinuousMap.coe_mk]
    exact R.surjective.range_comp D'
  · have h : R (SolidTorusExtension.circleToDisc z) =
        ⟨f ⟨(z : ℂ), z.2⟩, sphere_subset_closedBall (f ⟨(z : ℂ), z.2⟩).2⟩ :=
      Subtype.ext (Homeomorph.radialExtension_of_mem_sphere fh ⟨(z : ℂ), z.2⟩)
    show (D' (R _) : EuclideanSpace ℝ (Fin 3)) = _
    rw [h, hf]
    rfl

open SliceBoundary (arcPoint Iv)

/-- The arc outside that of the seam, with the same ends. -/
def outerArc : C(Iv, Circle) :=
  ⟨fun s => Circle.exp (π - 3 * arctan s), by fun_prop⟩

/-- At the ends the two arcs agree. -/
theorem outerArc_of_end {s : Iv} (h : (s : ℝ) = -1 ∨ (s : ℝ) = 1) : outerArc s = arcPoint s := by
  show Circle.exp (π - 3 * arctan s) = Circle.exp (arctan s)
  rcases h with h | h <;> rw [h]
  · rw [arctan_neg, arctan_one]
    exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  · rw [arctan_one]
    congr 1
    ring

/-- The outer arc is injective. -/
theorem outerArc_injective : Function.Injective outerArc := fun s t h => by
  have hs := abs_le.1 (show |arctan (s : ℝ)| ≤ π / 4 by
    rw [abs_le, ← arctan_one, ← arctan_neg]
    exact ⟨arctan_strictMono.monotone s.2.1, arctan_strictMono.monotone s.2.2⟩)
  have ht := abs_le.1 (show |arctan (t : ℝ)| ≤ π / 4 by
    rw [abs_le, ← arctan_one, ← arctan_neg]
    exact ⟨arctan_strictMono.monotone t.2.1, arctan_strictMono.monotone t.2.2⟩)
  have := Circle.exp_injOn_Icc (a := π / 4) (b := 7 * π / 4) (by linarith [pi_pos])
    (show π - 3 * arctan (s : ℝ) ∈ Icc (π / 4) (7 * π / 4) by constructor <;> linarith)
    (show π - 3 * arctan (t : ℝ) ∈ Icc (π / 4) (7 * π / 4) by constructor <;> linarith) h
  exact Subtype.ext (arctan_injective (by linarith))

/-- The two arcs cover the circle. -/
theorem exists_outerArc_or_arcPoint (z : Circle) :
    (∃ s : Iv, arcPoint s = z) ∨ ∃ s : Iv, outerArc s = z := by
  rcases le_or_gt (1 / √2) (z : ℂ).re with h | h
  · exact Or.inl (SliceBoundary.exists_arcPoint h)
  · right
    obtain ⟨θ, ⟨hθ₁, hθ₂⟩, hθ⟩ : ∃ θ ∈ Ioc (-π) π, Circle.exp (π + θ) = z :=
      ⟨(-(z : ℂ)).arg, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.ext (by
        have hn : ‖-(z : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
        rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        have := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
        rw [hn, Complex.ofReal_one, one_mul] at this
        rw [this]
        ring)⟩
    rw [← hθ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, cos_add_pi] at h
    have habs : |θ| < 3 * π / 4 := by
      by_contra hc
      have h1 : cos |θ| ≤ cos (3 * π / 4) := cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (abs_le.2 ⟨hθ₁.le, hθ₂⟩) (by linarith [not_lt.1 hc])
      rw [cos_abs, show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at h1
      rw [show (1 : ℝ) / √2 = √2 / 2 by
        rw [eq_div_iff two_ne_zero, one_div_mul_eq_div, div_eq_iff (by positivity),
          mul_self_sqrt (by norm_num)]] at h
      linarith
    obtain ⟨ha, hb⟩ := abs_lt.1 habs
    refine ⟨⟨tan (-θ / 3), ?_, ?_⟩, ?_⟩
    · rw [← tan_pi_div_four, ← tan_neg]
      exact (strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith, by linarith⟩ (by linarith))
    · rw [← tan_pi_div_four]
      exact (strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith))
    · show Circle.exp (π - 3 * arctan (tan (-θ / 3))) = z
      rw [arctan_tan (by linarith) (by linarith), ← hθ]
      congr 1
      ring

/-- The two arcs meet only in their ends. -/
theorem arcPoint_eq_outerArc_iff (s t : Iv) :
    arcPoint s = outerArc t ↔ s = t ∧ ((s : ℝ) = -1 ∨ (s : ℝ) = 1) := by
  refine ⟨fun h => ?_, fun ⟨he, hs⟩ => he ▸ (outerArc_of_end hs).symm⟩
  have ht : |arctan (t : ℝ)| ≤ π / 4 := by
    rw [abs_le, ← arctan_one, ← arctan_neg]
    exact ⟨arctan_strictMono.monotone t.2.1, arctan_strictMono.monotone t.2.2⟩
  have hre : (outerArc t : ℂ).re ≤ 1 / √2 := by
    show (Circle.exp (π - 3 * arctan (t : ℝ)) : ℂ).re ≤ _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi_sub, ← cos_abs,
      show (1 : ℝ) / √2 = -cos (3 * π / 4) by
        rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four, neg_neg,
          eq_div_iff two_ne_zero, one_div_mul_eq_div, div_eq_iff (by positivity),
          mul_self_sqrt (by norm_num)]]
    refine neg_le_neg (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith
  have hs : (s : ℝ) = -1 ∨ (s : ℝ) = 1 := (SliceBoundary.re_arcPoint_eq_iff s).1 (h ▸ hre)
  exact ⟨outerArc_injective ((outerArc_of_end hs).trans h), hs⟩

end Knot.HalfSolvable

end

/-
The ends of the strips of a banded graph at its coloured points.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Positive
import Canon.Lemmas.FurtherTheory.ColouredRelExists.TipChart
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Heights

/-!
# The coloured points of a banded graph

The flat bands of a tangle state are, near a coloured point, sub-rectangles of the strip which
ends there.  This file gives their signs, their position and their distance from the curves of
the state.

## Main results

* `FurtherTheory.ColouredRelExists.exists_sign`: the sign of an end of a strip.
* `FurtherTheory.ColouredRelExists.exists_pointChart`: coordinates at a coloured point in which the
  neighbourhood of the graph is a half plane.
* `FurtherTheory.ColouredRelExists.strip_end_notMem_interior`: a univalent end lies on the
  frontier of the neighbourhood of the graph.
* `FurtherTheory.ColouredRelExists.exists_slab`: near a univalent end the curves are the centre
  lines of the strands.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} (G : StripGraph F nV nE) {e : Fin nE} {b : Bool}

/-- **The sign of an end.**  An affine change of the parameters whose determinant has this sign
turns a strip, seen from the end, positive. -/
theorem exists_sign (o : Manifold.Orientation (𝓡 2) F) (e : Fin nE) (b : Bool) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ (a₀ a₁ b₀ b₁ : ℝ) (q : ℝ × ℝ),
      (a₀ + a₁ * q.1, b₀ + b₁ * q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 → 0 < ε * (a₁ * b₁) →
        stdPlane.PreservesAt o (fun p => endStrip G e b (a₀ + a₁ * p.1, b₀ + b₁ * p.2)) q := by
  set U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ bandRect := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hC : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 (endStrip G e b) z := fun z hz =>
    ((contMDiffOn_endStrip G e b).contMDiffAt
      (mem_of_superset (hUo.mem_nhds hz) hsub)).of_le (by simp)
  have hbij : ∀ z ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (endStrip G e b) z) := by
    intro z hz
    refine bijective_of_injective_mfderiv ?_
    rw [← mfderivWithin_of_mem_nhds (mem_of_superset (hUo.mem_nhds hz) hsub)]
    exact injective_mfderivWithin_endStrip G e b (hsub hz)
  have hpre : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hz : ((1 / 2 : ℝ), (0 : ℝ)) ∈ U := by norm_num [U]
  rcases Manifold.Orientation.preservesAt_or_neg stdPlane o (hbij _ hz) with h | h
  · exact ⟨1, Or.inl rfl, fun a₀ a₁ b₀ b₁ q hq hs => preservesAt_affine o
      (h.of_isPreconnected hpre hC hbij hz hq) ((hC _ hq).mdifferentiableAt one_ne_zero)
      (by linarith)⟩
  · exact ⟨-1, Or.inr rfl, fun a₀ a₁ b₀ b₁ q hq hs => preservesAt_affine_neg o
      (h.of_isPreconnected hpre hC hbij hz hq) ((hC _ hq).mdifferentiableAt one_ne_zero)
      (by linarith)⟩

/-- The centre of a strand with an offset within its half width is inside the interval. -/
theorem centre_add_mem {N : ℕ} (k : Fin N) {x : ℝ} (hx : |x| ≤ 1 / (2 * N)) :
    cableCentre N k + x ∈ Ioo (-1 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast k.pos
  have hk : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 : (1 : ℝ) / (2 * N) < 1 / N := one_div_lt_one_div_of_lt hN (by linarith)
  have h4 : (2 * (k : ℝ) + 1) / N ≤ 2 - 1 / N := by
    rw [div_le_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
    linarith
  have h5 : 1 / (N : ℝ) ≤ (2 * (k : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith [(k.1.cast_nonneg : (0 : ℝ) ≤ (k : ℕ))]) hN.le
  unfold cableCentre
  constructor <;> linarith

/-- Strands of one cable do not overlap. -/
theorem centre_add_inj {N : ℕ} {k k' : Fin N} {x x' : ℝ} (hx : |x| ≤ 1 / (2 * N))
    (hx' : |x'| ≤ 1 / (2 * N)) (h : cableCentre N k + x = cableCentre N k' + x') :
    k = k' ∧ x = x' := by
  have hN : (0 : ℝ) < N := by exact_mod_cast k.pos
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨h1', h2'⟩ := abs_le.1 hx'
  have e1 : 2 * ((k : ℝ) - k') = (x' - x) * N := by
    have : ((2 * (k : ℝ) + 1) / N - (2 * (k' : ℝ) + 1) / N) * N = (x' - x) * N := by
      unfold cableCentre at h
      congr 1
      linarith
    rw [sub_mul, div_mul_cancel₀ _ hN.ne', div_mul_cancel₀ _ hN.ne'] at this
    linarith
  have e2 : |(x' - x) * N| ≤ 1 := by
    rw [abs_mul, abs_of_pos hN]
    have hw : 1 / (2 * (N : ℝ)) + 1 / (2 * N) = 1 / N := by field_simp; ring
    have hd : |x' - x| ≤ 1 / (N : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
    calc |x' - x| * N ≤ 1 / N * N := mul_le_mul_of_nonneg_right hd hN.le
      _ = 1 := div_mul_cancel₀ _ hN.ne'
  rw [← e1, abs_mul, abs_two] at e2
  obtain ⟨e3, e4⟩ := abs_le.1 (show |(k : ℝ) - k'| ≤ 1 / 2 by linarith)
  have e5 : ((k : ℕ) : ℤ) < (k' : ℕ) + 1 := by exact_mod_cast (by linarith : (k : ℝ) < k' + 1)
  have e6 : ((k' : ℕ) : ℤ) < (k : ℕ) + 1 := by exact_mod_cast (by linarith : (k' : ℝ) < k + 1)
  obtain rfl : k = k' := Fin.ext (by omega)
  exact ⟨rfl, by linarith⟩

variable [T2Space F]

/-- **Coordinates at a coloured point.**  At an inner point of a univalent end there are smooth
coordinates in which the neighbourhood of the graph is the left half plane, and on the left the
inverse is the strip. -/
theorem exists_pointChart (h : (e, b) ∈ G.pointEnds) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℂ) ∈ E.target ∧
      E.symm 0 = endStrip G e b (0, y) ∧ ∀ z ∈ E.target, (E.symm z ∈ G.pointSurface ↔ z.re ≤ 0) ∧
        (z.re ≤ 0 → (-z.re, y + z.im) ∈ bandRect ∧
          E.symm z = endStrip G e b (-z.re, y + z.im)) := by
  have hcard : (G.halfEdges (G.ends e b)).card = 1 := (Finset.mem_filter.1 h).2
  obtain ⟨E, hE, hE', hE0, hEp, hEside⟩ := exists_tipChart G e b hy
  have hmem : ((if b then 1 else 0 : ℝ), y) ∈ bandRect :=
    ⟨by cases b <;> simp, Ioo_subset_Icc_self hy⟩
  set Z : Set F := (⋃ v : {v // v ≠ G.ends e b}, G.disc v) ∪
    ⋃ e' : {e' // e' ≠ e}, G.strip e' '' bandRect
  have hZ : IsClosed Z := by
    refine (isClosed_iUnion_of_finite fun v => ?_).union (isClosed_iUnion_of_finite fun e' =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (G.contMDiffOn_strip e').continuousOn).isClosed)
    obtain ⟨φ, hφ, -, him, -⟩ := G.exists_disc_param v
    rw [← him]
    exact ((isCompact_closedBall 0 1).image_of_continuousOn hφ).isClosed
  have hpZ : G.strip e (if b then 1 else 0, y) ∉ Z := by
    rintro (h1 | h1)
    · obtain ⟨⟨v, hv⟩, h2⟩ := mem_iUnion.1 h1
      exact Set.disjoint_left.1 (G.disjoint_disc v _ hv) h2
        (G.strip_end_mem_disc e b (Ioo_subset_Icc_self hy))
    · obtain ⟨⟨e', he'⟩, q, hq, h2⟩ := mem_iUnion.1 h1
      exact he' (G.strip_injective e' e q hq _ hmem h2).1
  refine ⟨E.restrOpen Zᶜ hZ.isOpen_compl, hE.mono inter_subset_left, hE'.mono inter_subset_left,
    ⟨hE0, show E.symm 0 ∈ Zᶜ from hEp.symm ▸ hpZ⟩, ?_, fun z hz => ⟨⟨fun hP => ?_, fun hre => ?_⟩,
      (hEside z hz.1).2.2⟩⟩
  · rw [endStrip, endCoord_zero]
    exact hEp
  · rcases hP with h1 | h1
    · obtain ⟨v, hv, h2⟩ := mem_iUnion₂.1 h1
      exact (hz.2 (Or.inl (mem_iUnion.2 ⟨⟨v, fun he => hv (he ▸ hcard)⟩, h2⟩))).elim
    · obtain ⟨e', h2⟩ := mem_iUnion.1 h1
      rcases eq_or_ne e' e with rfl | he
      · exact not_lt.1 fun h3 => (hEside z hz.1).2.1 h3 h2
      · exact (hz.2 (Or.inr (mem_iUnion.2 ⟨⟨e', he⟩, h2⟩))).elim
  · obtain ⟨h1, h2⟩ := (hEside z hz.1).2.2 hre
    exact Or.inr (mem_iUnion.2 ⟨e, _, endCoord_mem b h1, h2.symm⟩)

/-- An inner point of a univalent end is on the frontier of the neighbourhood of the graph. -/
theorem strip_end_notMem_interior (h : (e, b) ∈ G.pointEnds) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    G.strip e (if b then 1 else 0, y) ∉ interior G.pointSurface := by
  obtain ⟨E, -, -, hE0, hEp, hE⟩ := exists_pointChart G h hy
  rw [endStrip, endCoord_zero] at hEp
  intro hin
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (E.open_target.mem_nhds hE0)
    ((E.continuousAt_symm hE0).preimage_mem_nhds (hEp.symm ▸ isOpen_interior.mem_nhds hin)))
  have hrb : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  obtain ⟨ht, hP⟩ := hsub hrb
  have h1 := ((hE _ ht).1).1 (interior_subset hP)
  simp only [Complex.ofReal_re] at h1
  linarith

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- **Near an end the curves are the centre lines of its strands**, once they meet it in the
centres and are straight there. -/
theorem exists_slab {N : ℕ} {C : Set F} (hC : IsClosed C)
    (hend : ∀ y ∈ Icc (-1 : ℝ) 1, endStrip G e b (0, y) ∈ C → ∃ k : Fin N, y = cableCentre N k)
    (hline : ∀ k : Fin N, ∀ᶠ q in 𝓝[bandRect] ((0 : ℝ), cableCentre N k),
      endStrip G e b q ∈ C → q.2 = cableCentre N k) :
    ∃ δ > 0, ∀ q ∈ bandRect, q.1 ≤ δ → endStrip G e b q ∈ C → ∃ k, q.2 = cableCentre N k := by
  set K := bandRect ∩ endStrip G e b ⁻¹' C
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((contMDiffOn_endStrip G e b).continuousOn.preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) hC) inter_subset_left
  choose O hO hOsub using fun k => mem_nhdsWithin.1 (hline k)
  obtain ⟨δ, hδ, hδO⟩ := ColouredRelUnique.exists_pos_forall_mem (O := ⋃ k, O k) hK
    (isOpen_iUnion hO) (g := fun q : ℝ × ℝ => q.1) continuousOn_fst (fun q hq => hq.1.1.1)
    (fun q hq hq0 => by
      obtain ⟨k, hk⟩ := hend q.2 hq.1.2 (by rw [← hq0]; exact hq.2)
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [show q = ((0 : ℝ), cableCentre N k) from Prod.ext hq0 hk]
      exact (hOsub k).1)
  refine ⟨δ, hδ, fun q hq hq1 hqC => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hδO q ⟨hq, hqC⟩ hq1)
  exact ⟨k, (hOsub k).2 ⟨hk, hq⟩ hqC⟩

end FurtherTheory.ColouredRelExists

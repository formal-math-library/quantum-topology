import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Pieces
import Canon.Lemmas.Skein.LadderGraph
import Canon.Skein.StripGraph

/-!
# Planar spines

The proofs draw a banded graph in the plane with coordinates around each vertex and along each edge.
Every such planar spine is an official banded graph in the plane: its discs are the squares of the
vertices, and its strips are the middle parts of the bands.

## Main results

* `spineGraph`: the official banded graph of a planar spine.
* `support_spineGraph`: its set of points.
-/

noncomputable section

open Set Complex Standardisation
open scoped Manifold ContDiff

namespace Published2.Links.Skein

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- The complex plane of the proofs as the Euclidean plane. -/
def euclideanPlane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The coordinates of a point are its real and imaginary part. -/
theorem euclideanPlane_apply (z : ℂ) : euclideanPlane z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [euclideanPlane]

/-- The square around a vertex is a closed disc. -/
theorem nonempty_homeomorph_stdSquare :
    Nonempty (stdSquare ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := _root_.Skein.LadderGraph.box_homeomorph (a₀ := -1) (a₁ := 1) (b₀ := -1) (b₁ := 1)
    (by norm_num) (by norm_num)
  refine ⟨((euclideanPlane.toHomeomorph.image stdSquare).trans (Homeomorph.setCongr ?_)).trans e⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [stdSquare, mem_reProdIm] at hz
    change euclideanPlane z ∈ _
    rw [euclideanPlane_apply]
    exact hz
  · intro hx
    refine ⟨⟨x 0, x 1⟩, hx, ?_⟩
    change euclideanPlane _ = x
    rw [euclideanPlane_apply]
    ext i
    fin_cases i <;> rfl

/-- The official strip lies in the rectangle of the band. -/
theorem symm_mem_bandRect {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Complex.equivRealProdCLM.symm q ∈ bandRect :=
  bandCore_subset hq

/-- Every planar spine of the proofs is an official banded graph in the plane, with the same ends of
the edges. -/
def spineGraph : _root_.Skein.StripGraph (EuclideanSpace ℝ (Fin 2)) nV nE where
  ends := S.ends
  disc v := euclideanPlane '' (S.chart v '' stdSquare)
  strip e q := euclideanPlane (S.band e (Complex.equivRealProdCLM.symm q))
  valence_le v := by
    refine (Finset.card_le_card_of_injOn (fun h : Fin nE × Bool => S.slot h.1 h.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) ?_).trans (by simp)
    rintro ⟨e, b⟩ h ⟨e', b'⟩ h' hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at h h'
    obtain ⟨rfl, rfl⟩ := S.slot_injective (h.trans h'.symm) hs
    rfl
  disc_homeomorph v := by
    obtain ⟨f⟩ := nonempty_homeomorph_stdSquare
    exact ⟨((euclideanPlane.toHomeomorph.image _).symm.trans
      ((S.chart v).toHomeomorph.image stdSquare).symm).trans f⟩
  disjoint_disc v w h := (disjoint_image_iff euclideanPlane.injective).2 (S.disjoint_square v w h)
  contMDiffOn_strip e := by
    obtain ⟨O, -, hO, hc, -⟩ := S.band_embedded e
    exact (euclideanPlane.contDiff.comp_contDiffOn
      (hc.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn
        fun q hq => hO (symm_mem_bandRect hq))).contMDiffOn
  mfderivWithin_strip_injective e q hq := by
    obtain ⟨O, hO, hsub, hc, -, hd⟩ := S.band_embedded e
    have hz := hsub (symm_mem_bandRect hq)
    have hu := (uniqueDiffOn_Icc (one_pos : (0 : ℝ) < 1)).prod
      (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num)) q hq
    have h := euclideanPlane.hasFDerivAt.comp q
      (((hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp q
        Complex.equivRealProdCLM.symm.hasFDerivAt)
    rw [mfderivWithin_eq_fderivWithin]
    erw [h.hasFDerivWithinAt.fderivWithin hu]
    have h' : Function.Injective (fderiv ℝ (S.band e) (Complex.equivRealProdCLM.symm q)) :=
      (LinearMap.equivOfDetNeZero _ (hd _ hz).ne').injective
    exact euclideanPlane.injective.comp (h'.comp Complex.equivRealProdCLM.symm.injective)
  strip_injective e e' q hq q' hq' h := by
    have h := euclideanPlane.injective h
    obtain rfl : e = e' := by
      by_contra he
      exact disjoint_left.1 (S.disjoint_band e e' he) ⟨_, symm_mem_bandRect hq, rfl⟩
        ⟨_, symm_mem_bandRect hq', h.symm⟩
    exact ⟨rfl, Complex.equivRealProdCLM.symm.injective
      (S.injOn_band e (symm_mem_bandRect hq) (symm_mem_bandRect hq') h)⟩
  strip_inter_disc e v := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      obtain ⟨b, hb, h⟩ := S.band_inter_square e v _ (symm_mem_bandRect hq)
        (euclideanPlane.injective.mem_set_image.1 hx)
      refine ⟨b, hb, q.2, hq.2, ?_⟩
      rw [← h]
      rfl
    · rintro ⟨b, rfl, s, hs, rfl⟩
      have hq : ((if b then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨by cases b <;> simp, hs⟩
      refine ⟨⟨_, hq, rfl⟩, mem_image_of_mem _ ?_⟩
      rw [S.band_end e b (z := Complex.equivRealProdCLM.symm (if b then 1 else 0, s))
        ⟨rfl, (symm_mem_bandRect hq).2⟩]
      exact mem_image_of_mem _ (arm_endSegment_mem _ _ ⟨rfl, (symm_mem_bandRect hq).2⟩)

/-- The points of the official banded graph are those of the squares and of the middle parts of the
bands. -/
theorem support_spineGraph : (spineGraph S).support =
    euclideanPlane '' ((⋃ v, S.chart v '' stdSquare) ∪ ⋃ e, S.band e '' bandCore) := by
  rw [_root_.Skein.StripGraph.support, image_union, image_iUnion, image_iUnion]
  refine congrArg (_ ∪ ·) (iUnion_congr fun e => Subset.antisymm ?_ ?_)
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, ⟨_, hq, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(z.re, z.im), hz, rfl⟩

end Published2.Links.Skein

/-
Stated tangles with longer or shorter framing vectors.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CrossPoints

/-!
# Stretched framings

The framing of a stated tangle may be multiplied by a positive number: this gives an isotopic tangle.

## Main definitions and results

* `Published2.Links.StatedTangle.stretch`: a framed point with a longer or shorter vector.
* `Published2.Links.StatedTangle.exists_stretch`: the stretched tangle.
-/

noncomputable section

open Set Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {k : ℝ}

/-- The framed point at the same place whose vector is `k` times as long. -/
def stretch (k : ℝ) (p : FramedPoint F) : FramedPoint F := ⟨p.proj, k • p.vector⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

theorem contMDiffOn_stretch {γ : ℝ → FramedPoint F} {D : Set ℝ}
    (h : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ D) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => stretch k (γ t)) D := by
  refine (contMDiffOn_combination (y := fun t => (γ t).proj) h h (contDiffOn_const (c := k))
    (contDiffOn_const (c := (0 : ℝ)))).congr fun t _ =>
      Canon.Skein.framedPoint_ext rfl ?_
  show k • (γ t).vector = k • (γ t).vector + (0 : ℝ) • (γ t).vector
  module

/-- Stretched framings of a tangle are framings. -/
theorem isTangleBand_stretch {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) (hk : 0 < k) :
    IsTangleBand (fun i t => stretch k (loop i t)) fun j t => stretch k (arc j t) := by
  have hind : ∀ {u v : Vec3}, LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![u, k • v] := by
    intro u v hu
    rw [LinearIndependent.pair_iff] at hu ⊢
    intro s t e
    rw [smul_smul] at e
    exact (hu s (t * k) e).imp_right fun h => (mul_eq_zero.1 h).resolve_right hk.ne'
  refine ⟨⟨fun i => ?_, fun i t => congrArg (stretch k) (h.loops.periodic i t), h.loops.injective,
    fun i t => hind (h.loops.independent i t)⟩, fun j => contMDiffOn_stretch (h.smooth j),
    h.injective, h.disjoint, h.loop_height, h.arc_height, h.loop_interior, h.arc_interior,
    h.end_boundary, h.transverse, fun j t ht => hind (h.independent j t ht), fun j b => ?_,
    h.heights_ne⟩
  · exact contMDiffOn_univ.1 (contMDiffOn_stretch (h.loops.smooth i).contMDiffOn)
  · obtain ⟨c, hc, e⟩ := h.vertical j b
    refine ⟨k * c, mul_pos hk hc, ?_⟩
    show k • (arc j (endTime b)).vector = _
    rw [e, Prod.smul_mk, smul_zero, smul_eq_mul]

/-- **A stretched framing gives an isotopic tangle.** -/
theorem exists_stretch (α : Canon.Skein.StatedTangle F) (hk : 0 < k) :
    ∃ α' : Canon.Skein.StatedTangle F, α.IsIsotopic α' ∧ α'.support = stretch k '' α.support ∧
      α'.statedEnds = α.statedEnds := by
  refine ⟨⟨⟨α.numLoops, α.numArcs, _, _, isTangleBand_stretch α.isTangleBand hk⟩, α.state⟩,
    isIsotopic_of_smul α _ (inv_pos.2 hk) (fun i t => ⟨rfl, ?_⟩) fun j t _ => ⟨rfl, ?_⟩, ?_, rfl⟩
  · exact (inv_smul_smul₀ hk.ne' _).symm
  · exact (inv_smul_smul₀ hk.ne' _).symm
  · simp only [Tangle.support, image_union, image_iUnion, image_image, ← range_comp]
    rfl

end Published2.Links.StatedTangle

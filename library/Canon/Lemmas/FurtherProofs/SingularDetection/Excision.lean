/-
The excision that computes the reduced singular homology of a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.CutSides
import Canon.Lemmas.FurtherProofs.SingularDetection.ExcisionCut
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# From a knot and its meridian to the closure of the knot

The reduced singular homology of a knot is that of the 3-sphere with the knot, a meridian and an arc
between them.  Cutting along a torus about the knot and one about the meridian and glueing crosswise
gives the 3-sphere with the link of two great circles and the closure of the exterior of the knot.

## Main result

* `FurtherProofs.InstantonKnot.IsSeifertMap.exists_torusExcision`
-/

open scoped Manifold ContDiff
open Set Topology Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure InstantonFloer.Admissible FarTopology.Excision
open FurtherProofs.SingularDetection
open SingularInstanton (greatDisk)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- **The excision that computes the reduced homology of a knot**: the 3-sphere with the knot, its
meridian and the arc is cut along the tori about the knot and about the meridian and glued to the
3-sphere with the great Hopf link and to the closure of the exterior of the knot. -/
theorem IsSeifertMap.exists_torusExcision (h : IsSeifertMap T F δ θ)
    (hw : InstantonFloer.IsLinkLocus ∅ (closureCurve T)) :
    ∃ (k l : ℝ → ℝ) (E : TorusExcision (FurtherTheory.fibreDisk T 0 π).arcLink.toTwistedLink
        (greatDisk.arcLink.toTwistedLink.sum (.ofCurve (seifertClosure h).orientation hw))),
      (∀ s, |k s| ≤ 1) ∧ (∀ s, |l s| ≤ 1 / 8) ∧ E.feet = {(1, 1)} ∧
      (∀ q, E.collar' 0 q = Sum.inl (hopfCollar k q)) ∧
      ∀ q, E.collar' 1 q = Sum.inr (closureCollar T l q) := by
  by_contra hgoal
  obtain ⟨m, ε, G, hG⟩ := exists_isPlaneMap
  obtain ⟨k, hk, hk', hk0, hk1, hk2, hU⟩ := exists_collarHeight hG.pos hG.delta_pos
  have hT := h.preservesOrientation
  have ho := preserves_seifertClosure h
  have hmono := strictMono_of_deriv_pos hk'
  have hnorm (s : ℝ) (b : Circle) : ‖(rexp (-k s) : ℂ) * b‖ = rexp (-k s) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have hcol := isCollarPair_tubeChart hG hT hk hk' hU
  have hcol' := isCollarPair_closureChart (hw := hw) hG hT ho hk hk' hU
  have hcore := coreTori_tubeChart (T := T) (m := m) hk0
  have hcore' := coreTori_closureChart (T := T) (m := m) hk0
  have hbij := bijOn_cutMap (T := T) hG
  rw [← hcore, ← hcore'] at hbij
  have hlink : cutMap T m G '' (meridianLink T).link =
      (hopfClosure (seifertClosure h).orientation hw).link := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (cutMap_mem_link_iff hG (hcore ▸ hcol.notMem_coreTori_of_mem_link hy)).2 hy
    · obtain ⟨y, hy, rfl⟩ := hbij.surjOn (hcol'.notMem_coreTori_of_mem_link hx)
      exact ⟨y, (cutMap_mem_link_iff hG (hcore ▸ hy)).1 hx, rfl⟩
  obtain ⟨E, h1, -, h3, -⟩ := exists_torusExcision_of_cut {(1, 1)} _ _ (cutMap T m G) (by simp)
    hcol hcol' (fun y hy => cutMap_spec hG hT ho (hcore ▸ hy)) hbij
    (fun i p s hs => cutMap_tubeChart_of_one_lt hG i p.1 (hU s p.2) (by
      rw [hnorm, Real.one_lt_exp_iff, neg_pos, ← hk0]
      exact hmono hs))
    (fun i p s hs => cutMap_tubeChart_of_lt_one hG i p.1 (hU s p.2) (by
      rw [hnorm, Real.exp_lt_one_iff, neg_lt_zero, ← hk0]
      exact hmono hs))
    hlink fun y hy => cutMap_mem_curve_iff hG (hcore ▸ hy)
  exact hgoal ⟨k, fun s => k s / m, E, hk1, hk2, h1,
    fun q => (congrFun (congrFun h3 0) q).trans (closureChart_zero_eq k q),
    fun q => (congrFun (congrFun h3 1) q).trans (closureChart_one_eq hG.pos.ne' k q)⟩

end FurtherProofs.InstantonKnot

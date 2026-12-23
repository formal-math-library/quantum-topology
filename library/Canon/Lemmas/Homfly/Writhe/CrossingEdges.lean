/-
The linking of the closed-up edges of the standard crossing, for every width.
-/
import Canon.Lemmas.Skein.CrossingModel
import Canon.Lemmas.Analysis.GaussLinking.LocalFormula
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# The edges of the standard crossing pushed to the two sides

The four edges of the standard crossing at distance `δ ∈ (0, 1/4]` from its strands form an
inside pair, and the Gauss linking integral of their cone closures does not depend on `δ`, hence
is `4π`.

## Main results

* `Homfly.Writhe.isInsidePair_crossEdge`: the inside pair.
* `Homfly.Writhe.gaussLinking_crossEdge`: the value `4π`.
-/

noncomputable section

namespace Homfly.Writhe

open Set GaussLinking Skein
open scoped ContDiff

/-- The edges `y = δ` of the upper and `x = -δ` of the lower band of the standard crossing. -/
def crossEdge (δ : ℝ) : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun v => (-3 + 6 * v, δ, hill (-3 + 6 * v)), fun v => (-δ, -3 + 6 * v, -hill (-3 + 6 * v))]

/-- The upper edge. -/
theorem crossEdge_zero (δ v : ℝ) :
    crossEdge δ 0 v = (-3 + 6 * v, δ, hill (-3 + 6 * v)) := rfl

/-- The lower edge. -/
theorem crossEdge_one (δ v : ℝ) :
    crossEdge δ 1 v = (-δ, -3 + 6 * v, -hill (-3 + 6 * v)) := rfl

/-- The edges at distance `1/4` are those of the model crossing. -/
theorem crossEdge_quarter :
    crossEdge (1 / 4) = crossingEdgePos ∧ crossEdge (-(1 / 4)) = crossingEdgeNeg := by
  constructor <;>
  · funext r v
    fin_cases r <;>
      simp [crossEdge, crossingEdgePos_zero, crossingEdgePos_one, crossingEdgeNeg_zero,
        crossingEdgeNeg_one, neg_div]

/-- The edges are twice continuously differentiable. -/
theorem contDiff_crossEdge (δ : ℝ) (r : Fin 2) : ContDiff ℝ 2 (crossEdge δ r) := by
  fin_cases r
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
      (contDiff_const.prodMk contDiff_hill_edgeParam)
  · exact contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
      contDiff_hill_edgeParam.neg)

/-- An edge at distance at most `3` has its points in the cube and meets the faces at its ends. -/
theorem crossEdge_bounds {δ : ℝ} (hδ : |δ| < 3) (r : Fin 2) :
    (∀ v ∈ Icc (0 : ℝ) 1, crossEdge δ r v ∈ cube ∧ |(crossEdge δ r v).2.2| ≤ 1) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, max |(crossEdge δ r v).1| |(crossEdge δ r v).2.1| < 3) ∧
        ∀ v, v = 0 ∨ v = 1 →
          (crossEdge δ r v).2.2 = 0 ∧ max |(crossEdge δ r v).1| |(crossEdge δ r v).2.1| = 3 := by
  have hh : ∀ t : ℝ, |hill t| ≤ 3 := fun t => (abs_hill_le_one t).trans (by norm_num)
  have hin : ∀ v ∈ Icc (0 : ℝ) 1, |-3 + 6 * v| ≤ 3 := fun v hv =>
    abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hlt : ∀ v ∈ Ioo (0 : ℝ) 1, |-3 + 6 * v| < 3 := fun v hv =>
    abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hend : ∀ v : ℝ, v = 0 ∨ v = 1 → |-3 + 6 * v| = 3 := by
    rintro v (rfl | rfl) <;> norm_num
  fin_cases r <;> refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩ <;>
    simp only [crossEdge_zero, crossEdge_one, cube, mem_ofPred_eq, abs_neg, Fin.zero_eta,
      Fin.mk_one]
  · exact ⟨⟨hin v hv, hδ.le, hh _⟩, abs_hill_le_one _⟩
  · exact max_lt (hlt v hv) hδ
  · exact ⟨hill_edgeParam_end hv, by rw [hend v hv, max_eq_left hδ.le]⟩
  · exact ⟨⟨hδ.le, hin v hv, hh _⟩, abs_hill_le_one _⟩
  · exact max_lt hδ (hlt v hv)
  · exact ⟨by rw [hill_edgeParam_end hv, neg_zero], by rw [hend v hv, max_eq_right hδ.le]⟩

/-- The edges on the two sides form an inside pair. -/
theorem isInsidePair_crossEdge {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    IsInsidePair (crossEdge δ) (crossEdge (-δ)) := by
  have hp : |δ| < 3 := by rw [abs_of_pos hδ]; linarith
  have hn : |-δ| < 3 := by rw [abs_neg]; exact hp
  have hhill : 0 < hill δ ∧ 0 < hill (-δ) :=
    ⟨hill_pos (by nlinarith), hill_pos (by nlinarith)⟩
  have hne : ∀ r r', ∀ u v : ℝ, crossEdge δ r u ≠ crossEdge (-δ) r' v := by
    intro r r' u v h
    fin_cases r <;> fin_cases r' <;>
      simp only [crossEdge_zero, crossEdge_one, neg_neg, Prod.mk.injEq, Fin.zero_eta,
        Fin.mk_one] at h
    · linarith [h.2.1]
    · obtain ⟨h1, h2, h3⟩ := h
      rw [h1, ← h2] at h3
      linarith [hhill.1]
    · obtain ⟨h1, h2, h3⟩ := h
      rw [h2, ← h1] at h3
      linarith [hhill.2]
    · linarith [h.1]
  refine ⟨contDiff_crossEdge δ, contDiff_crossEdge (-δ), fun r => (crossEdge_bounds hp r).1,
    fun r => (crossEdge_bounds hn r).1, fun r => (crossEdge_bounds hp r).2.1,
    fun r => (crossEdge_bounds hn r).2.1, fun r => (crossEdge_bounds hp r).2.2,
    fun r => (crossEdge_bounds hn r).2.2, fun r r' u _ v _ => hne r r' u v,
    fun r r' u v hu hv h => ?_⟩
  have h1 := ((crossEdge_bounds hp r).2.2 u hu).1
  have h2 := ((crossEdge_bounds hn r').2.2 v hv).1
  simp only [Prod.mk.injEq] at h
  exact hne r r' u v (Prod.ext h.1 (Prod.ext h.2 (h1.trans h2.symm)))

/-- The closed-up edges depend affinely on the width. -/
theorem chain_closure_crossEdge (σ δ t : ℝ) :
    chain (GaussLinking.closure (crossEdge δ) σ) t =
      chain (GaussLinking.closure (crossEdge 0) σ) t +
        δ • (chain (GaussLinking.closure (crossEdge 1) σ) t -
          chain (GaussLinking.closure (crossEdge 0) σ) t) := by
  have h : ∀ (q : ZMod 6) (w : ℝ), GaussLinking.closure (crossEdge δ) σ q w =
      GaussLinking.closure (crossEdge 0) σ q w +
        δ • (GaussLinking.closure (crossEdge 1) σ q w -
          GaussLinking.closure (crossEdge 0) σ q w) := by
    intro q w
    have : ∀ q : Fin 6, GaussLinking.closure (crossEdge δ) σ q w =
        GaussLinking.closure (crossEdge 0) σ q w +
          δ • (GaussLinking.closure (crossEdge 1) σ q w -
            GaussLinking.closure (crossEdge 0) σ q w) := by
      intro q
      fin_cases q <;>
        simp [GaussLinking.closure, cone, crossEdge] <;> ring
    exact this q
  simp only [chain, h]

/-- The closed-up edges are twice continuously differentiable in width and parameter. -/
theorem contDiff_chain_crossEdge (σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => chain (GaussLinking.closure (crossEdge (f p.1)) σ) p.2 := by
  have hc : ∀ δ, |δ| < 3 → ContDiff ℝ 2 (chain (GaussLinking.closure (crossEdge δ) σ)) :=
    fun δ hδ => contDiff_chain (n := 2)
      (fun q => contDiff_closure σ (by norm_cast) (contDiff_crossEdge δ) q)
      (closure_junction σ fun r v hv => ((crossEdge_bounds hδ r).2.2 v hv).1)
  simp only [chain_closure_crossEdge σ (f _)]
  exact ((hc 0 (by norm_num)).comp contDiff_snd).add ((hf.comp contDiff_fst).smul
    (((hc 1 (by norm_num)).comp contDiff_snd).sub ((hc 0 (by norm_num)).comp contDiff_snd)))

/-- **The linking of the closed-up edges is `4π`.** -/
theorem gaussLinking_crossEdge {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    gaussLinking 1 (fun s => chain (GaussLinking.closure (crossEdge δ) 1) s)
      (fun t => chain (GaussLinking.closure (crossEdge (-δ)) (-1)) t) = 4 * Real.pi := by
  have h := gaussLinking_eq_of_disjoint_on_uIcc
    (c₁ := fun u s => chain (GaussLinking.closure (crossEdge u) 1) s)
    (c₂ := fun u t => chain (GaussLinking.closure (crossEdge (-u)) (-1)) t)
    (contDiff_chain_crossEdge 1 contDiff_id) (contDiff_chain_crossEdge (-1) contDiff_id.neg)
    (fun u => chain_periodic _) (fun u => chain_periodic _) (u := δ) (u' := 1 / 4)
    (fun u hu s t e => by
      rw [uIcc_of_le hδ'] at hu
      obtain ⟨q, a, ha, e1⟩ := exists_chain_eq (GaussLinking.closure (crossEdge u) 1) s
      obtain ⟨q', b, hb, e2⟩ := exists_chain_eq (GaussLinking.closure (crossEdge (-u)) (-1)) t
      exact (isInsidePair_crossEdge (lt_of_lt_of_le hδ hu.1) hu.2).closure_ne q q' ha hb
        (e1.symm.trans (e.trans e2)))
  rw [h, crossEdge_quarter.1, crossEdge_quarter.2]
  have hid : ∀ p : ℝ × ℝ × ℝ, 0 < (1 : ℝ) * det3 (fderiv ℝ id p (1, 0, 0))
      (fderiv ℝ id p (0, 1, 0)) (fderiv ℝ id p (0, 0, 1)) := by
    intro p
    simp [det3]
  simpa using gaussLinking_closure_crossingEdge (Φ := id) contDiff_id (injOn_id _) hid

end Homfly.Writhe

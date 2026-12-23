/-
Renaming the darts of a graph in the sphere, and the graph with one edge between the poles.
-/
import Canon.Surface.EmbeddedSphereGraph
import Canon.Lemmas.Surface.SphereTheta

/-!
# A graph with one edge in the sphere

* `Published2.SphereGraph.rename`: a graph in the sphere with other names for its darts.
* `Published2.SphereGraph.segment`: half of a great circle between the poles.
-/

namespace Published2.SphereGraph

open Surface Set Metric Real EmbeddedSphereGraphExamples

variable {V D D' : Type*}

/-- A graph in the sphere with other names for its darts. -/
def rename (G : EmbeddedSphereGraph V D) (e : D' ≃ D) : EmbeddedSphereGraph V D' where
  chart := G.chart
  contDiffOn_chart := G.contDiffOn_chart
  injOn_chart := G.injOn_chart
  tripleProduct_pos := G.tripleProduct_pos
  disjoint_chart := G.disjoint_chart
  base d := G.base (e d)
  direction d := G.direction (e d)
  direction_injective h h' := e.injective (G.direction_injective h h')
  flip := (e.trans G.flip).trans e.symm
  flip_flip d := by simp [G.flip_flip]
  flip_ne d h := G.flip_ne (e d) (by simpa [Equiv.symm_apply_eq] using h)
  rotation := (e.trans G.rotation).trans e.symm
  base_rotation d := by simp [G.base_rotation]
  rotation_next d := by
    obtain ⟨θ, hθ, h1, h2⟩ := G.rotation_next (e d)
    exact ⟨θ, hθ, by simpa using h1, fun d' => h2 (e d')⟩
  arc d := G.arc (e d)
  continuousOn_arc d := G.continuousOn_arc (e d)
  contDiffOn_arc d := G.contDiffOn_arc (e d)
  deriv_arc_ne_zero d := G.deriv_arc_ne_zero (e d)
  arc_zero d := G.arc_zero (e d)
  arc_flip d := by simpa using G.arc_flip (e d)
  eq_of_arc_eq hs ht h := (G.eq_of_arc_eq hs ht h).imp (.imp_left (e.injective ·))
    (.imp_left fun h => by simp [← h])
  exists_radius d := G.exists_radius (e d)
  mem_radius v w hw d t ht h := by
    obtain ⟨d', h1, h2⟩ := G.mem_radius v w hw (e d) t ht h
    exact ⟨e.symm d', by simpa using h1, by simpa using h2⟩

/-- Half of a great circle, with the poles as vertices. -/
noncomputable def segment : EmbeddedSphereGraph Bool (Bool × ZMod 1) where
  chart := SphereTheta.chart
  contDiffOn_chart := SphereTheta.contDiffOn_chart
  injOn_chart := SphereTheta.injOn_chart
  tripleProduct_pos v _ hw := SphereTheta.det_chart_pos v hw
  disjoint_chart := SphereTheta.disjoint_chart
  base := Prod.fst
  direction _ := 1
  direction_injective h _ := Prod.ext h (Subsingleton.elim _ _)
  flip := Equiv.prodCongr Equiv.boolNot (Equiv.refl _)
  flip_flip := by decide
  flip_ne := by decide
  rotation := Equiv.refl _
  base_rotation _ := rfl
  rotation_next d := by
    refine ⟨2 * π, ⟨by positivity, le_rfl⟩, by simp, fun e _ φ hφ h => ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp φ = Circle.exp 0 by simpa using h.symm)
    have h0 : (0 : ℝ) < k := by nlinarith [hφ.1, pi_pos]
    have h1 : (k : ℝ) < 1 := by nlinarith [hφ.2, pi_pos]
    have h0' : 0 < k := by exact_mod_cast h0
    have h1' : k < 1 := by exact_mod_cast h1
    omega
  arc d := SphereTheta.arc (d.1, 0)
  continuousOn_arc d := SphereTheta.continuousOn_arc _
  contDiffOn_arc d := SphereTheta.contDiffOn_arc _
  deriv_arc_ne_zero d _ ht := SphereTheta.deriv_arc_ne_zero _ ht
  arc_zero d := SphereTheta.arc_zero _
  arc_flip d t _ := SphereTheta.arc_flip (d.1, 0) t
  eq_of_arc_eq {d e s t} hs ht h := by
    refine (SphereTheta.eq_of_arc_eq hs ht h).imp (.imp_left fun h => ?_) (.imp_left fun h => ?_)
    · exact Prod.ext (Prod.ext_iff.1 h).1 (Subsingleton.elim _ _)
    · exact Prod.ext (Prod.ext_iff.1 h).1 (Subsingleton.elim _ _)
  exists_radius d := by
    simpa [SphereTheta.direction] using SphereTheta.exists_radius (d.1, 0)
  mem_radius v w hw d t ht h := by
    have hv := congrArg Subtype.val h
    rw [SphereTheta.chart_val v hw, SphereTheta.arc_val] at hv
    have h0 : w.re / 2 = sin (π * t) := by
      simpa [vec, SphereTheta.midX] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
    have h1 : w.im = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
      cases v <;> simpa [vec, SphereTheta.midY, SphereTheta.sign] using this
    have hpos : 0 < sin (π * t) :=
      sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (by nlinarith [pi_pos, ht.2])
    have hw' : w = (w.re : ℂ) := Complex.ext rfl h1
    refine ⟨(v, 0), rfl, w.re, ⟨by linarith, ?_⟩, by simpa using hw'⟩
    exact (le_abs_self _).trans_lt ((Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))

end Published2.SphereGraph

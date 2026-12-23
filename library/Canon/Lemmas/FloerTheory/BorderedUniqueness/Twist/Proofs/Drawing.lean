/-
The twisted diagram with a finger of the loop of the vertical axis.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Sources

/-!
# The drawing of the fingered twisted code

A bordered diagram with a code and a straight collar of the first annulus gives, for the shear of
the parametrisation that acts on the lattice as `(p, q) ↦ (p, p + q)`, a diagram on the same
surface whose code is the fingered twisted one.  Its regions away from the base point are discs
with corners when the old ones are.

## Main results

* `FloerTheory.BorderedUniqueness.exists_twisted_diagram`: the twisted diagram.
-/

open Set Topology BorderedFloer BorderedFloer.GeometricTwist HeegaardFloer
  FloerTheory.BorderedUniqueness.FingerDrawing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g m n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M}
  {C U : Set M} {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M}
  {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z : M}

/-- **The twisted diagram.**  A nice diagram with a code and a straight collar, and a finger past
the crossings before the first marked one, give a diagram of the sheared parametrisation with the
fingered twisted code, whose regions away from the base point are discs with corners. -/
theorem exists_twisted_diagram (hd : IsBorderedDiagramOf bd φ g C U a b l)
    (hc : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c z)
    (hreg : ∀ y ∈ (C ∩ U) \ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)),
      z ∉ region (C ∩ U) (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y →
        Nonempty (region (C ∩ U) (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y ≃ₜ
          Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆
            region (C ∩ U) (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y)
    (hconn : IsPreconnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))))
    (hDa : ∀ i (x : Metric.closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u → D i x = a i u)
    (hGl : ∀ s u, G s (u, 0) = l s u)
    (W : AnnulusCollar bd φ C U D G w) (s : TwistSite p₀ edge low P n) {θ : ℕ → ℝ}
    (hW : IsStraight W b pt c s θ) {R : ℕ} (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P) :
    ∃ (T : ℝ × ℝ ≃ₜ ℝ × ℝ) (a' : Fin g → Circle → M) (l' : Fin 2 → Circle → M)
      (pt' : Fin (m + n + (R + R)) → M)
      (c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ) (z' : M),
      IsTorusChange T ∧ (∀ p, T (latticePoint p) = latticePoint (p.1, p.1 + p.2)) ∧
      IsBorderedDiagramOf bd (φ ∘ T) g C U a' b l' ∧
      IsPreconnected ((C ∩ U) \ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s))) ∧
      IsBorderedCodeAt (C ∩ U) a' b l' (kept R (old n p₀)) (fingerEdge s R) (fingerLow s R)
        (fingerUp s R up) (fingerMarked s R) pt' c' z' ∧
      ∀ y ∈ (C ∩ U) \ (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ ⋃ j, range (b j)),
      z' ∉ region (C ∩ U) (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ ⋃ j, range (b j)) y →
        Nonempty (region (C ∩ U) (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ ⋃ j, range (b j)) y
          ≃ₜ Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin (m + n + (R + R)) × ZMod 4, cornerSet (c' d.1) d.2 ⊆
            region (C ∩ U) (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ ⋃ j, range (b j)) y := by
  have hS : IsSetting W a b l pt c z s up θ R := ⟨hd, hc, hGl, hDa, hW, hR⟩
  obtain ⟨η, r, L, c', hC⟩ := hS.exists_isCharts
  have h := hS.knots
  set l' := movedLoops W h l
  set z' := stretchMap W n R θ z
  have hcode : IsBorderedCodeAt (C ∩ U) a b l' (kept R (old n p₀)) (fingerEdge s R)
      (fingerLow s R) (fingerUp s R up) (fingerMarked s R) (newPoint (n := n) W pt R θ) c' z' :=
    ⟨hS.newPoint_spec, hS.curves_spec, fun q => hS.chart_spec hC q, hS.loops_start hC,
      hS.areCoherentlyOriented hC,
      fun d => ⟨fingerEdge_fingerEdge s R hR d,
        fingerEdge_ne s (fun d => (hc.2.2.2.2.2.1 d).2.1) hR d, hS.hasArc_fingerEdge hC d⟩,
      (hS.fingerMarked_iff hC hRP (kept R (old n p₀), 0)).1
        ((mem_fingerMarked s R).2 ⟨(p₀, 0), s.zero_mem, by
        have := fingerSource_inFinger_zero s R
        rwa [inFinger, near_zero, nearEnd_zero] at this⟩),
      fun d => hS.fingerMarked_iff hC hRP d⟩
  refine ⟨collarShear W, a, l', newPoint (n := n) W pt R θ, c', z', isTorusChange_shear ..,
    shear_latticePoint _ _ _, hS.isBorderedDiagram_moved hC, hS.isPreconnected_compl_moved hconn,
    hcode, fun y hy hz =>
      ⟨hS.nonempty_homeomorph_region hC hRP (fun x hx hx' => (hreg x hx hx').1) hy hz,
        hS.exists_corner_subset hC hRP (fun x hx hx' => (hreg x hx hx').2) hy hz⟩⟩

end FloerTheory.BorderedUniqueness

end

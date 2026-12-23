/-
The readings of a rectangle and of the turned rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BoundedChange
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Points
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCovering

/-!
# The readings of a rectangle and of the turned one

The coefficient of the derivative along a section is a bounded field of square `-1`.  If a
rectangle of the dual height and its turn are read in two chart families then the two sections
have the same values at corresponding points and are smooth inside, so the change from the first
family, read in an extension of the turn, to the second is bounded along them.

## Main results

* `FloerTheory.RectangleSigns.isPuncturedTerm_lead`: the coefficient along a section.
* `FloerTheory.RectangleSigns.exists_turnedReading`: the bounded change between the readings.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The coefficient of the derivative along a section** is a bounded field of square `-1`. -/
theorem isPuncturedTerm_lead {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {C : Finset ℝ} {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
    (h : Punctured.IsPuncturedCoeff C U ρ R a b) {c : P} (hc : c ∈ U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hC : IsSpaced C} {ξ : Punctured.PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    Punctured.IsPuncturedTerm (fun x => a x (c, Punctured.rep ξ x) - Gauge.mulI d) ∧
      ∀ x ∈ interior strip, ∀ w,
        a x (c, Punctured.rep ξ x) (a x (c, Punctured.rep ξ x) w) = -w := by
  obtain ⟨r, hr, hle⟩ := hξ
  have hm : ∀ x, Punctured.rep ξ x ∈ ball (0 : Fin d → ℂ) ρ := fun x =>
    mem_ball_zero_iff.2 ((hle x).trans_lt hr)
  obtain ⟨B, hB⟩ := h.bounded_lead {c} (singleton_subset_iff.2 hc) isCompact_singleton r hr 0
  refine ⟨⟨(((h.contDiffOn_lead.continuousOn.comp
    (continuousOn_id.prodMk (continuousOn_const.prodMk (Punctured.continuousOn_rep ξ)))
      fun x hx => ⟨hx, hc, hm x⟩).mono Punctured.interior_strip_subset).sub continuousOn_const),
    B + ‖Gauge.mulI d‖, fun x hx => (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)⟩,
    fun x hx => h.sq_lead x (Punctured.interior_strip_subset hx) _ ⟨hc, hm x⟩⟩
  have := hB x (Punctured.interior_strip_subset hx) (c, Punctured.rep ξ x)
    ⟨rfl, mem_closedBall_zero_iff.2 (hle x)⟩
  rwa [norm_iteratedFDeriv_zero] at this

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {k : ℝ}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}

/-- **The change between the readings of a rectangle and of its turn.**  There are an extension
`g` of the turn and chart data of the two readings such that the change from the first family
read at `g` to the second is bounded along the sections, with bounded inverse. -/
theorem exists_turnedReading (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    {ξ : RectangleW d hk'} {ξ' : RectangleW d hk}
    (hr : IsRectangleReading a b c e J q hk' Φ Ψ 0 ξ)
    (hr' : IsRectangleReading b c e a (turnedFamily J) (turnPair q) hk Φ' Ψ' 0 ξ') :
    ∃ (x y z v : SymmetricProductSpace S d) (V V' : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ ρ' R R' : ℝ) (O : Set (ℝ × ℝ))
      (g : ℝ × ℝ → ℝ × ℝ),
      IsRectangleChart (torus fun i => range (a i)) (torus fun i => range (b i))
        (torus fun i => range (c i)) (torus fun i => range (e i)) (dualHeight k) x y z v Φ Ψ V W
        ρ R ∧
      IsRectangleChart (torus fun i => range (b i)) (torus fun i => range (c i))
        (torus fun i => range (e i)) (torus fun i => range (a i)) k y z v x Φ' Ψ' V' W' ρ' R' ∧
      IsOpen O ∧ Punctured.puncturedStrip ({0, k} : Finset ℝ) ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
      EqOn g (holoMap (turnStrip k)) (Punctured.puncturedStrip ({0, k} : Finset ℝ)) ∧
      (∃ r < ρ, ∀ p, ‖Punctured.rep ξ p‖ ≤ r) ∧ (∃ r < ρ', ∀ p, ‖Punctured.rep ξ' p‖ ≤ r) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ∀ u w, J (dualHeight k, ζ) u (J (dualHeight k, ζ) u w) = -w) ∧
      ContDiffOn ℝ ∞ (Punctured.rep (turnSections hk hk' ξ)) (interior strip) ∧
      ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip) ∧
      rectangleEquation (dualHeight k) Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, 0), ξ) = 0 ∧
      Punctured.IsBoundedChange (fun p => Φ (g p.1, p.2)) Ψ'
          (Prod.fst ⁻¹' O ∩ (fun p : (ℝ × ℝ) × (Fin d → ℂ) => (g p.1, p.2)) ⁻¹' V) W'
          (turnSections hk hk' ξ) ξ' ∧
        (∀ p ∈ GLUA.transitionDomain (fun p => Φ (g p.1, p.2))
            (Prod.fst ⁻¹' O ∩ (fun p : (ℝ × ℝ) × (Fin d → ℂ) => (g p.1, p.2)) ⁻¹' V) W',
          (Punctured.fibreField (GLUA.transition (fun p => Φ (g p.1, p.2)) Ψ') p).IsInvertible) ∧
        ∃ B : ℝ, ∀ x ∈ interior strip,
          let F := fun p =>
            (Punctured.fibreField (GLUA.transition (fun p => Φ (g p.1, p.2)) Ψ') p).inverse
          let p := (x, Punctured.rep (turnSections hk hk' ξ) x)
          ‖F p‖ ≤ B ∧ ‖(fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
            Punctured.scale ({0, k} : Finset ℝ) x *
              ‖(fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  have hk0 := pos_of_fifth_le hk
  obtain ⟨x, y, z, v, V, W, ρ, R, hsm, hc, hq, -, hs, h0⟩ := hr
  obtain ⟨x', y', z', v', V', W', ρ', R', hsm', hc', hq', -, hs', -⟩ := hr'
  rw [add_zero] at hq
  have he := fun m => (apply_rectangleVertex hsm'.2.1 m).symm.trans
    (apply_rectangleVertex (u := (turnPair q).2) (boundaryIn_turn hsm.1 hsm.2.1) m)
  obtain rfl : x' = y := he 0
  obtain rfl : y' = z := he 1
  obtain rfl : z' = v := he 2
  obtain rfl : v' = x := he 3
  obtain ⟨O, g, hO, hsub, hg, hgc⟩ := exists_extension_turnStrip k
  have hξ := hs.exists_norm_le
  have hξ' := hs'.exists_norm_le
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ rectangleCorners q.1 := fun w hw =>
    ⟨ball_subset_closedBall hw, Set.disjoint_left.1 (disjoint_ball_rectangleCorners q.1) hw⟩
  have hball' : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ rectangleCorners (turnPair q).1 := fun w hw =>
    ⟨ball_subset_closedBall hw,
      Set.disjoint_left.1 (disjoint_ball_rectangleCorners (turnPair q).1) hw⟩
  have hsξ : ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip) :=
    (hc.contDiffOn_rep_band hs (contMDiffOn_stripForm_openStrip
      (hsm.2.2.smooth.mono hball))).mono Punctured.interior_strip_eq_openStrip.subset
  have hsξ' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip) :=
    (hc'.contDiffOn_rep_band hs' (contMDiffOn_stripForm_openStrip
      (hsm'.2.2.smooth.mono hball'))).mono Punctured.interior_strip_eq_openStrip.subset
  have hsη : ContDiffOn ℝ ∞ (Punctured.rep (turnSections hk hk' ξ)) (interior strip) := by
    refine (hsξ.comp ((hg.mono (Punctured.interior_strip_subset.trans hsub)).congr
      fun p hp => (hgc (Punctured.interior_strip_subset hp)).symm) fun p hp => ?_).congr
        fun p hp => rep_turnSections ξ (Punctured.interior_strip_subset hp)
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_turnStrip (mem_interior_strip_iff.1 hp)
  have heq : ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Φ' (p, Punctured.rep ξ' p) =
        Φ (holoMap (turnStrip k) p, Punctured.rep ξ (holoMap (turnStrip k) p)) := fun p hp => by
    rw [← (isBandSection_zero.1 hs').2 p (rectangleStrip_eq k ▸ hp),
      stripForm_turnPair hk0 hq hp]
    exact (isBandSection_zero.1 hs).2 _
      (rectangleStrip_eq (dualHeight k) ▸ mapsTo_turnStrip_puncturedStrip hk0 hp)
  exact ⟨v', x', y', z', V, V', W, W', ρ, ρ', R, R', O, g, hc, hc', hO, hsub, hg, hgc, hξ, hξ',
    fun ζ hζ u w => by simpa [hq] using hsm.2.2.sq ζ hζ u w, hsη, hsξ', h0,
    isBoundedChange_turnStrip hk hk' hc hc' hO hsub hg hgc hξ hξ' heq⟩

end FloerTheory.RectangleSigns

end

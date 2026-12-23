/-
The gauge of a rectangle that two gauges of triangles with a common end glue to.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Turn
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.EndReading
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GaugedPiece
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedStrip
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData

/-!
# The glued gauge

Two sections along joined chart families that vanish late, with gauges of the triangles of a
framed quadruple that stand still with one value at the common end, the second shifted by the turn
of the first, glue to a section of the glued chart family with a gauge of the rectangle.  Its shift
is that of the second gauge.

## Main results

* `FloerTheory.RectangleSigns.glueTop_eq_left`, `FloerTheory.RectangleSigns.glueTop_eq_right`: the
  glued chart family near the two pieces.
* `FloerTheory.RectangleSigns.isRectangleGauge_glue`: the gauge.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.GLUB (fibreDeriv)
open FloerAnalysis.IndexBridge (chartI chartI_eq)
open FloerAnalysis.Punctured (moveTime glueShift)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint IsOverTriangle)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The fields stand still with one value beyond the height `S` at the common end: the first at
the end above, the second at the end below. -/
def IsJoinedBeyond {Y : Type*} (S : ℝ) (f₁ f₂ : ℝ × ℝ → Y) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, S ≤ t → t' ≤ -S →
    f₁ (s, t) = f₁ (s, S) ∧ f₂ (s, t') = f₁ (s, S)

/-- Joined fields glue to the first below the neck and to the second moved above it. -/
theorem IsJoinedBeyond.glueField_eq {Y : Type*} {S T : ℝ} {f₁ f₂ : ℝ × ℝ → Y}
    (h : IsJoinedBeyond S f₁ f₂) (hST : S ≤ T) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    (q.2 ≤ 2 * T - S → glueField T f₁ f₂ q = f₁ q) ∧
      (S ≤ q.2 → glueField T f₁ f₂ q = f₂ (moveTime (2 * T) q)) := by
  obtain ⟨s, t⟩ := q
  simp only [glueField, Punctured.glueShift, cond_true, moveTime] at *
  refine ⟨fun ht => ?_, fun ht => ?_⟩ <;> split_ifs with h1
  · rfl
  · rw [not_le] at h1
    exact ((h s hq t (t - 2 * T) (by linarith) (by linarith)).2).trans
      (h s hq t (-S) (by linarith) le_rfl).1.symm
  · exact ((h s hq t (t - 2 * T) ht (by linarith)).1).trans
      (h s hq t (t - 2 * T) ht (by linarith)).2.symm
  · rfl

variable {Ta Tb Tc Td : Set X} {x y w z v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R T : ℝ}
  (h : IsJoinedPair Ta Tb Tc Td x y w z v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
include h

/-- Near a point of the first piece below the neck the glued chart family is the first one. -/
theorem glueTop_eq_left {q : ℝ × ℝ} (hq : q ∈ FloerAnalysis.triangleStrip)
    (ht : q.2 < 2 * T - R) {u : Fin d → ℂ} (hu : u ∈ ball (0 : Fin d → ℂ) ρ) :
    glueTop T Φ₁ Φ₂ (q, u) = Φ₁ (q, u) ∧
      fibreDeriv (glueTop T Φ₁ Φ₂) (q, u) = fibreDeriv Φ₁ (q, u) := by
  have hm : (q, u) ∈ V₁ := h.fst.subset_source ⟨hq, hu⟩
  refine ⟨glueTop_left h.agree ht hm, ?_⟩
  have he := glueTop_eventuallyEq_left (T := T) h.agree h.fst.isOpen_source (q := (q, u)) ht hm
  simp only [fibreDeriv, GLUB.flatDeriv, he.mfderiv_eq]

/-- Near a point of the second piece above the neck the glued chart family is the second one,
moved. -/
theorem glueTop_eq_right {q : ℝ × ℝ} (hq : moveTime (2 * T) q ∈ FloerAnalysis.triangleStrip)
    (ht : R < q.2) {u : Fin d → ℂ} (hu : u ∈ ball (0 : Fin d → ℂ) ρ) :
    glueTop T Φ₁ Φ₂ (q, u) = Φ₂ (moveTime (2 * T) q, u) ∧
      fibreDeriv (glueTop T Φ₁ Φ₂) (q, u) = fibreDeriv Φ₂ (moveTime (2 * T) q, u) := by
  have e : ∀ a : ℝ × ℝ, a + (0, -(2 * T)) = moveTime (2 * T) a := fun a => by
    ext <;> simp [moveTime, sub_eq_add_neg]
  have hm : ((q, u).1 + (0, -(2 * T)), u) ∈ V₂ := by
    rw [e]
    exact h.snd.subset_source ⟨hq, hu⟩
  refine ⟨by rw [glueTop_right h.agree (q := (q, u)) ht hm, e], ?_⟩
  have he := glueTop_eventuallyEq_right (T := T) (q := (q, u)) h.agree h.snd.isOpen_source ht hm
  have hd := (h.snd.contMDiffOn.contMDiffAt
    (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  have key := fibreDeriv_comp_base (Φ := Φ₂) (g := fun a : ℝ × ℝ => a + (0, -(2 * T)))
    (q := (q, u)) (contDiff_id.add contDiff_const) hd
  simp only [fibreDeriv, GLUB.flatDeriv, he.mfderiv_eq] at key ⊢
  rw [← e]
  exact key

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {K₁ K₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ₁ : FloerAnalysis.TriangleClass Ta Tb Tc x y w}
  {ψ₂ : FloerAnalysis.TriangleClass Ta Tc Td w z v} {k₁ k₂ : ℤ}
  {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {G₁ G₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {N S : ℝ}

/-- **The glued gauge.** -/
theorem isRectangleGauge_glue (hK₁ : IsSettledTriangleFamily Ta Tb Tc K₁)
    (hK₂ : IsSettledTriangleFamily Ta Tc Td K₂)
    (hr₁ : IsOverTriangle (triangleRep Φ₁ K₁ f₁) K₁ ψ₁)
    (hr₂ : IsOverTriangle (triangleRep Φ₂ K₂ f₂) K₂ ψ₂)
    (hG₁ : IsTriangleGauge F.abc (scaledTriangleRep (triangleRep Φ₁ K₁ f₁) K₁ 0) x y w k₁ G₁)
    (hG₂ : IsTriangleGauge (F.acd.turnFirst k₁) (scaledTriangleRep (triangleRep Φ₂ K₂ f₂) K₂ 0)
      w z v k₂ G₂)
    (hsmall : ∀ p, ‖f₁ p‖ < ρ ∧ ‖f₂ p‖ < ρ)
    (hreal : ∀ p ∈ FloerAnalysis.triangleStrip, p.1 = 0 ∨ p.1 = 1 →
      f₁ p ∈ realVectors d ∧ f₂ p ∈ realVectors d)
    (hN : 1 ≤ N) (hRN : R < N)
    (hzero : ∀ p ∈ FloerAnalysis.triangleStrip, (N ≤ |p.2| ∨ (cornerCoord p).2 ≤ -N) →
      f₁ p = 0 ∧ f₂ p = 0)
    (hfS : IsJoinedBeyond S f₁ f₂) (hGS : IsJoinedBeyond S G₁ G₂)
    (hS : R + 1 ≤ S) (hST : S + 1 ≤ T) :
    IsRectangleGauge F (2 * T) (glueTop T Φ₁ Φ₂) x y z v k₂ (glueField T f₁ f₂)
      (glueField T G₁ G₂) := by
  have hR0 := h.fst.time_nonneg
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set h₂ := 2 * T with hh₂
  set fg := glueField T f₁ f₂
  set Gg := glueField T G₁ G₂
  set Φg := glueTop T Φ₁ Φ₂
  -- the two sides
  have hmemL : ∀ p ∈ rectangleStrip h₂, p ∈ FloerAnalysis.triangleStrip := fun p hp =>
    (mem_triangleStrip_of_rectangleStrip hp).1
  have hmemR : ∀ p ∈ rectangleStrip h₂, moveTime h₂ p ∈ FloerAnalysis.triangleStrip :=
      fun p hp => by
    have e : moveTime h₂ p = p + (0, -h₂) := by ext <;> simp [moveTime, sub_eq_add_neg]
    exact e ▸ (mem_triangleStrip_of_rectangleStrip hp).2
  have hball : ∀ p, f₁ p ∈ ball (0 : Fin d → ℂ) ρ ∧ f₂ p ∈ ball (0 : Fin d → ℂ) ρ := fun p =>
    ⟨mem_ball_zero_iff.2 (hsmall p).1, mem_ball_zero_iff.2 (hsmall p).2⟩
  have hleft : ∀ p ∈ rectangleStrip h₂, p.2 < h₂ - S → fg p = f₁ p ∧ Gg p = G₁ p ∧
      Φg (p, fg p) = Φ₁ (p, f₁ p) ∧ fibreDeriv Φg (p, fg p) = fibreDeriv Φ₁ (p, f₁ p) := by
    intro p hp ht
    have e := (hfS.glueField_eq (T := T) (by linarith) hp.1.1).1 ht.le
    obtain ⟨e₁, e₂⟩ := glueTop_eq_left (T := T) h (hmemL p hp)
      (show p.2 < 2 * T - R by linarith) (hball p).1
    exact ⟨e, (hGS.glueField_eq (by linarith) hp.1.1).1 ht.le,
      by rw [show fg p = _ from e]; exact e₁,
      by rw [show fg p = _ from e]; exact e₂⟩
  have hright : ∀ p ∈ rectangleStrip h₂, S < p.2 → fg p = f₂ (moveTime h₂ p) ∧
      Gg p = G₂ (moveTime h₂ p) ∧ Φg (p, fg p) = Φ₂ (moveTime h₂ p, f₂ (moveTime h₂ p)) ∧
      fibreDeriv Φg (p, fg p) = fibreDeriv Φ₂ (moveTime h₂ p, f₂ (moveTime h₂ p)) := by
    intro p hp ht
    have e := (hfS.glueField_eq (T := T) (by linarith) hp.1.1).2 ht.le
    obtain ⟨e₁, e₂⟩ := glueTop_eq_right (T := T) h (hmemR p hp)
      (show R < p.2 by linarith) (hball _).2
    exact ⟨e, (hGS.glueField_eq (by linarith) hp.1.1).2 ht.le,
      by rw [show fg p = _ from e]; exact e₁,
      by rw [show fg p = _ from e]; exact e₂⟩
  have hside : ∀ p : ℝ × ℝ, p.2 < h₂ - S ∨ S < p.2 := fun p =>
    (lt_or_ge p.2 (h₂ - S)).imp id fun ht => by linarith
  have hunit : ∀ {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {q}, (fibreDeriv Φ q).IsInvertible →
      IsUnit (fibreDeriv Φ q) := fun hi => IndexBridge.isUnit_of_isInvertible hi
  -- a gauge of a piece is complex linear after the fibre derivative
  have hcomm : ∀ {D G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsUnit D →
      (∀ u, D (G (Complex.I • u)) = Complex.I • D (G u)) →
      G * Gauge.mulI d = Ring.inverse D * (Gauge.mulI d * D) * G := fun {D G} hD hI => by
    have e : D * (G * Gauge.mulI d) = Gauge.mulI d * (D * G) := ContinuousLinearMap.ext hI
    rw [mul_assoc, mul_assoc, ← e, ← mul_assoc, Ring.inverse_mul_cancel _ hD, one_mul]
  refine ⟨?_, fun p hp => ?_, fun i p hi => ?_, fun j s hs => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    rcases hside p with ht | ht
    · refine ⟨{q | q.2 < h₂ - S}, isOpen_lt continuous_snd continuous_const, ht, ?_⟩
      exact (hG₁.contDiffOn.mono fun q hq => hmemL q hq.1).congr
        fun q hq => (hleft q hq.1 hq.2).2.1
    · refine ⟨{q | S < q.2}, isOpen_lt continuous_const continuous_snd, ht, ?_⟩
      exact (hG₂.contDiffOn.comp (f := moveTime h₂)
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
        fun q hq => hmemR q hq.1).congr fun q hq => (hright q hq.1 hq.2).2.1
  · rcases hside p with ht | ht
    · obtain ⟨-, eG, -, eD⟩ := hleft p hp ht
      refine ⟨eG ▸ hG₁.isUnit (hmemL p hp), ?_⟩
      rw [chartI_eq, eG, eD]
      exact hcomm (hunit (h.fst.isInvertible _ (h.fst.subset_source ⟨hmemL p hp, (hball p).1⟩)))
        (hG₁.map_smul_I p (hmemL p hp))
    · obtain ⟨-, eG, -, eD⟩ := hright p hp ht
      refine ⟨eG ▸ hG₂.isUnit (hmemR p hp), ?_⟩
      rw [chartI_eq, eG, eD]
      exact hcomm (hunit (h.snd.isInvertible _ (h.snd.subset_source ⟨hmemR p hp, (hball _).2⟩)))
        (hG₂.map_smul_I _ (hmemR p hp))
  · have hp := (hi.mem (by linarith : (0 : ℝ) < h₂)).1
    have hac := F.ac_eq
    obtain ⟨s, t⟩ := p
    rcases hside (s, t) with ht | ht
    · obtain ⟨-, eG, eΦ, eD⟩ := hleft _ hp ht
      rw [eG, eΦ, eD]
      refine ContinuousLinearMap.ext fun u => ?_
      fin_cases i <;> simp [IsRectangleEdge] at hi
      · subst hi
        exact hG₁.edge_one t u
      · obtain ⟨rfl, hi⟩ := hi
        exact hG₁.edge_lower t hi u
      · obtain ⟨rfl, hi, -⟩ := hi
        exact hG₁.edge_upper t hi u
      · simp only at ht
        linarith [hi.2]
    · obtain ⟨-, eG, eΦ, eD⟩ := hright _ hp ht
      rw [eG, eΦ, eD]
      refine ContinuousLinearMap.ext fun u => ?_
      fin_cases i <;> simp [IsRectangleEdge] at hi
      · subst hi
        refine (hG₂.edge_one (t - h₂) u).trans ?_
        show F.acd.ab.frameα (Φ₂ (moveTime h₂ (1, t), f₂ (moveTime h₂ (1, t)))) u =
          F.abc.ab.frameα (Φ₂ (moveTime h₂ (1, t), f₂ (moveTime h₂ (1, t)))) u
        rw [hac, F.abc.frame_α (Φ₂ (moveTime h₂ (1, t), f₂ (moveTime h₂ (1, t))))
          ((h.snd.edge_one (t - h₂) _ (hball _).2).2
          (hreal _ (hmemR _ hp) (Or.inr rfl)).2)]
      · simp only at ht
        linarith [hi.2]
      · obtain ⟨rfl, -, hi⟩ := hi
        refine (hG₂.edge_lower (t - h₂) (by linarith) u).trans ?_
        show F.acd.ab.frameβ _ u = F.abc.ac.frameβ _ u
        rw [hac]
        rfl
      · obtain ⟨rfl, hi⟩ := hi
        exact hG₂.edge_upper (t - h₂) (by linarith) u
  · obtain ⟨hl₁, hc₁, -⟩ := hG₁.endLimit_frameInChart (hK₁.isOverTriangle_scaled hr₁ m0)
      (isComplexFamily_scaledFamily_zero K₁)
    obtain ⟨-, hc₂, hl₂⟩ := hG₂.endLimit_frameInChart (hK₂.isOverTriangle_scaled hr₂ m0)
      (isComplexFamily_scaledFamily_zero K₂)
    -- the frame in the chart at a vertex where the cut vanishes
    have hat : ∀ {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
        {f : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} {z₀ : X}, f q = 0 → Φ (q, 0) = z₀ →
        (scaledTriangleRep (triangleRep Φ K f) K 0).frameInChart z₀ q = fibreDeriv Φ (q, 0) := by
      intro Φ K f q z₀ hf hz
      show (chartDeriv z₀ (Φ (q, f q))).comp (fibreDeriv Φ (q, f q)) = _
      rw [hf, hz, chartDeriv_self]
      exact one_mul _
    have hcorner : ∀ q ∈ strip, N + 1 ≤ -q.2 → cornerPoint q ∈ FloerAnalysis.triangleStrip ∧
        (cornerCoord (cornerPoint q)).2 < -R ∧ (cornerCoord (cornerPoint q)).2 ≤ -N := by
      intro q hq ht
      obtain ⟨e₁, e₂⟩ := cornerCoord_cornerPoint_le hq (by linarith)
      exact ⟨e₁, by linarith, by linarith⟩
    have hzone : ∀ q ∈ strip, N + 1 ≤ -q.2 → |(holoMap (cornerInv 0) q).2| < 1 / 4 := by
      intro q hq ht
      obtain ⟨e₁, e₂, -⟩ := cornerInv_point hq.1 (show q.2 < 0 by linarith)
      exact (cornerZone_subset hN (show holoMap (cornerInv 0) q ∈ cornerZone N from
        ⟨e₁, by rw [e₂]; linarith⟩)).2
    have fin : ∀ (σ : ℤˣ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
        l = (fun a => F.endFrames x y z v j * TR.endRotation (F.angles x y z v k₂ j) a) →
        EndLimit (fun q => fibreDeriv Φg (rectangleEndLine h₂ j q, 0) *
          Gg (rectangleEndLine h₂ j q)) l σ →
        Tendsto (fun t => ((σ : ℤ) : ℝ) * t) (rectangleEndFilter j) atTop →
        Tendsto (fun q => fibreDeriv Φg (rectangleEndLine h₂ j q, 0) *
            Gg (rectangleEndLine h₂ j q)) (rectangleEndNhds j s) (𝓝 (l s)) ∧
          Tendsto (fderivWithin ℝ (fun q => fibreDeriv Φg (rectangleEndLine h₂ j q, 0) *
            Gg (rectangleEndLine h₂ j q)) strip) (rectangleEndNhds j s)
            (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv l s))) := by
      rintro σ _ rfl hL hσ
      exact tendsto_of_endLimit hL
        (contDiff_const.mul (TR.contDiff_endRotation _)) hσ
    have hbot : Tendsto (fun t : ℝ => ((((-1 : ℤˣ) : ℤ) : ℝ)) * t) atBot atTop := by
      simpa using tendsto_neg_atBot_atTop
    have htop : Tendsto (fun t : ℝ => ((((1 : ℤˣ) : ℤ) : ℝ)) * t) atTop atTop := by
      exact tendsto_id.congr fun t => by simp
    fin_cases j
    · refine fin (-1) _ rfl ?_ hbot
      refine hl₁.congr (T₀ := N + 1) fun q hq ht => ?_
      replace ht : N + 1 ≤ -q.2 := by simpa using ht
      have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun e => by
        rw [mem_singleton_iff.1 e] at ht; simp at ht; linarith⟩
      have hf0 := (hzero q hqT (Or.inl (le_trans (by linarith) (neg_le_abs _)))).1
      show fibreDeriv Φg (q, 0) * glueField T G₁ G₂ q = _
      rw [(glueTop_eq_left (T := T) h hqT (by linarith) (mem_ball_self h.fst.radius_pos)).2,
        (hGS.glueField_eq (T := T) (by linarith) hq.1).1 (by linarith),
        hat hf0 (h.fst.zero_neg _ (h.fst.zero_mem hqT) (by linarith))]
    · refine fin (-1) _ rfl ?_ hbot
      have hH : EndLimit ((fun p => fibreDeriv Φ₁ (p, 0) * G₁ p) ∘ cornerPoint) _ (-1) :=
        hc₁.congr (T₀ := N + 1) fun q hq ht => by
          obtain ⟨e₁, e₂, e₃⟩ := hcorner q hq (by simpa using ht)
          show fibreDeriv Φ₁ (cornerPoint q, 0) * G₁ (cornerPoint q) = _
          rw [hat (hzero _ e₁ (Or.inr e₃)).1 (h.fst.zero_corner _ e₁ e₂)]
      refine (endLimit_comp_cornerInv hH).congr (T₀ := N + 1) fun q hq ht => ?_
      replace ht : N + 1 ≤ -q.2 := by simpa using ht
      have hz := abs_lt.1 (hzone q hq ht)
      obtain ⟨e₁, -, -⟩ := cornerInv_point hq.1 (show q.2 < 0 by linarith)
      show fibreDeriv Φg (holoMap (cornerInv 0) q, 0) *
        glueField T G₁ G₂ (holoMap (cornerInv 0) q) = _
      rw [(glueTop_eq_left (T := T) h e₁ (by linarith) (mem_ball_self h.fst.radius_pos)).2,
        (hGS.glueField_eq (T := T) (by linarith) e₁.1.1).1 (by linarith)]
      rfl
    · refine fin (-1) _ rfl ?_ hbot
      have hH : EndLimit ((fun p => fibreDeriv Φ₂ (p, 0) * G₂ p) ∘ cornerPoint) _ (-1) :=
        hc₂.congr (T₀ := N + 1) fun q hq ht => by
          obtain ⟨e₁, e₂, e₃⟩ := hcorner q hq (by simpa using ht)
          show fibreDeriv Φ₂ (cornerPoint q, 0) * G₂ (cornerPoint q) = _
          rw [hat (hzero _ e₁ (Or.inr e₃)).2 (h.snd.zero_corner _ e₁ e₂)]
      refine (endLimit_comp_cornerInv hH).congr (T₀ := N + 1) fun q hq ht => ?_
      replace ht : N + 1 ≤ -q.2 := by simpa using ht
      have hz := abs_lt.1 (hzone q hq ht)
      obtain ⟨e₁, -, -⟩ := cornerInv_point hq.1 (show q.2 < 0 by linarith)
      have e : moveTime h₂ (holoMap (cornerInv h₂) q) = holoMap (cornerInv 0) q := by
        rw [holoMap_cornerInv_eq h₂]
        ext <;> simp [moveTime]
      have hsnd : S < (holoMap (cornerInv h₂) q).2 := by
        rw [holoMap_cornerInv_eq h₂]
        simp
        linarith
      show fibreDeriv Φg (holoMap (cornerInv h₂) q, 0) *
        glueField T G₁ G₂ (holoMap (cornerInv h₂) q) = _
      rw [(glueTop_eq_right (T := T) h (q := holoMap (cornerInv h₂) q) (e.symm ▸ e₁) (by linarith)
          (mem_ball_self h.fst.radius_pos)).2,
        (hGS.glueField_eq (T := T) (by linarith) (by
          rw [holoMap_cornerInv_eq h₂]; simpa using e₁.1.1)).2 hsnd.le, e]
      rfl
    · refine fin 1 _ rfl ?_ htop
      have hH : EndLimit (fun p => fibreDeriv Φ₂ (p, 0) * G₂ p) _ 1 :=
        hl₂.congr (T₀ := N + 1) fun q hq ht => by
          replace ht : N + 1 ≤ q.2 := by simpa using ht
          have hqT : q ∈ FloerAnalysis.triangleStrip := ⟨hq, fun e => by
            rw [mem_singleton_iff.1 e] at ht; simp at ht; linarith⟩
          rw [hat (hzero q hqT (Or.inl (le_trans (by linarith) (le_abs_self _)))).2
            (h.snd.zero_pos _ (h.snd.zero_mem hqT) (by linarith))]
      refine ((hH.comp_near (η := 1) (σ := 1) (EndLimit.const 0 1) (v := (0, -h₂))
        (fun a ha => by simpa using ha) (T₀ := 0) (Φ := moveTime h₂) fun q hq _ => ⟨by
          ext <;> simp [moveTime, sub_eq_add_neg], ⟨hq.1, trivial⟩⟩).congr
        (T₀ := h₂ + N + 1) fun q hq ht => ?_).congr_limit fun a _ => by simp; rfl
      replace ht : h₂ + N + 1 ≤ q.2 := by simpa using ht
      have hqT : moveTime h₂ q ∈ FloerAnalysis.triangleStrip := ⟨⟨hq.1, trivial⟩, fun e => by
        have := congrArg Prod.snd (mem_singleton_iff.1 e)
        simp [moveTime] at this
        linarith⟩
      show fibreDeriv Φg (q, 0) * glueField T G₁ G₂ q =
        fibreDeriv Φ₂ (moveTime (2 * T) q, 0) * G₂ (moveTime (2 * T) q)
      rw [(glueTop_eq_right (T := T) h hqT (by linarith) (mem_ball_self h.fst.radius_pos)).2,
        (hGS.glueField_eq (T := T) (by linarith) hq.1).2 (by linarith)]

end FloerTheory.RectangleSigns

end

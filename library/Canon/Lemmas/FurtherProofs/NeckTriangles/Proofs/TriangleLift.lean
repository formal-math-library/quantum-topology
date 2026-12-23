/-
The lift of the sum in the torus along a holomorphic triangle of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSmallEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity
import Canon.Lemmas.FurtherProofs.NeckTriangles.DiscLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeBands
import Canon.Lemmas.FurtherProofs.NeckTriangles.NearTimes
import Canon.Lemmas.FurtherProofs.NeckTriangles.OpenStripLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleArea

/-!
# The sum in the torus along a triangle

Let a map of the surface to the torus of two angles send the sums of the three tori of a triple to
the lower circle, the thin one and the upper one.  Along a holomorphic triangle the sum then lifts
to the plane.  If it is nearly holomorphic with constant `C` against the density of the area, the
Dirichlet integral of the lift, in each of the two charts of the triangle, is at most `C` times the
area and a constant times the height `h` of the thin circle; where the lift is outside the band of
half width `2 h` about the real line it is at most `C` times the area.

## Main definitions

* `FurtherProofs.NeckTriangles.IsThinLift`: a lift with bounds of its Dirichlet integrals.

## Main results

* `FurtherProofs.NeckTriangles.finite_chart_preimage`: the exceptional times in a chart.
* `FurtherProofs.NeckTriangles.exists_dirichlet_cornerForm_le`: the Dirichlet integral of a lift.
* `FurtherProofs.NeckTriangles.exists_triangle_lift`: the lift along a triangle.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch FloerAnalysis.OneHandle

/-- A lift `F` to the plane of the map `q` of the closed disc to the torus, with the edges of a thin
triple of height `h`, whose Dirichlet integral in each of the two charts of the triangle is at most
`A`, and at most `A'` off every band about the real line of more than twice the height. -/
structure IsThinLift (h : ℝ) (A A' : ℝ≥0∞) (q : ℂ → AngleTorus) (F : ℂ → ℂ) : Prop
    extends HasThinEdges h F where
  /-- It is continuous. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- It lifts `q`. -/
  proj_eq : ∀ z ∈ closedBall (0 : ℂ) 1, AngleTorus.proj (F z) = q z
  /-- It is differentiable off a countable set. -/
  differentiableAt : ∀ r : ℂ, r = 1 ∨ r = -Complex.I → ∃ P : Set (ℝ × ℝ), P.Countable ∧
    ∀ p ∈ openStrip, p ∉ P → DifferentiableAt ℝ (cornerForm r F) p
  /-- The Dirichlet integral. -/
  dirichlet_le : ∀ r : ℂ, r = 1 ∨ r = -Complex.I →
    ∫⁻ p in openStrip, ENNReal.ofReal (sqLength (cornerForm r F) p) ≤ A
  /-- The Dirichlet integral off a band. -/
  dirichlet_off_le : ∀ r : ℂ, r = 1 ∨ r = -Complex.I → ∀ b : ℝ, 0 < b → |h| ≤ b →
    ∫⁻ p in openStrip ∩ {p | 2 * b ≤ |(cornerForm r F p).im|},
      ENNReal.ofReal (sqLength (cornerForm r F) p) ≤ A'

/-- **The exceptional times in a chart.**  In each of the two charts of the triangle the vertices
and a finite subset of the open disc are finitely many times of the open strip and two corners. -/
theorem finite_chart_preimage {r : ℂ} (hr : r = 1 ∨ r = -Complex.I) {B : Set ℂ} (hB : B.Finite)
    (hBb : B ⊆ ball 0 1) :
    {p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      discChart r (p.1 + p.2 * Complex.I) ∈ triangleVertices ∪ B}.Finite ∧
    {p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      discChart r (p.1 + p.2 * Complex.I) ∈ triangleVertices ∪ B} ⊆
        {(0, 0), (1, 0)} ∪ openStrip := by
  have hr1 : ‖r‖ = 1 := by rcases hr with rfl | rfl <;> simp
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr1
  refine ⟨Set.Finite.of_finite_image
    (f := fun p : ℝ × ℝ => discChart r (p.1 + p.2 * Complex.I)) ?_ fun p hp q hq h => ?_, ?_⟩
  · refine ((toFinite ({-Complex.I, -1, Complex.I} : Set ℂ)).union hB).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  · have h1 : (p.1 : ℂ) + p.2 * Complex.I = q.1 + q.2 * Complex.I := by
      rw [← stripInv_stripMap (re_coord_mem hp.1), ← stripInv_stripMap (re_coord_mem hq.1)]
      exact congrArg stripInv (mul_left_cancel₀ hr0 h)
    exact Prod.ext (by simpa using congrArg Complex.re h1) (by simpa using congrArg Complex.im h1)
  · rintro p ⟨hp, hv | hpB⟩
    · refine Or.inl (by_contra fun h => ?_)
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
      rcases hr with rfl | rfl
      · rw [discChart, one_mul] at hv
        refine stripMap_notMem_vertices (re_coord_mem hp) (fun h0 => h.1 ?_) hv
        exact Prod.ext (by simpa using congrArg Complex.re h0)
          (by simpa using congrArg Complex.im h0)
      · exact cornerChart_notMem_vertices hp h.1 h.2 hv
    · refine Or.inr ⟨⟨hp.1.1.lt_of_ne fun h => ?_, hp.1.2.lt_of_ne fun h => ?_⟩, hp.2⟩ <;>
      · have h1 := mem_ball_zero_iff.1 (hBb hpB)
        rw [discChart, norm_mul, hr1, one_mul] at h1
        refine h1.ne ?_
        first
          | exact norm_stripMap_of_re_eq_zero (by rw [re_coord, ← h])
          | exact norm_stripMap_of_re_eq_one (by rw [re_coord, h])

/-- **The Dirichlet integral of a lift.**  In each of the two charts of the triangle the Dirichlet
integral of a function with the edges of a thin triple is at most the square integral of
`∂F/∂s + i ∂F/∂t` and a constant times the height.  Off a band about the real line of more than
twice the height the constant is not needed. -/
theorem exists_dirichlet_cornerForm_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : ℝ} {F : ℂ → ℂ} {r : ℂ} {B : Set ℂ},
    r = 1 ∨ r = -Complex.I → B.Finite → B ⊆ ball 0 1 → ContinuousOn F (closedBall 0 1) →
    HasThinEdges h F → ContDiffOn ℝ 2 (cornerForm r F) {p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      discChart r (p.1 + p.2 * Complex.I) ∉ triangleVertices ∪ B} →
    ∫⁻ z in openStrip, ENNReal.ofReal (sqLength (cornerForm r F) z) ≠ ⊤ →
    ∫⁻ z in openStrip, ENNReal.ofReal (sqLength (cornerForm r F) z) ≤
        (∫⁻ z in openStrip, ENNReal.ofReal (‖partialS (cornerForm r F) z +
          Complex.I * partialT (cornerForm r F) z‖ ^ 2)) + ENNReal.ofReal (K * |h|) ∧
      ∀ b : ℝ, 0 < b → |h| ≤ b →
        ∫⁻ z in openStrip ∩ {z | 2 * b ≤ |(cornerForm r F z).im|},
            ENNReal.ofReal (sqLength (cornerForm r F) z) ≤
          ∫⁻ z in openStrip, ENNReal.ofReal (‖partialS (cornerForm r F) z +
            Complex.I * partialT (cornerForm r F) z‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_dirichlet_le
  obtain ⟨B₀, hB₀, hB⟩ := exists_edge_primitive
  refine ⟨C * B₀, by positivity, fun {h F r B} hr hBf hBb hFc hed hsm hfin => ?_⟩
  have hr1 : ‖r‖ = 1 := by rcases hr with rfl | rfl <;> simp
  obtain ⟨hEf, hEO⟩ := finite_chart_preimage hr hBf hBb
  obtain ⟨A, hA, hAε⟩ := hB hr1 hed
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hFc
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      discChart r (p.1 + p.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_discChart_le hr1 (re_coord_mem hp))
  have hFc' : ContinuousOn (cornerForm r F) (Icc (0 : ℝ) 1 ×ˢ univ) := hFc.comp
    (fun p hp => (contDiffAt_discChart_coord hp.1).continuousAt.continuousWithinAt) hmem
  have hsm' : ContDiffOn ℝ 2 (cornerForm r F) (Icc (0 : ℝ) 1 ×ˢ univ ∩
      {p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        discChart r (p.1 + p.2 * Complex.I) ∈ triangleVertices ∪ B}ᶜ) :=
    hsm.mono fun p hp => ⟨hp.1, fun hpB => hp.2 ⟨hp.1, hpB⟩⟩
  have hM' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖cornerForm r F p‖ ≤ M := fun p hp =>
    hM _ (hmem p hp)
  rw [mul_assoc, mul_comm B₀]
  refine ⟨hC hEf hEO hFc' hsm' (fun a t ha hE x hx =>
      hA a t ha (fun hv => hE ⟨⟨?_, mem_univ _⟩, Or.inl hv⟩) x hx) hAε hM' hfin,
    fun b hb hhb => lintegral_sqLength_off_band_le hEf hEO hFc' hsm' hb (fun a t ha => ?_) hM' hfin⟩
  · rcases ha with rfl | rfl <;> simp
  · refine (hed.re_eq_zero_or (z := discChart r (a + t * Complex.I)) ?_).imp_right fun h1 =>
      h1.trans hhb
    rw [discChart, norm_mul, hr1, one_mul]
    rcases ha with rfl | rfl
    exacts [norm_stripMap_of_re_eq_zero (by simp), norm_stripMap_of_re_eq_one (by simp)]

/-- **The lift along a triangle.**  Along a holomorphic triangle the sum of a map of the surface to
the torus lifts to the plane when the sums of the three tori are on the circles of a thin triple.
If the sum is nearly holomorphic with constant `C`, the Dirichlet integral of the lift in each of
the two charts is at most `C` times the area and a constant times the height, the latter only from
the band about the real line. -/
theorem exists_triangle_lift : ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {D : MultiDiagram n}
    (Δ : MultiAnalyticData D) {i j l : Fin n} (_ : i ≠ j) (_ : j ≠ l) (_ : i ≠ l)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (_ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {π : D.Surface → AngleTorus} (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π) {h : ℝ} (_ : |h| ≤ 1)
    (_ : ∀ q ∈ torus (range ∘ D.curve i), torusSum π q ∈ range torusLower)
    (_ : ∀ q ∈ torus (range ∘ D.curve j), torusSum π q ∈ range (thinLower h))
    (_ : ∀ q ∈ torus (range ∘ D.curve l), torusSum π q ∈ range torusUpper)
    {C : ℝ} (_ : 0 ≤ C)
    (_ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin D.d → D.Surface) (v w : Fin D.d → ℂ),
      Function.Injective p → J z (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
      ‖∑ k, torusDeriv π (p k) (v k) + Complex.I * ∑ k, torusDeriv π (p k) (w k)‖ ^ 2 ≤
        C * factorArea Δ.metric p v w)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (_ : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {N : ℝ≥0∞} (_ : N ≠ ⊤)
    (_ : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity Δ.metric (diskExtension u) z) ≤ N),
    ∃ F : ℂ → ℂ, IsThinLift h (ENNReal.ofReal C * N + ENNReal.ofReal (K * |h|))
      (ENNReal.ofReal C * N) (fun z => torusSum π (diskExtension u z)) F := by
  obtain ⟨K, hK0, hK⟩ := exists_dirichlet_cornerForm_le
  refine ⟨K, hK0, fun {n D} Δ {i j l} hij hjl hil {Jab Jbc Jac T J} hab hbc hac hfam {π} hπ {h} hh
    h0 h1 h2 {C} hC hdbar {x y v ψ u} hu {N} hN harea => ?_⟩
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₁, hC₁⟩ := hfam.exists_isTamedField G hg hab hbc hac hV hdiag
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_sq_torusDeriv_le Δ.metric hπ
  have hsmf := (Δ.triangle_regularity hij hjl hil hab hbc hac hfam hu).1
  obtain ⟨hW, -, hsm, hhol⟩ := hu
  set f := diskExtension u with hf
  have hfc : ContinuousOn f (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hfu : ∀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1), f z = u ⟨z, hz⟩ := fun hz =>
    StripDisc.diskExtension_apply hz
  have hball : ∀ z ∈ ball (0 : ℂ) 1, z ∈ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩
  have hb : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hi : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ torus (range ∘ D.curve i) := fun z hz hre => by
    rw [hfu (hb z hz)]; exact hW.2.2.2.1 _ hz hre
  have hj : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ torus (range ∘ D.curve j) :=
    fun z hz hre him => by rw [hfu (hb z hz)]; exact hW.2.2.2.2.1 _ hz hre him
  have hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ torus (range ∘ D.curve l) :=
    fun z hz hre him => by rw [hfu (hb z hz)]; exact hW.2.2.2.2.2 _ hz hre him
  -- the lift
  obtain ⟨F, hFc, hF, hed⟩ := exists_disc_lift hh
    (q := fun z => torusSum π (f z)) ((continuous_torusSum hπ.continuous).comp_continuousOn hfc)
    (fun z hz hre => h0 _ (hi z hz hre)) (fun z hz hre him => h1 _ (hj z hz hre him))
    fun z hz hre him => h2 _ (hl z hz hre him)
  suffices H : ∀ r : ℂ, r = 1 ∨ r = -Complex.I →
      (∃ P : Set (ℝ × ℝ), P.Countable ∧
        ∀ p ∈ openStrip, p ∉ P → DifferentiableAt ℝ (cornerForm r F) p) ∧
      ∫⁻ p in openStrip, ENNReal.ofReal (sqLength (cornerForm r F) p) ≤
        ENNReal.ofReal C * N + ENNReal.ofReal (K * |h|) ∧
      ∀ b : ℝ, 0 < b → |h| ≤ b → ∫⁻ p in openStrip ∩ {p | 2 * b ≤ |(cornerForm r F p).im|},
        ENNReal.ofReal (sqLength (cornerForm r F) p) ≤ ENNReal.ofReal C * N from
    ⟨F, hed, hFc, hF, fun r hr => (H r hr).1, fun r hr => (H r hr).2.1, fun r hr => (H r hr).2.2⟩
  intro r hr
  have hr1 : ‖r‖ = 1 := by rcases hr with rfl | rfl <;> simp
  -- the diagonal
  have hoff : ∀ (m : Fin n) (q : SymmetricProductSpace D.Surface D.d),
      q ∈ torus (range ∘ D.curve m) → (points q).Nodup := fun m q hq =>
    nodup_points_of_notMem hdiag fun hqV =>
      disjoint_left.1 (Δ.disjoint_closure m) (subset_closure hqV) hq
  have hsph : ∀ z : ℂ, ‖z‖ = 1 → (points (f z)).Nodup := fun z hz => by
    rcases le_total 0 z.re with hre | hre
    · exact hoff _ _ (hi z hz hre)
    · rcases le_total z.im 0 with him | him
      exacts [hoff _ _ (hj z hz hre him), hoff _ _ (hl z hz hre him)]
  set B : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ¬ (points (f z)).Nodup} with hB
  have hBf : B.Finite := finite_diagonalPreimage_of_nodup_sphere hV hdiag hsph hsm
    fun z hz hzV => (hhol z hz).trans
      ((hfam.2.1 z (hball z hz)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one) _ hzV _)
  have hBb : B ⊆ ball 0 1 := fun z hz => hz.1
  obtain ⟨hEf, -⟩ := finite_chart_preimage hr hBf hBb
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set κ : ℝ × ℝ → ℂ := fun p => discChart r (p.1 + p.2 * Complex.I) with hκ
  set E : Set (ℝ × ℝ) := {p ∈ S | κ p ∈ triangleVertices ∪ B} with hE
  have hκb : ∀ p ∈ S, κ p ∈ closedBall (0 : ℂ) 1 := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_discChart_le hr1 (re_coord_mem hp))
  have hκo : ∀ p ∈ openStrip, κ p ∈ ball (0 : ℂ) 1 := fun p hp =>
    mem_ball_zero_iff.2 (norm_discChart_lt hr1 (by rw [re_coord]; exact hp.1))
  have hκc : ∀ p ∈ S, ContinuousAt κ p := fun p hp =>
    (contDiffAt_discChart_coord hp.1).continuousAt
  have hOS : openStrip ⊆ S := prod_mono Ioo_subset_Icc_self subset_rfl
  have hnd : ∀ p ∈ S, p ∉ E → (points (cornerForm r f p)).Nodup := fun p hp hpE => by
    by_contra hn
    refine hpE ⟨hp, Or.inr ⟨mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 (hκb p hp)).lt_of_ne fun h => hn (hsph _ h)), hn⟩⟩
  -- smoothness
  set S' : Set (ℝ × ℝ) := {p ∈ S | κ p ∉ triangleVertices} with hS'
  have hvs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (cornerForm r f) S' :=
    hsmf.comp (fun p hp => (contDiffAt_discChart_coord hp.1.1).contDiffWithinAt.contMDiffWithinAt)
      fun p hp => ⟨hκb p hp.1, hp.2⟩
  have hFc' : ContinuousOn (cornerForm r F) S := hFc.comp
    (fun p hp => (hκc p hp).continuousWithinAt) hκb
  have hF' : ∀ p ∈ S, AngleTorus.proj (cornerForm r F p) = torusSum π (cornerForm r f p) :=
    fun p hp => hF _ (hκb p hp)
  have hsmF : ContDiffOn ℝ 2 (cornerForm r F) {p ∈ S | κ p ∉ triangleVertices ∪ B} :=
    (contDiffOn_lift hπ (s := S') (fun p hp => ⟨hp.1, fun h => hp.2 (Or.inl h)⟩)
      (fun p hp => hnd p hp.1 fun h => hp.2 h.2) hvs (fun p hp => hF' p hp.1)
      (hFc'.mono fun p hp => hp.1)).of_le (WithTop.coe_le_coe.2 le_top)
  have hOS' : openStrip ⊆ S' := fun p hp => ⟨hOS hp, (hball _ (hκo p hp)).2⟩
  have hEn : volume E = 0 := Measure.volume_eq_prod ℝ ℝ ▸ hEf.measure_zero (volume.prod volume)
  have hrel : ∀ z ∈ openStrip, ∀ p a b, IsVectorLift (cornerForm r f ∘ Complex.equivRealProdCLM)
      (Complex.equivRealProdCLM.symm z) p a b →
      J (κ z) (SymmetricProductSpace.mk p) (mkDeriv p a) = mkDeriv p b := fun z hz p a b hp => by
    have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : SymmetricProductSpace D.Surface D.d)
        (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x), J z x (J z x w) = -w := fun z hz =>
      (hfam.2.1 z (hball z hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
    have hv := isStripSolution_cornerForm (T₀ := univ) (T₁ := univ) hr1 hsq hsmf hhol
      (isOpen_Ioo.prod isOpen_univ : IsOpen openStrip) (fun p hp => (hOS' hp.1).2)
      (fun _ _ => mem_univ _) fun _ _ => mem_univ _
    obtain ⟨w, rfl⟩ := Complex.equivRealProdCLM.surjective z
    rw [ContinuousLinearEquiv.symm_apply_apply] at hp
    have h := solvesAt_of_isStripSolution hv ⟨hz, hz⟩ fun ξ => hsq _ (hκo _ hz) _ ξ
    rw [hp.2.2.1, hp.2.2.2, h.2, hp.1]
  -- the integrals
  set e := Complex.equivRealProdCLM with he
  have hscale : ∀ C' : ℝ, 0 ≤ C' → ∫⁻ z in openStrip, ENNReal.ofReal
      (C' * areaDensity Δ.metric (cornerForm r f ∘ e) (e.symm z)) ≤ ENNReal.ofReal C' * N := by
    intro C' hC'
    rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    simp only [ENNReal.ofReal_mul hC']
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ((le_of_eq ?_).trans harea)
    rw [← lintegral_areaDensity_cornerForm hg hr1 hsm]
    refine lintegral_congr fun w => ?_
    rw [show Complex.measurableEquivRealProd w = e w from rfl, e.symm_apply_apply]
  have hdb := (lintegral_sq_lift_le_of_openStrip hπ (hvs.mono hOS') (fun z hz => hF' z (hOS hz))
    (hFc'.mono hOS) hEn (fun z hz => hnd z (hOS hz)) (Φ := fun a b => ‖a + Complex.I * b‖ ^ 2)
    (h := fun z => ENNReal.ofReal (C * areaDensity Δ.metric (cornerForm r f ∘ e) (e.symm z)))
    fun z hz hzE p a b hp => by
      rw [areaDensity_eq_of_lift hp]
      exact ENNReal.ofReal_le_ofReal (hdbar _ (hκo z hz) p a b hp.2.1 (hrel z hz p a b hp))).trans
    (hscale C hC)
  have hfin : ∫⁻ z in openStrip, ENNReal.ofReal (sqLength (cornerForm r F) z) ≠ ⊤ := by
    set C' : ℝ := D.d * C₂ * (C₁ * C₁ + 2) with hC'
    have hC'0 : 0 ≤ C' := by positivity
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN)
      ((lintegral_sq_lift_le_of_openStrip hπ (hvs.mono hOS') (fun z hz => hF' z (hOS hz))
        (hFc'.mono hOS) hEn (fun z hz => hnd z (hOS hz)) (Φ := fun a b => ‖a‖ ^ 2 + ‖b‖ ^ 2)
        (h := fun z => ENNReal.ofReal
          (C' * areaDensity Δ.metric (cornerForm r f ∘ e) (e.symm z)))
        fun z hz hzE p a b hp => ?_).trans (hscale C' hC'0))
    rw [areaDensity_eq_of_lift hp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := (hC₁ _ (hball _ (hκo z hz))).sum_sq_le_taming C₁.coe_nonneg hg
      ((hfam.2.1 _ (hball _ (hκo z hz))).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)) hp.2.1
      (hrel z hz p a b hp).symm
    have hsum : ∀ ξ : Fin D.d → ℂ, ‖∑ k, torusDeriv π (p k) (ξ k)‖ ^ 2 ≤
        D.d * C₂ * ∑ k, Δ.metric.inner (p k) (ξ k) (ξ k) := by
      intro ξ
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (sq_sum_le_card_mul_sum_sq.trans ?_)
      rw [mul_assoc, Finset.mul_sum _ _ C₂, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hC₂ (p k) (ξ k))
        (by positivity)
    refine (add_le_add (hsum a) (hsum b)).trans ?_
    rw [← mul_add, ← Finset.sum_add_distrib, hC', mul_assoc _ (_ + _)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  obtain ⟨hK1, hK2⟩ := hK hr hBf hBb hFc hed hsmF hfin
  refine ⟨⟨E, hEf.countable, fun q hq hqE => ?_⟩, hK1.trans (add_le_add hdb le_rfl),
    fun b hb hhb => (hK2 b hb hhb).trans hdb⟩
  refine (hsmF.contDiffAt (mem_of_superset (((isOpen_Ioo.prod isOpen_univ).inter
    hEf.isClosed.isOpen_compl).mem_nhds ⟨hq, hqE⟩) fun p hp => ?_)).differentiableAt (by norm_num)
  exact ⟨hOS hp.1, fun h => hp.2 ⟨hOS hp.1, h⟩⟩

end FurtherProofs.NeckTriangles

end

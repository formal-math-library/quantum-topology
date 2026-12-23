/-
The area of a holomorphic triangle against the multiplicities of its class.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsArea
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# The area of a holomorphic triangle

With an area bound of constant `K` a holomorphic polygon of finite energy has area at most `K M`
when its windings off a null set that contains its boundary are at most `M`.  So the area of a
triangle of a family is at most `K` times a bound on the multiplicities of its class at the marked
points.  Read in a chart of the strip it is the same.

## Main results

* `FurtherProofs.NeckTriangles.lintegral_areaDensity_le_of_windings`: the bound for a polygon.
* `FurtherProofs.NeckTriangles.lintegral_areaDensity_triangle_le`: the bound for a triangle.
* `FurtherProofs.NeckTriangles.lintegral_areaDensity_cornerForm`: the area in a chart.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer Function
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

section Polygon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **The area of a holomorphic polygon.**  With an area bound of constant `K` a disc of finite
energy that solves the equation of tamed fields, with boundary on a null set, has area at most `K M`
when its windings off that set are at most `M`. -/
theorem lintegral_areaDensity_le_of_windings (hg : IsInvariantI g) {K : ℝ≥0}
    (hK : HasAreaBound g K) {V : Set (SymmetricProductSpace S d)} {C : ℝ≥0}
    {F : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hF : ∀ z ∈ ball (0 : ℂ) 1, IsTamedField g G V C (F z) ∧
      ∀ x ∈ V, ∀ v : Fin d → ℂ, F z x v = Complex.I • v)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, FloerAnalysis.planeDeriv (diskExtension u) z Complex.I =
      F z (diskExtension u z) (FloerAnalysis.planeDeriv (diskExtension u) z 1))
    {N : Set S} (hN : IsChartNull N)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, ∀ q, SymmetricProductSpace.mk q = diskExtension u z →
      ∀ k, q k ∈ N)
    (hne : ∃ z ∈ sphere (0 : ℂ) 1, (points (diskExtension u z)).Nodup)
    (hfin : energy G (ball 0 1) (diskExtension u) ≠ ⊤) {M : ℕ}
    (hM : ∀ p ∉ N, ∀ n, HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n → n ≤ M) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity g (diskExtension u) z) ≤ K * M := by
  have hc := MultiplicityUnique.continuousOn_diskExtension u
  have hoff : ∀ w ∉ N, ∀ z ∈ closedBall (0 : ℂ) 1,
      w ∈ points (diskExtension u z) → z ∈ ball (0 : ℂ) 1 := by
    intro w hw z hz hwz
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => ?_)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z)
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hq.symm ▸ hwz : w ∈ points (SymmetricProductSpace.mk q))
    exact hw (hbd z (mem_sphere_zero_iff_norm.2 e) q hq k)
  have hne' : ∃ z ∈ ball (0 : ℂ) 1, (points (diskExtension u z)).Nodup := by
    obtain ⟨z, hz, hzn⟩ := hne
    obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hc) _
      (SymmetricProductSpace.isOpen_setOf_nodup (S := S) (d := d))
    have h1 := hOeq.le ⟨hzn, sphere_subset_closedBall hz⟩
    obtain ⟨y, hyO, hyb⟩ := mem_closure_iff_nhds.1
      (show z ∈ closure (ball (0 : ℂ) 1) by
        rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hz) O (hO.mem_nhds h1.1)
    exact ⟨y, hyb, (hOeq.ge ⟨hyO, ball_subset_closedBall hyb⟩).1⟩
  set f := diskExtension u with hf
  set e : ℂ → ℝ := fun z =>
    G.inner (f z) (FloerAnalysis.planeDeriv f z 1) (FloerAnalysis.planeDeriv f z 1) +
      G.inner (f z) (FloerAnalysis.planeDeriv f z Complex.I)
        (FloerAnalysis.planeDeriv f z Complex.I) with he
  have henergy : energy G (ball 0 1) f = 2⁻¹ * ∫⁻ z in ball 0 1, ENNReal.ofReal (e z) := rfl
  have hnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ areaDensity g f z := fun z hz => by
    by_cases hn : (points (f z)).Nodup
    · exact ((hF z hz).1.inner_planeDeriv_le g hn (heq z hz)).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hneg : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin d → S) (v w : Fin d → ℂ), IsVectorLift f z p v w →
      ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (w k)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (e z) := by
    intro z hz p v w hl
    have hvw : mkDeriv p w = F z (mk p) (mkDeriv p v) := by
      rw [hl.2.2.1, hl.2.2.2, heq z hz, hl.1]
    by_cases hpV : mk p ∈ V
    · rw [(hF z hz).2 _ hpV, ← mkDeriv_smul_I] at hvw
      obtain rfl : w = Complex.I • v := (bijective_mkDeriv hl.2.1).1 hvw
      refine (Finset.sum_eq_zero fun k _ => ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 ?_)).trans_le
        zero_le
      simp only [Pi.smul_apply, smul_eq_mul]
      exact inner_surface_self_nonneg g (p k) (Complex.I * v k)
    · have hle := ((hF z hz).1 p hl.2.1 v w hvw).2.2 hpV
      rw [hl.2.2.1, hl.2.2.2, hl.1] at hle
      rw [← ENNReal.ofReal_mul C.coe_nonneg]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
      have hs0 : ∀ k, 0 ≤ g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k) :=
        fun k => add_nonneg (inner_surface_self_nonneg g (p k) (v k))
          (inner_surface_self_nonneg g (p k) (w k))
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k]
      exact Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
        ((neg_inner_I_mul_le hg (p k) (v k) (w k)).trans (half_le_self (hs0 k)))
  have hint : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal C * ENNReal.ofReal (e z) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun h => hfin ?_
    rw [henergy, h, ENNReal.mul_top (by simp)]
  have hZ := countable_diagonalPreimage hV hdiag isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hsm
    (fun z hz hzV => (heq z hz).trans ((hF z hz).2 _ hzV _)) hne'
  refine hK d (ball 0 1) f isOpen_ball hZ (fun z hz hn => exists_isLocalLift isOpen_ball hsm hz hn)
    hnn _ hint hneg N hN (fun w hw => ?_) M fun w hw T ε hT hε => ?_
  · have h1 : {z ∈ ball (0 : ℂ) 1 | w ∈ points (f z)} =
        closedBall (0 : ℂ) 1 ∩ f ⁻¹' {x | w ∈ points x} := by
      ext z
      exact ⟨fun h => ⟨ball_subset_closedBall h.1, h.2⟩, fun h => ⟨hoff w hw z h.1 h.2, h.2⟩⟩
    rw [h1]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_setOf_mem_points w))
      inter_subset_left
  · exact hM w hw _ (hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk
      (fun _ _ => SymmetricProductSpace.mk_eq_mk_iff _ _)
      (hasMultiplicity_of_crossings (hoff w hw) hT hε))

end Polygon

section Triangle

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **The area of a holomorphic triangle.**  With an area bound of constant `K` a triangle of a
family has area at most `K M` when `M` bounds the multiplicities of its class at the marked
points. -/
theorem lintegral_areaDensity_triangle_le (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {K : ℝ≥0} (hK : HasAreaBound Δ.metric K)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {M : ℕ}
    (hM : ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity Δ.metric (diskExtension u) z) ≤ K * M := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C, hC⟩ := hfam.exists_isTamedField G hg hab hbc hac hV hdiag
  have hfin := Δ.triangle_energy_ne_top G hij hjl hil hab hbc hac hfam hu
  have hle := fun {p} hp {m} hm =>
    (Δ.multiplicity_nonneg_of_triangle hfam hu (p := p) hp (m := m) hm).2 M hM
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩
  refine lintegral_areaDensity_le_of_windings G hg hK hV hdiag hsm
    (fun z hz => ⟨hC z (hmem z hz),
      (hfam.2.1 z (hmem z hz)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
    hhol (MultiAnalyticData.isChartNull_circles D)
    (fun z hz q hq => MultiAnalyticData.mem_circles_of_isWhitneyTriangle hW hz hq)
    ⟨1, by simp, ?_⟩ hfin fun p hp m hm => hle hp
      ((isTriangleMultiplicity_mk_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
        (D.notMem_circle hp l) hW).2 hm)
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨q, hq, hqv⟩ := hW.2.2.2.1 ⟨1, h1⟩ (by simp) (by simp)
  rw [diskExtension, dif_pos h1, ← hqv, nodup_points_mk]
  exact not_not.1 fun h => disjoint_left.1 (Δ.disjoint_closure i)
    (subset_closure (hdiag ⟨q, h, rfl⟩)) ⟨q, hq, rfl⟩

end Triangle

section Chart

/-- The derivative of a chart of the disc. -/
theorem hasDerivAt_discChart {r : ℂ} (hr : ‖r‖ = 1) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (discChart r) (deriv (discChart r) w) w :=
  (exists_hasDerivAt_discChart hr (Ioo_subset_Icc_self hw)).choose_spec.2
    |>.differentiableAt.hasDerivAt

/-- The determinant of the multiplication by a complex number. -/
theorem abs_det_toSpanSingleton (c : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| = Complex.normSq c := by
  rw [ContinuousLinearMap.det, show
    (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ c from LinearMap.ext fun v => mul_comm v _,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- **Change of variables** in a chart of the disc. -/
theorem lintegral_ball_eq_discChart {r : ℂ} (hr : ‖r‖ = 1) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (0 : ℂ) 1, f z = ∫⁻ w in Complex.re ⁻¹' Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Complex.normSq (deriv (discChart r) w)) * f (discChart r w) := by
  have himage : discChart r '' (Complex.re ⁻¹' Ioo (0 : ℝ) 1) = ball 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw =>
      mem_ball_zero_iff.2 (norm_discChart_lt hr hw)) fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := exists_discChart_eq hr (mem_ball_zero_iff.1 hz)
    exact ⟨w, hw, hwz⟩
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
    (fun w hw => ((hasDerivAt_discChart hr hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    fun a ha b hb h => by
      rw [← stripInv_stripMap (Ioo_subset_Icc_self ha),
        ← stripInv_stripMap (Ioo_subset_Icc_self hb), mul_left_cancel₀ hr0 h]]
  simp only [abs_det_toSpanSingleton]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The area of a map of the disc is its area in a turned chart. -/
theorem lintegral_areaDensity_cornerForm (hg : IsInvariantI g) {f : ℂ → SymmetricProductSpace S d}
    {r : ℂ} (hr : ‖r‖ = 1) (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f (ball 0 1)) :
    ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip,
        ENNReal.ofReal (areaDensity g (cornerForm r f ∘ Complex.equivRealProdCLM) z) =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity g f z) := by
  have hform : cornerForm r f ∘ Complex.equivRealProdCLM = f ∘ discChart r := funext fun w => by
    simp [cornerForm, Complex.equivRealProdCLM_apply, Complex.re_add_im]
  rw [preimage_openStrip, hform, lintegral_ball_eq_discChart hr]
  refine setLIntegral_congr_fun (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
    fun w hw => ?_
  have hwb : discChart r w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_discChart_lt hr hw)
  rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
    areaDensity_comp hg (hasDerivAt_discChart hr hw)
      ((hsm.contMDiffAt (isOpen_ball.mem_nhds hwb)).mdifferentiableAt (by simp))]

end Chart

end FurtherProofs.NeckTriangles

end

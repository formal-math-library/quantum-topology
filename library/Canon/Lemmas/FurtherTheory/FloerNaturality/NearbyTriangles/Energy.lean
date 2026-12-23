/-
One energy bound for the triangles of the families near a given one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Divisors
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Taming
import Canon.Lemmas.FloerAnalysis.CONT.UniformEnergy

/-!
# The energy of triangles for nearby complex structures

Let families over the triangle for nearby complex structures converge, with their paths at the
vertices, to a family for the base structure.  A triangle of such a family, followed by the
comparison map, has non-negative area density for the fixed area form and the class of the triangle,
so one constant bounds the energy of all these triangles by their multiplicities at the marked
points (Ozsváth and Szabó, Lemma 3.5).

## Main results

* `IsTriangleFamilyLimit.exists_eventually_energy_le`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Complex Metric Set Function Filter MeasureTheory FloerAnalysis HeegaardFloer
  HeegaardFloer.ModuliTransport SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N}

/-- A Whitney triangle takes a tuple of distinct points in the open disc. -/
theorem exists_nodup_of_isWhitneyTriangle (Δ : MultiAnalyticData D) {i j l : Fin N}
    {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u) :
    ∃ z ∈ ball (0 : ℂ) 1, (points (diskExtension u z)).Nodup := by
  have h1 : (points (diskExtension u 1)).Nodup := by
    have h1b : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    obtain ⟨q, hq, hqv⟩ := hu.2.2.2.1 ⟨1, h1b⟩ (by simp) (by simp)
    rw [diskExtension, dif_pos h1b, ← hqv, nodup_points_mk]
    exact not_not.1 fun h => disjoint_left.1 (Δ.disjoint_closure i)
      (subset_closure (Δ.data_conditions.2.1 ⟨q, h, rfl⟩)) ⟨q, hq, rfl⟩
  have := mem_closure_iff_nhdsWithin_neBot.1
    (show (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) by simp [closure_ball _ one_ne_zero])
  have hev : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (1 : ℂ), (points (diskExtension u z)).Nodup :=
    ((MultiplicityUnique.continuousOn_diskExtension u 1 (by simp)).mono
      ball_subset_closedBall).eventually (isOpen_setOf_nodup.eventually_mem h1)
  obtain ⟨z, hz, hzb⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨z, hzb, hz⟩

variable {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)
  {R : ℝ} {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

include hF hWV hlim

/-- **The energy bound near a family over the triangle.**  One constant `C` bounds, eventually, the
energy of the triangles of the families `K o` by `C` times any bound on the multiplicities of their
classes at the marked points. -/
theorem IsTriangleFamilyLimit.exists_eventually_energy_le {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) :
    ∃ C : ℝ≥0, ∀ᶠ o in 𝔩, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ →
      ∀ M : ℕ, (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) →
        energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := Δ.metric) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.exists_eventually_sum_sq_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := hlim.exists_eventually_sum_sq_le hVo hdiag
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_sum_sq_le_inner_mkDeriv (g := Δ.metric) G hVo hdiag
  obtain ⟨A, hA⟩ := exists_lintegral_areaDensity_le Δ.metric hg
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  set E : ℝ := CG * (C₁ + C₂) with hEdef
  refine ⟨E.toNNReal * A, ?_⟩
  filter_upwards [hlim.tendsto_param.eventually hCG, hlim.tendsto_param.eventually hC₁, hC₂,
    hlim.tendsto_param.eventually (ball_mem_nhds a₀ hr), hlim.path, hlim.family]
    with o hG hsq htame hir hJ hK x y v ψ u hu M hM
  have ht : τ o ∈ U := hrU hir
  have hnonneg := fun {q} hq {m} hm => (multiplicity_nonneg hF hWV hrU hir hK hu (q := q) hq
    (m := m) hm).2 M hM
  have hfin : energy G (ball 0 1) (diskExtension u) ≠ ⊤ := by
    obtain ⟨hsm, hx, hy, hv⟩ := triangle_regularity hF ht hWV hij hjl hil (hJ 0) (hJ 1) (hJ 2) hK hu
    exact energy_ball_ne_top_of_ends hsm hx hv hy
  obtain ⟨hW, hψ, hsm, hhol⟩ := hu
  obtain ⟨w, hw, hwu⟩ := exists_homotopicWith_comparisonMap hF hWV hrU hir hW
  have hwW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 w := by simpa using hwu.some.prop 1
  have hwf : diskExtension w = fun z => comparisonMap h Φ (τ o) (diskExtension u z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> exact hw _
  set f := diskExtension u with hfdef
  set e : ℂ → ℝ := fun z => G.inner (f z) (planeDeriv f z 1) (planeDeriv f z 1) +
    G.inner (f z) (planeDeriv f z I) (planeDeriv f z I) with hedef
  have henergy : energy G (ball 0 1) f = 2⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (e z) :=
    rfl
  have hKz := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    hK.isNearlySymmetricThrough z (mem_puncturedTriangle_of_mem_ball hz)
  have hZ : {z ∈ ball (0 : ℂ) 1 | ¬ (points (diskExtension w z)).Nodup}.Countable := by
    rw [hwf]
    refine hF.countable_diagonalPreimage_comparisonMap ht hWV hVo hdiag hsm
      (fun z hz hzV => (hhol z hz).trans ?_) ?_
    · exact ContinuousLinearMap.ext_iff.1
        ((hKz z hz).eq_pullback 0 (left_mem_Icc.2 zero_le_one) _ hzV) _
    · obtain ⟨z, hz, hzn⟩ := exists_nodup_of_isWhitneyTriangle Δ hwW
      exact ⟨z, hz, by rwa [hwf] at hzn⟩
  have hlift : ∀ z ∈ ball (0 : ℂ) 1, (points (diskExtension w z)).Nodup →
      ∃ W P, z ∈ W ∧ IsLocalLift (diskExtension w) W P := by
    intro z hz hn
    rw [hwf] at hn ⊢
    obtain ⟨p, hp⟩ := mk_surjective (comparisonMap h Φ (τ o) (f z))
    obtain ⟨W', P, hzW, hP, -, -⟩ := exists_isLocalLift_comparisonMap (τ o) isOpen_ball hsm hz hp
      (nodup_points_mk.1 (hp ▸ hn))
    exact ⟨W', P, hzW, hP⟩
  have hkey : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin D.d → D.Surface) (b b' : Fin D.d → ℂ),
      IsVectorLift (diskExtension w) z p b b' →
      0 ≤ ∑ k, Δ.metric.inner (p k) (I * b k) (b' k) ∧
      e z ≤ E * ∑ k, Δ.metric.inner (p k) (I * b k) (b' k) ∧
      ∑ k, ENNReal.ofReal (-Δ.metric.inner (p k) (I * b k : ℂ) (b' k)) ≤
        ENNReal.ofReal C₃ * ENNReal.ofReal (e z) := by
    intro z hz p b b' hl
    rw [hwf] at hl
    obtain ⟨h0, hle, hnn⟩ := hF.sum_sq_le_of_isVectorLift ht hWV hC₁0 hC₂0 hsq
      (J := fun _ => K o z) (fun _ _ => htame z (mem_puncturedTriangle_of_mem_ball hz))
      (hKz z hz).eq_pullback hz hsm (hhol z hz) hl
    obtain ⟨hb, hb'⟩ := mfderiv_tupleMap_of_isVectorLift (τ o) isOpen_ball hsm hz hl
    have hpu : tupleMap h Φ (τ o) p = f z := tupleMap_eq_of_comparisonMap hl.1.symm
    refine ⟨h0, ?_, ?_⟩
    · have h1 : G.inner (f z) (planeDeriv f z 1) (planeDeriv f z 1) ≤
          CG * ∑ k, Δ.metric.inner (p k) (b k) (b k) := by
        rw [← hb, ← hpu]
        exact hG p b
      have h2 : G.inner (f z) (planeDeriv f z I) (planeDeriv f z I) ≤
          CG * ∑ k, Δ.metric.inner (p k) (b' k) (b' k) := by
        rw [← hb', ← hpu]
        exact hG p b'
      rw [hEdef, mul_assoc]
      refine (add_le_add h1 h2).trans ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left hle hCG0
    by_cases hzV : f z ∈ Δ.nearDiagonal
    · exact (Finset.sum_eq_zero fun k _ =>
        ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hnn hzV k))).trans_le zero_le
    · have hp : SymmetricProductSpace.mk p = f z :=
        hl.1.trans (hF.comparisonMap_of_notMem ht fun hW' => hzV (hWV hW'))
      have hpW : SymmetricProductSpace.mk p ∉ W := fun hW' => hzV (hp ▸ hWV hW')
      rw [hF.mfderiv_tupleMap_of_notMem ht hpW] at hb hb'
      have h1 := hC₃ p (hp ▸ hzV) b
      have h2 := hC₃ p (hp ▸ hzV) b'
      rw [hb, hp] at h1
      rw [hb', hp] at h2
      set s : Fin D.d → ℝ := fun k =>
        Δ.metric.inner (p k) (b k) (b k) + Δ.metric.inner (p k) (b' k) (b' k) with hs
      have hs0 : ∀ k, 0 ≤ s k := fun k => add_nonneg (inner_surface_self_nonneg Δ.metric _ _)
        (inner_surface_self_nonneg Δ.metric _ _)
      calc ∑ k, ENNReal.ofReal (-Δ.metric.inner (p k) (I * b k : ℂ) (b' k))
          ≤ ∑ k, ENNReal.ofReal (s k) := Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
            ((neg_inner_I_mul_le hg (p k) (b k) (b' k)).trans (half_le_self (hs0 k)))
        _ = ENNReal.ofReal (∑ k, s k) := (ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k).symm
        _ ≤ ENNReal.ofReal (C₃ * e z) := ENNReal.ofReal_le_ofReal (by
            simp only [hs, Finset.sum_add_distrib, hedef, mul_add]
            exact add_le_add h1 h2)
        _ = ENNReal.ofReal C₃ * ENNReal.ofReal (e z) := ENNReal.ofReal_mul hC₃0
  have hD : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ areaDensity Δ.metric (diskExtension w) z := fun z hz => by
    by_cases hn : (points (diskExtension w z)).Nodup
    · obtain ⟨p, hp⟩ := mk_surjective (diskExtension w z)
      obtain ⟨b, b', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
      rw [areaDensity_eq_of_lift hl]
      exact (hkey z hz p b b' hl).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hint : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal C₃ * ENNReal.ofReal (e z) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun h' => hfin ?_
    rw [henergy, h', ENNReal.mul_top (by simp)]
  have hoff : ∀ q ∉ ⋃ c, familySet D.curve c, ∀ z ∈ closedBall (0 : ℂ) 1,
      q ∈ points (diskExtension w z) → z ∈ ball (0 : ℂ) 1 := by
    intro q hq z hz hqz
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun he => ?_)
    obtain ⟨p, hp⟩ := mk_surjective (diskExtension w z)
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hp.symm ▸ hqz : q ∈ points (SymmetricProductSpace.mk p))
    exact hq (MultiAnalyticData.mem_circles_of_isWhitneyTriangle hwW
      (mem_sphere_zero_iff_norm.2 he) hp k)
  have hcount := hA D.d (ball 0 1) (diskExtension w) isOpen_ball hZ hlift hD _ hint
    (fun z hz p b b' hl => (hkey z hz p b b' hl).2.2) _ (MultiAnalyticData.isChartNull_circles D)
    (fun q hq => ?_) M fun q hq F ε hF' hε => hnonneg hq
      ⟨w, hwW, (Quot.sound hwu.symm).trans hψ, hasMultiplicity_of_crossings (hoff q hq) hF' hε⟩
  · have hae : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (e z) ≤ ∫⁻ z in ball (0 : ℂ) 1,
        (E.toNNReal : ℝ≥0∞) * ENNReal.ofReal (areaDensity Δ.metric (diskExtension w) z) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hZ.measure_zero volume))] with z hz hzZ
      obtain ⟨p, hp⟩ := mk_surjective (diskExtension w z)
      have hn : (points (diskExtension w z)).Nodup := not_not.1 fun hn => hzZ ⟨hz, hn⟩
      obtain ⟨b, b', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
      rw [areaDensity_eq_of_lift hl, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        Real.coe_toNNReal _ (mul_nonneg hCG0 (add_nonneg hC₁0.le hC₂0.le))]
      exact ENNReal.ofReal_le_ofReal (hkey z hz p b b' hl).2.1
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hae
    rw [henergy, ENNReal.coe_mul, mul_assoc]
    calc 2⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (e z)
        ≤ 1 * ((E.toNNReal : ℝ≥0∞) *
            ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity Δ.metric (diskExtension w) z)) :=
          mul_le_mul' (ENNReal.inv_le_one.2 (by norm_num)) hae
      _ ≤ E.toNNReal * (A * M) := by rw [one_mul]; exact mul_le_mul' le_rfl hcount
  · have he : {z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension w z)} =
        closedBall (0 : ℂ) 1 ∩ diskExtension w ⁻¹' {x | q ∈ points x} := by
      ext z
      exact ⟨fun h => ⟨ball_subset_closedBall h.1, h.2⟩, fun h => ⟨hoff q hq z h.1 h.2, h.2⟩⟩
    rw [he]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      ((MultiplicityUnique.continuousOn_diskExtension w).preimage_isClosed_of_isClosed
        isClosed_closedBall (isClosed_setOf_mem_points q)) inter_subset_left

end FurtherTheory.FloerNaturality

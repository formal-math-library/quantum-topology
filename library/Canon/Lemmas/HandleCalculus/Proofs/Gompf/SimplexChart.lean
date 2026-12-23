/-
The simplices of a smooth triangulation in the coordinates of a tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube
import Canon.Lemmas.Triangulation.Linearisation

/-!
# The simplices of a smooth triangulation in the coordinates of a tube

In the coordinates of a tube a simplex of a smooth triangulation of a closed four-manifold is given
by a map which is close to an injective linear map near each point.  Hence the barycentric
coordinates are locally Lipschitz functions on the manifold.

## Main results

* `HandleCalculus.Gompf.exists_simplexChart`: a simplex in the coordinates of a tube.
* `HandleCalculus.Gompf.exists_lipschitzOnWith_coords`: the barycentric coordinates are locally
  Lipschitz.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier mem_simplex_iff_carrier_subset carrier_subset_iff)
open AbstractSimplicialComplex (closedFace convex_closedFace)
open scoped Manifold ContDiff NNReal

noncomputable section

namespace HandleCalculus.Gompf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map that is `C¹` within a convex set is close to its differential near each point. -/
theorem exists_lipschitzOnWith_sub {g : E → F} {S : Set E} {y : E} (hS : Convex ℝ S) (hy : y ∈ S)
    (hg : ContDiffWithinAt ℝ 1 g S y) :
    ∃ L : E →L[ℝ] F, HasFDerivWithinAt g L S y ∧ ∀ c : ℝ≥0, 0 < c →
      ∃ δ > 0, LipschitzOnWith c (fun x => g x - L x) (S ∩ ball y δ) := by
  obtain ⟨u, hu, p, hp⟩ := hg 1 le_rfl
  rw [insert_eq_of_mem hy] at hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhdsWithin_iff.1 hu
  replace hp := hp.mono hεu
  set S' := ball y ε ∩ S
  have hS' : Convex ℝ S' := (convex_ball _ _).inter hS
  have hyS' : y ∈ S' := ⟨mem_ball_self hε, hy⟩
  set f' := fun x => continuousMultilinearCurryFin1 ℝ E F (p x 1)
  have hder : ∀ x ∈ S', HasFDerivWithinAt g (f' x) S' x := fun x hx =>
    hp.hasFDerivWithinAt one_ne_zero hx
  have hcont : ContinuousWithinAt f' S' y :=
    (continuousMultilinearCurryFin1 ℝ E F).continuousAt.comp_continuousWithinAt
      (hp.cont _ le_rfl _ hyS')
  refine ⟨f' y, (hder y hyS').mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds y hε)) self_mem_nhdsWithin), fun c hc => ?_⟩
  obtain ⟨t, ht, hct⟩ := hS'.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
    (f := fun x => g x - f' y x) (f' := fun x => f' x - f' y) (x := y)
    (eventually_nhdsWithin_of_forall fun x hx => (hder x hx).sub (f' y).hasFDerivWithinAt)
    (hcont.sub continuousWithinAt_const) c (by simpa using hc)
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhdsWithin_iff.1 ht
  exact ⟨min ε δ, lt_min hε hδ, hct.mono fun x hx => hδt ⟨ball_subset_ball (min_le_right _ _) hx.2,
    ball_subset_ball (min_le_left _ _) hx.2, hx.1⟩⟩

omit [NormedSpace ℝ F] in
/-- A map on a convex set which at each point does not stretch distances by more than `K` is
`K`-Lipschitz. -/
theorem lipschitzOnWith_of_eventually {f : E → F} {S : Set E} (hS : Convex ℝ S) {K : ℝ≥0}
    (hf : ContinuousOn f S) (h : ∀ x ∈ S, ∀ᶠ x' in 𝓝[S] x, ‖f x' - f x‖ ≤ K * ‖x' - x‖) :
    LipschitzOnWith K f S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  set γ : ℝ → E := fun t => y + t • (x - y)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => hS.add_smul_sub_mem hy hx ht
  have hγc : Continuous γ := by fun_prop
  have hst : ∀ s t, ‖γ s - γ t‖ = |s - t| * ‖x - y‖ := fun s t => by
    simp only [γ, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have key : Icc (0 : ℝ) 1 ⊆ {t | ‖f (γ t) - f y‖ ≤ K * (t * ‖x - y‖)} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [γ]) fun t ht u hu => ?_
    · rw [inter_comm]
      exact isClosed_Icc.isClosed_le
        ((hf.comp hγc.continuousOn hγ).sub continuousOn_const).norm (by fun_prop)
    · have h1 : Tendsto γ (𝓝[>] t) (𝓝[S] γ t) := tendsto_nhdsWithin_iff.2
        ⟨hγc.continuousWithinAt, by
          filter_upwards [Ioo_mem_nhdsGT ht.2.2] with v hv
          exact hγ v ⟨ht.2.1.trans hv.1.le, hv.2.le⟩⟩
      obtain ⟨v, hv, hvu⟩ := ((h1.eventually (h _ (hγ t (Ico_subset_Icc_self ht.2)))).and
        (Ioc_mem_nhdsGT hu)).exists
      refine ⟨v, ?_, hvu⟩
      rw [hst, abs_of_pos (sub_pos.2 hvu.1)] at hv
      have h2 : ‖f (γ t) - f y‖ ≤ K * (t * ‖x - y‖) := ht.1
      show ‖f (γ v) - f y‖ ≤ K * (v * ‖x - y‖)
      calc _ ≤ ‖f (γ v) - f (γ t)‖ + ‖f (γ t) - f y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K * ((v - t) * ‖x - y‖) + K * (t * ‖x - y‖) := add_le_add hv h2
        _ = _ := by ring
  simpa [γ, dist_eq_norm] using key (right_mem_Icc.2 zero_le_one)

variable {N : ClosedFour} {T : TriangulationB N.carrier} {k l : ℕ} {φ : CellModel k l → N.carrier}

/-- A simplex of a smooth triangulation in the coordinates of a tube. -/
theorem exists_simplexChart (hT : T.IsOfClass (𝓡∂ 4) ∞) (hφ : IsCellTube N φ)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) {a : CellModel k l}
    (ha : carrier T (φ a) ⊆ s) :
    ∃ (G : (Fin T.numVertices → ℝ) → CellModel k l)
      (L : (Fin T.numVertices → ℝ) →L[ℝ] CellModel k l),
      (∀ b, carrier T (φ b) ⊆ s → G (coords T (φ b)) = b) ∧
      (∀ᶠ y in 𝓝[closedFace s] coords T (φ a), coords T (φ (G y)) = y ∧
        ContDiffWithinAt ℝ ∞ G (closedFace s) y) ∧
      (∀ u, (∀ i, i ∉ s → u i = 0) → ∑ i, u i = 0 → L u = 0 → u = 0) ∧
      ∀ c : ℝ≥0, 0 < c → ∃ δ > 0,
        LipschitzOnWith c (fun y => G y - L y) (closedFace s ∩ ball (coords T (φ a)) δ) := by
  obtain ⟨g, hg, hgs, hgi⟩ := hT.2 s hs
  set y₀ := coords T (φ a)
  have hy₀ : y₀ ∈ closedFace s := carrier_subset_iff.1 ha
  have hgc : ∀ x, carrier T x ⊆ s → g (coords T x) = x := fun x hx =>
    (hg (T.toHomeomorph.symm x) (carrier_subset_iff.1 hx)).trans (T.toHomeomorph.apply_symm_apply x)
  have hgφ : ∀ᶠ y in 𝓝[closedFace s] y₀, g y ∈ range φ :=
    (hgs.continuousOn y₀ hy₀).eventually_mem (hφ.isOpen_range.mem_nhds (by
      rw [hgc _ ha]
      exact mem_range_self a))
  have hG : ∀ y ∈ closedFace s, g y ∈ range φ →
      ContDiffWithinAt ℝ ∞ (fun y => invFun φ (g y)) (closedFace s) y := fun y hy ⟨p, hp⟩ => by
    have h1 := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
    rw [hp] at h1
    have h2 := h1.comp_contMDiffWithinAt y (hgs y hy)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffWithinAt
  have hGa : ∀ b, carrier T (φ b) ⊆ s → invFun φ (g (coords T (φ b))) = b := fun b hb => by
    rw [hgc _ hb, leftInverse_invFun hφ.injective b]
  obtain ⟨L, hL, hLc⟩ := exists_lipschitzOnWith_sub (convex_closedFace s) hy₀
    ((hG y₀ hy₀ (hgφ.self_of_nhdsWithin hy₀)).of_le (by simp))
  refine ⟨fun y => invFun φ (g y), L, hGa, ?_, fun u hu hu0 hLu => ?_, hLc⟩
  · filter_upwards [hgφ, self_mem_nhdsWithin] with y hy hys
    refine ⟨?_, hG y hys hy⟩
    rw [invFun_eq hy, hg ⟨y, AbstractSimplicialComplex.closedFace_subset_realization _ hs hys⟩ hys]
    exact EulerVect.coords_toHomeomorph _
  · have h1 : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) ((𝓡 k).prod (𝓡 l))
        (fun y => invFun φ (g y)) (closedFace s) y₀ L := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hL.hasMFDerivWithinAt
    have h2 := ((hφ.isLocalDiffeomorph (invFun φ (g y₀))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (h2.comp_hasMFDerivWithinAt y₀ h1).congr_of_eventuallyEq
      (hgφ.mono fun y hy => (invFun_eq hy).symm)
      (invFun_eq (hgφ.self_of_nhdsWithin hy₀)).symm
    refine hgi y₀ hy₀ _ h3 u hu hu0 ?_
    show mfderiv ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) φ (invFun φ (g y₀)) (L u) = 0
    rw [hLu]
    exact map_zero (mfderiv ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) φ (invFun φ (g y₀)))

/-- The barycentric coordinates are Lipschitz on each simplex. -/
theorem exists_norm_coords_sub_le (hT : T.IsOfClass (𝓡∂ 4) ∞) (hφ : IsCellTube N φ)
    (a : CellModel k l) (s : Finset (Fin T.numVertices)) (hs : s ∈ T.faces) :
    ∃ K : ℝ≥0, ∃ δ > 0, ∀ b ∈ ball a δ, ∀ b' ∈ ball a δ, carrier T (φ b) ⊆ s →
      carrier T (φ b') ⊆ s → ‖coords T (φ b') - coords T (φ b)‖ ≤ K * ‖b' - b‖ := by
  have hc : Continuous fun b => coords T (φ b) :=
    EulerVect.continuous_coords.comp hφ.isLocalDiffeomorph.contMDiff.continuous
  by_cases ha : carrier T (φ a) ⊆ s
  · obtain ⟨G, L, hG, -, hL, hLc⟩ := exists_simplexChart hT hφ hs ha
    obtain ⟨i, hi⟩ := T.nonempty_of_mem s hs
    obtain ⟨j, hj, hjs, hjv⟩ := TriangulationB.exists_edgeParametrisation hi
    obtain ⟨K, hK, hKL⟩ := LinearMap.exists_antilipschitzWith (L.comp j).toLinearMap
      (LinearMap.ker_eq_bot'.2 fun u hu => funext fun i =>
        (hj u i).symm.trans (congrFun (hL (j u) (hjs u).1 (hjs u).2 hu) i))
    obtain ⟨δ, hδ, hδL⟩ := hLc (2 * (K * ‖j‖₊ + 1))⁻¹ (by positivity)
    obtain ⟨ε, hε, hεδ⟩ := Metric.continuousAt_iff.1 hc.continuousAt δ hδ
    refine ⟨2 * (K * ‖j‖₊ + 1), ε, hε, fun b hb b' hb' hbs hbs' => ?_⟩
    set d := coords T (φ b') - coords T (φ b)
    have hy := carrier_subset_iff.1 hbs
    have hy' := carrier_subset_iff.1 hbs'
    have h1 := hδL.norm_sub_le ⟨hy', hεδ hb'⟩ ⟨hy, hεδ hb⟩
    rw [hG b hbs, hG b' hbs'] at h1
    have h2 : j (fun i => d i) = d := hjv d (fun i hi => by simp [d, hy.2 i hi, hy'.2 i hi])
      (by simp [d, hy.1.2, hy'.1.2])
    have h3 : ‖d‖ ≤ K * ‖j‖ * ‖L d‖ := by
      have h := hKL.le_mul_dist (fun i => d i) 0
      rw [dist_zero_right, map_zero, dist_zero_right] at h
      calc ‖d‖ = ‖j fun i => d i‖ := by rw [h2]
        _ ≤ ‖j‖ * (K * ‖L (j fun i => d i)‖) := (j.le_opNorm _).trans (by gcongr; exact h)
        _ = _ := by rw [h2]; ring
    set A : ℝ := K * ‖j‖ + 1
    have hA : 0 < A := by positivity
    have h4 : ‖L d‖ ≤ ‖b' - b‖ + (2 * A)⁻¹ * ‖d‖ := by
      have h5 : L d = (b' - b) - (b' - L (coords T (φ b')) - (b - L (coords T (φ b)))) := by
        rw [map_sub]
        abel
      rw [h5]
      exact (norm_sub_le _ _).trans (by gcongr; exact h1)
    have h5 : ‖d‖ ≤ A * (‖b' - b‖ + (2 * A)⁻¹ * ‖d‖) :=
      h3.trans (mul_le_mul (by simp [A]) h4 (norm_nonneg _) hA.le)
    have h6 : A * ((2 * A)⁻¹ * ‖d‖) = ‖d‖ / 2 := by field_simp
    show ‖d‖ ≤ 2 * A * ‖b' - b‖
    linarith
  · obtain ⟨i, hi, his⟩ := Finset.not_subset.1 ha
    have h1 := (EulerVect.isOpen_setOf_subset_carrier (T := T) {i}).preimage
      hφ.isLocalDiffeomorph.contMDiff.continuous
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 h1 a (Finset.singleton_subset_iff.2 hi)
    exact ⟨0, δ, hδ, fun b hb _ _ hbs => (his (hbs (Finset.singleton_subset_iff.1 (h hb)))).elim⟩

/-- **The barycentric coordinates of a smooth triangulation are locally Lipschitz.** -/
theorem exists_lipschitzOnWith_coords (hT : T.IsOfClass (𝓡∂ 4) ∞) (hφ : IsCellTube N φ)
    (a : CellModel k l) :
    ∃ K : ℝ≥0, ∃ δ > 0, LipschitzOnWith K (fun b => coords T (φ b)) (ball a δ) := by
  have hφc := hφ.isLocalDiffeomorph.contMDiff.continuous
  choose! K δ hδ h using fun s hs => exists_norm_coords_sub_le hT hφ a s hs
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ s ∈ T.faces, ε ≤ δ s := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s, s ∈ T.faces → ε ≤ δ s := eventually_all.2 fun s => by
      by_cases hs : s ∈ T.faces
      · filter_upwards [Ioc_mem_nhdsGT (hδ s hs)] with ε hε _ using hε.2
      · exact Eventually.of_forall fun _ h => (hs h).elim
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  refine ⟨Finset.univ.sup K, ε, hε, lipschitzOnWith_of_eventually (convex_ball a ε)
    (EulerVect.continuous_coords.comp hφc).continuousOn fun b hb => ?_⟩
  have ho := (EulerVect.isOpen_setOf_subset_carrier (T := T) (carrier T (φ b))).preimage hφc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds (Finset.Subset.refl _))] with b' hb' hbb'
  have hs := EulerVect.carrier_mem_faces (T := T) (φ b')
  refine (h _ hs b (ball_subset_ball (hεδ _ hs) hb) b' (ball_subset_ball (hεδ _ hs) hb') hbb'
    subset_rfl).trans ?_
  gcongr
  exact Finset.le_sup (f := K) (Finset.mem_univ _)

end HandleCalculus.Gompf

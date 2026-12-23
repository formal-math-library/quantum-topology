/-
The leaves of a Lipschitz foliation in a tube about a closed curve in a leaf.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.GraphLeaves
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Tube

/-!
# The leaves in a tube

Read in a tube about a closed curve in a leaf, the form of a Lipschitz foliation is
`ds - q dt - r dy` with Lipschitz coefficients, and the plaques are graphs.  So the tube, cut open
along a disc, is filled by leaves that are graphs.  A path in a leaf next to the curve is on one of
them, and the leaf shows where the holonomy along the curve carries its first point.

## Main results

* `FurtherProofs.TautFoliation.IsTube.exists_isLeafHeight`
-/

open Set Filter Function Manifold
open scoped ContDiff NNReal Topology
open GaugeAnalysis.ContactExistence (Space3)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A function that is locally Lipschitz on a compact set has a bounded extension that is Lipschitz
everywhere. -/
theorem exists_lipschitzWith_eqOn {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {s : Set X}
    (hs : IsCompact s) (hf : LocallyLipschitzOn s f) :
    ∃ (g : X → ℝ) (K B : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ B) ∧ EqOn g f s := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact hs
  obtain ⟨g, hg, he⟩ := hK.extend_real
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨fun x => max (min (g x) B.toNNReal) (-B.toNNReal), K, B.toNNReal,
    (hg.min_const _).max_const _, fun x => ?_, fun x hx => ?_⟩
  · exact abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self B.toNNReal.2)⟩
  · have h1 := abs_le.1 ((hB x hx).trans (Real.le_coe_toNNReal B))
    beta_reduce
    rw [← he hx, min_eq_left h1.2, max_eq_left h1.1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {S : Set (OpenPartialHomeomorph M (Plane × Line))} {Z : (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : Space3 → M}

/-- The slope in the direction `i` of the planes on which `α` vanishes, read by the map `X`. -/
def tubeSlope (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (X : Space3 → M) (i : Fin 3)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  -α (X !₂[p.1, p.2.1, p.2.2]) fun _ =>
    mfderiv (𝓡 3) (𝓡 3) X !₂[p.1, p.2.1, p.2.2] (EuclideanSpace.single i 1)

/-- A vector of space as a combination of the standard vectors. -/
theorem vec3_eq (a b c : ℝ) : (!₂[a, b, c] : Space3) = a • EuclideanSpace.single 0 1 +
    b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

/-- The slopes are locally Lipschitz. -/
theorem locallyLipschitz_tubeSlope (hα : ∀ x, IsLipschitzAt α x) (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (i : Fin 3) : LocallyLipschitz (tubeSlope α X i) := fun p => by
  have h1 := IsLipschitzAt.of_pullback (α := pullback (𝓡 3) (𝓡 3) X α) (hX !₂[p.1, p.2.1, p.2.2])
    (hα _) (.of_forall fun _ => rfl)
  rw [IsLipschitzAt, formInChart_modelSpace] at h1
  have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : Space3) := by
    simp only [vec3_eq]
    fun_prop
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_comp h2.continuous.continuousAt
    h2.contDiffAt.exists_lipschitzOnWith (x := p) (f := fun z =>
      (show Space3 [⋀^Fin 1]→L[ℝ] ℝ from pullback (𝓡 3) (𝓡 3) X α z)) h1
  exact ⟨_, U, hU, (-ContinuousAlternatingMap.apply ℝ Space3 ℝ
    fun _ : Fin 1 => EuclideanSpace.single i 1).lipschitz.comp_lipschitzOnWith hK⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form in the coordinates given by `X`. -/
theorem apply_mfderiv_tube (hZ : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z))
    (h1 : ∀ x, α x (fun _ => Z x) = 1) (t y s a b c : ℝ) :
    α (X !₂[t, y, s]) (fun _ => mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s] !₂[a, b, c]) =
      c - leafSlope (tubeSlope α X 0) (tubeSlope α X 1) (t, y) s (a, b) := by
  let A : Space3 →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm
    (show Space3 [⋀^Fin 1]→L[ℝ] ℝ from α (X !₂[t, y, s]))
  let D : Space3 →L[ℝ] Space3 := mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s]
  have h3 : A (D (EuclideanSpace.single 2 1)) = 1 := by
    refine Eq.trans ?_ (h1 (X !₂[t, y, s]))
    exact congrArg (α (X !₂[t, y, s])) (funext fun _ => hZ !₂[t, y, s])
  have h4 : A (D !₂[a, b, c]) = a * A (D (EuclideanSpace.single 0 1)) +
      b * A (D (EuclideanSpace.single 1 1)) + c := by
    simp only [vec3_eq, map_add, map_smul, h3, smul_eq_mul, mul_one]
  refine Eq.trans h4 ?_
  rw [leafSlope_apply]
  change _ = c - (-A (D (EuclideanSpace.single 0 1)) * a + -A (D (EuclideanSpace.single 1 1)) * b)
  ring

/-- The form vanishes on the velocity of a family of points of a plaque, read by `X`. -/
theorem apply_mfderiv_fderiv_eq_zero (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : F → Space3} {κ : F → Plane} {x : F}
    {c : Line} (hm : DifferentiableAt ℝ m x) (hκ : DifferentiableAt ℝ κ x)
    (hx : (κ x, c) ∈ φ.target) (he : (fun x => X (m x)) =ᶠ[𝓝 x] fun x => φ.symm (κ x, c)) (v : F) :
    α (X (m x)) (fun _ => mfderiv (𝓡 3) (𝓡 3) X (m x) (fderiv ℝ m x v)) = 0 := by
  have h1 := DFunLike.congr_fun (((hX (m x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    hm.hasFDerivAt.hasMFDerivAt).mfderiv v
  have h2 := DFunLike.congr_fun (((h.contMDiffAt_plaque φ hφ _ hx).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x hκ.hasFDerivAt.hasMFDerivAt).mfderiv v
  have h3 : ∀ y : M, y = φ.symm (κ x, c) → (α y fun _ => (show Space3 from
      mfderiv (𝓡 3) (𝓡 3) X (m x) (fderiv ℝ m x v))) = 0 := by
    rintro _ rfl
    refine Eq.trans (congrArg (α (φ.symm (κ x, c))) (funext fun _ => ?_))
      (h.apply_plaque φ hφ _ hx (fderiv ℝ κ x v))
    exact h1.symm.trans ((DFunLike.congr_fun he.mfderiv_eq v).trans h2)
  exact h3 _ he.self_of_nhds

/-- Through each point of the tube there is a leaf that is a graph, and it is in a plaque. -/
theorem exists_leaf_tube (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hZ : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z)) {t y s : ℝ}
    (hb : Bijective (mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s])) (hs : X !₂[t, y, s] ∈ φ.source) :
    ∃ w : ℝ × ℝ → ℝ, w (t, y) = s ∧ ContDiffAt ℝ ∞ w (t, y) ∧ ∀ᶠ p in 𝓝 (t, y),
      HasFDerivAt w (leafSlope (tubeSlope α X 0) (tubeSlope α X 1) p (w p)) p ∧
      X !₂[p.1, p.2, w p] ∈ φ.source ∧
      (φ (X !₂[p.1, p.2, w p])).2 = (φ (X !₂[t, y, s])).2 := by
  have hi := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun z => hX z) hb
  set z : Space3 := !₂[t, y, s]
  set u₀ := (φ (X z)).1
  set c := (φ (X z)).2
  set π : Plane → M := fun u => φ.symm (u, c)
  have hπ : ContMDiffAt 𝓘(ℝ, Plane) (𝓡 3) ∞ π u₀ :=
    h.contMDiffAt_plaque φ hφ (φ (X z)) (φ.map_source hs)
  have hπ0 : π u₀ = X z := φ.left_inv hs
  set σ : Plane → Space3 := fun u => hi.localInverse (π u)
  have hσ0 : σ u₀ = z := by
    simp only [σ, hπ0]
    exact hi.localInverse_left_inv hi.localInverse_mem_target
  have hσ : ContDiffAt ℝ ∞ σ u₀ := by
    refine (ContMDiffAt.comp u₀ ?_ hπ).contDiffAt
    rw [hπ0]
    exact hi.localInverse_contMDiffAt
  have hXσ : (fun u => X (σ u)) =ᶠ[𝓝 u₀] π :=
    (hπ.continuousAt.eventually (hπ0 ▸ hi.localInverse_eventuallyEq_right)).mono fun u hu => hu
  have hut : ∀ᶠ u in 𝓝 u₀, (u, c) ∈ φ.target :=
    (Continuous.prodMk_left c).continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (φ.map_source hs))
  have hσd : DifferentiableAt ℝ σ u₀ := hσ.differentiableAt (by simp)
  -- the projection of the plaque to the plane is a local diffeomorphism
  have hD : ∀ v, fderiv ℝ σ u₀ v 0 = 0 → fderiv ℝ σ u₀ v 1 = 0 → v = 0 := fun v hv0 hv1 => by
    have h1 := apply_mfderiv_fderiv_eq_zero h hφ hX (κ := id) hσd differentiableAt_id
      (φ.map_source hs) hXσ v
    have h2 : fderiv ℝ σ u₀ v = !₂[0, 0, fderiv ℝ σ u₀ v 2] := by
      ext i
      fin_cases i
      exacts [hv0, hv1, rfl]
    rw [h2, hσ0, apply_mfderiv_tube hZ h.apply_eq_one, leafSlope_apply, mul_zero, mul_zero,
      add_zero, sub_zero] at h1
    rw [h1, vec3_eq, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h2
    have h3 : ContDiffAt ℝ ∞ (fun z => (φ (X z)).1) (σ u₀) := by
      rw [hσ0]
      exact (((h.contMDiffOn_fst φ hφ).contMDiffAt (φ.open_source.mem_nhds hs)).comp z
        (hX z)).contDiffAt
    have h4 : (fun u => (φ (X (σ u))).1) =ᶠ[𝓝 u₀] id := by
      filter_upwards [hXσ, hut] with u h5 h6
      rw [h5, φ.right_inv h6]
      rfl
    have h5 : HasFDerivAt (fun u => (φ (X (σ u))).1)
        ((fderiv ℝ (fun z => (φ (X z)).1) (σ u₀)).comp (fderiv ℝ σ u₀)) u₀ :=
      HasFDerivAt.comp (g := fun z => (φ (X z)).1) u₀
        (h3.differentiableAt (by simp)).hasFDerivAt hσd.hasFDerivAt
    have h6 := DFunLike.congr_fun (h5.unique ((hasFDerivAt_id u₀).congr_of_eventuallyEq h4)) v
    rw [ContinuousLinearMap.comp_apply, h2, map_zero] at h6
    exact h6.symm
  set τ : Plane → ℝ × ℝ := fun u => (σ u 0, σ u 1)
  have hτ0 : τ u₀ = (t, y) := by
    simp only [τ, hσ0]
    rfl
  let pr (i : Fin 3) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hτ : ContDiffAt ℝ ∞ τ u₀ :=
    ((pr 0).contDiff.contDiffAt.comp u₀ hσ).prodMk ((pr 1).contDiff.contDiffAt.comp u₀ hσ)
  let T : Plane →L[ℝ] ℝ × ℝ := ((pr 0).comp (fderiv ℝ σ u₀)).prod ((pr 1).comp (fderiv ℝ σ u₀))
  have hT : HasFDerivAt τ T u₀ := ((pr 0).hasFDerivAt.comp u₀ hσd.hasFDerivAt).prodMk
    ((pr 1).hasFDerivAt.comp u₀ hσd.hasFDerivAt)
  have hTi : Injective T := (injective_iff_map_eq_zero T).2 fun v hv =>
    hD v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  let L : Plane ≃L[ℝ] ℝ × ℝ :=
    (LinearMap.linearEquivOfInjective (T : Plane →ₗ[ℝ] ℝ × ℝ) hTi (by simp)).toContinuousLinearEquiv
  have hL : HasFDerivAt τ (L : Plane →L[ℝ] ℝ × ℝ) u₀ := hT
  set ν := hτ.localInverse hL (by simp)
  have hν : ContDiffAt ℝ ∞ ν (t, y) := hτ0 ▸ hτ.to_localInverse hL (by simp)
  have hν0 : ν (t, y) = u₀ := hτ0 ▸ hτ.localInverse_apply_image hL (by simp)
  have hτν : ∀ᶠ p in 𝓝 (t, y), τ (ν p) = p :=
    hτ0 ▸ (hτ.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse
  have hw : ContDiffAt ℝ ∞ (fun p => σ (ν p) 2) (t, y) :=
    (pr 2).contDiff.contDiffAt.comp (t, y) ((hν0.symm ▸ hσ).comp (t, y) hν)
  refine ⟨fun p => σ (ν p) 2, by
    beta_reduce
    rw [hν0, hσ0]
    rfl, hw, ?_⟩
  have hν' : Tendsto ν (𝓝 (t, y)) (𝓝 u₀) := hν0 ▸ hν.continuousAt.tendsto
  have hm : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), X !₂[p.1, p.2, σ (ν p) 2] = φ.symm (ν p, c) := by
    filter_upwards [hτν, hν'.eventually hXσ] with p h1 h2
    rw [← show X (σ (ν p)) = φ.symm (ν p, c) from h2]
    congr 1
    ext i
    fin_cases i
    exacts [(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm, rfl]
  filter_upwards [hm.eventually_nhds, hν'.eventually hut,
    (hw.of_le (m := 1) (by simp)).eventually (by simp),
    (hν.of_le (m := 1) (by simp)).eventually (by simp)] with p h1 h2 h3 h4
  rw [h1.self_of_nhds, φ.right_inv h2]
  refine ⟨?_, φ.map_target h2, rfl⟩
  have h5 := (h3.differentiableAt one_ne_zero).hasFDerivAt
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h6 : HasFDerivAt (fun p : ℝ × ℝ => (!₂[p.1, p.2, σ (ν p) 2] : Space3))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1) +
        (fderiv ℝ (fun p => σ (ν p) 2) p).smulRight (EuclideanSpace.single 2 1)) p := by
    simp only [vec3_eq]
    exact ((hasFDerivAt_fst.smul_const _).add (hasFDerivAt_snd.smul_const _)).add
      (h5.smul_const _)
  have h7 := apply_mfderiv_fderiv_eq_zero h hφ hX (κ := ν) h6.differentiableAt
    (h4.differentiableAt one_ne_zero) h2 h1 v
  have h8 := vec3_eq v.1 v.2 (fderiv ℝ (fun p => σ (ν p) 2) p v)
  rw [h6.fderiv] at h7
  have h9 := (apply_mfderiv_tube hZ h.apply_eq_one p.1 p.2 (σ (ν p) 2) v.1 v.2
    (fderiv ℝ (fun p => σ (ν p) 2) p v)).symm.trans ((congrArg (α (X !₂[p.1, p.2, σ (ν p) 2]))
      (funext fun _ => congrArg (mfderiv (𝓡 3) (𝓡 3) X !₂[p.1, p.2, σ (ν p) 2]) h8)).trans h7)
  exact sub_eq_zero.1 h9


variable {F : Topology.Pseudogroup.CodimensionFoliation 3 1 M} {o : Manifold.Orientation (𝓡 3) M}
  {γ : ℝ → M} {ε : ℝ}

/-- The differential of the tube is bijective near the axis. -/
theorem IsTube.bijective_mfderiv (hX : IsTube o Z α γ ε X) (t : ℝ) {y s : ℝ} (hy : y ∈ Ioo (-ε) ε)
    (hs : s ∈ Ioo (-ε) ε) : Bijective (mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s]) := by
  obtain ⟨A, hA, -⟩ := hX.preservesAt t y hy s hs
  rw [← show ⇑A = mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s] from funext hA]
  exact A.bijective

/-- The slope vanishes on the axis of the tube. -/
theorem IsTube.tubeSlope_axis (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ)
    (hX : IsTube o Z α γ ε X) (t : ℝ) : tubeSlope α X 0 (t, 0, 0) = 0 := by
  obtain ⟨φ, hφ, hs, hd, -⟩ := hγ.exists_chart t
  have h1 : HasFDerivAt (fun t : ℝ => (!₂[t, 0, 0] : Space3))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)) t := by
    simp only [vec3_eq, zero_smul, add_zero]
    exact (hasFDerivAt_id t).smul_const _
  have h2 := apply_mfderiv_fderiv_eq_zero h hφ hX.contMDiff (κ := fun t => (φ (γ t)).1)
    (c := (φ (γ t)).2) h1.differentiableAt (hd.differentiableAt (by simp))
    (φ.map_source hs.self_of_nhds.1) (hs.mono fun s hs => by
      beta_reduce
      rw [← hs.2, hX.apply_axis, Prod.mk.eta, φ.left_inv hs.1]) 1
  rw [h1.fderiv] at h2
  refine neg_eq_zero.2 (Eq.trans ?_ h2)
  exact congrArg (α (X !₂[t, 0, 0])) (funext fun _ =>
    congrArg (mfderiv (𝓡 3) (𝓡 3) X !₂[t, 0, 0]) (one_smul ℝ (EuclideanSpace.single 0 1)).symm)

/-- A tube about a leaf loop is filled by leaves that are graphs. -/
theorem IsTube.exists_leafHeight (h : IsLipschitzFoliation S Z α) (hS : IsFlowAtlas F S)
    (hγ : IsLeafLoop S γ) (hε : 0 < ε) (hX : IsTube o Z α γ ε X) :
    ∃ ρ L w, IsLeafHeight α ε X ρ L w := by
  have h0 := lt_min hε one_pos
  set η := min ε 1 / 2
  have hη : 0 < η := half_pos h0
  have hηε : η < ε := (half_lt_self h0).trans_le (min_le_left _ _)
  have hη1 : η < 1 := (half_lt_self h0).trans_le (min_le_right _ _)
  have hI : ∀ {y}, y ∈ Ioo (-η) η → y ∈ Ioo (-ε) ε := fun {y} hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs : IsCompact (Icc (-1 : ℝ) 2 ×ˢ Icc (-η) η ×ˢ Icc (-η) η) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hl := locallyLipschitz_tubeSlope h.isLipschitzAt hX.contMDiff
  obtain ⟨q, K, B, hq, hB, hqe⟩ := exists_lipschitzWith_eqOn hs (hl 0).locallyLipschitzOn
  obtain ⟨r, K', -, hr, -, hre⟩ := exists_lipschitzWith_eqOn hs (hl 1).locallyLipschitzOn
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ y ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η,
      (t, y, s) ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-η) η ×ˢ Icc (-η) η := fun t ht y hy s hs =>
    ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hy, Ioo_subset_Icc_self hs⟩
  have hqr : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ y ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η,
      leafSlope (tubeSlope α X 0) (tubeSlope α X 1) (t, y) s = leafSlope q r (t, y) s :=
    fun t ht y hy s hs => by
      rw [leafSlope, leafSlope, hqe (hmem t ht y hy s hs), hre (hmem t ht y hy s hs)]
  have hz : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hflat : ∀ t ∈ Ioo (-η) η, ∀ y ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η,
      q (t, y, s) = 0 ∧ r (t, y, s) = 0 := fun t ht y hy s hs => by
    have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : ∀ i, tubeSlope α X i (t, y, s) = -(EuclideanSpace.single i 1 : Space3) 2 := fun i =>
      congrArg Neg.neg (hX.apply_flat t (hI ht) y (hI hy) s (hI hs) _)
    rw [hqe (hmem t ht' y hy s hs), hre (hmem t ht' y hy s hs), h1, h1]
    simp
  have hleaf : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ y ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η, ∃ w : ℝ × ℝ → ℝ,
      w (t, y) = s ∧ ContDiffAt ℝ ∞ w (t, y) ∧
        ∀ᶠ p in 𝓝 (t, y), HasFDerivAt w (leafSlope q r p (w p)) p := fun t ht y hy s hs => by
    obtain ⟨φ, hφ, hx⟩ := hS.exists_mem_source (X !₂[t, y, s])
    obtain ⟨w, hw, hwc, hwd⟩ := exists_leaf_tube h hφ hX.contMDiff hX.mfderiv_apply
      (hX.bijective_mfderiv t (hI hy) (hI hs)) hx
    refine ⟨w, hw, hwc, ?_⟩
    have h1 : ∀ᶠ p in 𝓝 (t, y), w p ∈ Ioo (-η) η :=
      hwc.continuousAt.preimage_mem_nhds (hw.symm ▸ Ioo_mem_nhds hs.1 hs.2)
    filter_upwards [hwd, h1, prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hy.1 hy.2)]
      with p h2 h3 h4
    rw [← hqr p.1 h4.1 p.2 h4.2 _ h3]
    exact h2.1
  obtain ⟨ρ, hρ, hρ1, hρη, L, w, hw, hwa, hw0, hwL, hwl⟩ := exists_leafHeights
    (hq.weaken (le_max_left K K')) (hr.weaken (le_max_right K K')) hB hη
    (fun t ht => (hqe (hmem t ht 0 hz 0 hz)).trans (hX.tubeSlope_axis h hγ t)) hflat hleaf
  have hT : ∀ {t}, t ∈ Ioo (-ρ) (1 + ρ) → t ∈ Ioo (-1 : ℝ) 2 := fun {t} ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hR : ∀ {y}, y ∈ Ioo (-ρ) ρ → y ∈ Ioo (-η) η := fun {y} hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨ρ, L, w, hρ, fun t ht y hy l hl => hI (hw t ht y hy l hl).1,
    fun t ht y hy l hl => (hw t ht y hy l hl).2.1, fun t ht y hy l hl a b => by
      rw [apply_mfderiv_tube hX.mfderiv_apply h.apply_eq_one, (hw t ht y hy l hl).2.2.fderiv,
        hqr t (hT ht) y (hR hy) _ (hw t ht y hy l hl).1, sub_self], hwa, hw0, hwL, hwl⟩


omit [IsManifold (𝓡 3) ∞ M] in
/-- The lines in the third direction are mapped to orbits. -/
theorem hasMFDerivAt_line (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hZ : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z)) (t y s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => X !₂[t, y, s]) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (X !₂[t, y, s]))) := by
  have h1 : HasFDerivAt (fun s : ℝ => (!₂[t, y, s] : Space3))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)) s := by
    simp only [vec3_eq]
    exact ((hasFDerivAt_id s).smul_const _).const_add _
  refine (((hX !₂[t, y, s]).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    h1.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun a => ?_)
  exact (map_smul (mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s]) (show ℝ from a) _).trans
    (congrArg ((show ℝ from a) • ·) (hZ !₂[t, y, s]))

/-- The leaf coordinates are constant along the lines in the third direction. -/
theorem fst_eq_of_mem (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hZ : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z)) {t y : ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : IsPreconnected J) (hs : ∀ s ∈ J, X !₂[t, y, s] ∈ φ.source) {s s' : ℝ}
    (hsJ : s ∈ J) (hsJ' : s' ∈ J) : (φ (X !₂[t, y, s])).1 = (φ (X !₂[t, y, s'])).1 := by
  have h1 : ∀ s ∈ J, HasDerivAt (fun s => (φ (X !₂[t, y, s])).1) 0 s := fun s hsJ => by
    have h2 : HasFDerivAt (fun s => (φ (X !₂[t, y, s])).1) (show ℝ →L[ℝ] Plane from
        (mfderiv (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) (X !₂[t, y, s])).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (X !₂[t, y, s])))) s :=
      (HasMFDerivAt.comp (g := fun x => (φ x).1) s (((h.contMDiffOn_fst φ hφ).contMDiffAt
        (φ.open_source.mem_nhds (hs s hsJ))).mdifferentiableAt (by simp)).hasMFDerivAt
          (hasMFDerivAt_line hX hZ t y s)).hasFDerivAt
    refine h2.hasDerivAt.congr_deriv (Eq.trans ?_ (h.mfderiv_fst φ hφ _ (hs s hsJ)))
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) (X !₂[t, y, s]))
      (one_smul ℝ (Z (X !₂[t, y, s])))
  exact hJ.is_const_of_deriv_eq_zero hJc
    (fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h1 s hs).deriv)
    hsJ hsJ'

/-- Near a point of the tube, the points of the line through it in a chart are on the line in the
third direction. -/
theorem eventually_exists_eq (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hZ : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z)) {t y s : ℝ}
    (hs : X !₂[t, y, s] ∈ φ.source) {U : Set ℝ} (hU : U ∈ 𝓝 s) :
    ∀ᶠ r in 𝓝 (φ (X !₂[t, y, s])).2, ∃ s' ∈ U,
      X !₂[t, y, s'] = φ.symm ((φ (X !₂[t, y, s])).1, r) := by
  obtain ⟨δ, hδ, hmono⟩ := h.strictMonoOn_snd φ hφ (fun s => X !₂[t, y, s]) s
    (.of_forall fun s => hasMFDerivAt_line hX hZ t y s) hs
  have hc : Continuous fun s => X !₂[t, y, s] := continuous_iff_continuousAt.2 fun s =>
    (hasMFDerivAt_line hX hZ t y s).continuousAt
  obtain ⟨δ', hδ', hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hU
    (Ioo_mem_nhds (sub_lt_self s hδ) (lt_add_of_pos_right s hδ)))
      (hc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs)))
  rw [Real.ball_eq_Ioo] at hb
  have hJ : Icc (s - δ' / 2) (s + δ' / 2) ⊆ Ioo (s - δ') (s + δ') := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsJ : s ∈ Icc (s - δ' / 2) (s + δ' / 2) := ⟨by linarith, by linarith⟩
  have hle : s - δ' / 2 ≤ s + δ' / 2 := by linarith
  have h2 : Continuous fun p : Plane × Line => p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd
  have h3 : ContinuousOn (fun s => (φ (X !₂[t, y, s])).2 0) (Icc (s - δ' / 2) (s + δ' / 2)) :=
    fun x hx => (h2.continuousAt.comp (ContinuousAt.comp (f := fun s => X !₂[t, y, s])
      (φ.continuousAt (hb (hJ hx)).2) hc.continuousAt)).continuousWithinAt
  have h4 : Continuous fun r : Line => r 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  filter_upwards [h4.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
    (hmono (hb (hJ (left_mem_Icc.2 hle))).1.2 (hb (hJ hsJ)).1.2 (by linarith))
    (hmono (hb (hJ hsJ)).1.2 (hb (hJ (right_mem_Icc.2 hle))).1.2 (by linarith)))] with r hr
  obtain ⟨s', hs', hr'⟩ := intermediate_value_Icc hle h3 (Ioo_subset_Icc_self hr)
  refine ⟨s', (hb (hJ hs')).1.1, ?_⟩
  have h5 : φ (X !₂[t, y, s']) = ((φ (X !₂[t, y, s])).1, r) := by
    refine Prod.ext (fst_eq_of_mem h hφ hX hZ isOpen_Ioo isPreconnected_Ioo (fun x hx => (hb hx).2)
      (hJ hs') (hJ hsJ)) ?_
    ext i
    rw [Subsingleton.elim i 0]
    exact hr'
  rw [← h5, φ.left_inv (hb (hJ hs')).2]

/-- The points of a line of a chart that starts on the axis of the tube are in the tube, if the line
does not meet the ends of the line in the third direction. -/
theorem exists_eq_of_segment [T2Space M] (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hX : ContMDiff (𝓡 3) (𝓡 3) ∞ X)
    (hZ : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z)) {t δ : ℝ} (hδ : 0 < δ)
    {p : Plane × Line} (h0 : φ.symm p = X !₂[t, 0, 0]) {r₁ : Line}
    (ht : ∀ r ∈ segment ℝ p.2 r₁, (p.1, r) ∈ φ.target ∧ φ.symm (p.1, r) ≠ X !₂[t, 0, δ] ∧
      φ.symm (p.1, r) ≠ X !₂[t, 0, -δ]) :
    ∃ s ∈ Ioo (-δ) δ, X !₂[t, 0, s] = φ.symm (p.1, r₁) := by
  have hc : Continuous fun s => X !₂[t, 0, s] := continuous_iff_continuousAt.2 fun s =>
    (hasMFDerivAt_line hX hZ t 0 s).continuousAt
  refine ((convex_segment p.2 r₁).isPreconnected.induction₂' (fun r r' : Line =>
    (∃ s ∈ Ioo (-δ) δ, X !₂[t, 0, s] = φ.symm (p.1, r)) →
      ∃ s ∈ Ioo (-δ) δ, X !₂[t, 0, s] = φ.symm (p.1, r')) (fun r hr => ?_)
        (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) (left_mem_segment ℝ p.2 r₁)
          (right_mem_segment ℝ p.2 r₁)) ⟨0, ⟨by linarith, hδ⟩, h0.symm⟩
  refine nhdsWithin_le_nhds ?_
  by_cases hr' : ∃ s ∈ Ioo (-δ) δ, X !₂[t, 0, s] = φ.symm (p.1, r)
  · obtain ⟨s, hs, he⟩ := hr'
    have h1 : φ (X !₂[t, 0, s]) = (p.1, r) := by rw [he, φ.right_inv (ht r hr).1]
    have h2 := eventually_exists_eq h hφ hX hZ (he ▸ φ.map_target (ht r hr).1)
      (Ioo_mem_nhds hs.1 hs.2)
    rw [h1] at h2
    exact h2.mono fun r' hr' => ⟨fun _ => hr', fun _ => ⟨s, hs, he⟩⟩
  · have h1 : φ.symm (p.1, r) ∉ (fun s => X !₂[t, 0, s]) '' Icc (-δ) δ := by
      rintro ⟨s, hs, he⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      exacts [(ht r hr).2.2 he.symm, (ht r hr).2.1 he.symm, hr' ⟨s, hs, he⟩]
    have h2 : ContinuousAt (fun r => φ.symm (p.1, r)) r :=
      ContinuousAt.comp (φ.continuousAt_symm (ht r hr).1) (Continuous.prodMk_right p.1).continuousAt
    filter_upwards [h2.preimage_mem_nhds
      ((isCompact_Icc.image hc).isClosed.isOpen_compl.mem_nhds h1)] with r' h3
    have h4 : ¬∃ s ∈ Ioo (-δ) δ, X !₂[t, 0, s] = φ.symm (p.1, r') := fun ⟨s, hs, he⟩ =>
      h3 ⟨s, Ioo_subset_Icc_self hs, he⟩
    exact ⟨fun h => (hr' h).elim, fun h => (h4 h).elim⟩

/-- The heights of a path in a leaf above the axis solve the equation of the leaves. -/
theorem IsTube.hasDerivWithinAt_height (h : IsLipschitzFoliation S Z α)
    (hX : IsTube o Z α γ ε X) {V : Set (M × M)} {Γ : ℝ → M} (hΓ : IsParallelPath S V γ Γ)
    {s : ℝ → ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Ioo (-ε) ε ∧ X !₂[t, 0, s t] = Γ t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt s (tubeSlope α X 0 (t, 0, s t)) (Icc 0 1) t := by
  obtain ⟨φ, hφ, hev⟩ := hΓ t ht
  have hε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [(hs t ht).1.1, (hs t ht).1.2],
    by linarith [(hs t ht).1.1, (hs t ht).1.2]⟩
  have ht' := hev.self_of_nhdsWithin ht
  have hb := hX.bijective_mfderiv t hε (hs t ht).1
  obtain ⟨w, hw, hwc, hwd⟩ := exists_leaf_tube h hφ hX.contMDiff hX.mfderiv_apply hb
    ((hs t ht).2 ▸ ht'.2.1)
  -- the height is continuous
  have hγ : Continuous γ := by
    have h1 : Continuous fun t : ℝ => (!₂[t, 0, 0] : Space3) := by
      simp only [vec3_eq]
      fun_prop
    exact (hX.contMDiff.continuous.comp h1).congr hX.apply_axis
  have hΓc : ContinuousWithinAt Γ (Icc 0 1) t := by
    have h1 : ContinuousAt (fun s => φ.symm ((φ (γ s)).1, (φ (Γ t)).2)) t := by
      refine ContinuousAt.comp (g := φ.symm) ?_ ((ContinuousAt.fst (ContinuousAt.comp
        (φ.continuousAt ht'.1) hγ.continuousAt)).prodMk continuousAt_const)
      rw [← ht'.2.2.1, Prod.mk.eta]
      exact φ.continuousAt_symm (φ.map_source ht'.2.1)
    refine h1.continuousWithinAt.congr_of_eventuallyEq_of_mem (hev.mono fun s hs => ?_) ht
    beta_reduce
    rw [← hs.2.2.1, ← hs.2.2.2.1, Prod.mk.eta, φ.left_inv hs.2.1]
  have hsc : ContinuousWithinAt s (Icc 0 1) t := by
    refine tendsto_def.2 fun N hN => ?_
    have hpr : ∀ i : Fin 3, Continuous fun z : Space3 => z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h1 : {z : Space3 | z 1 ∈ Ioo (-ε) ε ∧ z 2 ∈ N ∩ Ioo (-ε) ε} ∈ 𝓝 !₂[t, 0, s t] :=
      inter_mem ((hpr 1).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hε.1 hε.2))
        ((hpr 2).continuousAt.preimage_mem_nhds
          (inter_mem hN (Ioo_mem_nhds (hs t ht).1.1 (hs t ht).1.2)))
    have h2 := image_mem_map (m := X) h1
    rw [map_nhds_eq_of_bijective_mfderiv ((hX.contMDiff _).of_le (by simp)) hb, (hs t ht).2] at h2
    filter_upwards [hΓc h2, self_mem_nhdsWithin] with t' ⟨z, hz, he⟩ ht''
    have h3 : (!₂[z 0, z 1, z 2] : Space3) = z := by
      ext i
      fin_cases i <;> rfl
    rw [← (hs t' ht'').2, ← h3] at he
    have h4 := hX.eq_of_apply_eq t' (z 0) 0 hε (z 1) hz.1 (s t') (hs t' ht'').1 (z 2) hz.2.2 he.symm
    rw [mem_preimage, ← h4.2.2]
    exact hz.2.1
  -- so it is the height of the leaf
  have hwt : Tendsto (fun t => w (t, 0)) (𝓝 t) (𝓝 (s t)) :=
    hw ▸ ContinuousAt.comp (g := w) hwc.continuousAt (Continuous.prodMk_left 0).continuousAt
  have hm : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s t), X !₂[p.1, 0, p.2] ∈ φ.source ∧ p.2 ∈ Ioo (-ε) ε := by
    have h1 : Continuous fun p : ℝ × ℝ => (!₂[p.1, 0, p.2] : Space3) := by
      simp only [vec3_eq]
      fun_prop
    exact inter_mem ((hX.contMDiff.continuous.comp h1).continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (show X !₂[t, 0, s t] ∈ φ.source from (hs t ht).2 ▸ ht'.2.1)))
      (continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds (hs t ht).1.1 (hs t ht).1.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hm
  rw [← ball_prod_same] at hball
  have he : s =ᶠ[𝓝[Icc 0 1] t] fun t => w (t, 0) := by
    filter_upwards [hev, self_mem_nhdsWithin, hsc (Metric.ball_mem_nhds _ hδ),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ),
      nhdsWithin_le_nhds (hwt (Metric.ball_mem_nhds _ hδ)),
      nhdsWithin_le_nhds ((Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually hwd)]
      with t' h1 h2 h3 h4 h5 h6
    have h7 := fst_eq_of_mem h hφ hX.contMDiff hX.mfderiv_apply (t := t') (y := 0)
      Metric.isOpen_ball (convex_ball (s t) δ).isPreconnected
      (fun x hx => (hball (t', x) ⟨h4, hx⟩).1) h3 h5
    have h8 : X !₂[t', 0, s t'] = X !₂[t', 0, w (t', 0)] := by
      refine φ.injOn (hball (t', s t') ⟨h4, h3⟩).1 h6.2.1 (Prod.ext h7 ?_)
      rw [h6.2.2, (hs t' h2).2, (hs t ht).2, h1.2.2.2.1]
    exact (hX.eq_of_apply_eq t' t' 0 hε 0 hε _ (hs t' h2).1 _ (hball (t', w (t', 0)) ⟨h4, h5⟩).2
      h8).2.2.symm
  have h1 := hasDerivAt_leafSlope_fst hwd.self_of_nhds.1
  rw [hw] at h1
  exact h1.hasDerivWithinAt.congr_of_eventuallyEq he hw.symm

/-- Along the axis the leaves solve an ordinary differential equation. -/
theorem IsLeafHeight.hasDerivAt (h : IsLipschitzFoliation S Z α) (hX : IsTube o Z α γ ε X) {ρ : ℝ}
    {L : ℝ≥0} {w : ℝ → ℝ → ℝ → ℝ} (hw : IsLeafHeight α ε X ρ L w) {t y l : ℝ}
    (ht : t ∈ Ioo (-ρ) (1 + ρ)) (hy : y ∈ Ioo (-ρ) ρ) (hl : l ∈ Ioo (-ρ) ρ) :
    HasDerivAt (fun t => w t y l) (tubeSlope α X 0 (t, y, w t y l)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  refine (HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => w p.1 p.2 l) t
    ((hw.contDiffAt t ht y hy l hl).differentiableAt (by simp)).hasFDerivAt h1).congr_deriv ?_
  have h2 := hw.apply_eq_zero t ht y hy l hl 1 0
  rw [apply_mfderiv_tube hX.mfderiv_apply h.apply_eq_one, sub_eq_zero] at h2
  rw [h2, leafSlope_apply, mul_one, mul_zero, add_zero]

/-- If the holonomy moves points of `K` near the curve, then it does so in the tube. -/
theorem IsLeafHeight.exists_ne [T2Space M] (h : IsLipschitzFoliation S Z α) (hS : IsFlowAtlas F S)
    (hX : IsTube o Z α γ ε X) {ρ : ℝ} {L : ℝ≥0} {w : ℝ → ℝ → ℝ → ℝ}
    (hw : IsLeafHeight α ε X ρ L w) {K : Set M} (hK : MovesNear S K γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l ∈ Ioo (-ρ) ρ, |l| < δ ∧ X !₂[0, 0, l] ∈ K ∧ w 1 0 l ≠ l := by
  have hρ := hw.pos
  have hz : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hε : 0 < ε := by
    have := hw.mem 0 ⟨by linarith, by linarith⟩ 0 hz 0 hz
    linarith [this.1, this.2]
  have hz' : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  obtain ⟨δ₀, hδ₀, h1, h2, h3⟩ : ∃ δ₀ > 0, δ₀ < δ ∧ δ₀ < ρ ∧ δ₀ < ε := by
    obtain ⟨δ₀, h1, h2⟩ := exists_between (lt_min hδ (lt_min hρ hε))
    exact ⟨δ₀, h1, h2.trans_le (min_le_left _ _), h2.trans_le ((min_le_right _ _).trans
      (min_le_left _ _)), h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- the path stays in the tube if it avoids the ends of the lines
  have hc : ∀ a : ℝ, Continuous fun t : ℝ => X !₂[t, 0, a] := fun a => by
    have h1 : Continuous fun t : ℝ => (!₂[t, 0, a] : Space3) := by
      simp only [vec3_eq]
      fun_prop
    exact hX.contMDiff.continuous.comp h1
  have hV : ∀ a ∈ Ioo (-ε) ε, a ≠ 0 →
      ((fun t => (γ t, X !₂[t, 0, a])) '' Icc (0 : ℝ) 1)ᶜ ∈ 𝓝ˢ (diagonal M) := fun a ha ha0 => by
    refine (isCompact_Icc.image (Continuous.prodMk ((hc 0).congr hX.apply_axis)
      (hc a))).isClosed.isOpen_compl.mem_nhdsSet.2 ?_
    rintro x hx ⟨t, -, rfl⟩
    have h4 : X !₂[t, 0, 0] = X !₂[t, 0, a] := (hX.apply_axis t).trans hx
    exact ha0 (hX.eq_of_apply_eq t t 0 hz' 0 hz' 0 hz' a ha h4).2.2
  obtain ⟨Γ, hΓ, hΓK, hΓ1⟩ := hK _ (inter_mem (hV δ₀ ⟨by linarith, h3⟩ hδ₀.ne')
    (hV (-δ₀) ⟨by linarith, by linarith⟩ (neg_ne_zero.2 hδ₀.ne')))
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Ioo (-δ₀) δ₀, X !₂[t, 0, s] = Γ t := fun t ht => by
    obtain ⟨φ, hφ, hev⟩ := hΓ t ht
    obtain ⟨h4, h5, h6, -, h7⟩ := hev.self_of_nhdsWithin ht
    obtain ⟨a, b, r, -, hT⟩ := hS.target_eq φ hφ
    have h8 := hT ▸ φ.map_source h4
    have h9 := hT ▸ φ.map_source h5
    obtain ⟨s, hs, he⟩ := exists_eq_of_segment h hφ hX.contMDiff hX.mfderiv_apply hδ₀
      (p := φ (γ t)) (r₁ := (φ (Γ t)).2) ((φ.left_inv h4).trans (hX.apply_axis t).symm)
      fun r hr => ⟨hT ▸ ⟨h8.1, (convex_ball b _).segment_subset h8.2 h9.2 hr⟩,
        fun he => (h7 r hr).1 ⟨t, ht, by rw [he]⟩, fun he => (h7 r hr).2 ⟨t, ht, by rw [he]⟩⟩
    exact ⟨s, hs, by rw [he, ← h6, Prod.mk.eta, φ.left_inv h5]⟩
  choose! s hs he using hs
  have hsε : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Ioo (-ε) ε := fun t ht =>
    ⟨by linarith [(hs t ht).1], by linarith [(hs t ht).2]⟩
  have hd := fun t ht => hX.hasDerivWithinAt_height h hΓ
    (fun t ht => ⟨hsε t ht, he t ht⟩) (t := t) ht
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hl : s 0 ∈ Ioo (-ρ) ρ := ⟨by linarith [(hs 0 h01).1], by linarith [(hs 0 h01).2]⟩
  have hI : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (-ρ) (1 + ρ) := fun {t} ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdw := fun t ht => hw.hasDerivAt h hX (hI (t := t) ht) hz hl
  obtain ⟨C, hC⟩ := (locallyLipschitz_tubeSlope h.isLipschitzAt hX.contMDiff
    0).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 0 ×ˢ Icc (-ε) ε))
  have key : EqOn s (fun t => w t 0 (s 0)) (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t x => tubeSlope α X 0 (t, 0, x)) (K := C)
      (s := fun _ => Icc (-ε) ε)
      (fun t ht x hx y hy => (hC ⟨Ico_subset_Icc_self ht, ⟨le_rfl, le_rfl⟩, hx⟩
        ⟨Ico_subset_Icc_self ht, ⟨le_rfl, le_rfl⟩, hy⟩).trans_eq (by simp [Prod.edist_eq]))
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => Ioo_subset_Icc_self (hsε t (Ico_subset_Icc_self ht)))
      (fun t ht => (hdw t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => Ioo_subset_Icc_self (hw.mem t (hI (Ico_subset_Icc_self ht)) 0 hz _ hl))
      (hw.eq_self 0 hz 0 hz _ hl).symm
  refine ⟨s 0, hl, (abs_lt.2 (hs 0 h01)).trans h1, (he 0 h01).symm ▸ hΓK, fun h5 => hΓ1 ?_⟩
  rw [← he 1 h11, ← he 0 h01, key h11]
  beta_reduce
  rw [h5]
  simpa using hX.apply_add 0 0 (s 0)

/-- **The leaves in a tube.**  A tube about a leaf loop is filled by leaves that are graphs, and if
the holonomy along the loop moves points of `K` near the loop, then it moves points of `K` on the
third axis. -/
theorem IsTube.exists_isLeafHeight [T2Space M] (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ) {ε : ℝ} (hε : 0 < ε) {X : Space3 → M}
    (hX : IsTube o Z α γ ε X) {K : Set M} (hK : MovesNear S K γ) :
    ∃ ρ L w, IsLeafHeight α ε X ρ L w ∧
      ∀ δ > 0, ∃ l ∈ Ioo (-ρ) ρ, |l| < δ ∧ X !₂[0, 0, l] ∈ K ∧ w 1 0 l ≠ l := by
  obtain ⟨ρ, L, w, hw⟩ := hX.exists_leafHeight h hS hγ hε
  exact ⟨ρ, L, w, hw, fun δ hδ => hw.exists_ne h hS hX hK hδ⟩

end FurtherProofs.TautFoliation

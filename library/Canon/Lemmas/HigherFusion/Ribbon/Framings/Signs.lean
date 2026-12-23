import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Field
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Unfolded

/-!
# The signs of a solid framing on the two sides of a wall

In the coordinates of a parametrisation a solid framing of a family of manifolds with walls is a
matrix.  Off the walls its determinant does not vanish, at least over the parameters over which the
framing is injective on the tangent spaces of the strata; so it has a constant sign on each side of
a wall.  The framing has no fold at the wall if and only if both signs agree, and this can be seen
in a single member of the family.

## Main definitions

* `HigherFusion.HasNoFold S g y`: a map `g` of the tangent vectors of a set `S` has no fold near the
  point `y`.

## Main results

* `HigherFusion.WalledFamily.IsManifold.isUnfoldedAt`: a solid framing has no fold near a point if
  it has none at points of the walls nearby.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (continuous_toVec)

variable {Q : ParameterSpace} {B C : Set Q.Point} {N : ℕ}

/-- A map `g` of the tangent vectors of a set `S` has no fold near the point `y₀`: up to linear maps
of `ℝ³` with a determinant that is not negative, it is a continuous injection of the tangent
spaces. -/
def HasNoFold (S : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → (Fin N → ℝ) → Fin 3 → ℝ)
    (y₀ : Fin N → ℝ) : Prop :=
  ∃ ψ : (Fin N → ℝ) → Matrix (Fin 3) (Fin N) ℝ, ContinuousWithinAt ψ S y₀ ∧
    ∀ᶠ y in 𝓝[S] y₀, InjOn (ψ y *ᵥ ·) (tangentConeAt ℝ S y) ∧
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ A.det ∧
        ∀ v ∈ tangentConeAt ℝ S y, g y v = A *ᵥ (ψ y *ᵥ v)

/-- The matrix of the derivative of a parametrisation `κ` at the point with the coordinates `φ`. -/
def chartMatrix (φ : (Fin N → ℝ) × Q.Vec → Fin 3 → ℝ) (κ : (Fin 3 → ℝ) × Q.Vec → Fin N → ℝ)
    (z : Q.Points N) : Matrix (Fin N) (Fin 3) ℝ :=
  ((fderiv ℝ κ (φ (Q.toVec z), Q.vec z.2)).comp (.inl ℝ _ _)).toLinearMap.toMatrix'

/-- The matrix of a solid framing in the coordinates of a parametrisation. -/
def chartFrame (f : Q.Points N × (Fin N → ℝ) → Fin 3 → ℝ) (φ : (Fin N → ℝ) × Q.Vec → Fin 3 → ℝ)
    (κ : (Fin 3 → ℝ) × Q.Vec → Fin N → ℝ) (z : Q.Points N) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i k => f (z, (chartMatrix φ κ z).col k) i

/-- The point of a family with the coordinates `x` in a parametrisation. -/
def chartPoint (κ : (Fin 3 → ℝ) × Q.Vec → Fin N → ℝ) (x : (Fin 3 → ℝ) × Q.Point) : Q.Points N :=
  (κ (x.1, Q.vec x.2), x.2)

/-- The derivative of a parametrisation. -/
theorem chartMatrix_mulVec (φ : (Fin N → ℝ) × Q.Vec → Fin 3 → ℝ)
    (κ : (Fin 3 → ℝ) × Q.Vec → Fin N → ℝ) (z : Q.Points N) (u : Fin 3 → ℝ) :
    chartMatrix φ κ z *ᵥ u = fderiv ℝ κ (φ (Q.toVec z), Q.vec z.2) (u, 0) :=
  LinearMap.toMatrix'_mulVec _ u

/-- In a manifold with a wall the complement of the wall is dense, unless the manifold is a wall. -/
theorem subset_closure_sdiff {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) (hm' : m.1 ≠ {0}) :
    m.1 ⊆ closure (m.1 \ m.2) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [← compl_eq_univ_sdiff]
    exact fun t _ => dense_compl_singleton 0 t
  · simp
  · simp
  · exact absurd rfl hm'

namespace FramedFamily.IsChartAt

variable {m : Set ℝ × Set ℝ}

section

variable {W : FramedFamily Q} {w : Q.Points W.dim} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- The derivative of the coordinates is a left inverse of that of the parametrisation. -/
theorem leftInverse_fderiv (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.space) :
    Function.LeftInverse (fun v => fderiv ℝ φ (Q.toVec w) (v, 0))
      fun u => fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (u, 0) := by
  have hκ : κ (φ (Q.toVec w), Q.vec w.2) = w.1 := (h.mem_space.self_of_nhds.1 hw).2.2
  have h1 : HasFDerivAt κ _ (φ (Q.toVec w), Q.vec w.2) :=
    (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt φ (fderiv ℝ φ (Q.toVec w)) (κ (φ (Q.toVec w), Q.vec w.2), Q.vec w.2) := by
    rw [hκ]
    exact (h.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h3 := (HasFDerivAt.comp (g := φ) (f := fun y : (Fin 3 → ℝ) × Q.Vec => (κ y, y.2)) _ h2
    (h1.prodMk hasFDerivAt_snd)).unique (hasFDerivAt_fst.congr_of_eventuallyEq h.left_inv)
  exact fun u => DFunLike.congr_fun h3 (u, 0)

/-- Off the walls there is a parametrisation without a wall. -/
theorem of_notMem_wall (h : W.IsChartAt B w (univ, {0}) φ κ) (hw : w ∈ W.space)
    (hw' : w ∉ W.wall) : W.IsChartAt B w (univ, ∅) φ κ := by
  have hφ : φ (Q.toVec w) 2 ≠ 0 := fun h2 => hw' (h.mem_wall.self_of_nhds.2 ⟨hw, h2⟩)
  have hc : ContinuousAt (fun z => φ (Q.toVec z) 2) w :=
    (continuous_apply 2).continuousAt.comp' (continuous_fst.continuousAt.comp' h.continuousAt)
  refine ⟨.inl rfl, h.contDiffAt, h.contDiffAt_symm, h.left_inv, h.mem_space, ?_⟩
  filter_upwards [h.mem_wall, hc.eventually_ne hφ] with z hz hz'
  exact ⟨fun hzW => (hz' (hz.1 hzW).2).elim, fun hzW => hzW.2.elim⟩

/-- Only a manifold that is a wall has dimension two. -/
theorem ne_singleton (h : W.IsChartAt B w m φ κ) {t : ℝ} (ht : t ∈ m.1 \ m.2) : m.1 ≠ {0} := by
  intro hm
  have h0 := hm.le ht.1
  rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
  · exact absurd (hm.le (mem_univ 1)) one_ne_zero
  all_goals exact ht.2 h0

/-- The derivative of a parametrisation depends continuously on the point. -/
theorem continuousAt_chartMatrix (h : W.IsChartAt B w m φ κ) :
    ContinuousAt (chartMatrix φ κ) w := by
  have h1 : ContinuousAt (fderiv ℝ κ) (φ (Q.toVec w), Q.vec w.2) :=
    h.contDiffAt_symm.self_of_nhds.continuousAt_fderiv (by simp)
  have h2 : ContinuousAt (fun z : Q.Points W.dim => fderiv ℝ κ (φ (Q.toVec z), Q.vec z.2)) w :=
    ContinuousAt.comp (f := fun z : Q.Points W.dim => (φ (Q.toVec z), Q.vec z.2)) h1 h.continuousAt
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_
  exact (continuous_apply i).continuousAt.comp (h2.clm_apply continuousAt_const)

/-- The point with given coordinates depends continuously on them. -/
theorem continuousAt_chartPoint (h : W.IsChartAt B w m φ κ) :
    ContinuousAt (chartPoint κ) (φ (Q.toVec w), w.2) := by
  refine ContinuousAt.prodMk ?_ continuousAt_snd
  exact ContinuousAt.comp (g := κ) (f := fun x : (Fin 3 → ℝ) × Q.Point => (x.1, Q.vec x.2))
    h.contDiffAt_symm.self_of_nhds.continuousAt
      (continuous_fst.prodMk (Q.continuous_vec.comp continuous_snd)).continuousAt

/-- Near a point of the family the points with given coordinates tend to it. -/
theorem tendsto_chartPoint (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.space) :
    Tendsto (chartPoint κ) (𝓝 (φ (Q.toVec w), w.2)) (𝓝 w) := by
  have h0 : chartPoint κ (φ (Q.toVec w), w.2) = w :=
    Prod.ext (h.mem_space.self_of_nhds.1 hw).2.2 rfl
  have h1 := h.continuousAt_chartPoint.tendsto
  rwa [h0] at h1

/-- The points of the family in terms of their coordinates. -/
theorem eventually_chartPoint (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.space) :
    ∀ᶠ x in 𝓝 (φ (Q.toVec w), w.2), φ (Q.toVec (chartPoint κ x)) = x.1 ∧
      (x.2 ∈ B → x.1 2 ∈ m.1 → chartPoint κ x ∈ W.space) := by
  have h1 : Tendsto (fun x : (Fin 3 → ℝ) × Q.Point => (x.1, Q.vec x.2)) (𝓝 (φ (Q.toVec w), w.2))
      (𝓝 (φ (Q.toVec w), Q.vec w.2)) :=
    (continuous_fst.prodMk (Q.continuous_vec.comp continuous_snd)).tendsto _
  filter_upwards [(h.tendsto_chartPoint hw).eventually h.mem_space, h1.eventually h.left_inv]
    with x h2 h3
  have h4 : φ (Q.toVec (chartPoint κ x)) = x.1 := h3
  rw [h4] at h2
  exact ⟨h4, fun hB hm => h2.2 ⟨hB, hm, rfl⟩⟩

end

variable {W : WalledFamily Q} {w : Q.Points W.dim} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ} {f : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- The tangent vectors are the images of the directions of the standard manifold. -/
theorem eventually_mem_tangents (h : (W.withFrame 0).IsChartAt B w m φ κ) :
    ∀ᶠ z in 𝓝[W.space] w, ∀ u : Fin 3 → ℝ,
      (z, chartMatrix φ κ z *ᵥ u) ∈ W.tangents ↔ (m.1 = {0} → u 2 = 0) := by
  filter_upwards [h.tangent_eq, eventually_mem_nhdsWithin] with z hz hzW u
  simp only [chartMatrix_mulVec]
  constructor
  · intro hx
    obtain ⟨v, hv, hvu⟩ := hz.2.le hx.2
    exact hz.1 hvu ▸ hv
  · exact fun hu => ⟨hzW, hz.2.ge ⟨u, hu, rfl⟩⟩

/-- The matrix of a solid framing describes it, and it depends continuously on the point. -/
theorem eventually_chartFrame (h : (W.withFrame 0).IsChartAt B w m φ κ) (hf : W.IsTangentMap f) :
    ∀ᶠ z in 𝓝[W.space] w, ContinuousWithinAt (chartFrame f φ κ) W.space z ∧
      ∀ u : Fin 3 → ℝ, (m.1 = {0} → u 2 = 0) →
        f (z, chartMatrix φ κ z *ᵥ u) = chartFrame f φ κ z *ᵥ u := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h.eventually_mem_tangents,
    nhdsWithin_le_nhds h.eventually_isChartAt, eventually_mem_nhdsWithin] with z hz hzc hzW
  have hz' := hz.self_of_nhdsWithin hzW
  constructor
  · refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun k => ?_
    suffices H : ContinuousWithinAt (fun z : Q.Points W.dim => f (z, (chartMatrix φ κ z).col k))
        W.space z from (continuous_apply i).continuousAt.comp_continuousWithinAt H
    simp only [← Matrix.mulVec_single_one] at hz hz' ⊢
    by_cases hk : m.1 = {0} → (Pi.single k 1 : Fin 3 → ℝ) 2 = 0
    · have hc : ContinuousAt (fun z : Q.Points W.dim =>
          (z, chartMatrix φ κ z *ᵥ Pi.single k 1)) z :=
        continuousAt_id.prodMk ((continuous_id.matrix_mulVec continuous_const).continuousAt.comp
          hzc.continuousAt_chartMatrix)
      exact (hf.continuousOn _ ((hz' _).2 hk)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hc.continuousWithinAt, hz.mono fun z' hz' => (hz' _).2 hk⟩)
    · exact (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq
        (hz.mono fun z' hz' => hf.eq_zero _ fun h => hk ((hz' _).1 h))
          (hf.eq_zero _ fun h => hk ((hz' _).1 h))
  · intro u hu
    obtain ⟨A, hA⟩ := hf.exists_matrix z
    rw [hA _ ((hz' u).2 hu), Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : u k = 0
    · rw [hk, mul_zero, mul_zero]
    · have hk' : m.1 = {0} → (Pi.single k 1 : Fin 3 → ℝ) 2 = 0 := fun h =>
        Pi.single_eq_of_ne (fun h2 : (2 : Fin 3) = k => hk (h2 ▸ hu h)) _
      have := hA _ ((hz' _).2 hk')
      rw [Matrix.mulVec_single_one] at this
      exact congrArg (· * u k) (congrFun this i).symm

/-- The determinant of the matrix is continuous. -/
theorem eventually_continuousWithinAt_det (h : (W.withFrame 0).IsChartAt B w m φ κ)
    (hf : W.IsTangentMap f) : ∀ᶠ z in 𝓝[W.space] w,
      ContinuousWithinAt (fun z => (chartFrame f φ κ z).det) W.space z :=
  (h.eventually_chartFrame hf).mono fun _ hz =>
    ((continuous_id.matrix_det (R := ℝ) (n := Fin 3)).tendsto _).comp hz.1

/-- A solid framing has no fold near a point where its determinant does not change its sign. -/
theorem isUnfoldedAt_of_det (h : (W.withFrame 0).IsChartAt B w m φ κ) (hf : W.IsTangentMap f)
    {ε : ℝ} (hε : ε ≠ 0) (hD : ∀ᶠ z in 𝓝[W.space] w, 0 ≤ ε * (chartFrame f φ κ z).det) :
    W.IsUnfoldedAt f w := by
  let G : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ := fun z =>
    ((fderiv ℝ φ (Q.toVec z)).comp (.inl ℝ _ _)).toLinearMap.toMatrix'
  have H := (h.tangent_eq.and (h.eventually_chartFrame hf)).and
    (hD.and (nhdsWithin_le_nhds h.eventually_isChartAt))
  obtain ⟨O, hO, hOW⟩ := eventually_iff_exists_mem.1 (eventually_nhdsWithin_iff.1 H)
  refine ⟨O, hO, fun z => ε • G z, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨-, -, hc⟩ := hOW z hz.2 hz.1
    have h1 : ContinuousAt (fun z : Q.Points W.dim => fderiv ℝ φ (Q.toVec z)) z :=
      (hc.contDiffAt.self_of_nhds.continuousAt_fderiv (by simp)).comp continuous_toVec.continuousAt
    have h2 : ContinuousAt G z := continuousAt_pi.2 fun i => continuousAt_pi.2 fun k =>
      (continuous_apply i).continuousAt.comp (h1.clm_apply continuousAt_const)
    exact (h2.const_smul ε).continuousWithinAt
  · obtain ⟨⟨ht, -, hF⟩, hD, hc⟩ := hOW z hz.2 hz.1
    have hG : ∀ u, (ε • G z) *ᵥ (chartMatrix φ κ z *ᵥ u) = ε • u := fun u => by
      rw [Matrix.smul_mulVec, chartMatrix_mulVec]
      exact congrArg (ε • ·) ((LinearMap.toMatrix'_mulVec _ _).trans
        (hc.leftInverse_fderiv hz.1 u))
    simp only [← chartMatrix_mulVec] at ht
    refine ⟨?_, ε⁻¹ • chartFrame f φ κ z, ?_, fun v hv => ?_⟩
    · intro v hv v' hv' e
      obtain ⟨u, -, rfl⟩ := ht.2.le hv
      obtain ⟨u', -, rfl⟩ := ht.2.le hv'
      simp only [hG] at e
      exact congrArg _ (smul_right_injective _ hε e)
    · have h1 : ε⁻¹ ^ 3 * (chartFrame f φ κ z).det =
          (ε⁻¹ ^ 2) ^ 2 * (ε * (chartFrame f φ κ z).det) := by
        field_simp
      rw [Matrix.det_smul, Fintype.card_fin, h1]
      positivity
    · obtain ⟨u, hu, rfl⟩ := ht.2.le hv.2
      simp only [hG]
      rw [hF u hu, Matrix.smul_mulVec, Matrix.mulVec_smul, inv_smul_smul₀ hε]

/-- Near a point where a solid framing of one manifold has no fold its determinant does not change
its sign. -/
theorem exists_det (h : (W.withFrame 0).IsChartAt B w m φ κ) (hw : w ∈ W.space) (hm : m.1 ≠ {0})
    (hu : HasNoFold {y | (y, w.2) ∈ W.space} (fun y v => f ((y, w.2), v)) w.1) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ y in 𝓝[{y | (y, w.2) ∈ W.space}] w.1,
      0 ≤ ε * (chartFrame f φ κ (y, w.2)).det := by
  obtain ⟨ψ, hψ, H⟩ := hu
  let K : (Fin W.dim → ℝ) → Matrix (Fin W.dim) (Fin 3) ℝ := fun y => chartMatrix φ κ (y, w.2)
  have hb : Tendsto (fun y => (y, w.2)) (𝓝[{y | (y, w.2) ∈ W.space}] w.1) (𝓝[W.space] w) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left w.2).continuousWithinAt,
      eventually_mem_nhdsWithin⟩
  have hc : ContinuousWithinAt (fun y => (ψ y * K y).det) {y | (y, w.2) ∈ W.space} w.1 := by
    have h1 : ContinuousWithinAt K {y | (y, w.2) ∈ W.space} w.1 :=
      h.continuousAt_chartMatrix.tendsto.comp (hb.mono_right nhdsWithin_le_nhds)
    have h2 : Continuous fun p : Matrix (Fin 3) (Fin W.dim) ℝ × Matrix (Fin W.dim) (Fin 3) ℝ =>
        p.1 * p.2 := continuous_fst.matrix_mul continuous_snd
    have h3 : ContinuousWithinAt (fun y => ψ y * K y) {y | (y, w.2) ∈ W.space} w.1 :=
      (h2.tendsto (ψ w.1, K w.1)).comp (hψ.prodMk h1)
    exact ((continuous_id.matrix_det (R := ℝ) (n := Fin 3)).tendsto _).comp h3
  have ht := h.eventually_mem_tangents
  have hK : ∀ u, K w.1 *ᵥ u ∈ tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1 := fun u =>
    ((ht.self_of_nhdsWithin hw u).2 fun h => absurd h hm).2
  have hε : (ψ w.1 * K w.1).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hi := (h.tangent_eq.self_of_nhdsWithin hw).1
    simp only [← chartMatrix_mulVec] at hi
    refine hv (hi ((H.self_of_nhdsWithin hw).1 (hK v) (hK 0) ?_))
    simp only [Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  refine ⟨_, hε, ?_⟩
  have h1 : ContinuousWithinAt (fun y => (ψ w.1 * K w.1).det * (ψ y * K y).det)
    {y | (y, w.2) ∈ W.space} w.1 := continuousWithinAt_const.mul hc
  filter_upwards [h1.eventually_const_lt (mul_self_pos.2 hε), hb.eventually ht, H]
    with y hy ht' ⟨_, A, hA, hAf⟩
  have e : chartFrame f φ κ (y, w.2) = A * (ψ y * K y) := by
    ext i k
    have h2 := hAf _ ((ht' (Pi.single k 1)).2 fun h => absurd h hm).2
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h2
    exact congrFun h2 i
  rw [e, Matrix.det_mul, mul_left_comm]
  positivity

/-- A function on the manifolds that does not vanish over a convex set of parameters, at the heights
in an interval, has a constant sign there. -/
theorem exists_sign (h : (W.withFrame 0).IsChartAt B w m φ κ) (hw : w ∈ W.space) {J : Set ℝ}
    (hJ : Convex ℝ J) (hJm : J ⊆ m.1) (hC : Convex ℝ (Q.retract ⁻¹' C)) (hCB : C ⊆ B)
    {g : Q.Points W.dim → ℝ} (hg : ∀ᶠ z in 𝓝[W.space] w, ContinuousWithinAt g W.space z)
    (hg0 : ∀ᶠ z in 𝓝[W.space] w, z.2 ∈ C → φ (Q.toVec z) 2 ∈ J → g z ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧
      ∀ᶠ z in 𝓝[W.space] w, z.2 ∈ C → φ (Q.toVec z) 2 ∈ J → 0 < ε * g z := by
  let L : (Fin 3 → ℝ) × Q.Vec → (Fin 3 → ℝ) × Q.Point := fun v => (v.1, Q.retract v.2)
  have hLc : Continuous L := continuous_fst.prodMk (Q.continuous_retract.comp continuous_snd)
  have hL : Tendsto L (𝓝 (φ (Q.toVec w), Q.vec w.2)) (𝓝 (φ (Q.toVec w), w.2)) := by
    simpa only [L, Q.retract_vec] using hLc.tendsto (φ (Q.toVec w), Q.vec w.2)
  have H := (h.eventually_chartPoint hw).and ((h.tendsto_chartPoint hw).eventually
    (h.eventually_isChartAt.and (eventually_nhdsWithin_iff.1 (hg.and hg0))))
  obtain ⟨r, hr, hrH⟩ := Metric.eventually_nhds_iff_ball.1 (hL.eventually H)
  let K : Set ((Fin 3 → ℝ) × Q.Vec) := Metric.ball (φ (Q.toVec w), Q.vec w.2) r ∩
    {v | v.1 2 ∈ J ∧ v.2 ∈ Q.retract ⁻¹' C}
  have hK : IsPreconnected K := by
    refine ((convex_ball _ r).inter fun x hx y hy a b ha hb hab => ?_).isPreconnected
    exact ⟨hJ hx.1 hy.1 ha hb hab, hC hx.2 hy.2 ha hb hab⟩
  have hKs : ∀ v ∈ K, chartPoint κ (L v) ∈ W.space := fun v hv =>
    (hrH v hv.1).1.2 (hCB hv.2.2) (hJm hv.2.1)
  have hF : ContinuousOn (fun v => g (chartPoint κ (L v))) K := by
    intro v hv
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hrH v hv.1
    have h4 := h2.continuousAt_chartPoint
    rw [h1] at h4
    exact (h3 (hKs v hv)).1.comp (f := fun v => chartPoint κ (L v))
      (ContinuousAt.comp (f := L) (g := chartPoint κ) h4 hLc.continuousAt).continuousWithinAt hKs
  have hF0 : ∀ v ∈ K, g (chartPoint κ (L v)) ≠ 0 := fun v hv => by
    obtain ⟨⟨h1, -⟩, -, h3⟩ := hrH v hv.1
    exact (h3 (hKs v hv)).2 hv.2.2 (h1.symm ▸ hv.2.1)
  have hsign : ∀ v ∈ K, ∀ v' ∈ K, 0 < g (chartPoint κ (L v)) * g (chartPoint κ (L v')) := by
    intro v hv v' hv'
    by_contra hle
    obtain ⟨x, hx, hx0⟩ := hK.intermediate_value hv' hv (continuousOn_const.mul hF)
      ⟨not_lt.1 hle, mul_self_nonneg (g (chartPoint κ (L v)))⟩
    exact (mul_ne_zero (hF0 v hv) (hF0 x hx)) hx0
  have hz : ∀ᶠ z in 𝓝[W.space] w, z.2 ∈ C → φ (Q.toVec z) 2 ∈ J →
      ∃ v ∈ K, chartPoint κ (L v) = z := by
    filter_upwards [nhdsWithin_le_nhds (h.continuousAt.eventually (Metric.ball_mem_nhds _ hr)),
      nhdsWithin_le_nhds h.mem_space, eventually_mem_nhdsWithin] with z h1 h2 hzW hzC hzJ
    have h3 : Q.retract (Q.vec z.2) = z.2 := Q.retract_vec z.2
    refine ⟨(φ (Q.toVec z), Q.vec z.2), ⟨h1, hzJ, (congrArg (· ∈ C) h3).mpr hzC⟩, Prod.ext ?_ h3⟩
    exact (congrArg (fun b => κ (φ (Q.toVec z), Q.vec b)) h3).trans (h2.1 hzW).2.2
  rcases K.eq_empty_or_nonempty with hKe | ⟨v, hv⟩
  · refine ⟨1, one_ne_zero, hz.mono fun z hz hzC hzJ => ?_⟩
    obtain ⟨v, hv, -⟩ := hz hzC hzJ
    exact (hKe.le hv).elim
  · refine ⟨_, hF0 v hv, hz.mono fun z hz hzC hzJ => ?_⟩
    obtain ⟨v', hv', rfl⟩ := hz hzC hzJ
    exact hsign v hv v' hv'

/-- Near every point there are points over a dense set of parameters, at the heights in a dense
set. -/
theorem frequently_mem (h : (W.withFrame 0).IsChartAt B w m φ κ) (hw : w ∈ W.space) (hCB : C ⊆ B)
    (hC : w.2 ∈ closure C) {J : Set ℝ} (hJm : J ⊆ m.1) (hJ : φ (Q.toVec w) 2 ∈ closure J) :
    ∃ᶠ z in 𝓝[W.space] w, z.2 ∈ C ∧ φ (Q.toVec z) 2 ∈ J := by
  have hx : (φ (Q.toVec w), w.2) ∈ closure ((Function.eval 2 ⁻¹' J : Set (Fin 3 → ℝ)) ×ˢ C) := by
    rw [closure_prod_eq, ← (isOpenMap_eval 2).preimage_closure_eq_closure_preimage
      (continuous_apply 2)]
    exact ⟨hJ, hC⟩
  rw [mem_closure_iff_frequently] at hx
  rw [frequently_nhdsWithin_iff]
  refine (h.tendsto_chartPoint hw).frequently
    ((hx.and_eventually (h.eventually_chartPoint hw)).mono ?_)
  rintro x ⟨⟨hxJ, hxC⟩, h1, h2⟩
  exact ⟨⟨hxC, h1.symm ▸ hxJ⟩, h2 (hCB hxC) (hJm hxJ)⟩

/-- The determinant of a solid framing does not vanish off the walls. -/
theorem eventually_det_ne_zero (h : (W.withFrame 0).IsChartAt B w m φ κ) (hf : W.IsTangentMap f)
    (hi : ∀ z ∈ W.space, z.2 ∈ C → InjOn (fun v => f (z, v)) (W.tangent z)) :
    ∀ᶠ z in 𝓝[W.space] w, z.2 ∈ C → φ (Q.toVec z) 2 ∈ m.1 \ m.2 →
      (chartFrame f φ κ z).det ≠ 0 := by
  filter_upwards [h.eventually_chartFrame hf, h.tangent_eq,
    nhdsWithin_le_nhds h.eventually_isChartAt, nhdsWithin_le_nhds h.mem_wall,
    eventually_mem_nhdsWithin] with z hz ht hc hwall hzW hzC hzJ h0
  have hm := h.ne_singleton hzJ
  have ht' : W.tangent z = _ :=
    (hc.tangent_shape hzW fun h => hzJ.2 (hwall.1 h).2).trans ht.2
  have hK : ∀ u : Fin 3 → ℝ, chartMatrix φ κ z *ᵥ u ∈ W.tangent z := fun u =>
    ht'.ge ⟨u, fun h => absurd h hm, (chartMatrix_mulVec φ κ z u).symm⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hinj := ht.1
  simp only [← chartMatrix_mulVec] at hinj
  exact hv (hinj (hi z hzW hzC (hK v) (hK 0) ((hz.2 v fun h => absurd h hm).trans
    (hv0.trans ((Matrix.mulVec_zero _).symm.trans (hz.2 0 fun h => absurd h hm).symm)))))

/-- The determinant of a solid framing of surfaces is zero. -/
theorem eventually_det_eq_zero (h : (W.withFrame 0).IsChartAt B w m φ κ) (hf : W.IsTangentMap f)
    (hm : m.1 = {0}) : ∀ᶠ z in 𝓝[W.space] w, (chartFrame f φ κ z).det = 0 := by
  filter_upwards [h.eventually_mem_tangents] with z hz
  refine Matrix.det_eq_zero_of_column_eq_zero 2 fun i => congrFun (hf.eq_zero _ ?_) i
  rw [← Matrix.mulVec_single_one, hz]
  simp [hm]

/-- Off the walls the determinant has a constant sign, if it has the same sign on the two sides of a
wall. -/
theorem exists_sign_det (h : (W.withFrame 0).IsChartAt B w m φ κ) (hw : w ∈ W.space)
    (hf : W.IsTangentMap f) (hi : ∀ z ∈ W.space, z.2 ∈ C → InjOn (fun v => f (z, v)) (W.tangent z))
    (hC : Convex ℝ (Q.retract ⁻¹' C)) (hCB : C ⊆ B)
    (H : m = (univ, {0}) → ∃ᶠ p in 𝓝[W.space] w ×ˢ 𝓝[W.space] w,
      (p.1.2 ∈ C ∧ φ (Q.toVec p.1) 2 ∈ Ioi 0) ∧ (p.2.2 ∈ C ∧ φ (Q.toVec p.2) 2 ∈ Iio 0) ∧
        0 ≤ (chartFrame f φ κ p.1).det * (chartFrame f φ κ p.2).det) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ z in 𝓝[W.space] w, z.2 ∈ C → φ (Q.toVec z) 2 ∈ m.1 \ m.2 →
      0 < ε * (chartFrame f φ κ z).det := by
  have key : ∀ J : Set ℝ, Convex ℝ J → J ⊆ m.1 \ m.2 → ∃ ε : ℝ, ε ≠ 0 ∧
      ∀ᶠ z in 𝓝[W.space] w, z.2 ∈ C → φ (Q.toVec z) 2 ∈ J → 0 < ε * (chartFrame f φ κ z).det :=
    fun J hJ hJm => h.exists_sign hw hJ (hJm.trans sdiff_subset) hC hCB
      (h.eventually_continuousWithinAt_det hf)
      ((h.eventually_det_ne_zero hf hi).mono fun z hz hzC hzJ => hz hzC (hJm hzJ))
  rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
  · exact key _ (by simpa using convex_univ) subset_rfl
  · obtain ⟨ε, hε, h1⟩ := key (Ioi 0) (convex_Ioi 0) fun t ht => ⟨trivial, ne_of_gt ht⟩
    obtain ⟨ε', -, h2⟩ := key (Iio 0) (convex_Iio 0) fun t ht => ⟨trivial, ne_of_lt ht⟩
    obtain ⟨p, ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩, hp⟩, h3, h4⟩ :=
      ((H rfl).and_eventually (h1.prod_mk h2)).exists
    refine ⟨ε, hε, (h1.and h2).mono fun z hz hzC hzJ => ?_⟩
    rcases lt_or_gt_of_ne hzJ.2 with hz0 | hz0
    · have h5 := mul_pos (h3 hp1 hp1') (h4 hp2 hp2')
      rw [mul_mul_mul_comm] at h5
      have h6 := mul_pos (pos_of_mul_pos_left h5 hp) (hz.2 hzC hz0)
      have h7 : ε * ε' * (ε' * (chartFrame f φ κ z).det) =
          ε * (chartFrame f φ κ z).det * (ε' * ε') := by ring
      exact pos_of_mul_pos_left (h7 ▸ h6) (mul_self_nonneg ε')
    · exact hz.1 hzC hz0
  · exact key _ (by simpa using convex_Ioi (0 : ℝ)) subset_rfl
  · exact key _ (by simpa using convex_Iio (0 : ℝ)) subset_rfl
  · exact key _ (by simpa using convex_empty) subset_rfl

/-- A solid framing over a dense convex set of parameters has no fold near a point, if it has the
same sign on the two sides of a wall. -/
theorem isUnfoldedAt (h : (W.withFrame 0).IsChartAt B w m φ κ) (hw : w ∈ W.space)
    (hf : W.IsTangentMap f) (hi : ∀ z ∈ W.space, z.2 ∈ C → InjOn (fun v => f (z, v)) (W.tangent z))
    (hC : Convex ℝ (Q.retract ⁻¹' C)) (hCB : C ⊆ B) (hBC : B ⊆ closure C)
    (H : m = (univ, {0}) → ∃ᶠ p in 𝓝[W.space] w ×ˢ 𝓝[W.space] w,
      (p.1.2 ∈ C ∧ φ (Q.toVec p.1) 2 ∈ Ioi 0) ∧ (p.2.2 ∈ C ∧ φ (Q.toVec p.2) 2 ∈ Iio 0) ∧
        0 ≤ (chartFrame f φ κ p.1).det * (chartFrame f φ κ p.2).det) : W.IsUnfoldedAt f w := by
  by_cases hm : m.1 = {0}
  · exact h.isUnfoldedAt_of_det hf one_ne_zero ((h.eventually_det_eq_zero hf hm).mono fun z hz => by
      rw [hz, mul_zero])
  obtain ⟨ε, hε, hs⟩ := h.exists_sign_det hw hf hi hC hCB H
  refine h.isUnfoldedAt_of_det hf hε ?_
  filter_upwards [eventually_eventually_nhdsWithin.2 hs, h.eventually_continuousWithinAt_det hf,
    nhdsWithin_le_nhds h.eventually_isChartAt, nhdsWithin_le_nhds h.mem_space,
    eventually_mem_nhdsWithin] with z hz hzd hc hzs hzW
  have h1 := hc.frequently_mem hzW hCB (hBC (hzs.1 hzW).1) sdiff_subset
    (subset_closure_sdiff h.mem_wallModels hm (hzs.1 hzW).2.1)
  exact isClosed_Ici.mem_of_frequently_of_tendsto ((h1.and_eventually hz).mono fun z' hz' =>
    (hz'.2 hz'.1.1 hz'.1.2).le) (hzd.tendsto.const_mul ε)

/-- A solid framing of one manifold without fold at a wall has the same sign on both sides. -/
theorem frequently_sign (h : (W.withFrame 0).IsChartAt B w (univ, {0}) φ κ) (hW : w ∈ W.wall)
    (hC : w.2 ∈ C) (hu : HasNoFold {y | (y, w.2) ∈ W.space} (fun y v => f ((y, w.2), v)) w.1) :
    ∃ᶠ p in 𝓝[W.space] w ×ˢ 𝓝[W.space] w,
      (p.1.2 ∈ C ∧ φ (Q.toVec p.1) 2 ∈ Ioi 0) ∧ (p.2.2 ∈ C ∧ φ (Q.toVec p.2) 2 ∈ Iio 0) ∧
        0 ≤ (chartFrame f φ κ p.1).det * (chartFrame f φ κ p.2).det := by
  obtain ⟨hw, h0⟩ := h.mem_wall.self_of_nhds.1 hW
  obtain ⟨ε, hε, hD⟩ := h.exists_det hw (fun h => absurd (h.le (mem_univ 1)) one_ne_zero) hu
  have hb : {w.2} ⊆ B := singleton_subset_iff.2 (h.mem_space.self_of_nhds.1 hw).1
  have h1 := h.frequently_mem hw hb (subset_closure rfl) (J := Ioi 0) (subset_univ _)
    (by rw [closure_Ioi, h0]; exact self_mem_Ici)
  have h2 := h.frequently_mem hw hb (subset_closure rfl) (J := Iio 0) (subset_univ _)
    (by rw [closure_Iio, h0]; exact self_mem_Iic)
  have hD' : ∀ᶠ z in 𝓝[W.space] w, z.2 = w.2 → 0 ≤ ε * (chartFrame f φ κ z).det := by
    filter_upwards [nhdsWithin_le_nhds ((continuous_fst.tendsto w).eventually
      (eventually_nhdsWithin_iff.1 hD)), eventually_mem_nhdsWithin] with z hz hzW hz2
    have e : (z.1, w.2) = z := Prod.ext rfl hz2.symm
    exact e ▸ hz (e.symm ▸ hzW)
  refine ((frequently_prod_and.2 ⟨h1, h2⟩).and_eventually (hD'.prod_mk hD')).mono fun p hp =>
    ⟨⟨hp.1.1.1 ▸ hC, hp.1.1.2⟩, ⟨hp.1.2.1 ▸ hC, hp.1.2.2⟩, ?_⟩
  have h3 := mul_nonneg (hp.2.1 hp.1.1.1) (hp.2.2 hp.1.2.1)
  rw [mul_mul_mul_comm] at h3
  exact nonneg_of_mul_nonneg_right h3 (mul_self_pos.2 hε)

end FramedFamily.IsChartAt

namespace WalledFamily

variable {W : WalledFamily Q} {w : Q.Points W.dim}
  {f : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- Maps without folds restrict to maps without folds of the members of the family. -/
theorem IsUnfoldedAt.hasNoFold (hu : W.IsUnfoldedAt f w) (hw : w ∈ W.space) :
    HasNoFold {y | (y, w.2) ∈ W.space} (fun y v => f ((y, w.2), v)) w.1 := by
  obtain ⟨O, hO, ψ, hψ, H⟩ := hu
  have hc : Continuous fun y : Fin W.dim → ℝ => (y, w.2) := .prodMk_left _
  have hO' : {y | (y, w.2) ∈ O} ∈ 𝓝 w.1 := hc.continuousAt hO
  refine ⟨fun y => ψ (y, w.2), (continuousWithinAt_inter hO').1 ?_, ?_⟩
  · exact (hψ w ⟨hw, mem_of_mem_nhds hO⟩).comp (f := fun y => (y, w.2)) hc.continuousWithinAt
      fun y hy => hy
  · filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hO'] with y hy hyO
    obtain ⟨h1, A, hA, h2⟩ := H (y, w.2) ⟨hy, hyO⟩
    exact ⟨h1, A, hA, fun v hv => h2 v ⟨hy, hv⟩⟩

/-- Maps without folds near a point have none near the points nearby. -/
theorem IsUnfoldedAt.eventually (hu : W.IsUnfoldedAt f w) : ∀ᶠ z in 𝓝 w, W.IsUnfoldedAt f z := by
  obtain ⟨O, hO, H⟩ := hu
  exact (eventually_mem_nhds_iff.2 hO).mono fun z hz => ⟨O, hz, H⟩

/-- **A solid framing has no fold near a point if it has none at points of the walls nearby.**  It
may be degenerate outside a dense convex set `C` of parameters, and only its restriction to single
members of the family over `C` need be known. -/
theorem IsManifold.isUnfoldedAt (hW : W.IsManifold B) (hw : w ∈ W.space) (hf : W.IsTangentMap f)
    (hi : ∀ z ∈ W.space, z.2 ∈ C → InjOn (fun v => f (z, v)) (W.tangent z))
    (hC : Convex ℝ (Q.retract ⁻¹' C)) (hCB : C ⊆ B) (hBC : B ⊆ closure C)
    (H : w ∈ W.wall → ∃ᶠ z in 𝓝 w, z ∈ W.wall ∧ z.2 ∈ C ∧
      HasNoFold {y | (y, z.2) ∈ W.space} (fun y v => f ((y, z.2), v)) z.1) :
    W.IsUnfoldedAt f w := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  by_cases hm : m = (univ, {0})
  · subst hm
    by_cases hw' : w ∈ W.wall
    · refine h.isUnfoldedAt hw hf hi hC hCB hBC fun _ => ?_
      by_contra hn
      obtain ⟨t, ht, hn⟩ := eventually_prod_self_iff'.1 (not_frequently.1 hn)
      obtain ⟨z, ⟨hzW, hzC, hz⟩, hc, htz⟩ := ((H hw').and_eventually (h.eventually_isChartAt.and
        (eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 ht)))).exists
      obtain ⟨p, hp, hp1, hp2⟩ := ((hc.frequently_sign hzW hzC hz).and_eventually
        ((htz (hW.subset hzW)).prod_mk (htz (hW.subset hzW)))).exists
      exact hn p.1 hp1 p.2 hp2 hp
    · exact (h.of_notMem_wall hw hw').isUnfoldedAt hw hf hi hC hCB hBC fun h =>
        absurd (congrArg Prod.snd h) (singleton_ne_empty 0).symm
  · exact h.isUnfoldedAt hw hf hi hC hCB hBC fun h => absurd h hm

/-- The walls over a dense set of parameters are dense in the walls. -/
theorem IsManifold.frequently_mem_wall (hW : W.IsManifold B) (hw : w ∈ W.wall) (hCB : C ⊆ B)
    (hBC : B ⊆ closure C) : ∃ᶠ z in 𝓝 w, z ∈ W.wall ∧ z.2 ∈ C := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w (hW.subset hw)
  let W' : WalledFamily Q := ⟨W.dim, W.wall, W.wall⟩
  have h1 : (W'.withFrame 0).IsChartAt B w ({0}, {0}) φ κ := h.walls hw
  obtain ⟨h2, h3, -⟩ := h1.mem_space.self_of_nhds.1 hw
  exact (frequently_nhdsWithin_iff.1 (h1.frequently_mem hw hCB (hBC h2) subset_rfl
    (subset_closure h3))).mono fun z hz => ⟨hz.2, hz.1.1⟩

end WalledFamily

end HigherFusion

end

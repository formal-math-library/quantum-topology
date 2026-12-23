/-
Maps with embedded cores, links with trivialised normal bundles and normal framings of circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Published2.LevelDiagram.FramedLink
import Canon.TopologicalFour.Immersion.NormalFraming

/-!
# Maps with embedded cores and framed links

For the moves of Cerf theory the proofs use families of maps `T i` of `ℝ × ℂ`, of period `2π`, to a
three-manifold, of which only the germs at the cores `T i (s, 0)` matter.  The condition
`HandleCalculus.Cerf.IsCores` says that these germs are tubes about disjoint embedded circles.  It
holds exactly for the links with trivialised normal bundles in the official sense of
`Published2.LevelDiagram.IsTrivialisedLink`.  The maps of such a link are, near the cores, normal
framings of disjoint embedded circles in the sense of `TopologicalFour.IsNormalFraming`.

## Main results

* `Published2.Links.HandleCalculus.isCores_iff_isTrivialisedLink`: the two notions agree for all
  families of maps to a smooth three-manifold.
* `Published2.Links.HandleCalculus.isCores_iff`: the description by normal framings, for a
  Hausdorff three-manifold.
-/

open Set Metric Function Filter Real
open HandleCalculus.Cerf TopologicalFour
open scoped Manifold ContDiff Topology

namespace Published2.Links.HandleCalculus

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m : ℕ} {T : Fin m → ℝ × ℂ → N}

/-- **Maps with embedded cores are links with trivialised normal bundles.**  For all families of
maps of `ℝ × ℂ` to a smooth three-manifold the condition of the proofs agrees with the official one:
a smooth map is a local diffeomorphism at a point exactly when its differential there is bijective.
-/
theorem isCores_iff_isTrivialisedLink : IsCores T ↔ Published2.LevelDiagram.IsTrivialisedLink T :=
  ⟨fun h => ⟨h.contMDiff, h.periodic, fun i t =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h.contMDiff i y)
        (h.mfderiv_bijective i t), h.injective⟩,
    fun h => ⟨h.contMDiff, h.periodic, fun i t =>
      ((h.isLocalDiffeomorphAt i t).mfderivToContinuousLinearEquiv (by simp)).bijective,
      h.injective_core⟩⟩

/-- The covering of the product of the circle and the plane by the product of the line and the
complex numbers, with the second factor stretched, is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_cover {ε : ℝ} (hε : ε ≠ 0) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod (𝓡 2)) ∞
      (Prod.map Circle.exp fun w : ℂ => Complex.orthonormalBasisOneI.repr (ε • w)) := fun p =>
  (Manifold.isLocalDiffeomorph_circleExp p.1).prodMap
    (((ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε)).trans
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).toDiffeomorph.isLocalDiffeomorph
        p.2)

/-- Tubes give normal framings of their cores. -/
private theorem exists_isNormalFraming (hT : IsTubes T) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (c : Fin m → Circle → N) (F : Fin m → Circle × EuclideanSpace ℝ (Fin 2) → N),
      (∀ i, IsNormalFraming (𝓡 1) (𝓡 3) (c i) (F i)) ∧
      (Injective fun p : Fin m × Circle => c p.1 p.2) ∧
      ∀ i s w, F i (Circle.exp s, Complex.orthonormalBasisOneI.repr (ε • w)) = T i (s, w) := by
  let F : Fin m → Circle × EuclideanSpace ℝ (Fin 2) → N := fun i p =>
    T i (Complex.arg p.1, ε⁻¹ • Complex.orthonormalBasisOneI.repr.symm p.2)
  have hFT : ∀ i s w, F i (Circle.exp s, Complex.orthonormalBasisOneI.repr (ε • w)) = T i (s, w) :=
    fun i s w => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
      have hp : Periodic (fun t => T i (t, w)) (2 * π) := fun t => hT.periodic i t w
      simp only [F, LinearIsometryEquiv.symm_apply_apply, inv_smul_smul₀ hε, hn]
      exact hp.int_mul n s
  have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ (F i) := by
    rintro i ⟨z, v⟩
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨w, rfl⟩ : ∃ w : ℂ, Complex.orthonormalBasisOneI.repr (ε • w) = v :=
      ⟨ε⁻¹ • Complex.orthonormalBasisOneI.repr.symm v, by
        rw [smul_inv_smul₀ hε, LinearIsometryEquiv.apply_symm_apply]⟩
    have hTl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) (s, w) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hT.contMDiff i y)
        (hT.mfderiv_bijective i (s, w))
    have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := F i)
      (isLocalDiffeomorph_cover hε (s, w)) hTl (Eventually.of_forall fun q => hFT i q.1 q.2)
    exact h
  refine ⟨fun i z => F i (z, 0), F, fun i => ⟨(hloc i).contMDiff, fun p =>
    ((hloc i p).mfderivToContinuousLinearEquiv (by simp)).bijective, fun _ => rfl, fun p => ?_⟩,
    ?_, hFT⟩
  · simp [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      BoundarylessManifold.isInteriorPoint]
  · rintro ⟨i, z⟩ ⟨j, z'⟩ h
    obtain ⟨rfl, -, n, hn⟩ := hT.injective _ _ _ _ _ _ h
    refine Prod.ext rfl ?_
    change z = z'
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact Circle.exp_eq_exp.2 ⟨n, by linarith⟩

/-- **Maps with embedded cores are normal framings near the cores.**  A family of maps `T i` of
`ℝ × ℂ` to a Hausdorff three-manifold has embedded cores in the sense of the proofs exactly when the
maps are smooth and have period `2π` and agree near the cores with normal framings `F i` of disjoint
embedded circles `c i`, the complex numbers being identified with the plane as usual. -/
theorem isCores_iff [T2Space N] :
    IsCores T ↔ (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i)) ∧
      (∀ i t w, T i (t + 2 * π, w) = T i (t, w)) ∧
      ∃ (c : Fin m → Circle → N) (F : Fin m → Circle × EuclideanSpace ℝ (Fin 2) → N),
        (∀ i, IsNormalFraming (𝓡 1) (𝓡 3) (c i) (F i)) ∧
        (Injective fun p : Fin m × Circle => c p.1 p.2) ∧
        ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s,
          T i (s, w) = F i (Circle.exp s, Complex.orthonormalBasisOneI.repr w) := by
  constructor
  · intro h
    obtain ⟨U, -, hU, r, hr, hrU⟩ := exists_radius (P := ℝ) (K := fun _ => T)
      (fun i => (h.contMDiff i).comp contMDiff_snd) (fun _ => h.periodic)
      (isCompact_singleton (x := 0)) fun _ _ => h
    obtain ⟨hbij, hinj⟩ := hrU 0 (hU rfl)
    have hS : IsTubes (shrink (r / 2) T) := isTubes_squeezeMix h.contMDiff h.periodic hbij hinj
      le_rfl (half_pos hr).le (by simpa) fun w => mem_ball_zero_iff.2
        ((norm_squeezeMix_zero_lt (half_pos hr) w).trans_eq (by ring))
    obtain ⟨c, F, hF, hc, hFT⟩ := exists_isNormalFraming hS (half_pos hr).ne'
    refine ⟨h.contMDiff, h.periodic, c, F, hF, hc, fun i => ?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (half_pos hr)] with w hw s
    have h1 := hFT i s ((r / 2)⁻¹ • w)
    rw [shrink_apply_of_norm_le _ _ _ _ (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (half_pos hr).le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 hw) (half_pos hr).le),
      smul_inv_smul₀ (half_pos hr).ne'] at h1
    exact h1.symm
  · rintro ⟨hT, hper, c, F, hF, hc, hTF⟩
    have h0 : ∀ i s, T i (s, 0) = c i (Circle.exp s) := fun i s => by
      rw [(hTF i).self_of_nhds, map_zero, (hF i).2.2.1]
    refine ⟨hT, hper, fun i s => ?_, fun i j s t h => ?_⟩
    · have he : T i =ᶠ[𝓝 (s, 0)] F i ∘
          Prod.map Circle.exp fun w : ℂ => Complex.orthonormalBasisOneI.repr ((1 : ℝ) • w) := by
        filter_upwards [(continuous_snd.tendsto (s, (0 : ℂ))).eventually (hTF i)] with p hp
        rw [comp_apply, Prod.map_apply', one_smul]
        exact hp p.1
      have hj := isLocalDiffeomorph_cover one_ne_zero (s, 0)
      rw [he.mfderiv_eq, mfderiv_comp _ ((hF i).1.mdifferentiable (by simp) _)
        (hj.contMDiffAt.mdifferentiableAt (by simp))]
      exact ((hF i).2.1 _).comp (hj.mfderivToContinuousLinearEquiv (by simp)).bijective
    · rw [h0, h0] at h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (@hc (i, Circle.exp s) (j, Circle.exp t) h)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h'
      exact ⟨rfl, n, by linarith⟩

end Published2.Links.HandleCalculus

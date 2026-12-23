/-
The surface of all changes of a cube in the coordinates of a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeComap
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.RootAt
import Canon.Lemmas.FurtherProofs.SingularCube.CubeMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeNeck
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HostMap
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InPlace

/-!
# The surface of all changes near a neck

A host puts a solid torus with a tongue into the 3-manifold of a cube.  In these coordinates and in
the time of a neck, the surface of all changes consists of the core and of two changes in the ball
at the end of the tongue.

## Main results

* `FurtherProofs.SingularCube.IsHost.isConformalAt`: the link in the solid torus.
* `FurtherProofs.SingularCube.CubeEquations.isPlaceSurface`: the surface.
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {q : X ≃ₜ Y} {ε m : ℝ} {Ψ : Circle × ℂ → Y}

/-- In the solid torus of a host the second coordinate is an equation of the link. -/
theorem IsHost.isConformalAt {C : ConeStructure (𝓡 3) Y} (h : IsHost F S C q ε m Ψ)
    {x : Circle × ℂ} (hx : ‖x.2‖ ≤ 1) {k : C.Index} (hk : Ψ x ∈ C.source k) :
    IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (C.equation k ∘ Ψ) Prod.snd x := by
  obtain ⟨o, ho⟩ := h.exists_preserves_tonguePoint
  obtain ⟨j, hj, hjq, hF⟩ := h.exists_isHopfAlong
  obtain ⟨_, T', F', U, V, h1, h2, -⟩ := hF o ho
  obtain ⟨d, hd, -⟩ := h2 x (hj x hx)
  obtain ⟨i, e, he, hi⟩ := hd.isLocalDiffeomorphAt.comp (h.isLocalDiffeomorphAt (j x))
  -- the double cover, seen from the link
  have h3 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ e (lift x) :=
    ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, he.contMDiffOn, he.contMDiffOn_symm⟩,
      he.lift_mem_source, fun _ _ => rfl⟩
  obtain ⟨l, w, hl, hw⟩ := ((ConeManifold.isCoverAt (e (lift x))).comp h3).congr (q := Ψ ∘ proj) (by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      (continuous_proj.tendsto' (lift x) x (proj_lift x)).eventually
        (hi.and (j.open_source.eventually_mem (hj x hx)))] with y hy h4
    exact (hjq _ h4.2).symm.trans (h4.1.trans (he.proj_apply hy).symm))
  have hp := h1.isHopfSpace.contMDiff_proj
  have h4 : IsRootAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) proj (C.equation l ∘ Ψ) w
      (lift x) := ⟨.of_forall hp, hw.eventually_contMDiffAt, hw.eventually_sq, fun v hv =>
    hw.eq_zero v (by
      rw [mfderiv_comp _ (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
        (hp.mdifferentiable (by simp) _), ContinuousLinearMap.comp_apply, hv, map_zero])⟩
  -- and from the solid torus
  obtain ⟨r, h5⟩ := h1.isHopfSpace.exists_isRootAt_of_ne_zero h1.isHopfMap (c := .fst ℝ ℂ ℂ)
    (c' := .snd ℝ ℂ ℂ) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h5 h6 => Prod.ext h5 h6) (y := lift x) (Circle.coe_ne_zero _)
  let D := C.comap h.isLocalDiffeomorph.contMDiff fun x =>
    ((h.isLocalDiffeomorph x).bijective_mfderiv (by simp)).2
  have h6 := h5.isConformalAt h4 rfl (.of_forall fun _ => contMDiffAt_snd)
    h1.isHopfMap.surjective_fst (D.eventually_contMDiffAt hl) (D.surjective_mfderiv hl)
  rw [comp_apply, proj_lift] at hl
  rw [proj_lift] at h6
  exact (D.isEquationSystem.isConformalAt hk hl).trans h6

/-- The ball at the end of the tongue does not meet the solid torus. -/
theorem one_lt_norm_tonguePoint (hε : 0 < ε) (hεm : 2 * ε * m < 1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) : 1 < ‖(tonguePoint ε p).2‖ := by
  have h1 := (abs_le.1 (PiLp.norm_apply_le p 1)).1
  rw [← tonguePoint_smul, norm_tonguePoint, Real.one_lt_exp_iff, PiLp.smul_apply, smul_eq_mul]
  nlinarith

/-- The coordinates of the tongue are injective. -/
theorem eq_of_tonguePoint_eq (hε : 0 < ε) (hm : 1 < m) (hεm : 2 * ε * m < 1)
    {p p' : EuclideanSpace ℝ (Fin 3)} (h0 : p 1 ≤ 0) (h1 : -1 ≤ 2 * ε * p 1)
    (h2 : p 0 ^ 2 + p 2 ^ 2 ≤ m + |p 1|) (hp' : ‖p'‖ ≤ m)
    (h : tonguePoint ε p = tonguePoint ε p') : p = p' := by
  have h3 : (ε * p 0) ^ 2 + (ε * p 2) ^ 2 ≤ 1 := by
    rw [abs_of_nonpos h0] at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)]
  have h4 {x : ℝ} (hx : x ^ 2 ≤ 1) : |x| < Real.pi :=
    ((sq_le_one_iff_abs_le_one x).1 hx).trans_lt (by linarith [Real.two_le_pi])
  have h5 (i : Fin 3) : (ε * p' i) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos hε]
    nlinarith [PiLp.norm_apply_le p' i, Real.norm_eq_abs (p' i)]
  exact smul_right_injective _ hε.ne' (injOn_tonguePoint_of_abs_lt (x₁ := ε • p) (x₂ := ε • p')
    ⟨h4 (x := ε * p 0) (by nlinarith), h4 (x := ε * p 2) (by nlinarith)⟩ ⟨h4 (h5 0), h4 (h5 2)⟩
    (by rwa [tonguePoint_smul, tonguePoint_smul]))

variable {N n : ℕ} {Q : SaddleEquations} {L : (Fin N → Fin 3) → Set Y}
  {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y} {k : Fin N} {a b : Fin n} {θ : ℝ × Y → ℝ}

/-- **The surface of all changes in the coordinates of a neck** round two changes in the ball `k`,
in the time of the neck. -/
theorem CubeEquations.isPlaceSurface (Z : CubeEquations Q L φ) (h : IsSaddleCube L φ)
    (hab : (a : ℕ) = b + 1) (hθ : IsNeckTime φ k a b θ) (hε : 0 < ε) (hm : 5 ≤ m)
    (hεm : 2 * ε * m < 1) {v : Fin N → Fin 3} (hΨ : IsHost F S (Z.cone v) q ε m Ψ)
    {r : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hr : IsTongueEnd (φ k ∘ Knot.saddleTurn (b : ℕ)) ε m Ψ r)
    (hd : ∀ l ≠ k, Disjoint (range Ψ) (φ l '' closedBall 0 (3 / 2))) :
    IsPlaceSurface ε m {x | turnEquation 2 ((1 - x.1) / 2, x.2) = 0}
      ((fun p : ℝ × (Circle × ℂ) => (θ (p.1, Ψ p.2), Ψ p.2)) ⁻¹' (Z.surface h n).zeros)
      (fun i => (fun p : ℝ × (Circle × ℂ) => (θ (p.1, Ψ p.2), Ψ p.2)) ⁻¹' (Z.surface h n).source i)
      fun i => (Z.surface h n).equation i ∘ fun p => (θ (p.1, Ψ p.2), Ψ p.2) := by
  have hS := Z.isStillSurface_two h (m := n) (Z.surface h n).isEquationSystem
    (Z.surface h n).exists_mem_source (fun w i p hp =>
      (Z.surface h n).isEquationSystem.isConformalAt (j := .inl w) hp.1 hp.2) hab hθ
    (O := range Ψ) hd v
  have hG : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id Ψ) := IsLocalDiffeomorph.prodMap
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph hΨ.isLocalDiffeomorph
  have hB {x : Circle × ℂ} (hx : Ψ x ∈ φ k ∘ Knot.saddleTurn (b : ℕ) '' closedBall 0 1) :
      ∃ p, ‖p‖ ≤ 1 ∧ x = tonguePoint ε p := by
    obtain ⟨p, hp, h1⟩ := hx
    have h2 := mem_closedBall_zero_iff.1 hp
    refine ⟨p, h2, hΨ.injective (h1.symm.trans ?_)⟩
    rw [hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 (by linarith)),
      hr.eq_one h2, one_smul]
  have hL {t : ℝ} {x : Circle × ℂ}
      (hx : Ψ x ∉ φ k ∘ Knot.saddleTurn (b : ℕ) '' closedBall 0 1) :
      (θ (t, Ψ x), Ψ x) ∈ (Z.surface h n).zeros ↔ Ψ x ∈ L v := by
    obtain ⟨i, hi⟩ := hS.exists_mem (t, Ψ x)
    exact (hS.isEquationSystem.eq_zero_iff hi).symm.trans ((hS.isConformalAt (t := t) hi
      (mem_range_self x) hx).eq_zero_iff.trans ((Z.isEquation v).eq_zero_iff _))
  have hn {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) := one_lt_norm_tonguePoint hε hεm hp
  have hT {x : Circle × ℂ} (hx : ‖x.2‖ ≤ 1) :
      Ψ x ∉ φ k ∘ Knot.saddleTurn (b : ℕ) '' closedBall 0 1 := fun h1 => by
    obtain ⟨p, hp, rfl⟩ := hB h1
    exact hx.not_gt (hn (by linarith))
  refine ⟨hS.isEquationSystem.comp_isLocalDiffeomorph hG,
    hS.isClosed.preimage hG.contMDiff.continuous, fun p => hS.exists_mem _, fun {i p} hi hp => ?_,
    fun {p} hp hpS => ?_, fun {t p} hp h0 h1 h2 hpS => ?_, fun {t p} hp ht => ?_⟩
  · have h1 : ‖p.2.2‖ ≤ 1 := by simp [hp]
    exact ((hS.isConformalAt (t := p.1) hi (mem_range_self p.2) (hT h1)).comp (φ := Prod.map id Ψ)
      (x := p) hG.contMDiff).trans ((hΨ.isConformalAt h1 (k := ()) trivial).comp (φ := Prod.snd)
        (x := p) contMDiff_snd)
  · refine (hΨ.eq_zero_or (.inl hp) ((hL (hT hp)).1 hpS)).resolve_right ?_
    rintro ⟨p', hp', h1⟩
    exact hp.not_gt (h1 ▸ hn (mem_closedBall_zero_iff.1 hp'))
  · have h3 {p' : EuclideanSpace ℝ (Fin 3)} (hp' : ‖p'‖ ≤ m) :
        tonguePoint ε p ≠ tonguePoint ε p' := fun h3 =>
      hp.not_ge (eq_of_tonguePoint_eq hε (by linarith) hεm h0 h1 h2 hp' h3 ▸ hp')
    obtain h4 | ⟨p', hp', h4⟩ := hΨ.eq_zero_or (.inr ⟨p, .inr ⟨h0, h1, h2⟩, rfl⟩)
      ((hL fun h4 => by
        obtain ⟨p', hp', h4⟩ := hB h4
        exact h3 (by linarith) h4).1 hpS)
    · exact neg_ne_zero.2 (Complex.exp_ne_zero _) h4
    · exact h3 (mem_closedBall_zero_iff.1 hp') h4.symm
  · have h1 := hS.mem_iff (t := t) (q := r p • p) ((hr.norm_lt p).trans (by norm_num))
    have h2 : Ψ (tonguePoint ε p) = _ :=
      hr.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)
    show (θ (t, Ψ (tonguePoint ε p)), Ψ (tonguePoint ε p)) ∈ (Z.surface h n).zeros ↔ _
    rw [h2]
    rcases le_or_gt ‖p‖ 1 with h3 | h3
    · rw [hr.eq_one h3, one_smul] at h1 ⊢
      exact h1 ht
    · have h4 : 7 / 8 ≤ ‖r p • p‖ ^ 2 := by nlinarith [hr.one_le h3.le]
      exact (h1 (.inr h4)).trans ((isStillNearNeck_turnEquation 2).smul (by nlinarith) (hr.pos p)
        h4).symm

end FurtherProofs.SingularCube

/-
Flat sections of the projectivised Verlinde bundle by radial parallel transport.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Transport
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Coordinates

/-!
# Flat sections of the projectivised Verlinde bundle

With global smooth coordinates of Teichmüller space a vector of one fibre of the Verlinde bundle
is carried along the straight segments from its point to all the others.  When the connection is
projectively flat the result is covariantly constant up to scalars along every smooth path.

## Main results

* `FurtherTheory.Faithful.exists_isFlatSection`: flat sections through every non-zero
  vector, smooth along paths.
-/

open FlatConnection QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The fibre of the Verlinde bundle depends on the complex structure only. -/
theorem verlindeFibre_congr {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h')
    (e : ∀ m, Q.complexStructure h hh m = Q.complexStructure h' hh' m) :
    Q.verlindeFibre k h hh = Q.verlindeFibre k h' hh' := by
  ext s
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun p => ?_
  simp only [QuantumModuli.IsHolomorphicAt, e]

/-- The operators vanish at the velocity of a constant path. -/
theorem operator_eq_zero (hu : Q.IsConnectionForm k u)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) {t : ℝ}
    (h0 : markingVelocity c t = 0) {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (p : IrrTotal Q) : u (c t) (markingVelocity c t) s p = 0 := by
  simpa using hu.linear_velocity c c c hc hc hc t rfl rfl 0 0 (by simp [h0]) s hs p

namespace TeichmullerCoordinates

variable (C : TeichmullerCoordinates g N)

/-- The representations over the segments from a fixed point of the coordinate space to the points
of a curve. -/
def segments (y₀ : EuclideanSpace ℝ (Fin N)) (y : ℝ → EuclideanSpace ℝ (Fin N)) (r τ : ℝ) :
    SurfaceGroupExtension g →* SL(2, ℝ) :=
  C.lift (y₀ + r • (y τ - y₀))

/-- The segments to the points of a smooth curve are a smooth family. -/
theorem isSmoothMarkingFamily_segments (y₀ : EuclideanSpace ℝ (Fin N))
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : ContDiff ℝ ∞ y) :
    IsSmoothMarkingFamily (C.segments y₀ y) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => y₀ + z.1 • (y z.2 - y₀) := by fun_prop
  have hl : ∀ {f : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ f →
      IsSmoothMarkingCurve fun t => C.segments y₀ y (f t).1 (f t).2 := fun hf =>
    ⟨fun _ => C.isTeichmullerPoint_lift _, fun x i j => (C.contDiff_lift x i j).comp (h.comp hf)⟩
  exact ⟨fun r => hl (contDiff_const.prodMk contDiff_id),
    fun τ => hl (contDiff_id.prodMk contDiff_const), fun x i j => (C.contDiff_lift x i j).comp h⟩

end TeichmullerCoordinates

/-- The two covariant derivatives of a smooth family of holomorphic sections commute up to a
scalar, when the connection is projectively flat. -/
theorem exists_planeDeriv_sub_eq (hflat : IsProjectivelyFlat Q k u)
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hΓ : IsSmoothMarkingFamily Γ)
    (H : IsPlaneConnection (IsSmoothPlaneFamily Q)
      (fun z => Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2))
      (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
      (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)))
    {S : ℝ × ℝ → IrrTotal Q → ℂ} (hS : IsSmoothPlaneFamily Q S)
    (hSW : ∀ z, S z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2)) (z : ℝ × ℝ) :
    ∃ a : ℂ, ∀ p,
      planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0)
          (planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (0, 1) S) z p -
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (0, 1)
          (planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0) S)
          z p = a * S z p := by
  have e₁ : ∀ {G : ℝ × ℝ → IrrTotal Q → ℂ}, (∀ p, Differentiable ℝ fun z => G z p) → ∀ σ τ,
      covDerivAlong markingVelocity u (fun σ => Γ σ τ) (fun σ => G (σ, τ)) σ =
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0) G
          (σ, τ) := fun hG σ τ => funext fun p =>
    congrArg (· - _) (hasDerivAt_slice₁ (hG p) σ τ).deriv
  have e₂ : ∀ {G : ℝ × ℝ → IrrTotal Q → ℂ}, (∀ p, Differentiable ℝ fun z => G z p) → ∀ σ τ,
      covDerivAlong markingVelocity u (Γ σ) (fun τ => G (σ, τ)) τ =
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (0, 1) G (σ, τ) :=
    fun hG σ τ => funext fun p => congrArg (· - _) (hasDerivAt_slice₂ (hG p) σ τ).deriv
  have hd : ∀ p, Differentiable ℝ fun z => S z p := fun p =>
    (hS.contDiff p).differentiable (by simp)
  have hd' : ∀ v p, ContDiff ℝ ∞ fun z => fderiv ℝ (fun z => S z p) z v := fun v p =>
    ((hS.contDiff p).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  obtain ⟨a, ha⟩ := hflat Γ hΓ (fun σ τ => S (σ, τ)) hS.1 (fun σ τ => hSW (σ, τ)) z.1 z.2
  refine ⟨a, fun p => ?_⟩
  have h := ha p
  simp only [e₁ hd, e₂ hd] at h
  rwa [e₁ (G := planeDeriv _ (0, 1) S) fun p =>
      ((hd' _ p).sub (H.contDiff₂ S hS hSW p)).differentiable (by simp),
    e₂ (G := planeDeriv _ (1, 0) S) fun p =>
      ((hd' _ p).sub (H.contDiff₁ S hS hSW p)).differentiable (by simp)] at h

section

variable (hu : Q.IsConnectionForm k u)
  (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
    DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
  (hfr : HasSmoothFrames Q k) (hflat : IsProjectivelyFlat Q k u) (C : TeichmullerCoordinates g N)

include hu hJ hfr hflat C

/-- **Radial transport is flat**: a vector carried along the segments to the points of a smooth
curve gives a family that is smooth and covariantly constant up to scalars along the curve. -/
theorem exists_hasDerivAt_of_segments {y₀ : EuclideanSpace ℝ (Fin N)} {s₀ : IrrTotal Q → ℂ}
    (hs₀ : s₀ ∈ Q.verlindeFibre k (C.lift y₀) (C.isTeichmullerPoint_lift y₀)) (hne : s₀ ≠ 0)
    {R : EuclideanSpace ℝ (Fin N) → ℝ → IrrTotal Q → ℂ} (hR0 : ∀ y, R y 0 = s₀)
    (hR : ∀ y, IsParallelAlong Q k u (fun r => C.lift (y₀ + r • (y - y₀))) (R y))
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : ContDiff ℝ ∞ y) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × IrrTotal Q => R (y q.1) 1 q.2) ∧
      ∀ τ, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => R (y τ) 1 p)
        (u (C.lift (y τ)) (markingVelocity (fun τ => C.lift (y τ)) τ) (R (y τ) 1) p +
          a * R (y τ) 1 p) τ := by
  have hΓ := C.isSmoothMarkingFamily_segments y₀ hy
  have H := isPlaneConnection hu hJ hfr hΓ
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstart : ∀ τ, C.segments y₀ y 0 τ = C.lift y₀ := fun τ => by
    rw [TeichmullerCoordinates.segments, zero_smul, add_zero]
  have hend : ∀ τ, C.segments y₀ y 1 τ = C.lift (y τ) := fun τ => by
    rw [TeichmullerCoordinates.segments, one_smul, add_sub_cancel]
  have hmem : ∀ {h h'} (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h'), h' = h →
      s₀ ∈ Q.verlindeFibre k h hh → s₀ ∈ Q.verlindeFibre k h' hh' := by
    rintro h h' hh hh' rfl hs
    exact hs
  have key : ∀ τ₀, ∃ S, IsSmoothPlaneFamily Q S ∧ (∀ᶠ τ in 𝓝 τ₀, R (y τ) 1 = S (1, τ)) ∧
      ∃ a : ℂ, planeDeriv (fun z => u (C.segments y₀ y z.1 z.2)
        (markingVelocity (C.segments y₀ y z.1) z.2)) (0, 1) S (1, τ₀) = a • S (1, τ₀) := by
    intro τ₀
    obtain ⟨S, hS, hSW, hpar⟩ := H.exists_parallel (s := fun _ => s₀) (fun _ => contDiff_const)
      (fun τ => hmem _ _ (hstart τ) hs₀) τ₀
    have hτ₀ : τ₀ ∈ Icc (τ₀ - 1) (τ₀ + 1) := ⟨by linarith, by linarith⟩
    have hSp := fun τ hτ => H.isParallelAt hS hSW (hpar τ hτ).2
    refine ⟨S, hS, ?_, H.exists_smul_of_flat hS hSW (fun τ hτ => (hpar τ hτ).2)
      (exists_planeDeriv_sub_eq hflat hΓ H hS hSW) ⟨0, ?_⟩ fun h1 => hne ?_⟩
    · filter_upwards [Icc_mem_nhds (show τ₀ - 1 < τ₀ by linarith) (show τ₀ < τ₀ + 1 by linarith)]
        with τ hτ
      exact H.eq_of_isParallelAt ((isParallelAt_iff hΓ).2 (hR (y τ))) (hSp τ hτ)
        ((hR0 _).trans (hpar τ hτ).1.symm) h01
    · have hv : markingVelocity (C.segments y₀ y 0) τ₀ = 0 := by
        funext x
        ext i j
        simp [markingVelocity, hstart]
      funext p
      have h1 := (hasDerivAt_slice₂ ((hS.contDiff p).differentiable (by simp)) 0 τ₀).unique
        ((hasDerivAt_const τ₀ (s₀ p)).congr_of_eventuallyEq (by
          filter_upwards [Icc_mem_nhds (show τ₀ - 1 < τ₀ by linarith)
            (show τ₀ < τ₀ + 1 by linarith)] with τ hτ
          rw [(hpar τ hτ).1]))
      rw [planeDeriv, h1, zero_smul]
      simp [operator_eq_zero hu (hΓ.1 0) hv (hSW (0, τ₀)).1]
    · rw [← (hpar τ₀ hτ₀).1]
      exact H.eq_zero_of_isParallelAt_one (hSp τ₀ hτ₀) h1 ⟨le_rfl, zero_le_one⟩
  refine ⟨fun q => ?_, fun τ => ?_⟩
  · obtain ⟨S, hS, he, -⟩ := key q.1
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun q : ℝ × IrrTotal Q => S (1, q.1) q.2)
      ((hS.1.comp (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) q) ?_
    filter_upwards [continuous_fst.continuousAt.eventually he] with q' hq'
    rw [hq']
  · obtain ⟨S, hS, he, a, ha⟩ := key τ
    refine ⟨a, fun p => ?_⟩
    have h1 := (hasDerivAt_slice₂ ((hS.contDiff p).differentiable (by simp)) 1 τ)
      |>.congr_of_eventuallyEq (he.mono fun τ' h => congrFun h p)
    refine h1.congr_deriv ?_
    have h2 := congrFun ha p
    simp only [planeDeriv, Pi.smul_apply, smul_eq_mul] at h2
    rw [he.self_of_nhds, ← h2]
    have e : C.segments y₀ y 1 = fun τ => C.lift (y τ) := funext hend
    simp only [e]
    ring

/-- **Flat sections of the projectivised Verlinde bundle.**  If the connection is projectively
flat, a covariantly constant section passes through every non-zero vector of every fibre, and it is
smooth along paths, in the time and in the point of the circle bundle together. -/
theorem exists_isFlatSection
    (hCJ : ∀ h h', ∀ e : SameMarkedStructure h h', ∀ m,
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m)
    {h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} (hh₀ : IsTeichmullerPoint h₀) {s₀ : IrrTotal Q → ℂ}
    (hs₀ : s₀ ∈ Q.verlindeFibre k h₀ hh₀) (hne : s₀ ≠ 0) :
    ∃ T, Q.IsFlatSection k u T ∧ T h₀ = s₀ ∧ ∀ c, IsSmoothMarkingCurve c →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × IrrTotal Q => T (c q.1) q.2 := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hV : ∀ h hh, Q.verlindeFibre k (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) =
      Q.verlindeFibre k h hh := fun h hh =>
    verlindeFibre_congr _ _ (hCJ _ _ (C.same_lift_coord h hh))
  have hmem : ∀ {h h'} (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') {s}, h' = h →
      s ∈ Q.verlindeFibre k h hh → s ∈ Q.verlindeFibre k h' hh' := by
    rintro h h' hh hh' s rfl hs
    exact hs
  set y₀ := C.coord h₀
  have hc : ∀ y, IsSmoothMarkingCurve fun r : ℝ => C.lift (y₀ + r • (y - y₀)) := fun y =>
    C.isSmoothMarkingCurve_line y₀ (y - y₀)
  rw [← hV h₀ hh₀] at hs₀
  choose R hR0 hR using fun y => exists_isParallelAlong hu hJ hfr (hc y)
    (hmem (C.isTeichmullerPoint_lift y₀) _ (by simp) hs₀)
  have hT1 : ∀ h hh, R (C.coord h) 1 ∈ Q.verlindeFibre k h hh := fun h hh => by
    obtain ⟨hh', h'⟩ := (hR (C.coord h) 1 h01).1
    rw [← hV h hh]
    exact hmem hh' _ (by simp) h'
  refine ⟨fun h => R (C.coord h) 1, ⟨fun h hh => ⟨hT1 h hh, fun h0 => hne ?_⟩,
    fun h h' _ _ e => ⟨1, by simp only [C.coord_congr h h' e, one_smul]⟩, fun c hc t => ?_⟩, ?_,
    fun c hc => (exists_hasDerivAt_of_segments hu hJ hfr hflat C hs₀ hne hR0 hR
      (C.contDiff_coord hc.1 hc.2)).1⟩
  · rw [← hR0 (C.coord h)]
    exact eq_zero_of_isParallelAlong hu hJ hfr (hc _) (hR _) h0
  · obtain ⟨a, ha⟩ := (exists_hasDerivAt_of_segments hu hJ hfr hflat C hs₀ hne hR0 hR
      (C.contDiff_coord hc.1 hc.2)).2 t
    refine ⟨a, fun p => (ha p).congr_deriv ?_⟩
    rw [hu.congr_marking (fun τ => C.lift (C.coord (c τ))) c
      ⟨fun _ => C.isTeichmullerPoint_lift _, fun x i j =>
        (C.contDiff_lift x i j).comp (C.contDiff_coord hc.1 hc.2)⟩ hc
      (fun τ => C.same_lift_coord _ (hc.1 τ)) t _ (hT1 _ (hc.1 t)).1]
  · refine (eq_of_isParallelAlong hu hJ hfr (hc y₀) (hR y₀) (R' := fun _ => s₀) (fun r _ =>
      ⟨⟨C.isTeichmullerPoint_lift _, hmem _ _ (by simp [y₀]) hs₀⟩, fun p => ?_⟩) (hR0 y₀))
    refine (hasDerivAt_const r (s₀ p)).congr_deriv (operator_eq_zero hu (hc y₀) ?_ hs₀.1 p).symm
    funext x
    ext i j
    simp [markingVelocity]

end

end FurtherTheory.Faithful

end

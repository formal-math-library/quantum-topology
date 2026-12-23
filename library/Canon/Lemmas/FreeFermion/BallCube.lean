import Canon.Lemmas.FreeFermion.Descent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Balls and cubes

The radial rescaling between the Euclidean norm and the norm of the largest coordinate is a
homeomorphism of the closed ball onto the cube which commutes with all changes of sign of
coordinates.  So a ball, alone or over a base space and relative to its boundary, has the phases
of a signed cube.

## Main results

* `FreeFermion.nonempty_ballEquiv`: phases of a ball relative to its sphere.
* `FreeFermion.nonempty_ballBaseEquiv`: phases of a ball over a base space.
-/

namespace FreeFermion

open Filter Topology

variable {ι : Type} [Fintype ι]

/-- The closed unit ball of the Euclidean space on a finite set. -/
abbrev UnitBall (ι : Type) [Fintype ι] : Type := Metric.closedBall (0 : EuclideanSpace ℝ ι) 1

/-- The vector `x` scaled by `N x / M x`. -/
noncomputable def rescale (N M : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ := (N x / M x) • x

/-- The Euclidean norm of a vector of coordinates. -/
noncomputable def euclNorm (x : ι → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

/-- The largest coordinate is at most the Euclidean norm. -/
theorem norm_le_euclNorm (x : ι → ℝ) : ‖x‖ ≤ euclNorm x :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The Euclidean norm is continuous. -/
theorem continuous_euclNorm : Continuous (euclNorm (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).norm

/-- The Euclidean norm is homogeneous. -/
theorem euclNorm_smul (r : ℝ) (x : ι → ℝ) : euclNorm (r • x) = |r| * euclNorm x := by
  rw [euclNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rfl

/-- A rescaling by norms is continuous. -/
theorem continuous_rescale {N M : (ι → ℝ) → ℝ} (hN : Continuous N) (hN0 : N 0 = 0)
    (hM : Continuous M) (hle : ∀ x, ‖x‖ ≤ M x) : Continuous (rescale N M) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · show Tendsto (rescale N M) (𝓝 0) (𝓝 (rescale N M 0))
    rw [show rescale N M 0 = 0 from smul_zero _]
    have hlim : Tendsto (fun y => |N y|) (𝓝 0) (𝓝 0) := by
      simpa [hN0] using (hN.abs.tendsto (0 : ι → ℝ))
    refine squeeze_zero_norm (fun y => ?_) hlim
    rw [rescale, norm_smul, Real.norm_eq_abs, abs_div, div_mul_eq_mul_div]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hpos : 0 < M y := (norm_pos_iff.2 hy).trans_le (hle y)
      rw [div_le_iff₀ (abs_pos.2 hpos.ne'), abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (hle y) (abs_nonneg _)
  · exact (hN.continuousAt.div hM.continuousAt
      ((norm_pos_iff.2 hx).trans_le (hle x)).ne').smul continuousAt_id

/-- The rescaling carries `M` to `N`. -/
theorem apply_rescale {N M : (ι → ℝ) → ℝ} (hN : ∀ x, 0 ≤ N x) (hN0 : N 0 = 0)
    (hM : ∀ (r : ℝ) x, M (r • x) = |r| * M x) (hle : ∀ x, ‖x‖ ≤ M x) (x : ι → ℝ) :
    M (rescale N M x) = N x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [rescale, hN0] using hM 0 0
  · have hpos : 0 < M x := (norm_pos_iff.2 hx).trans_le (hle x)
    rw [rescale, hM, abs_div, abs_of_nonneg (hN x), abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- The two rescalings are inverse. -/
theorem rescale_rescale {N M : (ι → ℝ) → ℝ} (hN : ∀ (r : ℝ) x, N (r • x) = |r| * N x)
    (hM : ∀ (r : ℝ) x, M (r • x) = |r| * M x) (hNle : ∀ x, ‖x‖ ≤ N x) (hle : ∀ x, ‖x‖ ≤ M x)
    (x : ι → ℝ) : rescale M N (rescale N M x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rescale]
  · have hNpos : 0 < N x := (norm_pos_iff.2 hx).trans_le (hNle x)
    have hpos : 0 < M x := (norm_pos_iff.2 hx).trans_le (hle x)
    have hr : 0 < N x / M x := div_pos hNpos hpos
    show (M ((N x / M x) • x) / N ((N x / M x) • x)) • (N x / M x) • x = x
    rw [hN, hM, abs_of_pos hr, smul_smul]
    field_simp
    simp

/-- A change of signs of coordinates. -/
noncomputable def signVec (e : ι → ℤˣ) (x : ι → ℝ) : ι → ℝ := fun i => ((e i : ℤ) : ℝ) * x i

/-- A change of signs preserves the largest coordinate. -/
theorem norm_signVec (e : ι → ℤˣ) (x : ι → ℝ) : ‖signVec e x‖ = ‖x‖ := by
  have h : ∀ i, ‖signVec e x i‖₊ = ‖x i‖₊ := fun i => by
    rcases Int.units_eq_one_or (e i) with h | h <;> simp [signVec, h]
  simp only [Pi.norm_def, h]

/-- A change of signs preserves the Euclidean norm. -/
theorem euclNorm_signVec (e : ι → ℤˣ) (x : ι → ℝ) : euclNorm (signVec e x) = euclNorm x := by
  have h : ∀ i, ‖signVec e x i‖ = ‖x i‖ := fun i => by
    rcases Int.units_eq_one_or (e i) with h | h <;> simp [signVec, h]
  simp only [euclNorm, EuclideanSpace.norm_eq, h]

/-- The largest coordinate of a rescaled vector. -/
theorem norm_rescale (x : ι → ℝ) : ‖rescale euclNorm norm x‖ = euclNorm x :=
  apply_rescale (N := euclNorm) (M := norm) (fun _ => norm_nonneg _) (by simp [euclNorm])
    (fun r x => norm_smul r x) (fun _ => le_rfl) x

/-- The Euclidean norm of a rescaled vector. -/
theorem euclNorm_rescale (x : ι → ℝ) : euclNorm (rescale norm euclNorm x) = ‖x‖ :=
  apply_rescale (N := norm) (M := euclNorm) (fun _ => norm_nonneg _) norm_zero euclNorm_smul
    norm_le_euclNorm x

/-- The rescaling of the ball onto the cube. -/
noncomputable def ballToCube : C(UnitBall ι, ι → SI) :=
  ⟨fun v i => ⟨rescale euclNorm norm (WithLp.ofLp v.1) i, abs_le.1 (by
      refine (norm_le_pi_norm (rescale euclNorm norm (WithLp.ofLp v.1)) i).trans ?_
      rw [norm_rescale]
      exact mem_closedBall_zero_iff.1 v.2)⟩,
    continuous_pi fun i => (((continuous_apply i).comp
      ((continuous_rescale continuous_euclNorm (by simp [euclNorm]) continuous_norm
        fun _ => le_rfl).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))).subtype_mk
      _⟩

/-- A rescaled point of the cube lies in the ball. -/
theorem rescale_mem_ball (x : ι → SI) :
    WithLp.toLp 2 (rescale norm euclNorm fun i => (x i : ℝ)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  rw [mem_closedBall_zero_iff]
  refine (euclNorm_rescale fun i => (x i : ℝ)).trans_le ?_
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2 (x i).2

/-- The rescaling of the cube onto the ball. -/
noncomputable def cubeToBall : C(ι → SI, UnitBall ι) :=
  ⟨fun x => ⟨_, rescale_mem_ball x⟩,
    ((PiLp.continuous_toLp 2 _).comp ((continuous_rescale (N := norm) (M := euclNorm)
      continuous_norm norm_zero continuous_euclNorm norm_le_euclNorm).comp
        (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))).subtype_mk
      rescale_mem_ball⟩

/-- The rescalings are inverse on the cube. -/
theorem ballToCube_cubeToBall (x : ι → SI) : ballToCube (cubeToBall x) = x :=
  funext fun i => Subtype.ext (congrFun (rescale_rescale (fun r x => norm_smul r x) euclNorm_smul
    (fun _ => le_rfl) norm_le_euclNorm fun i => (x i : ℝ)) i)

/-- The rescalings are inverse on the ball. -/
theorem cubeToBall_ballToCube (v : UnitBall ι) : cubeToBall (ballToCube v) = v :=
  Subtype.ext (congrArg (WithLp.toLp 2) (rescale_rescale euclNorm_smul (fun r x => norm_smul r x)
    norm_le_euclNorm (fun _ => le_rfl) (WithLp.ofLp v.1)))

/-- The rescaling commutes with changes of signs. -/
theorem ballToCube_sign (e : ι → ℤˣ) {v w : UnitBall ι}
    (h : ∀ i, WithLp.ofLp w.1 i = ((e i : ℤ) : ℝ) * WithLp.ofLp v.1 i) (i : ι) :
    ballToCube w i = siAct (e i) (ballToCube v i) := by
  have hw : WithLp.ofLp w.1 = signVec e (WithLp.ofLp v.1) := funext h
  refine Subtype.ext ?_
  show rescale euclNorm norm (WithLp.ofLp w.1) i = _
  rw [hw, rescale, euclNorm_signVec, norm_signVec]
  show _ * (((e i : ℤ) : ℝ) * _) = ((e i : ℤ) : ℝ) * (_ * _)
  ring

/-- The sphere goes onto the boundary of the cube. -/
theorem exists_abs_ballToCube (v : UnitBall ι) :
    (∃ i, |(ballToCube v i : ℝ)| = 1) ↔ ‖v.1‖ = 1 := by
  have h : ‖fun i => (ballToCube v i : ℝ)‖ = ‖v.1‖ :=
    (norm_rescale (WithLp.ofLp v.1)).trans rfl
  rw [← h]
  constructor
  · rintro ⟨i, hi⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
      abs_le.2 (ballToCube v j).2) ?_
    have := norm_le_pi_norm (fun i => (ballToCube v i : ℝ)) i
    rwa [Real.norm_eq_abs, hi] at this
  · intro h1
    by_contra hne
    push Not at hne
    have hlt : ‖fun i => (ballToCube v i : ℝ)‖ < 1 :=
      (pi_norm_lt_iff zero_lt_one).2 fun i => lt_of_le_of_ne (abs_le.2 (ballToCube v i).2) (hne i)
    exact hlt.ne h1

/-- The ball on the cube, the coordinates numbered by `f`. -/
noncomputable def ballCube {m : ℕ} (f : Fin m ≃ ι) : C(UnitBall ι, Cube m) :=
  ⟨fun v i => ballToCube v (f i),
    continuous_pi fun i => (continuous_apply (f i)).comp (map_continuous ballToCube)⟩

/-- The cube on the ball, the coordinates numbered by `f`. -/
noncomputable def cubeBall {m : ℕ} (f : Fin m ≃ ι) : C(Cube m, UnitBall ι) :=
  cubeToBall.comp ⟨fun x a => x (f.symm a), by fun_prop⟩

/-- The numbered rescalings are inverse on the cube. -/
theorem ballCube_cubeBall {m : ℕ} (f : Fin m ≃ ι) (x : Cube m) : ballCube f (cubeBall f x) = x :=
  funext fun i => (congrFun (ballToCube_cubeToBall _) (f i)).trans
    (congrArg x (f.symm_apply_apply i))

/-- The numbered rescalings are inverse on the ball. -/
theorem cubeBall_ballCube {m : ℕ} (f : Fin m ≃ ι) (v : UnitBall ι) :
    cubeBall f (ballCube f v) = v := by
  refine (congrArg cubeToBall (funext fun a => ?_)).trans (cubeToBall_ballToCube v)
  simp [ballCube]

/-- The sphere corresponds to the boundary of the cube. -/
theorem ballCube_mem_boundary {m : ℕ} (f : Fin m ≃ ι) (v : UnitBall ι) :
    ballCube f v ∈ cubeBoundary m ↔ ‖v.1‖ = 1 := by
  rw [← exists_abs_ballToCube]
  exact ⟨fun ⟨i, hi⟩ => ⟨f i, hi⟩, fun ⟨a, ha⟩ => ⟨f.symm a, by simpa [ballCube] using ha⟩⟩

variable {G : Symm} {m : ℕ} (f : Fin m ≃ ι) (e : ι → ℤˣ) (ρ : C(UnitBall ι, UnitBall ι))
  (hρ : ∀ v a, WithLp.ofLp (ρ v).1 a = ((e a : ℤ) : ℝ) * WithLp.ofLp v.1 a)

include hρ in
/-- The numbered rescaling commutes with a change of signs. -/
theorem ballCube_comm (v : UnitBall ι) : ballCube f (ρ v) = cubeFlip (e ∘ f) (ballCube f v) :=
  funext fun i => ballToCube_sign e (hρ v) (f i)

include hρ in
/-- The inverse rescaling commutes with a change of signs. -/
theorem cubeBall_comm (x : Cube m) : cubeBall f (cubeFlip (e ∘ f) x) = ρ (cubeBall f x) := by
  conv_lhs => rw [← ballCube_cubeBall f x, ← ballCube_comm f e ρ hρ, cubeBall_ballCube]

include hρ in
/-- **Phases of a ball relative to its sphere are those of a signed cube.** -/
theorem nonempty_ballEquiv {Z : Set (UnitBall ι)} (hZ : ∀ v, v ∈ Z ↔ ‖v.1‖ = 1) :
    Nonempty (Phases G (momAct G ρ) Z ≃+ FlipPhases G (e ∘ f)) := by
  refine ⟨Phases.mapEquiv (cubeBall f) (ballCube f)
    ⟨fun i x => ?_, fun x hx => (hZ _).2 ((ballCube_mem_boundary f _).1 ?_)⟩
    ⟨fun i v => ?_, fun v hv => (ballCube_mem_boundary f v).2 ((hZ v).1 hv)⟩
    (cubeBall_ballCube f) (ballCube_cubeBall f)⟩
  · cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
    exact cubeBall_comm f e ρ hρ x
  · rwa [ballCube_cubeBall]
  · cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
    exact ballCube_comm f e ρ hρ v

include hρ in
/-- **Phases of a ball over a base space are those of a signed cube over it.** -/
theorem nonempty_ballBaseEquiv {X : Type} [TopologicalSpace X] (τ : C(X, X)) {Y : Set X}
    {Z : Set (X × UnitBall ι)} (hZ : ∀ p, p ∈ Z ↔ ‖p.2.1‖ = 1 ∨ p.1 ∈ Y) :
    Nonempty (Phases G (momAct G (τ.prodMap ρ)) Z ≃+
      Phases G (momAct G (τ.prodMap (cubeFlip (e ∘ f)))) (flipSet Y m)) := by
  refine ⟨Phases.mapEquiv ((ContinuousMap.id X).prodMap (cubeBall f))
    ((ContinuousMap.id X).prodMap (ballCube f))
    ⟨fun i p => ?_, fun p hp => (hZ _).2 (hp.elim Or.inr fun h => Or.inl
      ((ballCube_mem_boundary f _).1 (by rwa [← ballCube_cubeBall f p.2] at h)))⟩
    ⟨fun i p => ?_, fun p hp => ((hZ p).1 hp).elim
      (fun h => Or.inr ((ballCube_mem_boundary f _).2 h)) Or.inl⟩
    (fun p => Prod.ext rfl (cubeBall_ballCube f p.2))
    (fun p => Prod.ext rfl (ballCube_cubeBall f p.2))⟩
  · cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
    exact Prod.ext rfl (cubeBall_comm f e ρ hρ p.2)
  · cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
    exact Prod.ext rfl (ballCube_comm f e ρ hρ p.2)

end FreeFermion

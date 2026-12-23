/-
The connections of isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Twist
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Isomorphic spin-c structures with connections

An isomorphism of spin-c structures carries the connection to one which differs by a real one-form:
the difference commutes with the complex numbers and with all products with vectors.  The curvatures
of the determinant lines differ by its exterior derivative.  So the Seiberg-Witten equations of
isomorphic structures are the same.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_isSmoothAt_form`: the form.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.lineCurvature_eq`: the curvatures.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_form`: the equations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A quaternion that commutes with the complex numbers and is orthogonal to one of length one. -/
private theorem exists_eq_smul {z : ℂ} (hz : ‖z‖ = 1) {r : ℍ[ℝ]}
    (h1 : (Complex.I : ℍ[ℝ]) * r = r * (Complex.I : ℍ[ℝ])) (h2 : ⟪r, (z : ℍ[ℝ])⟫ = 0) :
    ∃ θ : ℝ, r = θ • ((Complex.I : ℍ[ℝ]) * (z : ℍ[ℝ])) := by
  have h3 := congrArg QuaternionAlgebra.imJ h1
  have h4 := congrArg QuaternionAlgebra.imK h1
  have h5 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Quaternion.inner_def] at h2
  simp at h2 h3 h4
  refine ⟨r.imI * z.re - r.re * z.im, ?_⟩
  ext <;> simp
  · linear_combination -r.re * h5 + z.re * h2
  · linear_combination -r.imI * h5 + z.im * h2
  · linarith
  · linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {g : N → ℂ} {x : N}
  {S' : SpincBundle T'} {S : SpincBundle T} {ψ : M → ℍ[ℝ]}

section Pairing

variable {F₁ F₂ : MetricBundle T ℍ[ℝ]} {F₁' F₂' : MetricBundle T' ℍ[ℝ]}
  {C : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
  {v : M → PiLp 2 fun _ : Fin 4 => ℝ} {u : M → ℍ[ℝ]}

private theorem isDiffAt_pairing
    (hC' : IsParallelPairing (MetricBundle.trivial T' ℝ).forms F₁' F₂' C)
    (hc : ∀ v z p, C v (phase z p) = phase z (C v p)) (h : T'.IsIdentification T j)
    (hx : x ∈ j.source) (hv : (MetricBundle.trivial T ℝ).forms.IsDiffAt v (j x))
    (hu' : F₁'.IsDiffAt (fun y => phase (g y) (u (j y))) x) :
    F₂'.IsDiffAt (fun y => phase (g y) (C (v (j y)) (u (j y)))) x := by
  have h1 := hC'.isDiffAt (((h.trivial (V := ℝ)).forms.isDiffAt_comp_iff hx).2 hv) hu'
  exact (funext fun y => hc (v (j y)) (g y) (u (j y)) : _ = _) ▸ h1

/-- The difference of the connections on a product with a vector field. -/
private theorem deriv_pairing (hC : IsParallelPairing (MetricBundle.trivial T ℝ).forms F₁ F₂ C)
    (hC' : IsParallelPairing (MetricBundle.trivial T' ℝ).forms F₁' F₂' C)
    (hc : ∀ v z p, C v (phase z p) = phase z (C v p)) (h : T'.IsIdentification T j)
    (hx : x ∈ j.source) (hv : (MetricBundle.trivial T ℝ).forms.IsDiffAt v (j x))
    (hu : F₁.IsDiffAt u (j x)) (hu' : F₁'.IsDiffAt (fun y => phase (g y) (u (j y))) x) (i : Fin 4) :
    F₂'.deriv i (fun y => phase (g y) (C (v (j y)) (u (j y)))) x -
        phase (g x) (F₂.deriv i (fun y => C (v y) (u y)) (j x)) =
      C (v (j x)) (F₁'.deriv i (fun y => phase (g y) (u (j y))) x -
        phase (g x) (F₁.deriv i u (j x))) := by
  have h1 := hC'.deriv (((h.trivial (V := ℝ)).forms.isDiffAt_comp_iff hx).2 hv) hu' i
  rw [(h.trivial (V := ℝ)).forms.deriv_comp hx hv] at h1
  simp only [Function.comp_apply, hc] at h1
  rw [h1, hC.deriv hv hu, map_add, map_sub, hc]
  abel

end Pairing

namespace SpincBundle.IsIso

/-- The connections differ by a multiple of the complex structure, at a point. -/
private theorem exists_quaternion (h : S'.IsIso S j g) (hx : x ∈ j.source) (i : Fin 4) :
    ∃ r : ℍ[ℝ], (∀ φ, S.plus.IsDiffAt φ (j x) →
      S'.plus.IsDiffAt (fun y => phase (g y) (φ (j y))) x ∧
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x - phase (g x) (S.plus.deriv i φ (j x)) =
        φ (j x) * r) ∧ ∀ φ, S.minus.IsDiffAt φ (j x) →
      S'.minus.IsDiffAt (fun y => phase (g y) (φ (j y))) x ∧
      S'.minus.deriv i (fun y => phase (g y) (φ (j y))) x - phase (g x) (S.minus.deriv i φ (j x)) =
        φ (j x) * r := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  obtain ⟨χ, hχ, hχ1, -⟩ := S.minus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  have hψ := hψ _ (T.mem_source_index _)
  have hχ := (hχ _ (T.mem_source_index _)).isDiffAt
  have hψ' := ((h.isSmoothAt_iff ψ x hx).2 hψ).isDiffAt
  rw [norm_one] at hψ1 hχ1
  have hm (φ) (hφ : S.minus.IsDiffAt φ (j x)) :
      S'.minus.IsDiffAt (fun y => phase (g y) (φ (j y))) x ∧
      S'.minus.deriv i (fun y => phase (g y) (φ (j y))) x - phase (g x) (S.minus.deriv i φ (j x)) =
        φ (j x) * (star (ψ (j x)) * (S'.plus.deriv i (fun y => phase (g y) (ψ (j y))) x -
          phase (g x) (S.plus.deriv i ψ (j x)))) := by
    have hv := S.isParallelPairing_spinorVector.isDiffAt hψ.isDiffAt hφ
    have h1 := isDiffAt_pairing S'.isParallelPairing_clifford clifford_phase h.toIsIdentification hx
      hv hψ'
    have h2 := deriv_pairing S.isParallelPairing_clifford S'.isParallelPairing_clifford
      clifford_phase h.toIsIdentification hx hv hψ.isDiffAt hψ' i
    simp only [clifford_spinorVector (hψ1 _)] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    rw [clifford_apply, toQuaternion_spinorVector, star_mul, star_star, mul_assoc]
  refine ⟨_, fun φ hφ => ?_, hm⟩
  have hv := S.isParallelPairing_spinorVector.isDiffAt hφ hχ
  have h1 := isDiffAt_pairing S'.isParallelPairing_cliffordStar cliffordStar_phase
    h.toIsIdentification hx hv (hm χ hχ).1
  have h2 := deriv_pairing S.isParallelPairing_cliffordStar S'.isParallelPairing_cliffordStar
    cliffordStar_phase h.toIsIdentification hx hv hχ (hm χ hχ).1 i
  simp only [cliffordStar_spinorVector (hχ1 _)] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  rw [(hm χ hχ).2, cliffordStar_apply, toQuaternion_spinorVector, mul_assoc, ← mul_assoc (star _),
    star_mul_self_eq_one (hχ1 _), one_mul]

/-- **The connections differ by a real number**, at a point along a vector. -/
theorem exists_real (h : S'.IsIso S j g) (hx : x ∈ j.source) (i : Fin 4) : ∃ θ : ℝ,
    (∀ φ, S.plus.IsDiffAt φ (j x) → S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
      phase (g x) (S.plus.deriv i φ (j x) + θ • phase Complex.I (φ (j x)))) ∧
    ∀ φ, S.minus.IsDiffAt φ (j x) → S'.minus.deriv i (fun y => phase (g y) (φ (j y))) x =
      phase (g x) (S.minus.deriv i φ (j x) + θ • phase Complex.I (φ (j x))) := by
  obtain ⟨r, h1, h2⟩ := h.exists_quaternion hx i
  obtain ⟨ψ, hψ, hψ1, hψx⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  have hψ := (hψ _ (T.mem_source_index _)).isDiffAt
  rw [norm_one] at hψ1
  obtain ⟨h3, h4⟩ := h1 ψ hψ
  -- the quaternion commutes with the complex structure
  have h5 : (Complex.I : ℍ[ℝ]) * r = r * (Complex.I : ℍ[ℝ]) := by
    have h5 := (h1 _ (S.isParallel_plus.isDiffAt hψ)).2
    simp only [phase_comm _ Complex.I] at h5
    rw [S'.isParallel_plus.deriv h3, S.isParallel_plus.deriv hψ, phase_comm, ← map_sub, h4, hψx,
      phase_apply, phase_apply, one_mul, one_mul] at h5
    exact h5.symm
  -- and it is orthogonal to the function
  have h6 : ⟪r, (g x : ℍ[ℝ])⟫ = 0 := by
    have h6 := MetricBundle.inner_deriv_self h3 (by
      filter_upwards [j.open_source.mem_nhds hx] with y hy
      rw [norm_phase, hψ1, one_mul, h.norm_eq_one y hy]) i
    have h7 := MetricBundle.inner_deriv_self hψ (.of_forall hψ1) i
    rw [← inner_phase_phase (h.norm_eq_one x hx)] at h7
    have h8 := congrArg (fun q => ⟪q, phase (g x) (ψ (j x))⟫) h4
    simp only [inner_sub_left, h6, h7, sub_zero] at h8
    rw [hψx, one_mul, phase_apply, one_mul] at h8
    exact h8.symm
  obtain ⟨θ, rfl⟩ := exists_eq_smul (h.norm_eq_one x hx) h5 h6
  have h7 (p q : ℍ[ℝ]) : phase (g x) p + q * θ • ((Complex.I : ℍ[ℝ]) * (g x : ℍ[ℝ])) =
      phase (g x) (p + θ • phase Complex.I q) := by
    rw [map_add, map_smul, phase_apply _ (phase _ _), phase_apply Complex.I, mul_smul_comm,
      mul_assoc]
  exact ⟨θ, fun φ hφ => (sub_eq_iff_eq_add'.1 (h1 φ hφ).2).trans (h7 _ _),
    fun φ hφ => (sub_eq_iff_eq_add'.1 (h2 φ hφ).2).trans (h7 _ _)⟩

/-- The form of the difference of the connections, by a spinor of length one. -/
private theorem inner_deriv {p q r : ℍ[ℝ]} {θ : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ = 1)
    (hr : r = phase z (p + θ • phase Complex.I q)) :
    ⟪phase Complex.I (phase z q), r⟫ = ⟪phase Complex.I q, p⟫ + θ := by
  rw [hr, phase_comm, inner_phase_phase hz, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_phase, hq, Complex.norm_I]
  ring

/-- **The connections differ by a smooth real form.** -/
theorem exists_isSmoothAt_form (h : S'.IsIso S j g) : ∃ θ : N → PiLp 2 fun _ : Fin 4 => ℝ,
    (∀ x ∈ j.source, (MetricBundle.trivial T' ℝ).forms.IsSmoothAt θ x) ∧
    (∀ φ, ∀ x ∈ j.source, S.plus.IsDiffAt φ (j x) → ∀ i,
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x)))) ∧
    ∀ φ, ∀ x ∈ j.source, S.minus.IsDiffAt φ (j x) → ∀ i,
      S'.minus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.minus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x))) := by
  classical
  let θ (x : N) : PiLp 2 fun _ : Fin 4 => ℝ := WithLp.toLp 2 fun i =>
    if hx : x ∈ j.source then (h.exists_real hx i).choose else 0
  have hθ {x : N} (hx : x ∈ j.source) (i : Fin 4) : θ x i = (h.exists_real hx i).choose :=
    dif_pos hx
  have hp : ∀ φ, ∀ x ∈ j.source, S.plus.IsDiffAt φ (j x) → ∀ i,
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x))) :=
    fun φ x hx hφ i => by rw [hθ hx]; exact (h.exists_real hx i).choose_spec.1 φ hφ
  refine ⟨θ, fun x hx => ?_, hp, fun φ x hx hφ i => by
    rw [hθ hx]; exact (h.exists_real hx i).choose_spec.2 φ hφ⟩
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  rw [norm_one] at hψ1
  have h1 := (h.isSmoothAt_iff ψ x hx).2 (hψ _ (T.mem_source_index _))
  have h2 := S'.plus.isParallelPairing_inner.forms.isSmoothAt (S'.isParallel_plus.isSmoothAt h1)
    h1.gradient
  have h3 := ((h.trivial (V := ℝ)).forms.isSmoothAt_comp_iff hx).2
    (S.plus.isParallelPairing_inner.forms.isSmoothAt (S.isParallel_plus.isSmoothAt
      (hψ _ (T.mem_source_index _))) (hψ _ (T.mem_source_index _)).gradient)
  refine (h2.add (MetricBundle.IsSmoothAt.smul (contMDiffAt_const (c := (-1 : ℝ)))
    h3)).congr_of_eventuallyEq ?_
  filter_upwards [(j.isOpen_inter_preimage (T.isOpen_source (T.index (j x)))).mem_nhds
    ⟨hx, T.mem_source_index _⟩] with y hy
  ext i
  have h4 := inner_deriv (h.norm_eq_one y hy.1) (hψ1 _) (hp ψ y hy.1 (hψ _ hy.2).isDiffAt i)
  show θ y i = ⟪phase Complex.I (phase (g y) (ψ (j y))),
      S'.plus.deriv i (fun y => phase (g y) (ψ (j y))) y⟫ +
    (-1 : ℝ) • ⟪phase Complex.I (ψ (j y)), S.plus.deriv i ψ (j y)⟫
  rw [h4, smul_eq_mul]
  ring

end SpincBundle.IsIso

/-- The exterior derivative of the form which the connection gives for a spinor. -/
private theorem extDeriv_inner_gradient [BoundarylessManifold I M] {z : M}
    (hψ : S.plus.IsSmoothAt ψ z) (i m : Fin 4) : (MetricBundle.trivial T ℝ).extDeriv
      (fun y => mapForm 4 (innerₗ ℍ[ℝ] (phase Complex.I (ψ y))) (S.plus.gradient ψ y)) i m z =
        ⟪phase Complex.I (ψ z), S.plus.curvatureMap i m z (ψ z)⟫ +
          2 * ⟪phase Complex.I (S.plus.deriv i ψ z), S.plus.deriv m ψ z⟫ := by
  have h1 := S.plus.isParallelPairing_inner.extDeriv (i := i) (j := m)
    (S.isParallel_plus.isDiffAt hψ.isDiffAt) hψ.gradient.isDiffAt
  have h2 := inner_phase_I (S.plus.deriv m ψ z) (S.plus.deriv i ψ z)
  rw [h1, MetricBundle.extDeriv_gradient hψ, S.isParallel_plus.deriv hψ.isDiffAt,
    S.isParallel_plus.deriv hψ.isDiffAt]
  simp only [innerₗ_apply_apply, MetricBundle.gradient_apply]
  rw [real_inner_comm _ (S.plus.deriv m ψ z)] at h2
  linarith

namespace SpincBundle.IsIso

/-- The curvature on a spinor of length one. -/
private theorem inner_curvatureMap [BoundarylessManifold I M] [BoundarylessManifold I' N]
    (h : S'.IsIso S j g) {θ : N → PiLp 2 fun _ : Fin 4 => ℝ} (hx : x ∈ j.source)
    (hθ : (MetricBundle.trivial T' ℝ).forms.IsSmoothAt θ x)
    (hp : ∀ φ, ∀ x ∈ j.source, S.plus.IsDiffAt φ (j x) → ∀ i,
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x)))) (i m : Fin 4)
    {p : ℍ[ℝ]} (hp1 : ‖p‖ = 1) :
    ⟪phase Complex.I (phase (g x) p), S'.plus.curvatureMap i m x (phase (g x) p)⟫ =
      ⟪phase Complex.I p, S.plus.curvatureMap i m (j x) p⟫ +
        (MetricBundle.trivial T' ℝ).extDeriv θ i m x := by
  obtain ⟨ψ, hψ, hψ1, hψx⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) p
  rw [hp1] at hψ1
  have hψx' := hψ _ (T.mem_source_index (j x))
  have h1 := (h.isSmoothAt_iff ψ x hx).2 hψx'
  have h2 := extDeriv_inner_gradient h1 i m
  have h3 := extDeriv_inner_gradient hψx' i m
  set a := fun y => mapForm 4 (innerₗ ℍ[ℝ] (phase Complex.I (ψ y))) (S.plus.gradient ψ y)
  have ha : (MetricBundle.trivial T ℝ).forms.IsDiffAt a (j x) :=
    S.plus.isParallelPairing_inner.forms.isDiffAt (S.isParallel_plus.isDiffAt hψx'.isDiffAt)
      hψx'.gradient.isDiffAt
  have h4 : (fun y => mapForm 4 (innerₗ ℍ[ℝ] (phase Complex.I (phase (g y) (ψ (j y)))))
      (S'.plus.gradient (fun y => phase (g y) (ψ (j y))) y)) =ᶠ[𝓝 x] fun y => (a ∘ j) y + θ y := by
    filter_upwards [(j.isOpen_inter_preimage (T.isOpen_source (T.index (j x)))).mem_nhds
      ⟨hx, T.mem_source_index _⟩] with y hy
    ext i
    exact inner_deriv (h.norm_eq_one y hy.1) (hψ1 _) (hp ψ y hy.1 (hψ _ hy.2).isDiffAt i)
  have h5 (i : Fin 4) := (MetricBundle.deriv_congr_of_eventuallyEq
    (F := (MetricBundle.trivial T' ℝ).forms) h4 i).trans (MetricBundle.deriv_add
      (((h.trivial (V := ℝ)).forms.isDiffAt_comp_iff hx).2 ha) hθ.isDiffAt)
  have h6 := (h.trivial (V := ℝ)).extDeriv_comp hx ha i m
  have h7 (i : Fin 4) : ⟪S.plus.deriv i ψ (j x), ψ (j x)⟫ = 0 :=
    MetricBundle.inner_deriv_self hψx'.isDiffAt (.of_forall hψ1) i
  have h8 : ⟪phase Complex.I (S'.plus.deriv i (fun y => phase (g y) (ψ (j y))) x),
      S'.plus.deriv m (fun y => phase (g y) (ψ (j y))) x⟫ =
        ⟪phase Complex.I (S.plus.deriv i ψ (j x)), S.plus.deriv m ψ (j x)⟫ := by
    have h9 := inner_phase_I (phase Complex.I (ψ (j x))) (S.plus.deriv m ψ (j x))
    have h10 := inner_phase_I (ψ (j x)) (ψ (j x))
    have h11 := h7 m
    rw [real_inner_comm] at h11
    rw [inner_phase_phase Complex.norm_I, h11, add_zero] at h9
    rw [real_inner_comm (phase Complex.I (ψ (j x)))] at h10
    rw [hp ψ x hx hψx'.isDiffAt, hp ψ x hx hψx'.isDiffAt, phase_comm,
      inner_phase_phase (h.norm_eq_one x hx), map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, inner_phase_phase Complex.norm_I, inner_phase_phase Complex.norm_I,
      h7 i, h9, (by linarith : ⟪phase Complex.I (ψ (j x)), ψ (j x)⟫ = 0)]
    ring
  rw [MetricBundle.extDeriv] at h2 h3 h6 ⊢
  rw [h5, h5, PiLp.add_apply, PiLp.add_apply] at h2
  simp only [hψx] at h2 h3
  rw [MetricBundle.extDeriv] at h6
  linarith

/-- **The curvatures of the determinant lines** differ by the exterior derivative. -/
theorem lineCurvature_eq [BoundarylessManifold I M] [BoundarylessManifold I' N]
    (h : S'.IsIso S j g) {θ : N → PiLp 2 fun _ : Fin 4 => ℝ} (hx : x ∈ j.source)
    (hθ : (MetricBundle.trivial T' ℝ).forms.IsSmoothAt θ x)
    (hp : ∀ φ, ∀ x ∈ j.source, S.plus.IsDiffAt φ (j x) → ∀ i,
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x)))) (i m : Fin 4) :
    S'.lineCurvature i m x = S.lineCurvature i m (j x) +
      (MetricBundle.trivial T' ℝ).extDeriv θ i m x := by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (k : Fin (Module.finrank ℝ ℍ[ℝ])) :
      ⟪phase (g x) (b k), S'.plus.curvatureMap i m x (phase Complex.I (phase (g x) (b k)))⟫ =
        ⟪b k, S.plus.curvatureMap i m (j x) (phase Complex.I (b k))⟫ -
          (MetricBundle.trivial T' ℝ).extDeriv θ i m x := by
    have h2 := h.inner_curvatureMap hx hθ hp i m (p := phase Complex.I (b k)) (by
      rw [norm_phase, b.norm_eq_one, Complex.norm_I, one_mul])
    have h3 (p : ℍ[ℝ]) : phase Complex.I (phase Complex.I p) = -p := by
      rw [← phase_mul, Complex.I_mul_I, map_neg, LinearMap.neg_apply, phase_one]
    rw [phase_comm _ Complex.I, h3, h3, inner_neg_left, inner_neg_left] at h2
    linarith
  have h4 : LinearMap.trace ℝ ℍ[ℝ]
      ((S'.plus.curvatureMap i m x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) =
        LinearMap.trace ℝ ℍ[ℝ] ((S.plus.curvatureMap i m (j x) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ
          phase Complex.I) - 4 * (MetricBundle.trivial T' ℝ).extDeriv θ i m x := by
    rw [LinearMap.trace_eq_sum_inner _ (b.map (phaseIsometry (h.norm_eq_one x hx))),
      LinearMap.trace_eq_sum_inner _ b]
    simp only [OrthonormalBasis.map_apply, phaseIsometry_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Quaternion.finrank_eq_four, nsmul_eq_mul, Nat.cast_ofNat]
  rw [lineCurvature, lineCurvature, h4]
  ring

/-- **The connections differ by a real form**, and the equations agree. -/
theorem exists_form [BoundarylessManifold I M] [BoundarylessManifold I' N] (h : S'.IsIso S j g) :
    ∃ θ : N → PiLp 2 fun _ : Fin 4 => ℝ,
    (∀ x ∈ j.source, (MetricBundle.trivial T' ℝ).forms.IsSmoothAt θ x) ∧
    (∀ φ, ∀ x ∈ j.source, S.plus.IsDiffAt φ (j x) → ∀ i,
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x)))) ∧
    ∀ u : M → PairSpace, ∀ x ∈ j.source,
      ((MetricBundle.trivial T ℝ).forms.prod S.plus).IsSmoothAt u (j x) →
      S'.equation (fun y => WithLp.toLp 2 ((u (j y)).fst - θ y, phase (g y) (u (j y)).snd)) x =
        WithLp.toLp 2 ((S.equation u (j x)).fst, phase (g x) (S.equation u (j x)).snd) := by
  obtain ⟨θ, hθ, hp, -⟩ := h.exists_isSmoothAt_form
  refine ⟨θ, hθ, hp, fun u x hx hu => ?_⟩
  obtain ⟨ha, hφ⟩ := MetricBundle.isDiffAt_prod.1 hu.isDiffAt
  have hc (i m : Fin 4) : S'.curvature (fun y => (u (j y)).fst - θ y) i m x =
      S.curvature (fun y => (u y).fst) i m (j x) := by
    have h1 (i : Fin 4) := MetricBundle.deriv_sub (i := i)
      (((h.trivial (V := ℝ)).forms.isDiffAt_comp_iff hx).2 ha) (hθ x hx).isDiffAt
    have h2 := (h.trivial (V := ℝ)).extDeriv_comp hx ha i m
    rw [MetricBundle.extDeriv] at h2
    rw [curvature, curvature, h.lineCurvature_eq hx (hθ x hx) hp, ← h2, MetricBundle.extDeriv,
      MetricBundle.extDeriv]
    refine (congrArg (_ + ·) (congrArg₂ (· - ·) (congrArg (· m) (congrArg WithLp.ofLp (h1 i)))
      (congrArg (· i) (congrArg WithLp.ofLp (h1 m))))).trans ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hd : S'.dirac (fun y => (u (j y)).fst - θ y) (fun y => phase (g y) (u (j y)).snd) x =
      phase (g x) (S.dirac (fun y => (u y).fst) (fun y => (u y).snd) (j x)) := by
    rw [dirac, dirac, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← clifford_phase, covariant, covariant, hp _ x hx hφ, phase_comm Complex.I, PiLp.sub_apply]
    simp only [map_add, map_sub, map_smul, sub_smul]
    abel
  have hs : (WithLp.toLp 2 (Fin.cons 0 fun i =>
      PropertyP.selfDual (fun k m => S'.curvature (fun y => (u (j y)).fst - θ y) k m x) i +
        spinorSquare (phase (g x) (u (j x)).snd) i) : PiLp 2 fun _ : Fin 4 => ℝ) =
      (S.equation u (j x)).fst := by
    simp only [hc, spinorSquare_phase (h.norm_eq_one x hx)]
    rfl
  exact congrArg₂ (fun p q => WithLp.toLp 2 (p, q)) hs hd

end SpincBundle.IsIso

end FurtherProofs.MonopoleKnot

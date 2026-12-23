/-
Hamiltonian fields of finitely many functions and their horizontal lifts to a circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Fields
import Canon.QuantumRep.SUn.Representation

/-!
# Hamiltonian frames

Let `π : P → M` be a circle bundle with a connection over a manifold with a symplectic form.  The
Hamiltonian fields of finitely many functions on `M`, whose differentials span the cotangent spaces,
have horizontal lifts to `P`.  Differential operators on the sections of the line bundle are written
with these lifts.

## Main definitions and results

* `FurtherTheory.Faithful.IsHamiltonianFrame`: the functions, the fields and the lifts.
* `FurtherTheory.Faithful.IsCircleConnection.exists_isHamiltonianFrame`: existence.
* `FurtherTheory.Faithful.IsHamiltonianFrame.map_fields`: naturality.
-/

open Module Set QuantumRep.SUn Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

section Horizontal

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M] {r : ℝ → P → P} {π : P → M}
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}

/-- At every point of a circle bundle there is a vertical vector on which the connection form has
the value one. -/
theorem IsCircleConnection.exists_vertical (h : IsCircleConnection (E := E) r π θ) (p : P) :
    ∃ v : F, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = 0 ∧ θ p v = 1 := by
  obtain ⟨t, ht⟩ := (h.proj_eq_iff p p).1 rfl
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ fun s => r s p :=
    h.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)
  have h1 := mfderiv_comp t (h.contMDiff_proj.mdifferentiableAt (by simp) (x := r t p))
    (hr.mdifferentiableAt (by simp))
  have h2 : π ∘ (fun s => r s p) = fun _ => π p :=
    funext fun s => ((h.proj_eq_iff _ _).2 ⟨s, rfl⟩).symm
  rw [h2, mfderiv_const] at h1
  have h3 := h.form_rotation t p
  have key : ∀ q, q = p → ∀ v : F, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π q v = 0 → θ q v = 1 →
      ∃ v : F, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = 0 ∧ θ p v = 1 := by
    rintro q rfl v hv hv'
    exact ⟨v, hv, hv'⟩
  exact key _ ht _ (congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) h1.symm) h3

/-- Every tangent vector of the base of a circle bundle has a horizontal lift. -/
theorem IsCircleConnection.exists_horizontal (h : IsCircleConnection (E := E) r π θ) (p : P)
    (X : E) : ∃ v : F, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = X ∧ θ p v = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : F, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = X := h.surjective_proj p X
  obtain ⟨w, hw, hw'⟩ := h.exists_vertical p
  refine ⟨v - (show F →L[ℝ] ℝ from θ p) v • w, ?_, ?_⟩
  · rw [map_sub, map_smul, hw, smul_zero, sub_zero]
    exact hv
  · refine (map_sub (show F →L[ℝ] ℝ from θ p) _ _).trans ?_
    rw [map_smul, show (show F →L[ℝ] ℝ from θ p) w = 1 from hw', smul_eq_mul, mul_one, sub_self]

/-- A horizontal vector over zero is zero. -/
theorem IsCircleConnection.eq_zero [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (h : IsCircleConnection (E := E) r π θ) (hdim : finrank ℝ F = finrank ℝ E + 1) {p : P} {v : F}
    (hv : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = 0) (hθ : θ p v = 0) : v = 0 := by
  let L : F →ₗ[ℝ] E × ℝ :=
    (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p).toLinearMap.prod (show F →L[ℝ] ℝ from θ p).toLinearMap
  have hL : Function.Surjective L := fun ⟨X, a⟩ => by
    obtain ⟨v, hv, hv'⟩ := h.exists_horizontal p X
    obtain ⟨w, hw, hw'⟩ := h.exists_vertical p
    refine ⟨v + a • w, Prod.ext ?_ ?_⟩
    · show rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p (v + a • w) = X
      rw [map_add, map_smul, hv, hw, smul_zero, add_zero]
    · show (show F →L[ℝ] ℝ from θ p) (v + a • w) = a
      rw [map_add, map_smul, show (show F →L[ℝ] ℝ from θ p) v = 0 from hv',
        show (show F →L[ℝ] ℝ from θ p) w = 1 from hw', smul_eq_mul, mul_one, zero_add]
  have hfin : finrank ℝ F = finrank ℝ (E × ℝ) := by rw [hdim, finrank_prod, finrank_self]
  exact (injective_iff_map_eq_zero L).1
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hL) v (Prod.ext hv hθ)

end Horizontal

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {ι : Type*} [Fintype ι]

/-- Functions `H i` on the base `M` of a circle bundle `π : P → M` with connection form `θ`, whose
differentials have no common zero vector; their Hamiltonian fields `X i` for the two-form `Ω`; the
fields `Y i` dual to the differentials for the metric `∑ (dH_i)²`; and the horizontal lifts `W i` of
the `X i`. -/
structure IsHamiltonianFrame (π : P → M) (θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ)
    (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (H : ι → M → ℝ)
    (X Y : ι → M → EuclideanSpace ℝ (Fin m)) (W : ι → Π p : P, TangentSpace (𝓡 n) p) : Prop where
  contMDiff_function : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (H i)
  contMDiff_hamiltonian : ∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞
    fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 m) M)
  contMDiff_dual : ∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞
    fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 m) M)
  contMDiff_lift : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun p => (⟨p, W i p⟩ : TangentBundle (𝓡 n) P)
  eq_zero : ∀ x v, (∀ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v = 0) → v = 0
  form_hamiltonian : ∀ i x v, Ω x (X i x) v = rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v
  sum_dual : ∀ i x v, ∑ j, rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x (Y i x) * rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x v =
    rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v
  proj_lift : ∀ i p, rawDeriv (𝓡 n) (𝓡 m) π p (W i p) = X i (π p)
  form_lift : ∀ i p, θ p (W i p) = 0

variable {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}

/-- **Hamiltonian frames exist** for smooth functions whose differentials have no common zero
vector. -/
theorem IsCircleConnection.exists_isHamiltonianFrame [T2Space M] [T2Space P]
    (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hΩ : ∀ Z Z' : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Z x) (Z' x))
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) (hH : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (H i))
    (hinj : ∀ x v, (∀ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v = 0) → v = 0) :
    ∃ X Y W, IsHamiltonianFrame π θ Ω H X Y W := by
  have hdH : ∀ i, ∀ Z : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x (Z x) := fun i Z hZ =>
    contMDiff_mfderiv_apply (hH i) hZ
  choose X hX hXΩ using fun i => exists_representingField (I := 𝓡 m) (B := Ω) hΩ hnd
    (α := fun x => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x) (hdH i)
  let B : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun x =>
    ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x).smulRight (rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x)
  have hB : ∀ x v w, B x v w =
      ∑ j, rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x v * rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x w := fun x v w => by
    simp [B]
  choose Y hY hYB using fun i => exists_representingField (I := 𝓡 m) (B := B)
    (fun Z Z' hZ hZ' => (contMDiff_finsetSum fun j _ => (hdH j Z hZ).mul (hdH j Z' hZ')).congr
      fun x => hB x _ _)
    (fun x v hv => hinj x v fun i => by
      have h0 := (hB x v v).symm.trans (hv v)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h0
      exact mul_self_eq_zero.1 (h0 i (Finset.mem_univ i)))
    (α := fun x => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x) (hdH i)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  choose W hW hWX using fun i => exists_horizontalField (I := 𝓡 m) (J := 𝓡 n) h.contMDiff_proj
    h.contMDiff_form (fun p v hv hθ => h.eq_zero hdim hv hθ) h.exists_horizontal hH hinj (hX i)
  exact ⟨X, Y, W, hH, hX, hY, hW, hinj, hXΩ, fun i x v => (hB x _ _).symm.trans (hYB i x v),
    fun i p => (hWX i p).1, fun i p => (hWX i p).2⟩

namespace IsHamiltonianFrame

variable (hF : IsHamiltonianFrame π θ Ω H X Y W)

include hF

/-- Every tangent vector is the combination of the dual fields with the values of the differentials
as coefficients. -/
theorem sum_smul_dual (x : M) (v : EuclideanSpace ℝ (Fin m)) :
    ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v • Y i x = v := by
  refine sub_eq_zero.1 (hF.eq_zero x _ fun i => ?_)
  have h0 : ∀ w, ∑ j, rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x
      (∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v • Y i x - v) * rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x w = 0 :=
    fun w => by
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_mul, Finset.sum_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hF.sum_dual i x w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 := h0 (∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v • Y i x - v)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h1
  exact mul_self_eq_zero.1 (h1 i (Finset.mem_univ i))

/-- Every tangent vector is a combination of the Hamiltonian fields. -/
theorem sum_form_smul {x : M} (hnd : ∀ v, (∀ w, Ω x v w = 0) → v = 0)
    (v : EuclideanSpace ℝ (Fin m)) : ∑ i, Ω x v (Y i x) • X i x = v := by
  refine sub_eq_zero.1 (hnd _ fun w => ?_)
  have h1 : Ω x v w = ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x w * Ω x v (Y i x) := by
    conv_lhs => rw [← hF.sum_smul_dual x w]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [map_sub, sub_apply, h1, map_sum, sum_apply, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, smul_apply, hF.form_hamiltonian, smul_eq_mul, mul_comm]

/-- **Naturality of the fields.**  A map of the base that permutes the functions and preserves the
symplectic form permutes the Hamiltonian fields and the dual fields, and so does a map of the bundle
over it that preserves the connection with their lifts. -/
theorem map_fields (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) {τ : M → M} (hτ : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hτs : ∀ x, Function.Surjective (rawDeriv (𝓡 m) (𝓡 m) τ x))
    (hτΩ : ∀ x v w, Ω (τ x) (rawDeriv (𝓡 m) (𝓡 m) τ x v) (rawDeriv (𝓡 m) (𝓡 m) τ x w) = Ω x v w)
    {σ : Equiv.Perm ι} (hσ : ∀ i x, H (σ i) (τ x) = H i x) {Φ : P → P}
    (hΦ : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ) (hΦθ : PreservesForm (𝓡 n) θ Φ)
    (hπ : ∀ p, π (Φ p) = τ (π p)) (i : ι) :
    (∀ x, rawDeriv (𝓡 m) (𝓡 m) τ x (X i x) = X (σ i) (τ x)) ∧
      (∀ x, rawDeriv (𝓡 m) (𝓡 m) τ x (Y i x) = Y (σ i) (τ x)) ∧
        ∀ p, rawDeriv (𝓡 n) (𝓡 n) Φ p (W i p) = W (σ i) (Φ p) := by
  have hd : ∀ i x v, rawDeriv (𝓡 m) 𝓘(ℝ) (H (σ i)) (τ x) (rawDeriv (𝓡 m) (𝓡 m) τ x v) =
      rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v := fun i x v => by
    have h1 := mfderiv_comp x ((hF.contMDiff_function (σ i)).mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp))
    rw [show H (σ i) ∘ τ = H i from funext (hσ i)] at h1
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L v) h1).symm
  have hX : ∀ x, rawDeriv (𝓡 m) (𝓡 m) τ x (X i x) = X (σ i) (τ x) := fun x => by
    refine sub_eq_zero.1 (hnd (τ x) _ fun w => ?_)
    obtain ⟨w, rfl⟩ := hτs x w
    rw [map_sub, sub_apply, hτΩ, hF.form_hamiltonian, hF.form_hamiltonian, hd, sub_self]
  refine ⟨hX, fun x => ?_, fun p => ?_⟩
  · have h0 : ∀ w, ∑ j, rawDeriv (𝓡 m) 𝓘(ℝ) (H j) (τ x)
        (rawDeriv (𝓡 m) (𝓡 m) τ x (Y i x) - Y (σ i) (τ x)) *
          rawDeriv (𝓡 m) 𝓘(ℝ) (H j) (τ x) w = 0 := fun w => by
      obtain ⟨w, rfl⟩ := hτs x w
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hF.sum_dual, hd, ← hF.sum_dual i x w, sub_eq_zero, ← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun j _ => by rw [hd, hd]
    have h1 := h0 (rawDeriv (𝓡 m) (𝓡 m) τ x (Y i x) - Y (σ i) (τ x))
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h1
    exact sub_eq_zero.1 (hF.eq_zero (τ x) _ fun j =>
      mul_self_eq_zero.1 (h1 j (Finset.mem_univ j)))
  · have h1 := mfderiv_comp p (hc.contMDiff_proj.mdifferentiableAt (by simp) (x := Φ p))
      (hΦ.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp p (hτ.mdifferentiableAt (by simp) (x := π p))
      (hc.contMDiff_proj.mdifferentiableAt (by simp))
    rw [show π ∘ Φ = τ ∘ π from funext hπ] at h1
    have h3 : rawDeriv (𝓡 n) (𝓡 m) π (Φ p) (rawDeriv (𝓡 n) (𝓡 n) Φ p (W i p)) =
        rawDeriv (𝓡 m) (𝓡 m) τ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p (W i p)) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) => L (W i p))
        (h1.symm.trans h2)
    let w : EuclideanSpace ℝ (Fin n) := rawDeriv (𝓡 n) (𝓡 n) Φ p (W i p)
    let w' : EuclideanSpace ℝ (Fin n) := W (σ i) (Φ p)
    have h4 : rawDeriv (𝓡 n) (𝓡 m) π (Φ p) w = rawDeriv (𝓡 n) (𝓡 m) π (Φ p) w' :=
      h3.trans ((congrArg (rawDeriv (𝓡 m) (𝓡 m) τ (π p)) (hF.proj_lift i p)).trans
        ((hX (π p)).trans ((congrArg (X (σ i)) (hπ p).symm).trans (hF.proj_lift (σ i) (Φ p)).symm)))
    have h5 : θ (Φ p) w = θ (Φ p) w' :=
      (hΦθ p (W i p)).trans ((hF.form_lift i p).trans (hF.form_lift (σ i) (Φ p)).symm)
    show w = w'
    refine sub_eq_zero.1 (hc.eq_zero (by simp [hn]) (p := Φ p) ?_ ?_)
    · rw [map_sub, h4, sub_self]
    · exact (map_sub (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from θ (Φ p)) w w').trans
        (sub_eq_zero.2 h5)

end IsHamiltonianFrame

end FurtherTheory.Faithful

end

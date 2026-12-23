/-
Local isomorphisms of spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Products

/-!
# Local isomorphisms

Every spinor is the product of vectors with one spinor of length one.  So a function of length one
is an isomorphism of spin-c structures near a point if it carries one spinor of length one to a
smooth one.  Such a function exists near each point: project a smooth spinor of the second structure
to the complex line of a smooth spinor of the first.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isIso_of_forall`: one spinor is enough.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.symm`,
  `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.trans`: inverses and composites.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_isIso_nhds`: two structures are isomorphic
  near each point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {g : N → ℂ} {x : N}
  {S' : SpincBundle T'} {S : SpincBundle T} {φ ψ : M → ℍ[ℝ]}

/-- Products with a vector field carried over. -/
private theorem isSmoothAt_pairing {F₁' F₂' : MetricBundle T' ℍ[ℝ]}
    {C : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} {v : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hC' : IsParallelPairing (MetricBundle.trivial T' ℝ).forms F₁' F₂' C)
    (hc : ∀ v z p, C v (phase z p) = phase z (C v p)) (h : T'.IsIdentification T j)
    (hx : x ∈ j.source) (hv : (MetricBundle.trivial T ℝ).forms.IsSmoothAt v (j x))
    (hu' : F₁'.IsSmoothAt (fun y => phase (g y) (φ (j y))) x) :
    F₂'.IsSmoothAt (fun y => phase (g y) (C (v (j y)) (φ (j y)))) x :=
  (hC'.isSmoothAt ((h.trivial.forms.isSmoothAt_comp_iff hx).2 hv) hu').congr_of_eventuallyEq
    (.of_forall fun _ => (hc _ _ _).symm)

/-- If one positive spinor of length one is carried to a smooth one, then so are all negative
spinors. -/
private theorem isSmoothAt_minus (h : T'.IsIdentification T j) (hx : x ∈ j.source)
    (hψ : S.plus.IsSmoothAt ψ (j x)) (h1 : ∀ᶠ y in 𝓝 (j x), ‖ψ y‖ = 1)
    (hψ' : S'.plus.IsSmoothAt (fun y => phase (g y) (ψ (j y))) x)
    (hφ : S.minus.IsSmoothAt φ (j x)) :
    S'.minus.IsSmoothAt (fun y => phase (g y) (φ (j y))) x := by
  refine (isSmoothAt_pairing S'.isParallelPairing_clifford clifford_phase h hx
    (S.isParallelPairing_spinorVector.isSmoothAt hψ hφ) hψ').congr_of_eventuallyEq ?_
  filter_upwards [(j.continuousAt hx).eventually h1] with y hy
  rw [clifford_spinorVector hy]

/-- If one positive spinor of length one is carried to a smooth one, then so are all. -/
private theorem isSmoothAt_plus (h : T'.IsIdentification T j) (hx : x ∈ j.source)
    (hψ : S.plus.IsSmoothAt ψ (j x)) (h1 : ∀ᶠ y in 𝓝 (j x), ‖ψ y‖ = 1)
    (hψ' : S'.plus.IsSmoothAt (fun y => phase (g y) (ψ (j y))) x)
    (hφ : S.plus.IsSmoothAt φ (j x)) :
    S'.plus.IsSmoothAt (fun y => phase (g y) (φ (j y))) x := by
  obtain ⟨χ, hχ, hχ1, -⟩ := S.minus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  have hχ := hχ _ (T.mem_source_index _)
  refine (isSmoothAt_pairing S'.isParallelPairing_cliffordStar cliffordStar_phase h hx
    (S.isParallelPairing_spinorVector.isSmoothAt hφ hχ)
      (isSmoothAt_minus h hx hψ h1 hψ' hχ)).congr_of_eventuallyEq (.of_forall fun y =>
        congrArg (phase (g y)) (cliffordStar_spinorVector (by rw [hχ1, norm_one]) _).symm)

/-- A function of length one is an isomorphism if near each point it carries some spinor of length
one to a smooth one. -/
theorem SpincBundle.isIso_of_forall (h : T'.IsIdentification T j) (hg : ∀ x ∈ j.source, ‖g x‖ = 1)
    (hs : ∀ x ∈ j.source, ∃ ψ, S.plus.IsSmoothAt ψ (j x) ∧ (∀ᶠ y in 𝓝 (j x), ‖ψ y‖ = 1) ∧
      S'.plus.IsSmoothAt (fun y => phase (g y) (ψ (j y))) x) : S'.IsIso S j g where
  toIsIdentification := h
  norm_eq_one := hg
  isSmoothAt_iff φ x hx := by
    obtain ⟨ψ, hψ, h1, hψ'⟩ := hs x hx
    refine ⟨fun hφ => ?_, fun hφ => isSmoothAt_plus h hx hψ h1 hψ' hφ⟩
    have h2 (φ : M → ℍ[ℝ]) : φ =ᶠ[𝓝 (j x)]
        fun y => phase (g (j.symm y))⁻¹ (phase (g (j.symm y)) (φ (j (j.symm y)))) := by
      filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
      rw [← phase_mul, inv_mul_cancel₀ (norm_ne_zero_iff.1 (hg _ (j.map_target hy) ▸ one_ne_zero)),
        phase_one, j.right_inv hy]
    have h3 : ∀ᶠ y in 𝓝 (j.symm (j x)), ‖phase (g y) (ψ (j y))‖ = 1 := by
      rw [j.left_inv hx]
      filter_upwards [j.open_source.mem_nhds hx, (j.continuousAt hx).eventually h1] with y hy hy1
      rw [norm_phase, hg y hy, hy1, one_mul]
    exact (isSmoothAt_plus (S' := S) (S := S') (j := j.symm) (g := fun y => (g (j.symm y))⁻¹)
      (φ := fun y => phase (g y) (φ (j y))) h.symm (j.map_source hx) (by rwa [j.left_inv hx]) h3
        (hψ.congr_of_eventuallyEq (h2 ψ).symm) (by rwa [j.left_inv hx])).congr_of_eventuallyEq
          (h2 φ)

/-- The projection of a spinor to the complex line of another one of length one. -/
private theorem phase_projection {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (r : ℍ[ℝ]) :
    phase ⟨(star p * r).re, (star p * r).imI⟩ p = (2⁻¹ : ℝ) • (r + (-1 : ℝ) • phase Complex.I
      (cliffordStar (spinorVector (phase Complex.I p) q) (clifford (spinorVector p q) r))) := by
  have h1 : p * star p = 1 := by
    rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, star_mul_self_eq_one hp]
  have h2 (c : ℍ[ℝ]) : ((⟨c.re, c.imI⟩ : ℂ) : ℍ[ℝ]) =
      (2⁻¹ : ℝ) • (c + (-1 : ℝ) • ((Complex.I : ℍ[ℝ]) * c * (Complex.I : ℍ[ℝ]))) := by
    ext <;> simp <;> ring
  have h3 : cliffordStar (spinorVector (phase Complex.I p) q) (clifford (spinorVector p q) r) =
      p * (Complex.I : ℍ[ℝ]) * (star p * r) := by
    rw [cliffordStar_apply, clifford_apply, toQuaternion_spinorVector, toQuaternion_spinorVector,
      phase_apply, star_mul, star_star, mul_assoc _ (star q), ← mul_assoc (star q),
      ← mul_assoc (star q), star_mul_self_eq_one hq, one_mul]
  have h4 : r = p * (star p * r) := by rw [← mul_assoc, h1, one_mul]
  rw [h3, phase_apply, h2, phase_apply, mul_smul_comm, mul_add, ← h4, mul_smul_comm]
  simp only [mul_assoc]

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {K : Type*}
  [TopologicalSpace K] [ChartedSpace H'' K] [IsManifold I'' ∞ K] {T'' : MetricFrame I'' K 4}
  {S'' : SpincBundle T''}

namespace SpincBundle.IsIso

theorem ne_zero (h : S'.IsIso S j g) (hx : x ∈ j.source) : g x ≠ 0 :=
  norm_ne_zero_iff.1 (h.norm_eq_one x hx ▸ one_ne_zero)

theorem of_isIdentification (h : S'.plus.IsIdentification S.plus j) : S'.IsIso S j 1 where
  toIsIdentification := h.toIsIdentification
  norm_eq_one _ _ := norm_one
  isSmoothAt_iff φ x hx := by
    rw [← h.isSmoothAt_comp_iff hx]
    exact iff_of_eq (congrArg (fun f => S'.plus.IsSmoothAt f x) (funext fun _ => phase_one _))

theorem symm (h : S'.IsIso S j g) : S.IsIso S' j.symm (fun y => (g (j.symm y))⁻¹) where
  toIsIdentification := h.toIsIdentification.symm
  norm_eq_one y hy := by rw [norm_inv, h.norm_eq_one _ (j.map_target hy), inv_one]
  isSmoothAt_iff φ y hy := by
    have h1 := h.isSmoothAt_iff (fun z => phase (g (j.symm z))⁻¹ (φ (j.symm z))) _ (j.map_target hy)
    rw [j.right_inv hy] at h1
    have h2 : (fun z => phase (g z) (phase (g (j.symm (j z)))⁻¹ (φ (j.symm (j z)))))
        =ᶠ[𝓝 (j.symm y)] φ := by
      filter_upwards [j.open_source.mem_nhds (j.map_target hy)] with z hz
      rw [j.left_inv hz, ← phase_mul, mul_inv_cancel₀ (h.ne_zero hz), phase_one]
    rw [← h1]
    exact ⟨fun h => h.congr_of_eventuallyEq h2.symm, fun h => h.congr_of_eventuallyEq h2⟩

theorem trans {i : OpenPartialHomeomorph K N} {f : K → ℂ} (hi : S''.IsIso S' i f)
    (h : S'.IsIso S j g) : S''.IsIso S (i.trans j) (fun x => f x * g (i x)) where
  toIsIdentification := (hi.toIsIdentification.trivial (V := ℝ).trans
    h.toIsIdentification.trivial).toIsIdentification
  norm_eq_one x hx := by
    rw [norm_mul, hi.norm_eq_one x hx.1, one_mul]
    exact h.norm_eq_one _ hx.2
  isSmoothAt_iff φ x hx := by
    have h1 := hi.isSmoothAt_iff (fun y => phase (g y) (φ (j y))) x hx.1
    simp only [← phase_mul] at h1
    exact h1.trans (h.isSmoothAt_iff φ _ hx.2)

private theorem isSmoothAt_minus_of (h : S'.IsIso S j g) {φ : M → ℍ[ℝ]} (hx : x ∈ j.source)
    (hφ : S.minus.IsSmoothAt φ (j x)) :
    S'.minus.IsSmoothAt (fun y => phase (g y) (φ (j y))) x := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  have hψ := hψ _ (T.mem_source_index _)
  exact isSmoothAt_minus h.toIsIdentification hx hψ (.of_forall fun y => (hψ1 y).trans norm_one)
    ((h.isSmoothAt_iff ψ x hx).2 hψ) hφ

/-- The negative spinors correspond, too. -/
theorem isSmoothAt_minus_iff (h : S'.IsIso S j g) (φ : M → ℍ[ℝ]) (hx : x ∈ j.source) :
    S'.minus.IsSmoothAt (fun y => phase (g y) (φ (j y))) x ↔ S.minus.IsSmoothAt φ (j x) := by
  refine ⟨fun hφ => ?_, h.isSmoothAt_minus_of hx⟩
  refine (h.symm.isSmoothAt_minus_of (φ := fun y => phase (g y) (φ (j y))) (j.map_source hx)
    (by rwa [j.left_inv hx])).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
  rw [← phase_mul, inv_mul_cancel₀ (h.ne_zero (j.map_target hy)), phase_one, j.right_inv hy]

/-- Two structures are isomorphic near each point. -/
theorem exists_isIso_nhds (h : T'.IsIdentification T j) (S' : SpincBundle T') (S : SpincBundle T)
    {x : N} (hx : x ∈ j.source) : ∃ (s : Set N) (hs : IsOpen s) (g : N → ℂ), x ∈ s ∧
      S'.IsIso S (j.restrOpen s hs) g := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  obtain ⟨χ, hχ, hχ1, -⟩ := S.minus.exists_isSmoothAt_eq (k := T.index (j x)) (z := j x) 1
  obtain ⟨ψ₀, hψ₀, -, h0⟩ := S'.plus.exists_isSmoothAt_eq (k := T'.index x) (z := x) (ψ (j x))
  rw [norm_one] at hψ1 hχ1
  set z : N → ℂ := fun y => ⟨(star (ψ (j y)) * ψ₀ y).re, (star (ψ (j y)) * ψ₀ y).imI⟩ with hz
  set m : N → ℍ[ℝ] := fun y => phase (z y) (ψ (j y)) with hm
  have h1 (y : N) := phase_projection (hψ1 (j y)) (hχ1 (j y)) (ψ₀ y)
  have hO : IsOpen (j.source ∩ j ⁻¹' T.source (T.index (j x)) ∩ T'.source (T'.index x)) :=
    (j.isOpen_inter_preimage (T.isOpen_source _)).inter (T'.isOpen_source _)
  have hm' {y : N} (hy : y ∈ j.source ∩ j ⁻¹' T.source (T.index (j x)) ∩ T'.source (T'.index x)) :
      S'.plus.IsSmoothAt m y := by
    have h2 {v : M → PiLp 2 fun _ : Fin 4 => ℝ} := (h.trivial (V := ℝ)).forms.isSmoothAt_comp_iff
      (f := v) hy.1.1
    have h3 := h2.2 (S.isParallelPairing_spinorVector.isSmoothAt (hψ _ hy.1.2) (hχ _ hy.1.2))
    have h4 := h2.2 (S.isParallelPairing_spinorVector.isSmoothAt
      (S.isParallel_plus.isSmoothAt (hψ _ hy.1.2)) (hχ _ hy.1.2))
    have h5 := S'.isParallel_plus.isSmoothAt (S'.isParallelPairing_cliffordStar.isSmoothAt h4
      (S'.isParallelPairing_clifford.isSmoothAt h3 (hψ₀ y hy.2)))
    exact (MetricBundle.IsSmoothAt.smul contMDiffAt_const ((hψ₀ y hy.2).add
      (MetricBundle.IsSmoothAt.smul contMDiffAt_const h5))).congr_of_eventuallyEq
        (.of_forall fun y => h1 y)
  have hn : ContinuousOn (fun y => ‖m y‖)
      (j.source ∩ j ⁻¹' T.source (T.index (j x)) ∩ T'.source (T'.index x)) := fun y hy =>
    (hm' hy).continuousAt_norm.continuousWithinAt
  have hmz (y : N) : ‖m y‖ = ‖z y‖ := by rw [hm, norm_phase, hψ1, one_mul]
  refine ⟨_, hn.isOpen_inter_preimage hO (isOpen_ne (x := (0 : ℝ))), fun y => (‖m y‖⁻¹ : ℝ) • z y,
    ⟨⟨⟨hx, T.mem_source_index _⟩, T'.mem_source_index x⟩, ?_⟩,
    isIso_of_forall (h.trivial (V := ℝ).restrOpen _).toIsIdentification (fun y hy => ?_) fun y hy =>
      ⟨ψ, hψ _ hy.2.1.1.2, .of_forall hψ1, ?_⟩⟩
  · have h2 : z x = 1 := by
      simp only [hz, h0, star_mul_self_eq_one (hψ1 _)]
      rfl
    show ‖m x‖ ≠ 0
    rw [hmz, h2, norm_one]
    exact one_ne_zero
  · rw [norm_smul, norm_inv, norm_norm, ← hmz, inv_mul_cancel₀ hy.2.2]
  · have h2 : m y ≠ 0 := norm_ne_zero_iff.1 hy.2.2
    have h3 : ContMDiffAt I' 𝓘(ℝ) ∞ (fun y => ‖m y‖⁻¹) y := by
      have h4 : S'.plus.read (T'.index y) m y ≠ 0 :=
        (map_ne_zero_iff _ (S'.plus.turn _ y).injective).2 h2
      refine (((contDiffAt_norm ℝ h4).inv (norm_ne_zero_iff.2 h4)).comp_contMDiffAt
        (hm' hy.2.1)).congr_of_eventuallyEq (.of_forall fun y => ?_)
      exact congrArg (·⁻¹) ((S'.plus.turn _ y).norm_map _).symm
    refine (MetricBundle.IsSmoothAt.smul h3 (hm' hy.2.1)).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    show phase (‖m y‖⁻¹ • z y) (ψ (j y)) = ‖m y‖⁻¹ • phase (z y) (ψ (j y))
    rw [map_smul, LinearMap.smul_apply]

end SpincBundle.IsIso

end FurtherProofs.MonopoleKnot

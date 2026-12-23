/-
Local homogeneous coordinates of the moduli space and functions on its cone.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Jet

/-!
# Local homogeneous coordinates

Sections of the prequantum line bundle with values in a vector space `V`, over an open set of the
irreducible locus, are homogeneous coordinates there when they immerse the set in the projective
space of `V`.  A section of the `k`-th power is then a homogeneous function of degree `k` on an open
cone in `V`.

## Main definitions and results

* `LaszloHitchin.vcov`: the covariant derivative of sections with values in a vector space.
* `LaszloHitchin.IsSectionFamily`, `LaszloHitchin.IsConeFrame`: families of holomorphic sections and
  of homogeneous coordinates over a space of markings.
* `LaszloHitchin.coneExtension`: the homogeneous function of a section.
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

section Cone

variable {P V F : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F] {O : Set P}
  {ζ : P → V} {k : ℕ} {s s' : P → F}

/-- On the set `O` the values of `s` are those of a homogeneous function of degree `k` at the values
of `ζ`. -/
def IsHomogeneousOn (O : Set P) (ζ : P → V) (k : ℕ) (s : P → F) : Prop :=
  ∀ p ∈ O, ∀ p' ∈ O, ∀ a : ℂ, ζ p' = a • ζ p → s p' = a ^ k • s p

open Classical in
/-- The homogeneous function of degree `k` on the cone over `ζ '' O` with the values `s p` at the
points `ζ p`, and `0` elsewhere. -/
def coneExtension (O : Set P) (ζ : P → V) (k : ℕ) (s : P → F) (z : V) : F :=
  if h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ z = x.1 • ζ x.2 then h.choose.1 ^ k • s h.choose.2 else 0

theorem coneExtension_add (O : Set P) (ζ : P → V) (k : ℕ) (s s' : P → F) (z : V) :
    coneExtension O ζ k (s + s') z = coneExtension O ζ k s z + coneExtension O ζ k s' z := by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ z = x.1 • ζ x.2 <;> simp [coneExtension, h]

theorem coneExtension_smul (O : Set P) (ζ : P → V) (k : ℕ) (c : ℂ) (s : P → F) (z : V) :
    coneExtension O ζ k (c • s) z = c • coneExtension O ζ k s z := by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ z = x.1 • ζ x.2 <;>
    simp [coneExtension, h, smul_comm c]

theorem coneExtension_mul (O : Set P) (ζ : P → V) (k k' : ℕ) (s s' : P → ℂ) (z : V) :
    coneExtension O ζ (k + k') (s * s') z =
      coneExtension O ζ k s z * coneExtension O ζ k' s' z := by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ z = x.1 • ζ x.2
  · simp only [coneExtension, h, dif_pos, smul_eq_mul, Pi.mul_apply]
    ring
  · simp [coneExtension, h]

/-- The values of the function on the cone. -/
theorem IsHomogeneousOn.coneExtension_apply (hs : IsHomogeneousOn O ζ k s) {a : ℂ} (ha : a ≠ 0)
    {p : P} (hp : p ∈ O) : coneExtension O ζ k s (a • ζ p) = a ^ k • s p := by
  have h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ a • ζ p = x.1 • ζ x.2 := ⟨(a, p), ha, hp, rfl⟩
  have key : ∀ x : ℂ × P, x.1 ≠ 0 → x.2 ∈ O → a • ζ p = x.1 • ζ x.2 →
      x.1 ^ k • s x.2 = a ^ k • s p := by
    intro x h1 h2 h3
    rw [hs p hp x.2 h2 (x.1⁻¹ * a) (by rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ h1, one_smul]),
      smul_smul, ← mul_pow, mul_inv_cancel_left₀ h1]
  rw [coneExtension, dif_pos h]
  exact key _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

/-- The values at the points `ζ p`. -/
theorem IsHomogeneousOn.coneExtension_apply_self (hs : IsHomogeneousOn O ζ k s) {p : P}
    (hp : p ∈ O) : coneExtension O ζ k s (ζ p) = s p := by
  simpa using hs.coneExtension_apply one_ne_zero hp

/-- The function on the cone is homogeneous. -/
theorem IsHomogeneousOn.coneExtension_smul_apply (hs : IsHomogeneousOn O ζ k s) {a : ℂ}
    (ha : a ≠ 0) (z : V) : coneExtension O ζ k s (a • z) = a ^ k • coneExtension O ζ k s z := by
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ z = x.1 • ζ x.2
  · obtain ⟨x, hx, hxO, rfl⟩ := h
    rw [smul_smul, hs.coneExtension_apply (mul_ne_zero ha hx) hxO, hs.coneExtension_apply hx hxO,
      mul_pow, mul_smul]
  · have h' : ¬∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ a • z = x.1 • ζ x.2 := fun ⟨x, hx, hxO, hz⟩ =>
      h ⟨(a⁻¹ * x.1, x.2), mul_ne_zero (inv_ne_zero ha) hx, hxO, by
        rw [mul_smul, ← hz, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
    rw [coneExtension, dif_neg h', coneExtension, dif_neg h, smul_zero]

end Cone

section Smooth

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {μ : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin μ)) P] [IsManifold (𝓡 μ) ∞ P] {O : Set P} {Z : S → P → V}
  {s : S → P → F} {k : ℕ} {t₀ : S} {p₀ : P}

/-- The real dimension of a complex vector space. -/
theorem finrank_real : finrank ℝ V = 2 * finrank ℂ V := by
  rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

/-- **The functions on the cone depend smoothly on the parameters and the point.** -/
theorem contDiffAt_coneExtension
    (hZ : ContMDiffAt (𝓘(ℝ, S).prod (𝓡 μ)) 𝓘(ℝ, V) ∞ (fun x : S × P => Z x.1 x.2) (t₀, p₀))
    (hinj : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin μ)), r • Z t₀ p₀ +
      (id (mfderiv (𝓡 μ) 𝓘(ℝ, V) (Z t₀) p₀ v) : V) = 0 → r = 0 ∧ v = 0)
    (hV : 2 * finrank ℂ V = μ + 1)
    (hs : ContMDiffAt (𝓘(ℝ, S).prod (𝓡 μ)) 𝓘(ℝ, F) ∞ (fun x : S × P => s x.1 x.2) (t₀, p₀))
    (hO : O ∈ 𝓝 p₀) (hh : ∀ᶠ t in 𝓝 t₀, IsHomogeneousOn O (Z t) k (s t)) :
    ContDiffAt ℝ ∞ (fun x : S × V => coneExtension O (Z x.1) k (s x.1) x.2) (t₀, Z t₀ p₀) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  obtain ⟨ρ, σ, hρ, hσ, hρ1, hσp, h⟩ := exists_polar hZ hinj (by rw [finrank_real, hV])
  have h1 : ContMDiffAt 𝓘(ℝ, S × V) 𝓘(ℝ, F) ∞ (fun x : S × V => s x.1 (σ x)) (t₀, Z t₀ p₀) :=
    ContMDiffAt.comp (g := fun x : S × P => s x.1 x.2) (t₀, Z t₀ p₀) (by rw [hσp]; exact hs)
      (contDiffAt_fst.contMDiffAt.prodMk hσ)
  refine ((hρ.pow k).smul h1.contDiffAt).congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ x in 𝓝 (t₀, Z t₀ p₀), ρ x ≠ 0 := hρ.continuousAt.eventually_ne (by simp [hρ1])
  filter_upwards [h, h2, continuousAt_fst.eventually hh, hσ.continuousAt.eventually
    (by rw [hσp]; exact hO)] with x hx hx2 hx3 hx4
  have h3 := hx3.coneExtension_apply (Complex.ofReal_ne_zero.2 hx2) hx4
  rw [Complex.coe_smul, ← hx, ← Complex.ofReal_pow, Complex.coe_smul] at h3
  exact h3

end Smooth

section Sections

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {V F : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ} {ζ : IrrTotal Q → V}
  {s : IrrTotal Q → F} {p : IrrTotal Q} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}

/-- The covariant derivative of a section of the `k`-th power of the line bundle with values in a
vector space. -/
def vcov (k : ℕ) (ζ : IrrTotal Q → V) (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) : V :=
  (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) +
    (((k : ℕ) * Q.θ p v : ℝ) * Complex.I : ℂ) • ζ p

/-- A section with values in a vector space is holomorphic at a point for the complex structure of
`h`. -/
def IsHolomorphicSection (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (k : ℕ) (ζ : IrrTotal Q → V) (p : IrrTotal Q) : Prop :=
  ∀ v w, Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v) →
    vcov k ζ p w = Complex.I • vcov k ζ p v

/-- The covariant derivative of a homogeneous function of a section, where the function has a
derivative that is homogeneous along the ray. -/
theorem vcov_comp_real (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p) {φ : V → F}
    (hφ : DifferentiableAt ℝ φ (ζ p))
    (hk : ∀ a : ℂ, fderiv ℝ φ (ζ p) (a • ζ p) = (k * a : ℂ) • φ (ζ p))
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    vcov k (fun p => φ (ζ p)) p v = fderiv ℝ φ (ζ p) (vcov 1 ζ p v) := by
  have h1 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) (fun p => φ (ζ p)) p v) : F) =
      fderiv ℝ φ (ζ p) (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) := by
    have h := hφ.hasFDerivAt.hasMFDerivAt.comp p hζ.hasMFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] F => L v) h.mfderiv
  rw [vcov, vcov, map_add, h1, hk]
  push_cast
  congr 2
  ring

/-- The covariant derivative of a homogeneous holomorphic function of a section. -/
theorem vcov_comp (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p) {φ : V → F}
    (hφ : DifferentiableAt ℂ φ (ζ p)) (hk : fderiv ℂ φ (ζ p) (ζ p) = (k : ℂ) • φ (ζ p))
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    vcov k (fun p => φ (ζ p)) p v = fderiv ℂ φ (ζ p) (vcov 1 ζ p v) := by
  have h1 : fderiv ℝ φ (ζ p) = (fderiv ℂ φ (ζ p)).restrictScalars ℝ := hφ.fderiv_restrictScalars ℝ
  rw [vcov_comp_real hζ (hφ.restrictScalars ℝ) (fun a => ?_), h1]
  · rfl
  · rw [h1, ContinuousLinearMap.coe_restrictScalars', map_smul, hk, smul_smul, mul_comm]

/-- Homogeneous holomorphic functions of holomorphic sections are holomorphic sections. -/
theorem IsHolomorphicSection.comp (hζh : IsHolomorphicSection h hh 1 ζ p)
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p) {φ : V → F}
    (hφ : DifferentiableAt ℂ φ (ζ p)) (hk : fderiv ℂ φ (ζ p) (ζ p) = (k : ℂ) • φ (ζ p)) :
    IsHolomorphicSection h hh k (fun p => φ (ζ p)) p := fun v w hvw => by
  rw [vcov_comp hζ hφ hk, vcov_comp hζ hφ hk, hζh v w hvw, map_smul]

/-- Two holomorphic sections together are one. -/
theorem IsHolomorphicSection.prodMk (hζh : IsHolomorphicSection h hh k ζ p)
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p)
    (hsh : IsHolomorphicSection h hh k s p)
    (hs : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) s p) :
    IsHolomorphicSection h hh k (fun p => (ζ p, s p)) p := fun v w hvw => by
  have h0 := (hζ.prodMk_space hs).hasMFDerivAt
  have h1 : ∀ v, vcov k (fun p => (ζ p, s p)) p v = (vcov k ζ p v, vcov k s p v) := fun v => by
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] V => L v)
      (((ContinuousLinearMap.fst ℝ V F).hasMFDerivAt (x := (ζ p, s p))).comp p h0).mfderiv
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] F => L v)
      (((ContinuousLinearMap.snd ℝ V F).hasMFDerivAt (x := (ζ p, s p))).comp p h0).mfderiv
    exact Prod.ext (congrArg (· + (((k : ℕ) * Q.θ p v : ℝ) * Complex.I : ℂ) • ζ p) h2.symm)
      (congrArg (· + (((k : ℕ) * Q.θ p v : ℝ) * Complex.I : ℂ) • s p) h3.symm)
  rw [h1, h1, hζh v w hvw, hsh v w hvw, Prod.smul_mk]

/-- The covariant derivative of a section is determined by the section near the point. -/
theorem vcov_congr {ζ' : IrrTotal Q → V} (h : ζ =ᶠ[𝓝 p] ζ')
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) : vcov k ζ p v = vcov k ζ' p v :=
  congrArg₂ (fun (L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] V) (x : V) =>
    L v + (((k : ℕ) * Q.θ p v : ℝ) * Complex.I : ℂ) • x) h.mfderiv_eq h.self_of_nhds

/-- The covariant derivative of a combination of two sections. -/
theorem vcov_add_const_smul {s' : IrrTotal Q → F}
    (hs : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) s p)
    (hs' : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) s' p) (a : ℂ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    vcov k (fun p => s p + a • s' p) p v = vcov k s p v + a • vcov k s' p v := by
  have h := hs.hasMFDerivAt.add (((a • ContinuousLinearMap.id ℝ F).hasMFDerivAt
    (x := s' p)).comp p hs'.hasMFDerivAt)
  have h1 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) (fun p => s p + a • s' p) p v) : F) =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) s p v) : F) +
        a • (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) s' p v) : F) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] F => L v) h.mfderiv
  simp only [vcov, h1]
  module

/-- A section that is holomorphic at `p` is parallel along the fibre at `p`. -/
theorem IsHolomorphicSection.vcov_eq_zero (hζ : IsHolomorphicSection h hh k ζ p)
    {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))} (hv : Q.dproj p v = 0) :
    vcov k ζ p v = 0 := by
  have h0 : Q.complexStructure h hh (Q.projIrr p) 0 = 0 := map_zero (Q.J h hh (Q.projIrr p))
  have h1 := hζ v v (by rw [hv, h0])
  have h3 : (1 - Complex.I) • vcov k ζ p v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  refine (smul_eq_zero.1 h3).resolve_left fun h4 => ?_
  simpa using congrArg Complex.im h4

/-- The derivatives of a holomorphic section that does not vanish and whose derivative is a multiple
of it only along the fibres are transversal to the rays. -/
theorem IsHolomorphicSection.eq_zero_of_smul_add (hζ : IsHolomorphicSection h hh 1 ζ p)
    (h0 : ζ p ≠ 0) (h1 : ∀ (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) (a : ℂ),
      vcov 1 ζ p v = a • ζ p → Q.dproj p v = 0) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (h : r • ζ p + (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) = 0) :
    r = 0 ∧ v = 0 := by
  have h2 : vcov 1 ζ p v = ((Q.θ p v : ℝ) * Complex.I - r : ℂ) • ζ p := by
    rw [vcov, eq_neg_of_add_eq_zero_right h, sub_smul, Complex.coe_smul, Nat.cast_one, one_mul]
    abel
  have h3 := h1 v _ h2
  rw [hζ.vcov_eq_zero h3] at h2
  have h4 := (smul_eq_zero.1 h2.symm).resolve_right h0
  have h5 : r = 0 := by simpa using congrArg Complex.re h4
  have h6 : Q.θ p v = 0 := by simpa using congrArg Complex.im h4
  exact ⟨h5, eq_zero_of_dproj_of_θ Q h3 h6⟩

/-- Every vector is a multiple of the value of a section that is transversal to the rays plus a
covariant derivative of it. -/
theorem exists_eq_smul_add_vcov [FiniteDimensional ℂ V]
    (hV : 2 * finrank ℂ V = moduliDim g n + 2)
    (hinj : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))), r • ζ p +
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) = 0 → r = 0 ∧ v = 0) (e : V) :
    ∃ (a : ℂ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))), e = a • ζ p + vcov 1 ζ p v := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] V :=
    mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p
  let K : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] V :=
    (LinearMap.toSpanSingleton ℝ _ (ζ p)).comp (LinearMap.fst ℝ ℝ _) +
      D.toLinearMap.comp (LinearMap.snd ℝ ℝ _)
  have hK : Function.Injective K := (injective_iff_map_eq_zero K).2 fun x hx => by
    obtain ⟨h1, h2⟩ := hinj x.1 x.2 hx
    exact Prod.ext h1 h2
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_real]
    omega)).1 hK e
  refine ⟨x.1 - (Q.θ p x.2 : ℝ) * Complex.I, x.2, ?_⟩
  have h2 : e = x.1 • ζ p + D x.2 := hx.symm
  rw [h2, vcov, sub_smul, Complex.coe_smul, Nat.cast_one, one_mul]
  change x.1 • ζ p + D x.2 = x.1 • ζ p - _ + (D x.2 + _)
  abel

/-- **Functions on the cone are holomorphic where their sections are.** -/
theorem differentiableAt_of_isHolomorphicSection [FiniteDimensional ℂ V]
    (hV : 2 * finrank ℂ V = moduliDim g n + 2) (hζ : IsHolomorphicSection h hh 1 ζ p)
    (hζd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p)
    (hinj : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))), r • ζ p +
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ p v) : V) = 0 → r = 0 ∧ v = 0)
    {φ : V → F} (hφ : DifferentiableAt ℝ φ (ζ p))
    (hk : ∀ a : ℂ, fderiv ℝ φ (ζ p) (a • ζ p) = (k * a : ℂ) • φ (ζ p))
    (hs : IsHolomorphicSection h hh k (fun p => φ (ζ p)) p) : DifferentiableAt ℂ φ (ζ p) := by
  have h2 := vcov_comp_real hζd hφ hk
  refine differentiableAt_of_fderiv_I hφ fun e => ?_
  obtain ⟨a, v, rfl⟩ := exists_eq_smul_add_vcov hV hinj e
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨w, hw⟩ := hD (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v))
  rw [← hDp] at hw
  rw [smul_add, ← hζ v w hw, map_add, map_add, ← h2, ← h2, hs v w hw, smul_smul, hk, hk, smul_add,
    smul_smul]
  congr 2
  ring

end Sections

section Frame

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {T V F : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T} {O : Set (IrrTotal Q)}
  {Z : T → IrrTotal Q → V}

/-- Over the set `O` of the circle bundle the functions `Z y`, for the parameters `y` in `W`, are
sections of the line bundle with values in `V`, holomorphic for the complex structure of the
marking `h y` and smooth in the parameter and the point together. -/
structure IsSectionFamily (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (W : Set T) (O : Set (IrrTotal Q))
    (Z : T → IrrTotal Q → V) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, V) ∞
    (fun x : T × IrrTotal Q => Z x.1 x.2) (W ×ˢ O)
  smul_eq : ∀ y ∈ W, ∀ p ∈ O, ∀ (c : Circle) (p' : IrrTotal Q), c • p.1 = p'.1 →
    Z y p = (c : ℂ) • Z y p'
  isHolomorphicSection : ∀ y ∈ W, ∀ p ∈ O, IsHolomorphicSection (h y) (hh y) 1 (Z y) p

/-- Over an open set `O` of the irreducible locus, for the parameters `y` in the open set `W`, the
sections `Z y` are homogeneous coordinates: they embed the set in the projective space of `V`. -/
structure IsConeFrame (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : ∀ y, IsTeichmullerPoint (h y)) (W : Set T) (O : Set (IrrTotal Q))
    (Z : T → IrrTotal Q → V) : Prop extends IsSectionFamily h hh W O Z where
  isOpen_left : IsOpen W
  isOpen_right : IsOpen O
  mem_of_projIrr_eq : ∀ p ∈ O, ∀ p', Q.projIrr p' = Q.projIrr p → p' ∈ O
  ne_zero : ∀ y ∈ W, ∀ p ∈ O, Z y p ≠ 0
  projIrr_eq : ∀ y ∈ W, ∀ p ∈ O, ∀ p' ∈ O, ∀ a : ℂ, Z y p' = a • Z y p →
    Q.projIrr p' = Q.projIrr p
  dproj_eq_zero : ∀ y ∈ W, ∀ p ∈ O, ∀ (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) (a : ℂ),
    vcov 1 (Z y) p v = a • Z y p → Q.dproj p v = 0

/-- Functions on the circle bundle that turn as the sections of the `k`-th power do. -/
def IsEquivariant (Q : QuantumModuli g n d) (O : Set (IrrTotal Q)) (k : ℕ) (s : IrrTotal Q → F) :
    Prop :=
  ∀ p ∈ O, ∀ (c : Circle) (p' : IrrTotal Q), c • p.1 = p'.1 → s p = (c : ℂ) ^ k • s p'

theorem isEquivariant_of_mem {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    IsEquivariant Q O k s := fun p _ c p' h => by
  rw [← hs.2 c p p' h, smul_eq_mul, mul_comm]

namespace IsConeFrame

variable (hF : IsConeFrame h hh W O Z) {y : T} (hy : y ∈ W) {p : IrrTotal Q} (hp : p ∈ O) {k : ℕ}

include hF hy

/-- Sections are homogeneous in the coordinates. -/
theorem isHomogeneousOn {s : IrrTotal Q → F} (hs : IsEquivariant Q O k s) :
    IsHomogeneousOn O (Z y) k s := fun p hp p' hp' a h => by
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 p'.1).1
    (congrArg Subtype.val (hF.projIrr_eq y hy p hp p' hp' a h)).symm
  have h1 := hF.smul_eq y hy p hp c p' hc
  rw [h1, smul_smul] at h
  have h2 : (1 - a * (c : ℂ)) • Z y p' = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  have h3 : a * (c : ℂ) = 1 :=
    (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (hF.ne_zero y hy p' hp'))).symm
  rw [hs p hp c p' hc, smul_smul, ← mul_pow, h3, one_pow, one_smul]

include hp

/-- The set of the parameters and the points is a neighbourhood of each of its points. -/
theorem prod_mem_nhds : W ×ˢ O ∈ 𝓝 (y, p) :=
  _root_.prod_mem_nhds (hF.isOpen_left.mem_nhds hy) (hF.isOpen_right.mem_nhds hp)

/-- The coordinates are smooth in the parameter and the point together. -/
theorem contMDiffAt : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, V) ∞
    (fun x : T × IrrTotal Q => Z x.1 x.2) (y, p) :=
  hF.contMDiffOn.contMDiffAt (hF.prod_mem_nhds hy hp)

/-- The coordinates are smooth. -/
theorem contMDiffAt_right : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ∞ (Z y) p :=
  ContMDiffAt.comp (g := fun x : T × IrrTotal Q => Z x.1 x.2) (f := fun p => (y, p)) p
    (hF.contMDiffAt hy hp) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The coordinates are immersive and transversal to the rays. -/
theorem eq_zero_of_smul_add (r : ℝ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (h : r • Z y p + (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) (Z y) p v) : V) = 0) :
    r = 0 ∧ v = 0 :=
  (hF.isHolomorphicSection y hy p hp).eq_zero_of_smul_add (hF.ne_zero y hy p hp)
    (hF.dproj_eq_zero y hy p hp) r v h

variable [FiniteDimensional ℂ V] (hV : 2 * finrank ℂ V = moduliDim g n + 2)

include hV

/-- A property of the multiples of the coordinates of the points near `p` holds near the coordinates
of `p`. -/
theorem eventually_frame {A : V → Prop} (h : ∀ᶠ p' in 𝓝 p, ∀ a : ℂ, a ≠ 0 → A (a • Z y p')) :
    ∀ᶠ z in 𝓝 (Z y p), A z := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  obtain ⟨ρ, σ, hρ, hσ, hρ1, hσp, hx⟩ := exists_polar (T := ℝ) (Z := fun _ => Z y)
    (t₀ := 0) (ContMDiffAt.comp ((0 : ℝ), p) (hF.contMDiffAt_right hy hp)
      contMDiffAt_snd) (hF.eq_zero_of_smul_add hy hp) (by rw [finrank_real]; omega)
  have hi : ContinuousAt (fun z : V => ((0 : ℝ), z)) (Z y p) := by fun_prop
  have h1 : ∀ᶠ x in 𝓝 ((0 : ℝ), Z y p), ρ x ≠ 0 := hρ.continuousAt.eventually_ne (by simp [hρ1])
  have h2 : ∀ᶠ x in 𝓝 ((0 : ℝ), Z y p), ∀ a : ℂ, a ≠ 0 → A (a • Z y (σ x)) :=
    hσ.continuousAt.eventually (by rw [hσp]; exact h)
  filter_upwards [hi.eventually hx, hi.eventually h1, hi.eventually h2] with z hz1 hz2 hz3
  have h3 := hz3 (ρ ((0 : ℝ), z)) (Complex.ofReal_ne_zero.2 hz2)
  rw [Complex.coe_smul] at h3
  exact hz1 ▸ h3

/-- The function on the cone of a section is determined near a point by its values there. -/
theorem coneExtension_eventuallyEq {s : IrrTotal Q → F} (hs : IsEquivariant Q O k s) {ψ : V → F}
    (h : ∀ᶠ p' in 𝓝 p, ∀ a : ℂ, a ≠ 0 → ψ (a • Z y p') = a ^ k • s p') :
    coneExtension O (Z y) k s =ᶠ[𝓝 (Z y p)] ψ :=
  hF.eventually_frame hy hp hV ((h.and (hF.isOpen_right.mem_nhds hp)).mono fun p' hp' a ha => by
    rw [hp'.1 a ha]
    exact (hF.isHomogeneousOn hy hs).coneExtension_apply ha hp'.2)

/-- The functions on the cone of a smooth family of sections. -/
theorem contDiffAt_coneExtension {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [CompleteSpace S] {c : S → T} {x : S} (hc : ContDiffAt ℝ ∞ c x) (hcx : c x = y)
    {s : S → IrrTotal Q → F} (hs : ∀ x, IsEquivariant Q O k (s x))
    (hss : ContMDiffAt (𝓘(ℝ, S).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, F) ∞
      (fun x : S × IrrTotal Q => s x.1 x.2) (x, p)) :
    ContDiffAt ℝ ∞ (fun x : S × V => coneExtension O (Z (c x.1)) k (s x.1) x.2) (x, Z y p) := by
  subst hcx
  refine LaszloHitchin.contDiffAt_coneExtension (Z := fun x => Z (c x)) (P := IrrTotal Q) ?_
    (hF.eq_zero_of_smul_add hy hp) (by omega) hss (hF.isOpen_right.mem_nhds hp) ?_
  · exact ContMDiffAt.comp (x, p) (g := fun x : T × IrrTotal Q => Z x.1 x.2)
      (f := fun x : S × IrrTotal Q => (c x.1, x.2)) (hF.contMDiffAt hy hp)
      ((ContMDiffAt.comp (x, p) hc.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd)
  · filter_upwards [hc.continuousAt.eventually (hF.isOpen_left.mem_nhds hy)] with x' hx'
    exact hF.isHomogeneousOn hx' (hs x')

/-- The function on the cone of a smooth section is smooth. -/
theorem contDiffAt_coneExtension_right {s : IrrTotal Q → F} (hs : IsEquivariant Q O k s)
    (hss : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) ∞ s p) :
    ContDiffAt ℝ ∞ (coneExtension O (Z y) k s) (Z y p) :=
  ContDiffAt.comp (Z y p) (g := fun x : ℝ × V => coneExtension O (Z y) k s x.2)
    (f := fun z => ((0 : ℝ), z)) (hF.contDiffAt_coneExtension hy hp hV (c := fun _ : ℝ => y)
      (s := fun _ => s) contDiffAt_const rfl (fun _ => hs)
        (ContMDiffAt.comp ((0 : ℝ), p) hss contMDiffAt_snd)) (by fun_prop)

/-- The function on the cone of a section is holomorphic where the section is. -/
theorem differentiableAt_coneExtension {s : IrrTotal Q → F} (hs : IsEquivariant Q O k s)
    (hss : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) ∞ s p)
    (hsh : IsHolomorphicSection (h y) (hh y) k s p) :
    DifferentiableAt ℂ (coneExtension O (Z y) k s) (Z y p) := by
  have h1 := hF.isHomogeneousOn hy hs
  have h2 := (hF.contDiffAt_coneExtension_right hy hp hV hs hss).differentiableAt (by simp)
  have h3 : (fun p => coneExtension O (Z y) k s (Z y p)) =ᶠ[𝓝 p] s := by
    filter_upwards [hF.isOpen_right.mem_nhds hp] with p' hp' using h1.coneExtension_apply_self hp'
  refine differentiableAt_of_isHolomorphicSection (k := k) hV (hF.isHolomorphicSection y hy p hp)
    ((hF.contMDiffAt_right hy hp).mdifferentiableAt (by simp)) (hF.eq_zero_of_smul_add hy hp) h2
    (fderiv_ray h2 ?_) fun v w hvw => ?_
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    exact h1.coneExtension_smul_apply ha _
  · rw [vcov_congr h3, vcov_congr h3, hsh v w hvw]

/-- Near the coordinates of a point near which a section is smooth and holomorphic its function on
the cone is smooth and holomorphic. -/
theorem eventually_coneExtension {s : IrrTotal Q → F} (hs : IsEquivariant Q O k s)
    (hss : ∀ᶠ p in 𝓝 p, ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, F) ∞ s p)
    (hsh : ∀ᶠ p in 𝓝 p, IsHolomorphicSection (h y) (hh y) k s p) :
    ∀ᶠ z in 𝓝 (Z y p), ContDiffAt ℝ ∞ (coneExtension O (Z y) k s) z ∧
      DifferentiableAt ℂ (coneExtension O (Z y) k s) z := by
  have h0 := hF.isHomogeneousOn hy hs
  set φ := coneExtension O (Z y) k s
  refine hF.eventually_frame hy hp hV (((hss.and hsh).and (hF.isOpen_right.mem_nhds hp)).mono
    fun p' hp' a ha => ?_)
  have h1 : φ = fun w => a ^ k • φ (a⁻¹ • w) := funext fun w => by
    rw [← h0.coneExtension_smul_apply ha, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have h2 : a⁻¹ • a • Z y p' = Z y p' := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [h1]
  constructor
  · refine (ContDiffAt.comp (a • Z y p') (g := φ) (f := fun w => a⁻¹ • w) ?_
      (contDiffAt_id.const_smul a⁻¹)).const_smul (a ^ k)
    rw [h2]
    exact hF.contDiffAt_coneExtension_right hy hp'.2 hV hs hp'.1.1
  · refine (DifferentiableAt.comp (a • Z y p') (g := φ) (f := fun w => a⁻¹ • w) ?_
      (differentiableAt_id.const_smul a⁻¹)).const_smul (a ^ k)
    rw [h2]
    exact hF.differentiableAt_coneExtension hy hp'.2 hV hs hp'.1.1 hp'.1.2

omit hy hp hV [FiniteDimensional ℂ V] in
/-- Homogeneous coordinates on a smaller set. -/
theorem inter {O' : Set (IrrTotal Q)} (hO' : IsOpen O')
    (h' : ∀ p ∈ O', ∀ p', Q.projIrr p' = Q.projIrr p → p' ∈ O') :
    IsConeFrame h hh W (O ∩ O') Z where
  contMDiffOn := hF.contMDiffOn.mono (Set.prod_mono_right Set.inter_subset_left)
  smul_eq y hy p hp := hF.smul_eq y hy p hp.1
  isHolomorphicSection y hy p hp := hF.isHolomorphicSection y hy p hp.1
  isOpen_left := hF.isOpen_left
  isOpen_right := hF.isOpen_right.inter hO'
  mem_of_projIrr_eq p hp p' hp' := ⟨hF.mem_of_projIrr_eq p hp.1 p' hp', h' p hp.2 p' hp'⟩
  ne_zero y hy p hp := hF.ne_zero y hy p hp.1
  projIrr_eq y hy p hp p' hp' := hF.projIrr_eq y hy p hp.1 p' hp'.1
  dproj_eq_zero y hy p hp := hF.dproj_eq_zero y hy p hp.1

end IsConeFrame

end Frame

end LaszloHitchin

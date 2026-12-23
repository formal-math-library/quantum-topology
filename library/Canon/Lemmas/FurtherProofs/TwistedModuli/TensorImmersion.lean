/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherProofs.TwistedModuli.Tensor

/-!
# The tensor product with a representation as a holomorphic immersion

Let the tensor product with a representation `σ` keep the irreducible representations of the
surface group irreducible.  On their classes it is a smooth map.  It sends harmonic forms to
harmonic forms, so it is holomorphic for every point of Teichmüller space, and it multiplies the
symplectic form of Atiyah and Bott by the rank of `σ`, so it is an immersion.

## Main definitions

* `TwistedModuli.tensorRep`: the tensor product of irreducible representations.
* `TwistedModuli.tensorIrreducible`: the map of their classes.
-/

open Matrix FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped ContDiff Kronecker Manifold MatrixGroups

noncomputable section

namespace TwistedModuli

variable {g a b c : ℕ} {d : ZMod a} {d' : ZMod c}
  {z : Subgroup.center (specialUnitaryGroup (Fin b) ℂ)} {e : Fin a × Fin b ≃ Fin c}
  (hz : kroneckerHom e (specialUnitaryCentre a d, z) = specialUnitaryCentre c d')
  (σ : centralHolonomyVariety g (specialUnitaryGroup (Fin b) ℂ) z)
  (hσ : ∀ ρ : IrreducibleRep g a d, IsIrreducible (combine hz σ ρ.1).1)

/-- The tensor product of an irreducible representation with `σ`. -/
def tensorRep (ρ : IrreducibleRep g a d) : IrreducibleRep g c d' :=
  ⟨combine hz σ ρ.1, hσ ρ⟩

/-- The values of a tensor product. -/
theorem holonomy_tensorRep (ρ : IrreducibleRep g a d) (w : FreeGroup (Fin g × Fin 2)) :
    (tensorRep hz σ hσ ρ).holonomy w =
      reindex e e (ρ.holonomy w ⊗ₖ (FreeGroup.lift (fun x => σ.1 (some x)) w).1) := by
  have h : FreeGroup.lift (fun x => (combine hz σ ρ.1).1 (some x)) =
      (kroneckerHom e).comp ((FreeGroup.lift fun x => ρ.1.1 (some x)).prod
        (FreeGroup.lift fun x => σ.1 (some x))) :=
    FreeGroup.ext_hom _ _ fun x => by simp [combine]
  rw [IrreducibleRep.holonomy, tensorRep, h]
  rfl

/-- The values of `σ` are unitary. -/
theorem coe_mul_star (s : specialUnitaryGroup (Fin b) ℂ) : s.1 * star s.1 = 1 :=
  mem_unitaryGroup_iff.1 s.2.1

/-- A smooth curve of representations has a smooth tensor product with `σ`. -/
theorem isSmoothRepCurve_tensorRep {γ : ℝ → IrreducibleRep g a d} (hγ : IsSmoothRepCurve γ) :
    IsSmoothRepCurve fun t => tensorRep hz σ hσ (γ t) := fun x i j => by
  simp only [holonomy_tensorRep, reindex_apply, submatrix_apply, kroneckerMap_apply]
  exact (hγ x _ _).mul contDiff_const

/-- The velocity of a tensor product. -/
theorem velocity_tensorRep (γ : ℝ → IrreducibleRep g a d) (w : FreeGroup (Fin g × Fin 2)) :
    velocity (fun t => tensorRep hz σ hσ (γ t)) w = reindex e e (velocity γ w ⊗ₖ 1) := by
  have h : (Matrix.of fun i j => deriv (fun t => (tensorRep hz σ hσ (γ t)).holonomy w i j) 0) =
      reindex e e ((Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) ⊗ₖ
        (FreeGroup.lift (fun x => σ.1 (some x)) w).1) := Matrix.ext fun i j => by
    simp only [holonomy_tensorRep, reindex_apply, submatrix_apply, kroneckerMap_apply, of_apply]
    exact deriv_mul_const_field _
  rw [velocity, velocity, h, holonomy_tensorRep, star_eq_conjTranspose, conjTranspose_reindex,
    reindex_apply, reindex_apply, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, coe_mul_star, reindex_apply]

/-- The trace does not depend on the numbering of the indices. -/
theorem trace_reindex (A : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    (reindex e e A).trace = A.trace :=
  e.symm.sum_comp fun i => A i i

/-- Conjugation of the tensor product of a matrix with the identity. -/
theorem conj_reindex_kronecker (A B : Matrix (Fin a) (Fin a) ℂ)
    (s : specialUnitaryGroup (Fin b) ℂ) :
    reindex e e (A ⊗ₖ s.1) * reindex e e (B ⊗ₖ 1) * star (reindex e e (A ⊗ₖ s.1)) =
      reindex e e ((A * B * star A) ⊗ₖ 1) := by
  rw [star_eq_conjTranspose, conjTranspose_reindex, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, mul_one, ← star_eq_conjTranspose, ← star_eq_conjTranspose, coe_mul_star,
    reindex_apply]

/-- The tensor product of a twisted form with the identity is a twisted form. -/
theorem isAdjointDifferential_tensorRep {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g a d} {f : ℂ → Matrix (Fin a) (Fin a) ℂ}
    (hf : IsAdjointDifferential h ρ f) :
    IsAdjointDifferential h (tensorRep hz σ hσ ρ) fun z => reindex e e (f z ⊗ₖ 1) := by
  refine ⟨fun i j => ?_, fun z => ?_, fun x z => ?_⟩
  · simp only [reindex_apply, submatrix_apply, kroneckerMap_apply]
    exact (hf.1 _ _).mul_const _
  · dsimp only
    rw [trace_reindex, trace_kronecker, hf.2.1, zero_mul]
  · rw [holonomy_tensorRep, conj_reindex_kronecker, ← hf.2.2 x z, smul_kronecker]
    rfl

/-- The periods of the tensor product of a twisted form with the identity. -/
theorem harmonicPeriod_tensorRep {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep g a d} {f : ℂ → Matrix (Fin a) (Fin a) ℂ}
    (hf : IsAdjointDifferential h ρ f) {F : ℂ → Matrix (Fin c) (Fin c) ℂ}
    (hF : IsAdjointDifferential h (tensorRep hz σ hσ ρ) F) (hFf : ∀ z, F z = reindex e e (f z ⊗ₖ 1))
    (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh hF y = reindex e e (harmonicPeriod h hh hf y ⊗ₖ 1) := by
  refine Matrix.ext fun i j => ?_
  simp only [harmonicPeriod, segmentPeriod, harmonicForm, hFf, reindex_apply, submatrix_apply,
    kroneckerMap_apply, of_apply]
  rw [← intervalIntegral.integral_mul_const]
  congr 1
  funext t
  simp only [Matrix.sub_apply, Matrix.smul_apply, star_apply, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, eq_comm (a := (e.symm j).2)]
  split_ifs <;> simp

/-- The tensor product with `σ` on the classes of irreducible representations. -/
def tensorIrreducible (m : irreducibleModuli g a d) : irreducibleModuli g c d' :=
  ⟨combineModuli hz σ m.1, by
    obtain ⟨ρ, hρ, hm⟩ := m.2
    exact ⟨combine hz σ ρ, hσ ⟨ρ, hρ⟩, by rw [← hm]; rfl⟩⟩

/-- The class of a tensor product. -/
theorem toModuli_tensorRep (ρ : IrreducibleRep g a d) :
    (tensorRep hz σ hσ ρ).toModuli = tensorIrreducible hz σ hσ ρ.toModuli :=
  rfl

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of representations has a smooth tensor product with `σ`. -/
theorem isSmoothFamilyAt_tensorRep {F : M → IrreducibleRep g a d} {p : M}
    (hF : IsSmoothFamilyAt I F p) : IsSmoothFamilyAt I (fun q => tensorRep hz σ hσ (F q)) p :=
  fun x i j => by
  simp only [holonomy_tensorRep, reindex_apply, submatrix_apply, kroneckerMap_apply]
  exact ((ContinuousLinearMap.mul ℝ ℂ).flip _).contMDiff.contMDiffAt.comp p (hF x _ _)

end Family

/-- The pairing of Atiyah and Bott on a tensor product with `σ`. -/
theorem atiyahBottPairing_tensorRep {ρ : IrreducibleRep g a d} {c₁ c₂ : ρ.tangentCocycles}
    {b₁ b₂ : (tensorRep hz σ hσ ρ).tangentCocycles} (h₁ : ∀ w, b₁.1 w = reindex e e (c₁.1 w ⊗ₖ 1))
    (h₂ : ∀ w, b₂.1 w = reindex e e (c₂.1 w ⊗ₖ 1)) :
    atiyahBottPairing b₁ b₂ = b * atiyahBottPairing c₁ c₂ := by
  have h (A B : Matrix (Fin a) (Fin a) ℂ) : reindex e e (A ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)) *
      reindex e e (B ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)) = reindex e e ((A * B) ⊗ₖ 1) := by
    rw [reindex_apply, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, mul_one,
      reindex_apply]
  simp only [atiyahBottPairing, h₁, h₂, h, trace_sub, trace_reindex, trace_kronecker, trace_one,
    Fintype.card_fin, ← sub_mul, ← Finset.sum_mul]
  rw [mul_comm (∑ l ∈ _, _) (b : ℂ), ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  ring

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g a))) (irreducibleModuli g a d)]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g c))) (irreducibleModuli g c d')]

section Smooth

variable [IsManifold (𝓡 (moduliDim g c)) ∞ (irreducibleModuli g c d')]

/-- **The tensor product with `σ` is smooth** on the classes of irreducible representations. -/
theorem contMDiff_tensorIrreducible (hA : IsModuliAtlas g a d) (hA' : IsModuliAtlas g c d')
    (hg : 0 < g) : ContMDiff (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) ∞
      (tensorIrreducible hz σ hσ) := fun m => by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨U, s, hU, hρ, -, hs⟩ := hA.exists_section hg ρ
  refine (hA'.contMDiffAt_toModuli hg (isSmoothFamilyAt_tensorRep hz σ hσ
    (hs _ hρ).2)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hρ] with m hm
  rw [toModuli_tensorRep, (hs m hm).1]

end Smooth

/-- The tangent vector of the tensor product of a curve with `σ`. -/
theorem mfderiv_tensorIrreducible {γ : ℝ → IrreducibleRep g a d} {ρ : IrreducibleRep g a d}
    (h0 : γ 0 = ρ) (hτ : MDifferentiableAt (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c))
      (tensorIrreducible hz σ hσ) ρ.toModuli)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g a)) (fun t => (γ t).toModuli) 0) :
    (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) ρ.toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g a)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (moduliDim g c))) =
      mfderiv 𝓘(ℝ) (𝓡 (moduliDim g c)) (fun t => (tensorRep hz σ hσ (γ t)).toModuli) 0 (1 : ℝ) := by
  subst h0
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g c)) => L 1)
    (mfderiv_comp (0 : ℝ) hτ hγ)).symm

/-- **The tensor product with `σ` sends harmonic pairs to harmonic pairs.** -/
theorem isHarmonicPair_tensorIrreducible {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {m : irreducibleModuli g a d}
    (hτ : MDifferentiableAt (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m)
    (hcurve : ∀ γ : ℝ → IrreducibleRep g a d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g a)) (fun t => (γ t).toModuli) 0)
    {v w : EuclideanSpace ℝ (Fin (moduliDim g a))} (H : IsHarmonicPair h hh m v w) :
    IsHarmonicPair h hh (tensorIrreducible hz σ hσ m)
      (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m v)
      (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m w) := by
  obtain ⟨γ, γ', f, hγ, hγ', h0, rfl, hf, hp, hp', rfl, rfl⟩ := H
  refine ⟨fun t => tensorRep hz σ hσ (γ t), fun t => tensorRep hz σ hσ (γ' t), _,
    isSmoothRepCurve_tensorRep hz σ hσ hγ, isSmoothRepCurve_tensorRep hz σ hσ hγ',
    congrArg (tensorRep hz σ hσ) h0, toModuli_tensorRep hz σ hσ _,
    isAdjointDifferential_tensorRep hz σ hσ hf, fun x => ?_, fun x => ?_,
    mfderiv_tensorIrreducible hz σ hσ rfl hτ (hcurve γ hγ),
    mfderiv_tensorIrreducible hz σ hσ h0.symm hτ (hcurve γ' hγ')⟩
  · rw [velocity_tensorRep, hp, harmonicPeriod_tensorRep hz σ hσ hh hf _ fun z => rfl]
  · rw [velocity_tensorRep, hp', harmonicPeriod_tensorRep hz σ hσ hh hf.negStar _ fun z => ?_]
    simp only [negStarDifferential, smul_kronecker]
    rfl

/-- **The tensor product with `σ` is holomorphic** for every point of Teichmüller space. -/
theorem mfderiv_tensorIrreducible_rotation {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {m : irreducibleModuli g a d}
    (hτ : MDifferentiableAt (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m)
    (hcurve : ∀ γ : ℝ → IrreducibleRep g a d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g a)) (fun t => (γ t).toModuli) 0)
    {J : EuclideanSpace ℝ (Fin (moduliDim g a)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g a))}
    {J' : EuclideanSpace ℝ (Fin (moduliDim g c)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g c))}
    (hJ : IsRotationBy (IsHarmonicPair h hh m) J)
    (hJ' : IsRotationBy (IsHarmonicPair h hh (tensorIrreducible hz σ hσ m)) J')
    (v : EuclideanSpace ℝ (Fin (moduliDim g a))) :
    mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m (J v) =
      J' (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m v) := by
  obtain ⟨w, hw⟩ := hJ.2.1 v
  rw [hJ.2.2 v w hw]
  exact (hJ'.2.2 _ _ (isHarmonicPair_tensorIrreducible hz σ hσ hh hτ hcurve hw)).symm

section Form

variable {C : ℝ} {Ω : irreducibleModuli g a d → EuclideanSpace ℝ (Fin (moduliDim g a)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g a)) →L[ℝ] ℝ}
  {Ω' : irreducibleModuli g c d' → EuclideanSpace ℝ (Fin (moduliDim g c)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g c)) →L[ℝ] ℝ}

variable [IsManifold (𝓡 (moduliDim g a)) ∞ (irreducibleModuli g a d)]
  [IsManifold (𝓡 (moduliDim g c)) ∞ (irreducibleModuli g c d')]

/-- **The tensor product with `σ` multiplies the symplectic form by the rank of `σ`.** -/
theorem apply_mfderiv_tensorIrreducible (hΩ : IsAtiyahBottForm C Ω) (hΩ' : IsAtiyahBottForm C Ω')
    (hA : IsModuliAtlas g a d) (hA' : IsModuliAtlas g c d') (hg : 0 < g)
    (m : irreducibleModuli g a d) (v w : EuclideanSpace ℝ (Fin (moduliDim g a))) :
    Ω' (tensorIrreducible hz σ hσ m)
        (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m v)
        (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c)) (tensorIrreducible hz σ hσ) m w) =
      b * Ω m v w := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  have hcurve (v : EuclideanSpace ℝ (Fin (moduliDim g a))) : ∃ γ : ℝ → IrreducibleRep g a d,
      IsSmoothRepCurve γ ∧ γ 0 = ρ ∧
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g a)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g a))) = v := by
    obtain ⟨c, rfl⟩ := hL.surjective v
    obtain ⟨γ, hγ, h0, hv⟩ := exists_curve ρ c
    exact ⟨γ, hγ, h0, (hL.mfderiv_eq γ hγ h0).trans (congrArg L (Subtype.ext hv))⟩
  obtain ⟨γ, hγ, rfl, rfl⟩ := hcurve v
  obtain ⟨γ', hγ', h0, rfl⟩ := hcurve w
  have hτ := (contMDiff_tensorIrreducible hz σ hσ hA hA' hg).mdifferentiable (by simp)
    (γ 0).toModuli
  have hd (γ : ℝ → IrreducibleRep g a d) (hγ : IsSmoothRepCurve γ) :
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g a)) (fun t => (γ t).toModuli) 0 :=
    (hA.contMDiffAt_toModuli hg (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
  have h1 := hΩ' _ _ (isSmoothRepCurve_tensorRep hz σ hσ hγ)
    (isSmoothRepCurve_tensorRep hz σ hσ hγ') (congrArg (tensorRep hz σ hσ) h0.symm)
  rw [atiyahBottPairing_tensorRep hz σ hσ (c₁ := hγ.velocityCocycle rfl)
    (c₂ := hγ'.velocityCocycle h0) (velocity_tensorRep hz σ hσ γ) (velocity_tensorRep hz σ hσ γ'),
    mul_left_comm, ← hΩ γ γ' hγ hγ' h0.symm] at h1
  exact (congrArg₂ (fun x y => Ω' (tensorIrreducible hz σ hσ (γ 0).toModuli) x y)
    (mfderiv_tensorIrreducible hz σ hσ rfl hτ (hd γ hγ))
    (mfderiv_tensorIrreducible hz σ hσ h0 hτ (hd γ' hγ'))).trans h1

/-- **The tensor product with `σ` is an immersion** of the irreducible classes. -/
theorem injective_mfderiv_tensorIrreducible [NeZero b] (hA : IsModuliAtlas g a d)
    (hA' : IsModuliAtlas g c d') (hg : 0 < g) (m : irreducibleModuli g a d) :
    Function.Injective (mfderiv (𝓡 (moduliDim g a)) (𝓡 (moduliDim g c))
      (tensorIrreducible hz σ hσ) m) := by
  obtain ⟨Ω, ⟨B, hB⟩, hΩ⟩ := hA.exists_atiyahBottForm hg
  obtain ⟨Ω', -, hΩ'⟩ := hA'.exists_atiyahBottForm hg
  refine (injective_iff_map_eq_zero _).2 fun v hv => B.nondegenerate m v fun w => ?_
  have h := apply_mfderiv_tensorIrreducible hz σ hσ (C := 1) (Ω := Ω) (Ω' := Ω')
    (fun γ γ' hγ hγ' h0 => (hΩ γ γ' hγ hγ' h0).trans (one_mul _).symm)
    (fun γ γ' hγ hγ' h0 => (hΩ' γ γ' hγ hγ' h0).trans (one_mul _).symm) hA hA' hg m v w
  rw [hB]
  refine (mul_eq_zero.1 (h.symm.trans ?_)).resolve_left (NeZero.ne _)
  exact (congrArg (fun u : EuclideanSpace ℝ (Fin (moduliDim g c)) =>
    Ω' (tensorIrreducible hz σ hσ m) u _) hv).trans (by simp)

end Form

end TwistedModuli

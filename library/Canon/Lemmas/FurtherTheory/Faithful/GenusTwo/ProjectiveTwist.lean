/-
The twists in homogeneous coordinates on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Heisenberg
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Partner
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveSections
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist

/-!
# The twists in homogeneous coordinates

The lifts of the twists to the prequantum line bundle act on homogeneous coordinates of the moduli
space by matrices.  For flat `SU(2)`-connections on a closed surface of genus two these span all
matrices, so the coordinates separate the points of the whole moduli space and are immersive.

## Main results

* `FurtherTheory.Faithful.ProjectiveFrame.exists_twistMatrix`
* `FurtherTheory.Faithful.ProjectiveFrame.span_twistMatrix`
* `FurtherTheory.Faithful.ProjectiveFrame.proj_eq_of_smul`
* `FurtherTheory.Faithful.ProjectiveFrame.dproj_eq_zero_of_smul`
* `FurtherTheory.Faithful.isAmple_of_projectiveFrame`: ampleness.
-/

open FlatConnection Matrix QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- A matrix that maps every vector to a multiple of it is a multiple of the identity. -/
theorem exists_eq_smul_one_of_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ i j z, (A *ᵥ z) i * z j = (A *ᵥ z) j * z i) : ∃ c : ℂ, A = c • 1 := by
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := A.toLin') fun z hli => by
      rw [LinearIndependent.pair_iff] at hli
      by_cases h0 : z = 0
      · simpa [h0] using hli 1 0
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
        refine hi (hli (-(A *ᵥ z) i) (z i) (funext fun j => ?_)).2
        simp only [toLin'_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination -h i j z
  exact ⟨c, toLin'.injective (by rw [hc, map_smul, toLin'_one]; rfl)⟩

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {m : ℕ}

/-- The lifts of the twists act by matrices on sections whose linear combinations are all
holomorphic sections. -/
theorem exists_twistMatrix_of_continuous {Z : Q.Total → Fin m → ℂ} (hZ : Continuous Z)
    (hirr : Dense {p : Q.Total | Q.proj p ∈ irreducibleModuli g n d})
    (hZs : ∀ i, (fun p : IrrTotal Q => Z p.1 i) ∈ Q.verlindeFibre 1 h hh)
    (hlin : ∀ s ∈ Q.verlindeFibre 1 h hh, ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous 1 ∧
      ∀ p : IrrTotal Q, s p = MvPolynomial.eval (Z p.1) P) {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ p, Z (Ψ.toHomeomorph p) = A *ᵥ Z p := by
  have hi : ∀ i, ∃ a : Fin m → ℂ, ∀ p : IrrTotal Q, Z (Ψ.restrict p).1 i = ∑ j, a j * Z p.1 j :=
    fun i => by
      obtain ⟨P, hP, hPi⟩ := hlin _ (comp_twist_mem_verlindeFibre Ψ (hZs i))
      obtain ⟨a, ha⟩ := exists_eq_sum_of_isHomogeneous_one hP
      exact ⟨a, fun p => (hPi p).trans (ha _)⟩
  choose a ha using hi
  refine ⟨Matrix.of a, fun p => congrFun (Continuous.ext_on hirr
    (hZ.comp Ψ.toHomeomorph.continuous) (g := fun p => Matrix.of a *ᵥ Z p)
    (Continuous.matrix_mulVec continuous_const hZ) fun q hq => funext fun i => ?_) p⟩
  have := ha i ⟨q, hq⟩
  rw [Ψ.restrict_apply] at this
  exact this

namespace ProjectiveFrame

variable (F : ProjectiveFrame Q h hh m) (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]

include hm

/-- The lifts of the twists act on the coordinates by matrices. -/
theorem exists_twistMatrix {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ p, F.toFun (Ψ.toHomeomorph p) = A *ᵥ F.toFun p :=
  exists_twistMatrix_of_continuous F.continuous_toFun (F.dense_irreducible hm)
    F.mem_verlindeFibre (fun _ hs => F.exists_isHomogeneous hm hs) Ψ

/-- Matrices that agree up to factors on the coordinates of every point over the irreducible locus
agree up to one factor. -/
theorem exists_eq_smul_of_forall {A B : Matrix (Fin m) (Fin m) ℂ} (hB : IsUnit B)
    (hAB : ∀ p : IrrTotal Q, ∃ c : ℂ, A *ᵥ F.toFun p.1 = c • (B *ᵥ F.toFun p.1)) :
    ∃ c : ℂ, A = c • B := by
  obtain ⟨u, rfl⟩ := hB
  set N : Matrix (Fin m) (Fin m) ℂ := (u⁻¹).1 * A with hN
  have hNp : ∀ p : IrrTotal Q, ∃ c : ℂ, N *ᵥ F.toFun p.1 = c • F.toFun p.1 := fun p => by
    obtain ⟨c, hc⟩ := hAB p
    exact ⟨c, by
      rw [hN, ← mulVec_mulVec, hc, mulVec_smul, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  obtain ⟨l, P, hP, -, hP0⟩ := F.exists_equation
  have hcont : Continuous fun z : Fin m → ℂ => N *ᵥ z :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hz : ∀ (i j : Fin m) (z : Fin m → ℂ), (N *ᵥ z) i * z j = (N *ᵥ z) j * z i := fun i j z => by
    refine congrFun (Continuous.ext_on (dense_eval_ne_zero hP)
      (((continuous_apply i).comp hcont).mul (continuous_apply j))
      (((continuous_apply j).comp hcont).mul (continuous_apply i)) fun z hz => ?_) z
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    obtain ⟨c, hc⟩ := hNp ⟨p, (hP0 a p hz).2.1⟩
    change (N *ᵥ a • F.toFun p) i * (a • F.toFun p) j = (N *ᵥ a • F.toFun p) j * (a • F.toFun p) i
    rw [mulVec_smul, hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c, h1⟩ := exists_eq_smul_one_of_mul hz
  refine ⟨c, ?_⟩
  rw [← one_mul A, ← Units.mul_inv u, mul_assoc, ← hN, h1, mul_smul_comm, mul_one]

section GenusTwo

omit hm [Nonempty (IrrTotal Q)]

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4) [Nonempty (IrrTotal Q)]
  {Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ)}
  {A : (Fin 2 × Fin 2 → ZMod 2) → Matrix (Fin 4) (Fin 4) ℂ}
  (hA : ∀ χ p, F.toFun ((Ψ χ).toHomeomorph p) = A χ *ᵥ F.toFun p)

include hA

/-- The matrix of a twist is invertible. -/
theorem isUnit_twistMatrix (χ : Fin 2 × Fin 2 → ZMod 2) : IsUnit (A χ) := by
  refine mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (A χ).mulVecLin).2 fun z hz => ?_)
  obtain ⟨a, p, rfl⟩ := F.exists_eq_smul rfl z
  rw [mulVecLin_apply, mulVec_smul, ← hA, smul_eq_zero] at hz
  rw [hz.resolve_right (F.ne_zero _), zero_smul]

/-- **The matrices of the twists span all matrices.** -/
theorem span_twistMatrix : Submodule.span ℂ (Set.range A) = ⊤ := by
  refine span_eq_top_of_partner F.base (by simp) (fun χ => funext fun x => ?_)
    (F.isUnit_twistMatrix hA) (fun χ χ' => ?_) fun χ hχ => ?_
  · exact CharTwo.add_self_eq_zero _
  · refine F.exists_eq_smul_of_forall rfl (F.isUnit_twistMatrix hA _) fun p => ?_
    have h1 : Q.projIrr ((Ψ χ).restrict ((Ψ χ').restrict p)) =
        Q.projIrr ((Ψ (χ + χ')).restrict p) := by
      rw [projIrr_twist, projIrr_twist, projIrr_twist, twistModuli_add]
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (congrArg Subtype.val h1)
    refine ⟨c, ?_⟩
    rw [(Ψ χ).restrict_apply, (Ψ χ').restrict_apply, (Ψ (χ + χ')).restrict_apply] at hc
    rw [← mulVec_mulVec, ← hA, ← hA, ← hA, ← hc]
    exact F.toFun_smul rfl c _
  · obtain ⟨χ', hχ'⟩ := exists_partner hχ
    refine ⟨χ', fun v hv ⟨a, ha⟩ c hc => ?_⟩
    obtain ⟨b, p, rfl⟩ := F.exists_eq_smul rfl v
    have hb : b ≠ 0 := left_ne_zero_of_mul hv
    have hp : F.toFun p F.base ≠ 0 := right_ne_zero_of_mul hv
    have hfix : ∀ χ (a : ℂ), A χ *ᵥ b • F.toFun p = a • b • F.toFun p →
        QuantumModuli.IsTwist χ (Q.proj p) (Q.proj p) := fun χ a ha => by
      rw [mulVec_smul, smul_comm a b] at ha
      have h1 := (Ψ χ).rel_proj p
      rwa [F.proj_eq p _ a hp ((hA χ p).trans (smul_right_injective _ hb ha))] at h1
    exact hχ' _ (hfix χ a ha) (hfix χ' c hc)

/-- Every point has a twist where a given coordinate is not zero. -/
theorem exists_twist_ne_zero (p : Q.Total) (j : Fin 4) : ∃ χ, (A χ *ᵥ F.toFun p) j ≠ 0 := by
  by_contra! h0
  refine F.ne_zero p (funext fun i => ?_)
  have hX : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (X *ᵥ F.toFun p) j = 0 := fun X => by
    have hX : X ∈ Submodule.span ℂ (Set.range A) := F.span_twistMatrix hA ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨χ, rfl⟩ := h
      exact h0 χ
    | zero => simp
    | add _ _ _ _ h h' => rw [add_mulVec, Pi.add_apply, h, h', add_zero]
    | smul c _ _ h => rw [smul_mulVec, Pi.smul_apply, h, smul_zero]
  simpa [mulVec, dotProduct, Matrix.single_apply] using hX (Matrix.single j i 1)

/-- **The coordinates separate the points of the moduli space.** -/
theorem proj_eq_of_smul {p q : Q.Total} {a : ℂ} (hpq : F.toFun q = a • F.toFun p) :
    Q.proj q = Q.proj p := by
  obtain ⟨χ, hχ⟩ := F.exists_twist_ne_zero hA p F.base
  have h1 := F.proj_eq ((Ψ χ).toHomeomorph p) ((Ψ χ).toHomeomorph q) a (by rwa [hA])
    (by rw [hA, hA, hpq, mulVec_smul])
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 h1
  refine (Q.proj_eq_iff _ _).2 ⟨c, (Ψ χ).toHomeomorph.injective ?_⟩
  rw [(Ψ χ).map_smul c, hc]

/-- **The coordinates are immersive** over the irreducible locus. -/
theorem dproj_eq_zero_of_smul {p : IrrTotal Q} {v : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1))}
    {a : ℂ} (hv : F.differential p v = a • F.restrict p) : Q.dproj p v = 0 := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨χ, hχ⟩ := F.exists_twist_ne_zero hA p.1 F.base
  have hΨ : MDifferentiableAt (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2 + 1)) (Ψ χ).restrict p :=
    (Ψ χ).contMDiff_restrict.mdifferentiable (by simp) p
  set w : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) :=
    mfderiv (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2 + 1)) (Ψ χ).restrict p v
  have h1 : F.differential ((Ψ χ).restrict p) w = A χ *ᵥ F.differential p v := by
    have h3 := (F.contMDiff_restrict.mdifferentiable (by simp) ((Ψ χ).restrict p)).hasMFDerivAt.comp
      p hΨ.hasMFDerivAt
    have h4 := (LinearMap.toContinuousLinearMap
      ((A χ).mulVecLin.restrictScalars ℝ)).hasMFDerivAt.comp p
      (F.contMDiff_restrict.mdifferentiable (by simp) p).hasMFDerivAt
    have h5 : F.restrict ∘ (Ψ χ).restrict = LinearMap.toContinuousLinearMap
        ((A χ).mulVecLin.restrictScalars ℝ) ∘ F.restrict := funext fun q => by
      rw [Function.comp_apply, restrict, (Ψ χ).restrict_apply, hA]
      rfl
    rw [h5] at h3
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) →L[ℝ] Fin 4 → ℂ => L v)
      (hasMFDerivAt_unique h3 h4)
  have h2 : Q.dproj ((Ψ χ).restrict p) w = 0 := by
    refine F.dproj_eq_zero _ w a (by rwa [(Ψ χ).restrict_apply, hA]) fun i => ?_
    rw [← F.mfderiv_restrict_apply, (Ψ χ).restrict_apply, hA]
    refine (congrFun h1 i).trans ?_
    rw [hv, mulVec_smul]
    rfl
  rw [dproj_twist] at h2
  have hχ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, MDifferentiable (𝓡 (moduliDim 2 2)) (𝓡 (moduliDim 2 2))
      (twistModuli χ : irreducibleModuli 2 2 0 → irreducibleModuli 2 2 0) := fun χ =>
    (IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff two_pos).mdifferentiable (by simp)
  have h3 := mfderiv_comp (Q.projIrr p) (hχ χ _) (hχ χ _)
  have h4 : twistModuli χ ∘ twistModuli χ = (id : irreducibleModuli 2 2 0 → _) := funext fun m => by
    rw [Function.comp_apply, twistModuli_add, show χ + χ = 0 from
      funext fun x => CharTwo.add_self_eq_zero _, twistModuli_zero, id]
  rw [h4, mfderiv_id] at h3
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim 2 2)) => L (Q.dproj p v)) h3).trans ?_
  exact (congrArg (mfderiv (𝓡 (moduliDim 2 2)) (𝓡 (moduliDim 2 2)) (twistModuli χ)
    (twistModuli χ (Q.projIrr p))) h2).trans (map_zero _)

end GenusTwo

end ProjectiveFrame

/-- **The prequantum line bundle is ample** if the moduli space has homogeneous coordinates and the
twists have lifts. -/
theorem isAmple_of_projectiveFrame (Q : QuantumModuli 2 2 0) [Nonempty (IrrTotal Q)]
    (hF : ∀ h hh, Nonempty (ProjectiveFrame Q h hh 4))
    (hΨ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ))) :
    Q.IsAmple := fun h hh => by
  obtain ⟨F⟩ := hF h hh
  choose A hA using fun χ => F.exists_twistMatrix rfl (hΨ χ).some
  exact F.eventuallyEmbeds fun p q a => F.proj_eq_of_smul hA

end FurtherTheory.Faithful

end

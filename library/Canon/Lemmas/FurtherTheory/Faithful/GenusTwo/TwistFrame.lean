/-
Homogeneous coordinates of the moduli space in which the matrices of the twists are constant.
-/
import Canon.Lemmas.Analysis.Matrix.RowProjection
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameSection
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Lift
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveTwist

/-!
# Constant matrices of the twists

The lifts of the twists act on homogeneous coordinates of the moduli space by matrices that depend
on the point of Teichmüller space.  Near a given point a linear change of the coordinates makes
these matrices constant.

## Main results

* `FurtherTheory.Faithful.IsMovingFrame.mulVec`: linear changes of the coordinates.
* `FurtherTheory.Faithful.IsMovingFrame.exists_constant_twistMatrix`
-/

open FlatConnection Matrix QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- A matrix for which the vectors of an open set are eigenvectors is a multiple of the identity. -/
theorem exists_eq_smul_one_of_eventually {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {z₀ : Fin m → ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, ∃ c : ℂ, A *ᵥ z = c • z) : ∃ c : ℂ, A = c • 1 := by
  have hz : ∀ (i j : Fin m) (z : Fin m → ℂ), (A *ᵥ z) i * z j = (A *ᵥ z) j * z i := fun i j => by
    have ha : ∀ i : Fin m, AnalyticOnNhd ℂ (fun z : Fin m → ℂ => (A *ᵥ z) i) Set.univ := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).comp
        (LinearMap.toContinuousLinearMap A.mulVecLin)).analyticOnNhd _
    have hp : ∀ i : Fin m, AnalyticOnNhd ℂ (fun z : Fin m → ℂ => z i) Set.univ := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticOnNhd _
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq ((ha i).mul (hp j)) ((ha j).mul (hp i))
      (z₀ := z₀) ?_)
    filter_upwards [h] with z ⟨c, hc⟩
    change (A *ᵥ z) i * z j = (A *ᵥ z) j * z i
    simp only [hc, Pi.smul_apply, smul_eq_mul]
    ring
  exact exists_eq_smul_one_of_mul hz

/-- A smooth family of matrices is invertible on an open set. -/
theorem isOpen_det_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {S : Set E}
    (hS : IsOpen S) {B : E → Matrix (Fin m) (Fin m) ℂ}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun y => B y i j) S) : IsOpen (S ∩ {y | (B y).det ≠ 0}) := by
  have h1 : ContinuousOn B S :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hB i j).continuousOn
  have h2 : Continuous fun M : Matrix (Fin m) (Fin m) ℂ => M.det := continuous_id.matrix_det
  exact (h2.comp_continuousOn h1).isOpen_inter_preimage hS isOpen_ne

/-- The points over a dense set are dense. -/
theorem dense_preimage_proj {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {S : Set (SpecialUnitaryModuli g n d)} (hS : Dense S) : Dense (Q.proj ⁻¹' S) := by
  refine hS.preimage fun U hU => ?_
  rw [← Q.isQuotientMap_proj.isOpen_preimage]
  have h1 : Q.proj ⁻¹' (Q.proj '' U) = ⋃ c : Circle, (fun p => c • p) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨q, hq, h⟩ => ?_, fun ⟨c, hc⟩ => ⟨c • p, hc, ((Q.proj_eq_iff _ _).2 ⟨c, rfl⟩).symm⟩⟩
    obtain ⟨c, rfl⟩ := (Q.proj_eq_iff p q).1 h.symm
    exact ⟨c, hq⟩
  rw [h1]
  exact isOpen_iUnion fun c => hU.preimage (continuous_const_smul c)

namespace IsMovingFrame

section General

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  (hF : IsMovingFrame Q C W Z)

include hF

/-- Invertible linear changes of the coordinates. -/
theorem mulVec {W' : Set (EuclideanSpace ℝ (Fin N))} (hW' : IsOpen W') (hWW : W' ⊆ W)
    {B : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun y => B y i j) W') (hBu : ∀ y ∈ W', IsUnit (B y)) :
    IsMovingFrame Q C W' fun y p => B y *ᵥ Z y p := by
  have hinj : ∀ y ∈ W', Function.Injective (B y).mulVec := fun y hy =>
    mulVec_injective_iff_isUnit.2 (hBu y hy)
  have hc : ∀ i, ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) × Q.Total =>
      ∑ j, B x.1 i j * Z x.1 x.2 j) (W' ×ˢ Set.univ) := fun i => continuousOn_finsetSum _ fun j _ =>
    ((hB i j).continuousOn.comp continuousOn_fst fun x hx => hx.1).mul
      ((continuousOn_pi.1 hF.continuousOn_frame j).mono (Set.prod_mono_left hWW))
  refine ⟨hW', continuousOn_pi.2 hc, ?_, fun y hy i a => ?_, fun y hy p h0 => ?_, fun y hy a => ?_,
    fun y hy p p' a h => ?_, fun y hy p v a h => ?_, fun y hy k s hs => ?_⟩
  · refine contMDiffOn_pi_space.2 fun i => ?_
    change ContMDiffOn _ _ _ (fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q =>
      ∑ j, B x.1 i j * Z x.1 x.2.1 j) _
    refine contMDiffOn_finsetSum fun j _ => ?_
    exact (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun x : ℂ × ℂ => x.1 * x.2).contMDiff
      |>.comp_contMDiffOn (((hB i j).contMDiffOn.comp contMDiffOn_fst fun x hx => hx.1).prodMk_space
        ((contMDiffOn_pi_space.1 hF.contMDiffOn_frame j).mono (Set.prod_mono_left hWW)))
  · choose E hE hEf using hF.hasContinuousExtension y (hWW hy) i
    have h1 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add y
    have h2 : y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = y := by simp
    have h3 : ∀ b, HasDerivAt (fun t : ℝ => B (y + t • EuclideanSpace.single i 1) a b)
        (deriv (fun t : ℝ => B (y + t • EuclideanSpace.single i 1) a b) 0) 0 := fun b => by
      have h4 : DifferentiableAt ℝ (fun y => B y a b)
          (y + (0 : ℝ) • EuclideanSpace.single i 1) := by
        rw [h2]
        exact ((hB a b).contDiffAt (hW'.mem_nhds hy)).differentiableAt (by simp)
      exact (h4.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).differentiableAt.hasDerivAt
    refine ⟨fun p => ∑ b, (deriv (fun t : ℝ => B (y + t • EuclideanSpace.single i 1) a b) 0 *
      Z y p b + B y a b * E b p), continuous_finsetSum _ fun b _ =>
        (continuous_const.mul ((continuous_apply b).comp (hF.continuous_frame y (hWW hy)))).add
          (continuous_const.mul (hE b)), fun p => ?_⟩
    have h5 := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (h3 b).mul (hF.hasDerivAt_frame (hWW hy) i p b)
    rw [h2] at h5
    simp only [hEf]
    exact h5.deriv.symm
  · exact hF.ne_zero y (hWW hy) p (hinj y hy (by rw [h0, mulVec_zero]))
  · have h1 : (fun p : IrrTotal Q => (B y *ᵥ Z y p.1) a) =
        ∑ b, B y a b • fun p : IrrTotal Q => Z y p.1 b := funext fun p => by
      rw [Finset.sum_apply]
      rfl
    rw [h1]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hF.mem_verlindeFibre y (hWW hy) b)
  · exact hF.proj_eq y (hWW hy) p p' a (hinj y hy (by rw [mulVec_smul]; exact h))
  · refine hF.dproj_eq_zero y (hWW hy) p v a (hinj y hy ?_)
    have h1 := (LinearMap.toContinuousLinearMap
      ((B y).mulVecLin.restrictScalars ℝ)).hasMFDerivAt.comp p
        ((hF.contMDiff_frame (hWW hy)).mdifferentiable (by simp) p).hasMFDerivAt
    rw [mulVec_smul, ← h]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] Fin m → ℂ => L v)
      h1.mfderiv).symm
  · obtain ⟨P, hP, hPs⟩ := hF.exists_isHomogeneous y (hWW hy) k s hs
    have h1 : (B y)⁻¹ * B y = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hBu y hy))
    refine ⟨MvPolynomial.aeval (B y)⁻¹.toMvPolynomial P, ?_, fun p => ?_⟩
    · rw [← one_mul (k : ℕ)]
      exact hP.aeval _ fun b => toMvPolynomial_isHomogeneous _ b
    · have h2 := MvPolynomial.comp_aeval_apply (B y)⁻¹.toMvPolynomial
        (MvPolynomial.aeval (B y *ᵥ Z y p.1)) P
      simp only [MvPolynomial.aeval_eq_eval, toMvPolynomial_eval_eq_apply, mulVec_mulVec, h1,
        one_mulVec] at h2
      rw [hPs]
      exact h2.symm

/-- The coordinates of one point are smooth in the parameter. -/
theorem contDiffOn_frame (p : IrrTotal Q) (a : Fin m) : ContDiffOn ℝ ∞ (fun y => Z y p.1 a) W :=
  fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin m → ℂ) ∞ (fun y => Z y p.1) y :=
      ContMDiffAt.comp (f := fun y => (y, p)) y (hF.contMDiffAt_frame hy p)
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (contDiffAt_pi.1 h1.contDiffAt a).contDiffWithinAt

variable {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)

include hy

/-- The lifts of the twists act on the coordinates by matrices. -/
theorem exists_twistMatrix (hirr : Dense (irreducibleModuli g n d)) {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ p, Z y (Ψ.toHomeomorph p) = A *ᵥ Z y p :=
  exists_twistMatrix_of_continuous (hF.continuous_frame y hy) (dense_preimage_proj hirr)
    (hF.mem_verlindeFibre y hy) (hF.exists_isHomogeneous y hy 1) Ψ

variable (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]

include hm

/-- The coordinates of the points over the irreducible locus span everything. -/
theorem span_frame : Submodule.span ℂ (Set.range fun p : IrrTotal Q => Z y p.1) = ⊤ := by
  set V := Submodule.span ℂ (Set.range fun p : IrrTotal Q => Z y p.1)
  exact V.eq_top_of_nonempty_interior' ⟨Z y (Classical.arbitrary (IrrTotal Q)).1,
    mem_interior_iff_mem_nhds.2 (hF.eventually_frame (A := (· ∈ V)) hy hm
      (Eventually.of_forall fun p a _ => V.smul_mem a (Submodule.subset_span ⟨p, rfl⟩)))⟩

/-- A matrix for which the coordinates of all points are eigenvectors is a multiple of the
identity. -/
theorem exists_eq_smul_one {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ p : IrrTotal Q, ∃ c : ℂ, A *ᵥ Z y p.1 = c • Z y p.1) : ∃ c : ℂ, A = c • 1 :=
  exists_eq_smul_one_of_eventually (z₀ := Z y (Classical.arbitrary (IrrTotal Q)).1)
    (hF.eventually_frame hy hm (Eventually.of_forall fun p a _ =>
      (hA p).imp fun c hc => by rw [mulVec_smul, hc, smul_comm]))

/-- The matrices of the twists are invertible. -/
theorem isUnit_twistMatrix {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ p, Z y (Ψ.toHomeomorph p) = A *ᵥ Z y p) : IsUnit A := by
  have h1 : LinearMap.range A.mulVecLin = ⊤ :=
    eq_top_iff.2 ((hF.span_frame hy hm).ge.trans (Submodule.span_le.2 ?_))
  · exact mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 h1)
  rintro _ ⟨p, rfl⟩
  exact ⟨Z y (Ψ.toHomeomorph.symm p.1), by
    rw [mulVecLin_apply, ← hA, Homeomorph.apply_symm_apply]⟩

/-- The coordinates of some points are a basis. -/
theorem exists_isUnit_frame :
    ∃ p : Fin m → IrrTotal Q, IsUnit (Matrix.of fun a j => Z y (p j).1 a) := by
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    (Set.range fun p : IrrTotal Q => Z y p.1)
  have e : finrank ℂ (Submodule.span ℂ (Set.range fun p : IrrTotal Q => Z y p.1)) = m := by
    rw [hF.span_frame hy hm, finrank_top, finrank_fin_fun]
  choose p hp using hf
  refine ⟨fun j => p (Fin.cast e.symm j), linearIndependent_cols_iff_isUnit.1 ?_⟩
  have h1 : (Matrix.of fun a j => Z y (p (Fin.cast e.symm j)).1 a).col = f ∘ Fin.cast e.symm :=
    funext fun j => hp _
  rw [h1]
  exact hli.comp _ (Fin.cast_injective _)

omit hy in
/-- The matrices of the twists are smooth in the parameter. -/
theorem contDiffOn_twistMatrix {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ y ∈ W, ∀ p, Z y (Ψ.toHomeomorph p) = A y *ᵥ Z y p) (a b : Fin m) :
    ContDiffOn ℝ ∞ (fun y => A y a b) W := fun y₀ hy₀ => by
  obtain ⟨p, hp⟩ := hF.exists_isUnit_frame hy₀ hm
  let M : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ := fun y =>
    Matrix.of fun a j => Z y (p j).1 a
  have hM : ∀ a j, ContDiffOn ℝ ∞ (fun y => M y a j) W := fun a j => hF.contDiffOn_frame (p j) a
  have hW := (isOpen_det_ne_zero hF.isOpen hM).mem_nhds
    ⟨hy₀, ((isUnit_iff_isUnit_det _).1 hp).ne_zero⟩
  refine ContDiffAt.contDiffWithinAt (ContDiffOn.contDiffAt ?_ hW)
  refine (RowProjection.contDiffOn_mul
    (B := fun y => Matrix.of fun a j => Z y (Ψ.restrict (p j)).1 a) (C := fun y => (M y)⁻¹)
    (fun a j => (hF.contDiffOn_frame _ a).mono Set.inter_subset_left)
    (RowProjection.contDiffOn_inv (fun a j => (hM a j).mono Set.inter_subset_left)
      fun y hy => hy.2) a b).congr fun y hy => ?_
  have h1 : (Matrix.of fun a j => Z y (Ψ.restrict (p j)).1 a) = A y * M y := by
    ext a j
    rw [of_apply, Ψ.restrict_apply, hA y hy.1]
    rfl
  rw [h1, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy.2), Matrix.mul_one]

omit hy in
/-- The matrices of the twists multiply up to factors that do not depend on the parameter. -/
theorem exists_twistMatrix_mul_eq [NeZero n] {χ χ' : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) (Ψ' : Q.BundleLift (QuantumModuli.IsTwist χ'))
    (Ψ'' : Q.BundleLift (QuantumModuli.IsTwist (χ + χ')))
    {A A' A'' : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ y ∈ W, ∀ p, Z y (Ψ.toHomeomorph p) = A y *ᵥ Z y p)
    (hA' : ∀ y ∈ W, ∀ p, Z y (Ψ'.toHomeomorph p) = A' y *ᵥ Z y p)
    (hA'' : ∀ y ∈ W, ∀ p, Z y (Ψ''.toHomeomorph p) = A'' y *ᵥ Z y p) :
    ∃ c : ℂ, ∀ y ∈ W, A y * A' y = c • A'' y := by
  have h1 : ∀ p : IrrTotal Q, ∃ c : ℂ, ∀ y ∈ W, (A y * A' y) *ᵥ Z y p.1 = c • A'' y *ᵥ Z y p.1 :=
    fun p => by
      have h2 : Q.projIrr (Ψ.restrict (Ψ'.restrict p)) = Q.projIrr (Ψ''.restrict p) := by
        rw [projIrr_twist, projIrr_twist, projIrr_twist, twistModuli_add]
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (congrArg Subtype.val h2)
      refine ⟨c, fun y hy => ?_⟩
      have h3 := hF.frame_smul hy hc
      rwa [Ψ.restrict_apply, Ψ'.restrict_apply, Ψ''.restrict_apply, hA y hy, hA' y hy, hA'' y hy,
        mulVec_mulVec] at h3
  choose c hc using h1
  let p₀ : IrrTotal Q := Classical.arbitrary _
  refine ⟨c p₀, fun y hy => ?_⟩
  have hu : IsUnit (A'' y).det :=
    (isUnit_iff_isUnit_det _).1 (hF.isUnit_twistMatrix hy hm Ψ'' (hA'' y hy))
  have h4 : ∀ p : IrrTotal Q, ((A'' y)⁻¹ * (A y * A' y)) *ᵥ Z y p.1 = c p • Z y p.1 := fun p => by
    rw [← mulVec_mulVec, hc p y hy, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  obtain ⟨b, hb⟩ := hF.exists_eq_smul_one hy hm fun p => ⟨c p, h4 p⟩
  have h5 : b = c p₀ := by
    have h6 := h4 p₀
    rw [hb, smul_mulVec, one_mulVec] at h6
    exact smul_left_injective ℂ (hF.ne_zero y hy p₀.1) h6
  rw [← one_mul (A y * A' y), ← mul_nonsing_inv _ hu, Matrix.mul_assoc, hb, h5, Matrix.mul_smul,
    Matrix.mul_one]

end General

variable {N : ℕ} {Q : QuantumModuli 2 2 0} [Nonempty (IrrTotal Q)] {C : TeichmullerCoordinates 2 N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}

/-- **The matrices of the twists are constant** after a linear change of the coordinates. -/
theorem exists_constant_twistMatrix (hZ : IsMovingFrame Q C W Z) {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ W) : ∃ (W' : Set (EuclideanSpace ℝ (Fin N)))
      (Z' : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ), y₀ ∈ W' ∧ IsMovingFrame Q C W' Z' ∧
        ∀ (χ : Fin 2 × Fin 2 → ZMod 2) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
          ∃ A : Matrix (Fin 4) (Fin 4) ℂ, ∀ y ∈ W', ∀ p, Z' y (Ψ.toHomeomorph p) = A *ᵥ Z' y p := by
  let Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ) := fun χ =>
    (nonempty_bundleLift_isTwist_genusTwo χ).some
  choose! A hA using fun χ y (hy : y ∈ W) =>
    hZ.exists_twistMatrix hy Tip.dense_irreducibleModuli (Ψ χ)
  have hAu : ∀ χ, ∀ y ∈ W, IsUnit (A χ y) := fun χ y hy =>
    hZ.isUnit_twistMatrix hy rfl (Ψ χ) (hA χ y hy)
  -- the mean of the changes of the matrices
  let T : EuclideanSpace ℝ (Fin N) → Matrix (Fin 4) (Fin 4) ℂ := fun y =>
    ∑ χ, A χ y * (A χ y₀)⁻¹
  have hT : ∀ a j, ContDiffOn ℝ ∞ (fun y => T y a j) W := fun a j => by
    simp only [T, Matrix.sum_apply]
    exact ContDiffOn.sum fun χ _ => RowProjection.contDiffOn_mul (B := A χ)
      (C := fun _ => (A χ y₀)⁻¹) (hZ.contDiffOn_twistMatrix rfl (Ψ χ) (hA χ))
        (fun _ _ => contDiffOn_const) a j
  have hT₀ : (T y₀).det ≠ 0 := by
    have h1 : T y₀ = (Fintype.card (Fin 2 × Fin 2 → ZMod 2) : ℂ) • 1 := by
      simp only [T, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hAu _ y₀ hy₀)),
        Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rw [h1, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hTu : ∀ y ∈ W ∩ {y | (T y).det ≠ 0}, IsUnit (T y).det := fun y hy =>
    isUnit_iff_ne_zero.2 hy.2
  refine ⟨W ∩ {y | (T y).det ≠ 0}, fun y p => (T y)⁻¹ *ᵥ Z y p, ⟨hy₀, hT₀⟩,
    hZ.mulVec (isOpen_det_ne_zero hZ.isOpen hT) Set.inter_subset_left
      (RowProjection.contDiffOn_inv (fun a j => (hT a j).mono Set.inter_subset_left)
        fun y hy => hy.2)
      fun y hy => (isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ (hTu y hy)),
    fun χ' Ψ' => ?_⟩
  choose! A' hA' using fun y (hy : y ∈ W) => hZ.exists_twistMatrix hy Tip.dense_irreducibleModuli Ψ'
  choose c hc using fun χ => hZ.exists_twistMatrix_mul_eq rfl Ψ' (Ψ χ) (Ψ (χ' + χ)) hA' (hA χ)
    (hA (χ' + χ))
  refine ⟨A' y₀, fun y hy p => ?_⟩
  have key : A' y * T y = T y * A' y₀ := by
    have h1 : ∀ χ, A' y * (A χ y * (A χ y₀)⁻¹) = A (χ' + χ) y * (A (χ' + χ) y₀)⁻¹ * A' y₀ :=
      fun χ => by
        have h2 := (isUnit_iff_isUnit_det _).1 (hAu χ y₀ hy₀)
        have h3 := (isUnit_iff_isUnit_det _).1 (hAu (χ' + χ) y₀ hy₀)
        have h4 : (A (χ' + χ) y₀)⁻¹ * A' y₀ = c χ • (A χ y₀)⁻¹ := by
          rw [← Matrix.mul_one (A' y₀), ← mul_nonsing_inv _ h2, ← Matrix.mul_assoc (A' y₀),
            hc χ y₀ hy₀, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, nonsing_inv_mul _ h3,
            Matrix.one_mul]
        rw [← Matrix.mul_assoc, hc χ y hy.1, Matrix.mul_assoc (A (χ' + χ) y), h4, Matrix.smul_mul,
          Matrix.mul_smul]
    simp only [T, Matrix.mul_sum, Matrix.sum_mul, h1]
    exact Equiv.sum_comp (Equiv.addLeft χ') fun χ => A χ y * (A χ y₀)⁻¹ * A' y₀
  have h5 : A' y₀ * (T y)⁻¹ = (T y)⁻¹ * A' y := by
    rw [← Matrix.one_mul (A' y₀), ← nonsing_inv_mul _ (hTu y hy), Matrix.mul_assoc (T y)⁻¹, ← key,
      Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ (hTu y hy), Matrix.mul_one]
  beta_reduce
  rw [hA' y hy.1, mulVec_mulVec, mulVec_mulVec, h5]

end IsMovingFrame

end FurtherTheory.Faithful

end

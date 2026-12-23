import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameRotation
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Matrix.DetPosMul
import Canon.Lemmas.SingularCohomology.EvalLoop
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Loops of frames at one point

The loops that turn a plane of a frame of a connected oriented manifold once around are freely
homotopic to one another, up to their directions, and the loops of frames at one point are products
of them. So a homomorphism from the fundamental group of the frame bundle to `{1, -1}` is determined
on all these loops by its value on a single turn.

## Main results

* `Manifold.OrientedFrameBundle.apply_eq_of_rotationLoop`: all the turns have the same value.
* `Manifold.OrientedFrameBundle.apply_eq_one_of_fibre`: if it is `1`, then all the loops of frames
  at one point have the value `1`. -/

open scoped Manifold
open Module FundamentalGroup AlgebraicTopology

namespace Matrix

variable {n : ℕ}

/-- A permutation of the coordinates carries the rotations of one coordinate plane to those of
another one. -/
theorem planeRotation_mul_permMatrix (τ : Equiv.Perm (Fin n)) (i j : Fin n) (z : ℂ) :
    planeRotation i j z * τ.permMatrix ℝ = τ.permMatrix ℝ * planeRotation (τ i) (τ j) z := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  obtain ⟨b, rfl⟩ := τ.surjective b
  simp only [submatrix_apply, id, Equiv.symm_apply_apply, planeRotation_apply, τ.injective.eq_iff]

/-- Any two coordinate planes are exchanged by a matrix of positive determinant, which may turn the
rotations of the first one backwards. -/
theorem exists_detPos_conj {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ A : ↥(DetPos (Fin n)), (∀ z : ℂ, planeRotation i j z * A.1 = A.1 * planeRotation k l z) ∨
      ∀ z : ℂ, planeRotation j i z * A.1 = A.1 * planeRotation k l z := by
  have hdet : ∀ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = 1 →
      τ.permMatrix ℝ ∈ DetPos (Fin n) := fun τ hτ => by
    change 0 < (τ.permMatrix ℝ).det
    rw [det_permutation, hτ]
    simp
  obtain ⟨τ, hi, hj⟩ : ∃ τ : Equiv.Perm (Fin n), τ i = k ∧ τ j = l := by
    have h : Equiv.swap i k j ≠ k := fun h => hij ((Equiv.swap i k).injective
      ((Equiv.swap_apply_left i k).trans h.symm))
    refine ⟨(Equiv.swap i k).trans (Equiv.swap (Equiv.swap i k j) l), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.symm hkl]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · refine ⟨⟨_, hdet τ h⟩, Or.inl fun z => ?_⟩
    rw [planeRotation_mul_permMatrix, hi, hj]
  · refine ⟨⟨_, hdet (Equiv.swap k l * τ) ?_⟩, Or.inr fun z => ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap hkl, h]
      rfl
    · rw [planeRotation_mul_permMatrix, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hj,
        Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The rotations of any two coordinate planes are freely homotopic loops of matrices of positive
determinant, up to the direction of the first one. -/
theorem rotationLoop_homotopic_or {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    (rotationLoop i j hij).Homotopic (rotationLoop k l hkl) ∨
      (rotationLoop j i hij.symm).Homotopic (rotationLoop k l hkl) := by
  have : PathConnectedSpace ↥(DetPos (Fin n)) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_detPos
  obtain ⟨A, hA⟩ := exists_detPos_conj hij hkl
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : ↥(DetPos (Fin n))) A
  have h1 : ∀ (a b : Fin n) (h : a ≠ b), (∀ z : ℂ, planeRotation a b z * A.1 =
      A.1 * planeRotation k l z) → (rotationLoop a b h).Homotopic (rotationLoop k l hkl) := by
    intro a b h hA
    have h2 : (rotationLoop a b h).Homotopic (rotationLoop a b h * ContinuousMap.const _ A) :=
      ⟨{ toFun := fun x => rotationLoop a b h x.2 * γ x.1
         continuous_toFun := by fun_prop
         map_zero_left := fun z => by rw [γ.source, mul_one]
         map_one_left := fun z => by rw [γ.target]; rfl }⟩
    have h3 : (rotationLoop k l hkl).Homotopic (ContinuousMap.const _ A * rotationLoop k l hkl) :=
      ⟨{ toFun := fun x => γ x.1 * rotationLoop k l hkl x.2
         continuous_toFun := by fun_prop
         map_zero_left := fun z => by rw [γ.source, one_mul]
         map_one_left := fun z => by rw [γ.target]; rfl }⟩
    have h4 : rotationLoop a b h * ContinuousMap.const _ A =
        ContinuousMap.const _ A * rotationLoop k l hkl :=
      ContinuousMap.ext fun z => Subtype.ext (hA z)
    exact h2.trans (h4 ▸ h3.symm)
  exact hA.imp (h1 i j hij) (h1 j i hij.symm)

/-- The loop of rotations of a plane read backwards is that of the plane with its two coordinates
exchanged. -/
theorem rotationLoop_swap {i j : Fin n} (hij : i ≠ j) (z : Circle) :
    rotationLoop j i hij.symm z = rotationLoop i j hij z⁻¹ := by
  refine Subtype.ext ?_
  change planeRotation j i (z : ℂ) = planeRotation i j ((z⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj]
  ext a b
  simp only [planeRotation_apply, Complex.conj_re, Complex.conj_im]
  by_cases hi : a = i
  · subst hi
    rw [if_neg hij, if_pos rfl, if_pos rfl]
    ring
  · rw [if_neg hi, if_neg hi]
    split_ifs <;> ring

end Matrix

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {p₀ : OrientedFrameBundle o}

/-- A homomorphism to `{1, -1}` has one value on all the loops that turn a plane of a frame of a
connected manifold. -/
theorem OrientedFrameBundle.apply_eq_of_rotationLoop [ConnectedSpace M]
    (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ) {p q : OrientedFrameBundle o}
    {i j k l : Fin (finrank ℝ E)} {hij : i ≠ j} {hkl : k ≠ l}
    {g g' : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : RepresentsLoop g (rotationLoop p i j hij))
    (hg' : RepresentsLoop g' (rotationLoop q k l hkl)) : ξ g = ξ g' := by
  have h1 : ∀ (r : OrientedFrameBundle o) (a b : Fin (finrank ℝ E)) (h : a ≠ b),
      rotationLoop r a b h = (frameOfMatrix r).comp (Matrix.rotationLoop a b h) :=
    fun r a b h => ContinuousMap.ext fun z => (frameOfMatrix_rotationLoop r a b h z).symm
  have h2 : (rotationLoop q k l hkl).Homotopic (rotationLoop p k l hkl) := by
    obtain ⟨γ⟩ := joined q p
    exact ⟨{ toFun := fun z => rotateMap k l hkl (γ z.1, z.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun z => by simp
             map_one_left := fun z => by simp }⟩
  have h3 : ∀ {g : FundamentalGroup (OrientedFrameBundle o) p₀},
      RepresentsLoop g (rotationLoop p k l hkl) → ξ g = ξ g' := fun hg =>
    isConj_iff_eq.1 (ξ.map_isConj (hg.isConj (hg'.of_homotopic h2)))
  rcases Matrix.rotationLoop_homotopic_or hij hkl with h | h
  · refine h3 (hg.of_homotopic ?_)
    rw [h1, h1]
    exact (ContinuousMap.Homotopic.refl (frameOfMatrix p)).comp h
  · have h4 := h3 ((hg.inv (γ' := rotationLoop p j i hij.symm) fun z => ?_).of_homotopic ?_)
    · rw [← h4, map_inv, Int.units_inv_eq_self]
    · rw [h1, h1, ContinuousMap.comp_apply, ContinuousMap.comp_apply, Matrix.rotationLoop_swap]
    · rw [h1, h1]
      exact (ContinuousMap.Homotopic.refl (frameOfMatrix p)).comp h

/-- A homomorphism to `{1, -1}` with the value `1` on the loops that turn a plane of a frame has the
value `1` on every loop of frames at one point. -/
theorem OrientedFrameBundle.apply_eq_one_of_fibre [ConnectedSpace M]
    {ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ}
    (hξ : ∀ (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
      (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      RepresentsLoop g (rotationLoop p i j h) → ξ g = 1)
    {γ : C(Circle, OrientedFrameBundle o)} (hγ : ∀ z, proj (γ z) = proj (γ 1))
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : RepresentsLoop g γ) : ξ g = 1 := by
  obtain ⟨μ, hμ⟩ := exists_path_frameOfMatrix_eq (γ 1) (circleLoop γ) fun t => hγ _
  obtain ⟨L, hL⟩ := exists_circleMap μ
  have h1 : (frameOfMatrix (γ 1)).comp L = γ := by
    ext1 z
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [ContinuousMap.comp_apply, hL, hμ]
    rfl
  obtain ⟨r⟩ := joined (frameOfMatrix (γ 1) 1) p₀
  let ψ : FundamentalGroup ↥(Matrix.DetPos (Fin (finrank ℝ E))) 1 →* ℤˣ :=
    ξ.comp ((fundamentalGroupMulEquivOfPath r).toMonoidHom.comp
      (FundamentalGroup.map (frameOfMatrix (γ 1)) 1))
  have h2 : ∀ {m : FundamentalGroup ↥(Matrix.DetPos (Fin (finrank ℝ E))) 1}
      {l : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ E))))}, RepresentsLoop m l →
      RepresentsLoop (fundamentalGroupMulEquivOfPath r (FundamentalGroup.map
        (frameOfMatrix (γ 1)) 1 m)) ((frameOfMatrix (γ 1)).comp l) := fun h =>
    (representsLoop_mulEquivOfPath_iff r).2 (h.map _)
  have h3 : ψ = 1 := by
    refine MonoidHom.eq_of_eqOn_dense (Matrix.DetPos.closure_rotationClass _) ?_
    rintro _ ⟨q, rfl⟩
    refine hξ (γ 1) q.1.1 q.1.2 q.2 _ ?_
    have h4 : (frameOfMatrix (γ 1)).comp (Matrix.rotationLoop q.1.1 q.1.2 q.2) =
        rotationLoop (γ 1) q.1.1 q.1.2 q.2 :=
      ContinuousMap.ext fun z => frameOfMatrix_rotationLoop _ _ _ q.2 z
    rw [← h4]
    exact h2 (representsLoop_cast_circleLoop _ _)
  have h5 := h2 (representsLoop_fromPath μ L hL)
  rw [h1] at h5
  exact (hg.map_eq ξ h5).trans (DFunLike.congr_fun h3 _)

end Manifold

namespace AlgebraicTopology

/-- The value of the first cohomology class of a homomorphism on a closed curve is the value of the
homomorphism on the elements of the fundamental group that represent the curve. -/
theorem singularCohomologyB.evalLoop_circleLoop {R : Type*} [CommRing R] {X : Type*}
    [TopologicalSpace X] [PathConnectedSpace X] {A : Type*} [AddCommGroup A] [Module R A] {x₀ : X}
    (f : Additive (FundamentalGroup X x₀) →+ A) {γ : C(Circle, X)} {g : FundamentalGroup X x₀}
    (hg : RepresentsLoop g γ) :
    singularCohomologyB.evalLoop R A (circleLoop γ)
      ((singularCohomologyOneEquivHom R X A x₀).symm f) = f (Additive.ofMul g) := by
  obtain ⟨q, hq⟩ := hg
  rw [singularCohomologyB.evalLoop_equivHom_symm x₀ f _ q.symm, ← hq,
    fundamentalGroupMulEquivOfPath_symm_apply]

end AlgebraicTopology

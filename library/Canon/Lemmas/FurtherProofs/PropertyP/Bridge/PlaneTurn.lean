/-
Turning the complex line of a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# Frames turned by maps to the circle

Let `J` be the complex structure of a twisted space.  A map from the space to the circle turns the
frame in the plane of `1` and `J`.  The spin structure may change then, but the numbers do not.
Next to a surface this has the same effect as turning the frame about the plane of `1` and `J`, since
the two rotations together are multiplication by a unit quaternion on the right.

## Main definitions

* `FurtherProofs.PropertyP.normalMatrix s c`: the rotation about the plane of `1` and `s`.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_turned_plane`: the space with the turned frame.
* `FurtherProofs.PropertyP.Piece.CarriesField.turned`: the two rotations compared.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology Matrix
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The complex number `c` as a quaternion with the imaginary unit `s`. -/
def unitQuaternion (s : ℍ[ℝ]) (c : ℂ) : ℍ[ℝ] := c.re • 1 + c.im • s

/-- The rotation about the plane of `1` and `s`. -/
def normalMatrix (s : ℍ[ℝ]) (c : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  pairTurn (unitQuaternion s c) 1 * planeMatrix s (complexMatrix c)

/-- The product `d * q * d`, where `d` is a square root of `c`. -/
def squareTurn (s q : ℍ[ℝ]) (c : ℂ) : ℍ[ℝ] :=
  (2⁻¹ : ℝ) • ((1 + c.re) • q + c.im • (s * q + q * s) + (1 - c.re) • (s * q * s))

section Rotation

variable {s : ℍ[ℝ]} (hs : s * s = -1) {c : ℂ}
include hs

theorem unitQuaternion_mul (c d : ℂ) :
    unitQuaternion s (c * d) = unitQuaternion s c * unitQuaternion s d := by
  simp only [unitQuaternion, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hs,
    Complex.mul_re, Complex.mul_im]
  module

theorem norm_unitQuaternion (hc : ‖c‖ = 1) : ‖unitQuaternion s c‖ = 1 := by
  obtain ⟨h0, h⟩ := im_of_mul_self hs
  have h1 := Complex.normSq_eq_norm_sq c
  rw [hc, one_pow, Complex.normSq_apply] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [unitQuaternion, h0]
  linear_combination h1 + c.im ^ 2 * h

omit hs in
theorem exists_sq_eq (hc : ‖c‖ = 1) : ∃ d, ‖d‖ = 1 ∧ c = d * d := by
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  rw [norm_mul] at hc
  exact ⟨d, by nlinarith [norm_nonneg d], rfl⟩

omit hs in
theorem squareTurn_eq {d : ℂ} (hd : ‖d‖ = 1) (q : ℍ[ℝ]) :
    squareTurn s q (d * d) = unitQuaternion s d * q * unitQuaternion s d := by
  have h1 := Complex.normSq_eq_norm_sq d
  rw [hd, one_pow, Complex.normSq_apply] at h1
  have h2 : 1 + (d * d).re = 2 * (d.re * d.re) := by
    rw [Complex.mul_re]
    linarith
  have h3 : 1 - (d * d).re = 2 * (d.im * d.im) := by
    rw [Complex.mul_re]
    linarith
  have h4 : (d * d).im = 2 * (d.re * d.im) := by
    rw [Complex.mul_im]
    ring
  simp only [squareTurn, h2, h3, h4, unitQuaternion, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  module

theorem normalMatrix_eq {d : ℂ} (hd : ‖d‖ = 1) :
    normalMatrix s (d * d) = pairTurn (unitQuaternion s d) (unitQuaternion s d) := by
  have h1 := self_mul_star_of_norm_eq_one (norm_unitQuaternion hs hd)
  rw [normalMatrix, ← pairTurn_eq_planeMatrix hs hd, ← pairTurn_mul, one_mul,
    unitQuaternion_mul hs]
  change pairTurn (unitQuaternion s d * unitQuaternion s d * star (unitQuaternion s d))
    (unitQuaternion s d) = _
  rw [mul_assoc, h1, mul_one]

/-- The rotation of the plane, followed by a pair of unit quaternions and the rotation about the
normal plane. -/
theorem normalMatrix_mul_pairTurn_mul (hc : ‖c‖ = 1) {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) :
    normalMatrix s c * pairTurn u v * planeMatrix (star u * s * u) (complexMatrix c) =
      pairTurn u (squareTurn s (v * star u) c * u) := by
  obtain ⟨d, hd, rfl⟩ := exists_sq_eq hc
  have h1 := self_mul_star_of_norm_eq_one hu
  have h2 := star_mul_self_of_norm_eq_one hu
  have h3 : star u * s * u * (star u * s * u) = -1 := by
    simp only [mul_assoc]
    rw [← mul_assoc u (star u), h1, one_mul, ← mul_assoc s s, hs]
    simp [h2]
  have h4 : unitQuaternion (star u * s * u) d = star u * unitQuaternion s d * u := by
    simp [unitQuaternion, mul_add, add_mul, h2]
  have h5 := self_mul_star_of_norm_eq_one (norm_unitQuaternion hs hd)
  rw [← pairTurn_eq_planeMatrix h3 hd, normalMatrix_eq hs hd, squareTurn_eq hd, ← pairTurn_mul,
    ← pairTurn_mul]
  change pairTurn (unitQuaternion s d * u * star (unitQuaternion (star u * s * u) d))
    (unitQuaternion s d * v * unitQuaternion (star u * s * u) d) = _
  rw [h4]
  congr 1
  · simp only [star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc u, h1, one_mul, ← mul_assoc, h5, one_mul]
  · simp only [mul_assoc]

theorem normalMatrix_mem (hc : ‖c‖ = 1) :
    normalMatrix s c ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨d, hd, rfl⟩ := exists_sq_eq hc
  have h := norm_unitQuaternion hs hd
  rw [normalMatrix_eq hs hd]
  exact pairTurn_mem h h

/-- The matrix of the rotation. -/
theorem normalMatrix_eq_of (hc : ‖c‖ = 1) : normalMatrix s c = !![1, 0, 0, 0;
    0, c.re + (1 - c.re) * s.imI * s.imI, (1 - c.re) * s.imI * s.imJ - c.im * s.imK,
      (1 - c.re) * s.imI * s.imK + c.im * s.imJ;
    0, (1 - c.re) * s.imJ * s.imI + c.im * s.imK, c.re + (1 - c.re) * s.imJ * s.imJ,
      (1 - c.re) * s.imJ * s.imK - c.im * s.imI;
    0, (1 - c.re) * s.imK * s.imI - c.im * s.imJ, (1 - c.re) * s.imK * s.imJ + c.im * s.imI,
      c.re + (1 - c.re) * s.imK * s.imK] := by
  obtain ⟨h0, h⟩ := im_of_mul_self hs
  obtain ⟨d, hd, rfl⟩ := exists_sq_eq hc
  have h1 : d.re ^ 2 + d.im ^ 2 = 1 := by
    simpa [hd, Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq d
  rw [normalMatrix_eq hs hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTurn, unitQuaternion, leftMatrix, rightMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      h0] <;>
    first
      | ring1
      | linear_combination d.im ^ 2 * h + h1
      | linear_combination -d.im ^ 2 * h + s.imI ^ 2 * h1
      | linear_combination -d.im ^ 2 * h + s.imJ ^ 2 * h1
      | linear_combination -d.im ^ 2 * h + s.imK ^ 2 * h1
      | linear_combination s.imI * s.imJ * h1
      | linear_combination s.imJ * s.imK * h1
      | linear_combination s.imI * s.imK * h1

theorem norm_squareTurn (hc : ‖c‖ = 1) (q : ℍ[ℝ]) : ‖squareTurn s q c‖ = ‖q‖ := by
  obtain ⟨d, hd, rfl⟩ := exists_sq_eq hc
  rw [squareTurn_eq hd, norm_mul, norm_mul, norm_unitQuaternion hs hd, one_mul, mul_one]

theorem planeMatrix_mem (hc : ‖c‖ = 1) :
    planeMatrix s (complexMatrix c) ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨d, hd, rfl⟩ := exists_sq_eq hc
  have h := norm_unitQuaternion hs hd
  rw [← pairTurn_eq_planeMatrix hs hd]
  exact pairTurn_mem ((norm_star _).trans h) h

theorem quaternionTurn_planeMatrix (hc : ‖c‖ = 1) :
    quaternionTurn (planeMatrix s (complexMatrix c)) s = s := by
  obtain ⟨d, hd, rfl⟩ := exists_sq_eq hc
  have h := norm_unitQuaternion hs hd
  have h1 : s * unitQuaternion s d = unitQuaternion s d * s := by
    simp [unitQuaternion, mul_add, add_mul]
  rw [← pairTurn_eq_planeMatrix hs hd]
  refine (quaternionTurn_pairTurn ((norm_star _).trans h) h s).trans ?_
  rw [star_star]
  change star (unitQuaternion s d) * s * unitQuaternion s d = s
  rw [mul_assoc, h1, ← mul_assoc, star_mul_self_of_norm_eq_one h, one_mul]

end Rotation

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {s : M → ℍ[ℝ]} {c : M → ℂ}
  (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ c)
include hs hc

theorem contMDiff_unitQuaternion :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => unitQuaternion (s x) (c x) :=
  ((Complex.reCLM.contDiff.contMDiff.comp hc).smul contMDiff_const).add
    ((Complex.imCLM.contDiff.contMDiff.comp hc).smul hs)

theorem contMDiff_normalMatrix (i j : Fin 4) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => normalMatrix (s x) (c x) i j := fun x =>
  contMDiffAt_mul_apply (contMDiffAt_pairTurn (contMDiff_unitQuaternion hs hc x) contMDiffAt_const)
    (contMDiffAt_planeMatrix (hs x) (contMDiffAt_complexMatrix (hc x))) i j

theorem contMDiff_squareTurn {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => squareTurn (s x) (q x) (c x) := by
  have h1 := Complex.reCLM.contDiff.contMDiff.comp hc
  have h2 := Complex.imCLM.contDiff.contMDiff.comp hc
  have h3 : ∀ {a b : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ b →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => a x * b x := fun ha hb =>
    contDiff_mul.comp_contMDiff (ha.prodMk_space hb)
  exact (contDiff_const_smul (2⁻¹ : ℝ)).comp_contMDiff ((((contMDiff_const.add h1).smul hq).add
    (h2.smul ((h3 hs hq).add (h3 hq hs)))).add
      ((contMDiff_const.sub h1).smul (h3 (h3 hs hq) hs)))

end Smooth

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P P' Y Z : Piece G q} {τ : P' → P} {k : P → Y}
  {f : Y → Z} {s : P → ℍ[ℝ]} {J : Y → ℍ[ℝ]} {J' : Z → ℍ[ℝ]} {ψ : P' → ℂ}

/-- **The two rotations compared**: the frame of `P'` is that of `P` turned about the plane of `1`
and `s`, and `f` turns the frame of `Y` in the plane of `1` and `J`. -/
theorem Piece.CarriesField.turned (hks : Piece.CarriesField k s J) (hτ : Piece.IsPart τ)
    (hk : Piece.IsPart k) (hf : Piece.IsPart f) (hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs1 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ x, ‖ψ x‖ = 1) (hψG : ∀ (g : G) x, ψ (g • x) = ψ x)
    (hτe : ∀ i x, mfderiv (𝓡 4) (𝓡 4) τ x (P'.frame i x) =
      ∑ j, normalMatrix (s (τ x)) (ψ x) i j • P.frame j (τ x))
    (hfe : ∀ i x, mfderiv (𝓡 4) (𝓡 4) f (k (τ x)) (Y.frame i (k (τ x))) =
      ∑ j, planeMatrix (J (k (τ x))) (complexMatrix (ψ x)) i j • Z.frame j (f (k (τ x))))
    (hJ : ∀ x, J' (f (k (τ x))) = J (k (τ x))) :
    Piece.CarriesField (f ∘ k ∘ τ) (fun x => s (τ x)) J' := by
  obtain ⟨S, hS, hSJ⟩ := hks
  have hsτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => s (τ x) := hs.comp hτ.contMDiff
  have hR := contMDiff_normalMatrix hsτ hψ
  let R (x : P') : Matrix (Fin 4) (Fin 4) ℝ := normalMatrix (s (τ x)) (ψ x)
  have hR1 : ∀ x, R x * (R x)ᵀ = 1 ∧ (R x)ᵀ * R x = 1 ∧ (R x).det = 1 := fun x => by
    have h1 := Matrix.mem_specialOrthogonalGroup_iff.1 (normalMatrix_mem (hs1 (τ x)) (hψ1 x))
    exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).1 h1.1,
      (Matrix.mem_orthogonalGroup_iff' _ _).1 h1.1, h1.2⟩
  have hRG : ∀ (g : G) x, R (g • x) = R x := fun g x => by
    simp only [R, hτ.map_smul, hsG, hψG]
  have hmul : ∀ {a b : P' → ℍ[ℝ]}, ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ a →
      ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ b → ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => a x * b x :=
    fun ha hb => contDiff_mul.comp_contMDiff (ha.prodMk_space hb)
  have hl := S.contMDiff_left.comp hτ.contMDiff
  have hr := S.contMDiff_right.comp hτ.contMDiff
  let T : SpinTurn P' :=
    { left := fun x => S.left (τ x)
      right := fun x => squareTurn (s (τ x)) (S.right (τ x) * star (S.left (τ x))) (ψ x) *
        S.left (τ x)
      path := fun p => R p.2 * S.path (p.1, τ p.2) * (R p.2)ᵀ
      contMDiff_left := hl
      contMDiff_right := hmul (contMDiff_squareTurn hsτ hψ
        (hmul hr (conjugation.contDiff.comp_contMDiff hl))) hl
      contMDiff_path := fun i j p => by
        have h1 : ∀ i j, ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (fun p : ℝ × P' => R p.2 i j) p :=
          fun i j => (hR i j p.2).comp p contMDiffAt_snd
        exact contMDiffAt_mul_apply (contMDiffAt_mul_apply h1 fun i j =>
          ((S.contMDiff_path i j).comp (contMDiff_fst.prodMk
            (hτ.contMDiff.comp contMDiff_snd))) p) (fun i j => h1 j i) i j
      norm_left := fun x => S.norm_left _
      norm_right := fun x => by
        rw [norm_mul, norm_squareTurn (hs1 _) (hψ1 x), norm_mul, norm_star, S.norm_left,
          S.norm_right, one_mul, one_mul]
      det_ne_zero := fun p => by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, (hR1 p.2).2.2, one_mul, mul_one]
        exact S.det_ne_zero _
      left_smul := fun g x => by rw [hτ.map_smul, S.left_smul]
      right_smul := fun g x => by rw [hτ.map_smul, S.left_smul, S.right_smul, hsG, hψG]
      path_smul := fun g t x => by simp only [hRG, hτ.map_smul, S.path_smul]
      path_zero := fun x => by rw [S.path_zero, mul_one, (hR1 x).1] }
  refine ⟨T, fun i x => ?_, fun x => (hJ x).trans (hSJ _)⟩
  have h1 : T.matrix x =
      R x * (S.matrix (τ x) * planeMatrix (J (k (τ x))) (complexMatrix (ψ x))) := by
    have h2 := normalMatrix_mul_pairTurn_mul (hs1 (τ x)) (hψ1 x) (S.norm_left (τ x))
      (v := S.right (τ x))
    rw [← hSJ] at h2
    simp only [SpinTurn.matrix, T]
    rw [← h2]
    change R x * _ * (R x)ᵀ * (R x * _ * _) = _
    simp only [mul_assoc]
    rw [← mul_assoc (R x)ᵀ (R x), (hR1 x).2.1, one_mul]
  have h2 := mfderiv_comp_apply x ((hf.contMDiff _).mdifferentiableAt (by simp))
    (((hk.comp hτ).contMDiff x).mdifferentiableAt (by simp)) (P'.frame i x)
  have h3 := mfderiv_comp_apply x ((hk.contMDiff _).mdifferentiableAt (by simp))
    ((hτ.contMDiff x).mdifferentiableAt (by simp)) (P'.frame i x)
  rw [hτe, map_sum] at h3
  have h4 : ∀ j, mfderiv (𝓡 4) (𝓡 4) f (k (τ x)) (mfderiv (𝓡 4) (𝓡 4) k (τ x) (P.frame j (τ x))) =
      ∑ l, (S.matrix (τ x) * planeMatrix (J (k (τ x))) (complexMatrix (ψ x))) j l •
        Z.frame l (f (k (τ x))) := fun j => by
    rw [hS j (τ x), map_sum]
    simp only [_root_.map_smul, hfe]
    exact sum_smul_sum_smul _ _ _ _
  refine h2.trans ((congrArg _ h3).trans ?_)
  rw [h1, map_sum]
  simp only [_root_.map_smul]
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (h4 j)).trans ?_
  exact sum_smul_sum_smul _ _ _ _

/-- **The frame turned in the plane of `1` and the complex structure** by a map to the circle. -/
theorem TwistedSpace.exists_turned_plane (Y : TwistedSpace) {θ : Y → ℂ}
    (hθ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hθG : ∀ (g : Fin 2 → ℤˣ) x, θ (g • x) = θ x) (r : ℝ) :
    ∃ (Z : TwistedSpace) (f : Y.toPiece → Z.toPiece) (D : Y → Matrix (Fin 4) (Fin 4) ℝ),
      (Y.IsConnected → Z.IsConnected) ∧ Piece.IsPart f ∧ Function.Surjective f ∧
      (∀ x, D x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧ ∀ i,
        mfderiv (𝓡 4) (𝓡 4) f x (Y.toPiece.frame i x) = ∑ j, D x i j • Z.toPiece.frame j (f x)) ∧
      ∀ x, Y.time x < r → Z.complexField (f x) = Y.complexField x ∧
        D x = planeMatrix (Y.complexField x) (complexMatrix (θ x)) := by
  have hJ := Y.isComplexField
  set c : ℝ := max r 1
  have hc : 1 ≤ c := le_max_right _ _
  have hc0 : 0 ≤ c + 1 := by linarith
  -- the functions are stopped on the ends
  let e : ℂ →L[ℝ] ℍ[ℝ] := Quaternion.ofComplex.toLinearMap.toContinuousLinearMap
  let p : ℍ[ℝ] →L[ℝ] ℂ := (IsLinearMap.mk' (fun q : ℍ[ℝ] => (⟨q.re, q.imI⟩ : ℂ))
    ⟨fun _ _ => rfl, fun _ _ => Complex.ext (by simp) (by simp)⟩).toContinuousLinearMap
  have hpe : ∀ z, p (e z) = z := fun z => Complex.ext rfl rfl
  obtain ⟨w, hw, hwG, hwb, hwv, hwt⟩ := Y.isEndSystem.toIsTorusTime.exists_stopped Y.isLocalFrameOn
    hc (v := fun x => e (θ x)) (fun x _ => e.contDiff.contMDiff.comp hθ x) fun g x => by rw [hθG]
  obtain ⟨s, hs, hsG, hsb, hsv, hst⟩ := Y.isEndSystem.toIsTorusTime.exists_stopped Y.isLocalFrameOn
    hc (v := Y.complexField) (fun x _ => hJ.contMDiff x) hJ.smul
  have hw1 : ∀ x, ‖p (w x)‖ = 1 := fun x => by
    obtain ⟨y, -, hy⟩ := hwv x
    rw [hy, hpe, hθ1]
  have hs1 : ∀ x, s x * s x = -1 := fun x => by
    obtain ⟨y, -, hy⟩ := hsv x
    rw [hy, hJ.mul_self]
  have hpw : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun x => p (w x) := p.contDiff.contMDiff.comp hw
  let X₁ := Y.reframe (r := c + 1) Y.isLocalFrameOn Y.isTwist hc0 fun _ _ _ => rfl
  let D (x : Y) : Matrix (Fin 4) (Fin 4) ℝ := planeMatrix (s x) (complexMatrix (p (w x)))
  let D' (x : Y) : Matrix (Fin 4) (Fin 4) ℝ := planeMatrix (s x) (complexMatrix (conj (p (w x))))
  have hD : X₁.IsEndRotation D' := by
    refine ⟨fun i j x => contMDiffAt_planeMatrix (hs x) (contMDiffAt_complexMatrix
      (Complex.conjCLE.contDiff.contMDiff.comp hpw x)) i j, fun x => planeMatrix_mem (hs1 x)
        ((Complex.norm_conj _).trans (hw1 x)), fun g x => ?_, fun k t y ht => ?_⟩
    · exact congrArg₂ (fun s w => planeMatrix s (complexMatrix (conj (p w)))) (hsG g x) (hwG g x)
    · exact congrArg₂ (fun s w => planeMatrix s (complexMatrix (conj (p w))))
        (hst k (t + (c + 1 + 2)) (1 + (c + 1 + 2)) y (by linarith) (by linarith))
        (hwt k (t + (c + 1 + 2)) (1 + (c + 1 + 2)) y (by linarith) (by linarith))
  have hDm : ∀ x, D x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x =>
    planeMatrix_mem (hs1 x) (hw1 x)
  have hDD : ∀ x, D x * D' x = 1 := fun x => by
    rw [← planeMatrix_mul (hs1 x), ← complexMatrix_mul, Complex.mul_conj', hw1]
    simp [complexMatrix_one, planeMatrix_one]
  let Z := X₁.turned hD
  have hf : ∀ (x : Y.toPiece) i, mfderiv (𝓡 4) (𝓡 4) (id : Y.toPiece → Z.toPiece) x
      (Y.toPiece.frame i x) = ∑ j, D x i j • Z.toPiece.frame j (id x) := fun x i => by
    let v (k : Fin 4) : EuclideanSpace ℝ (Fin 4) := Y.frame k x
    have h1 : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A = 1 → v i = ∑ k, A i k • v k := by
      rintro _ rfl
      simp [Matrix.one_apply]
    exact (congrArg (fun B => B (Y.frame i x)) (mfderiv_id (M := Y))).trans
      ((h1 _ (hDD x)).trans (sum_smul_sum_smul (D x) (D' x) v i).symm)
  refine ⟨Z, (id : Y → Y), D, fun h => h, ⟨injective_id, contMDiff_id, fun _ _ => rfl,
    fun x => ⟨D x, ?_, hf x⟩⟩, surjective_id, fun x => ⟨hDm x, hf x⟩, fun x hx => ?_⟩
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hDm x)).2]
    exact one_pos
  · have hx' : Y.time x < c + 1 := hx.trans_le ((le_max_left _ _).trans (by linarith))
    have h1 : D x = planeMatrix (Y.complexField x) (complexMatrix (θ x)) := by
      simp only [D]
      rw [hsb x hx', hwb x hx', hpe]
    refine ⟨?_, h1⟩
    show quaternionTurn (D' x) (Y.complexField x) = Y.complexField x
    simp only [D']
    rw [hsb x hx']
    exact quaternionTurn_planeMatrix (hJ.mul_self x) ((Complex.norm_conj _).trans (hw1 x))

end FurtherProofs.PropertyP

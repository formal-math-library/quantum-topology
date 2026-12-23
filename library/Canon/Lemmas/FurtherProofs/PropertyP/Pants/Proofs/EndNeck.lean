/-
The necks at the ends of the product of the plane without two points and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PantsCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.StandardNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.MiddlePart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderField

/-!
# The necks at the ends

The product of the plane without two points and a closed surface has three ends.  The neck of the
surface with the labels of one end is the product of the line and the slices of this end, and its
frame at time zero is that of the end.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCopy.exists_isCylinderMap`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Function
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rotation of the circle moves the direction of the time. -/
theorem mfderiv_endDirection (l : Fin 3) (x : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (endDirection l) x (turnField x) =
      (endSense l * (2 * Real.pi * Complex.I * endDirection l x) : ℂ) := by
  have h1 := ((contMDiff_circle_coe (n := ∞) x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => conj (x : ℂ)) x _ :=
    (Complex.conjCLE.hasFDerivAt (x := (x : ℂ))).hasMFDerivAt.comp x h1
  have h3 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => conj (x : ℂ)) x (turnField x) =
      (-(2 * Real.pi * Complex.I * conj (x : ℂ)) : ℂ) := by
    rw [h2.mfderiv]
    refine (congrArg (conj : ℂ → ℂ) (mfderiv_coe_turnField x)).trans ?_
    simp [map_ofNat]
  have h4 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => -conj (x : ℂ)) x (turnField x) =
      (2 * Real.pi * Complex.I * conj (x : ℂ) : ℂ) := by
    have h5 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => -conj (x : ℂ)) x _ :=
      (Complex.conjCLE.hasFDerivAt (x := (x : ℂ))).neg.hasMFDerivAt.comp x h1
    rw [h5.mfderiv]
    refine (congrArg (fun z : ℂ => -conj z) (mfderiv_coe_turnField x)).trans ?_
    simp [map_ofNat]
  have h5 : ∀ l, (endSense l * (2 * Real.pi * Complex.I * endDirection l x) : ℂ) =
      ![2 * Real.pi * Complex.I * conj (x : ℂ), -(2 * Real.pi * Complex.I * conj (x : ℂ)),
        2 * Real.pi * Complex.I * x] l := fun l => by
    fin_cases l <;> simp [endSense, endDirection]
  rw [h5]
  fin_cases l
  exacts [h4, h3, mfderiv_coe_turnField x]

/-- The point in the plane at the time `t` on the end `l`. -/
private def endRadial (l : Fin 3) (c : ℝ) (p : ℝ × Circle) : ℂ :=
  endSense l * neckRadius (endSense l * c * p.1) * endDirection l p.2

private theorem contMDiff_endRadial (l : Fin 3) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (endRadial l c) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => endSense l * neckRadius (endSense l * c * t) :=
    contDiff_const.mul (contDiff_neckRadius.comp (contDiff_const.mul contDiff_id))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Circle =>
      (endSense l * neckRadius (endSense l * c * p.1)) • endDirection l p.2 :=
    (h1.comp_contMDiff contMDiff_fst).smul ((contMDiff_endDirection l).comp contMDiff_snd)
  exact h2.congr fun p => by rw [endRadial, Complex.real_smul, Complex.ofReal_mul]

theorem exists_mfderiv_endRadial (l : Fin 3) {c : ℝ} (hc : 0 < c) (p : ℝ × Circle) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (p.1 = 0 → a = c / 2 ∧ b = 2 * Real.pi) ∧ ∀ x y : ℝ,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (endRadial l c) p (x, y • turnField p.2) =
        ((a * x + b * y * Complex.I) * endDirection l p.2 : ℂ) := by
  set ρ := neckRadius (endSense l * c * p.1) with hρ
  set σ := Real.sigmoid (endSense l * c * p.1) with hσ
  have hσ0 : 0 < σ * (1 - σ) := mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))
  have hρ0 : 0 < ρ := Real.exp_pos _
  have h1 : HasDerivAt (fun t : ℝ => endSense l * neckRadius (endSense l * c * t))
      (c * (ρ * (2 * (σ * (1 - σ))))) p.1 := by
    have h2 : HasDerivAt neckRadius (ρ * (2 * (σ * (1 - σ)))) (endSense l * c * p.1) :=
      (((Real.hasDerivAt_sigmoid _).const_mul 2).sub_const 1).exp
    have h3 := (h2.comp p.1 ((hasDerivAt_id p.1).const_mul (endSense l * c))).const_mul (endSense l)
    refine h3.congr_deriv ?_
    linear_combination (c * (ρ * (2 * (σ * (1 - σ))))) * endSense_sq l
  refine ⟨c * (ρ * (2 * (σ * (1 - σ)))), 2 * Real.pi * ρ, by positivity, by positivity,
    fun h => ?_, fun x y => ?_⟩
  · have h4 : σ = 2⁻¹ := by rw [hσ, h, mul_zero, Real.sigmoid_zero]
    have h5 : ρ = 1 := by
      rw [hρ, neckRadius, ← hσ, h4]
      norm_num
    rw [h5, h4]
    constructor <;> ring
  · have h5 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p : ℝ × Circle =>
        ((endSense l * neckRadius (endSense l * c * p.1) : ℝ) : ℂ)) p _ :=
      (h1.ofReal_comp.hasFDerivAt.hasMFDerivAt).comp p (hasMFDerivAt_fst p)
    have h6 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p : ℝ × Circle =>
        endDirection l p.2) p _ :=
      ((contMDiff_endDirection l p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_snd p)
    have h7 : endRadial l c = (fun p : ℝ × Circle =>
        ((endSense l * neckRadius (endSense l * c * p.1) : ℝ) : ℂ)) * fun p => endDirection l p.2 :=
      funext fun p => congrArg (· * endDirection l p.2) (Complex.ofReal_mul _ _).symm
    have h8 : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (endDirection l) p.2 (y • turnField p.2) : ℂ) =
        y • (endSense l * (2 * Real.pi * Complex.I * endDirection l p.2) : ℂ) :=
      (map_smul _ _ _).trans (congrArg (fun z : ℂ => y • z) (mfderiv_endDirection l p.2))
    have h9 : ∀ z : ℂ, z = y • (endSense l * (2 * Real.pi * Complex.I * endDirection l p.2) : ℂ) →
        ((endSense l * ρ : ℝ) : ℂ) * z + endDirection l p.2 *
          (x • ((c * (ρ * (2 * (σ * (1 - σ)))) : ℝ) : ℂ)) =
        (((c * (ρ * (2 * (σ * (1 - σ)))) : ℝ) * x + (2 * Real.pi * ρ : ℝ) * y * Complex.I) *
          endDirection l p.2 : ℂ) := fun z hz => by
      have h10 : (endSense l : ℂ) ^ 2 = 1 := by exact_mod_cast endSense_sq l
      rw [hz, Complex.real_smul, Complex.real_smul]
      push_cast
      linear_combination (ρ * y * 2 * Real.pi * Complex.I * endDirection l p.2) * h10
    rw [h7, (h5.mul h6).mfderiv]
    exact h9 _ h8

/-- The rotations in the plane of the first vector and the normal. -/
theorem normalRotation_eq_planeMatrix {R : Type*} {n : Fin 3 → R → ℝ} (D : ℂ) (r : R) :
    normalRotation D (fun i => n i r) = planeMatrix (normalField n r) (complexMatrix D) := by
  ext i j
  have h : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, planeMatrix (normalField n r) B i j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + ((planeBasis (normalField n r) i 0 * (B 0 0 - 1) +
        planeBasis (normalField n r) i 1 * B 1 0) * planeBasis (normalField n r) j 0 +
        (planeBasis (normalField n r) i 0 * B 0 1 + planeBasis (normalField n r) i 1 *
          (B 1 1 - 1)) * planeBasis (normalField n r) j 1) := fun B => by
    simp [planeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  fin_cases i <;> fin_cases j <;>
    simp [normalRotation, planeBasis, complexMatrix, normalField, -mul_eq_mul_right_iff] <;> ring

theorem injective_endDirection (l : Fin 3) : Injective (endDirection l) := fun x y h => by
  fin_cases l
  exacts [Circle.ext ((starRingEnd ℂ).injective (neg_injective h)),
    Circle.ext ((starRingEnd ℂ).injective h), Circle.ext h]

theorem exists_endDirection_eq (l : Fin 3) {w : ℂ} (hw : ‖w‖ = 1) : ∃ x, endDirection l x = w := by
  have hw' : ‖conj w‖ = 1 := (RCLike.norm_conj w).trans hw
  fin_cases l
  · exact ⟨⟨-conj w, mem_sphere_zero_iff_norm.2 ((norm_neg _).trans hw')⟩, by simp [endDirection]⟩
  · exact ⟨⟨conj w, mem_sphere_zero_iff_norm.2 hw'⟩, by simp [endDirection]⟩
  · exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩

theorem planeMatrix_segment (s : ℍ[ℝ]) (B C : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (1 - t) • planeMatrix s B + t • planeMatrix s C = planeMatrix s ((1 - t) • B + t • C) := by
  have h : (1 - t) • B + t • C - 1 = (1 - t) • (B - 1) + t • (C - 1) := by module
  rw [planeMatrix, planeMatrix, planeMatrix, h, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

theorem norm_endDirection_eq_one (l : Fin 3) (x : Circle) : ‖endDirection l x‖ = 1 := by
  have h := norm_I_mul_endDirection l x
  rwa [norm_mul, Complex.norm_I, one_mul] at h

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {α β : Fin 2 → C(R, Circle)}
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {K : SurfaceNeck} {d : R → K}

/-- The coordinates of the neck at the end `l`. -/
private def endNeck (l : Fin 3) (c : ℝ) (d : R → K) (p : ℝ × CircleProduct R) : ℂ × K :=
  (endRadial l c (p.1, p.2.1), d p.2.2)

/-- The square roots on the neck in terms of those on the slices. -/
theorem SurfaceNeck.IsCopy.exists_endRoots {l : Fin 3} (h : K.IsCopy (endLabels α l) n u d)
    (c : ℝ) : ∃ (A : Fin 2 → ℂ × K → ℂ) (hA : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) A K.region)
      (r : Fin 2 → ℝ × CircleProduct R → ℂ)
      (m : hA.piece finrank_neck K.isLocalFrameOn → K.piece.relabel (endRelabel l)),
      (∀ i, Continuous (r i)) ∧
      (∀ i p, A i (endNeck l c d p) = r i p ^ 2 * (circleProductRoots α l).toFun i p.2) ∧
      Piece.IsEmbedding m ∧ Surjective m ∧
      ∀ x, K.base (m x) = hA.base finrank_neck K.isLocalFrameOn x := by
  have hρ : Continuous fun p : ℝ × CircleProduct R =>
      ((√(neckRadius (endSense l * c * p.1)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (contDiff_neckRadius.continuous.comp (continuous_const.mul continuous_fst)))
  have hρ2 : ∀ t, ((√(neckRadius t) : ℝ) : ℂ) ^ 2 = neckRadius t := fun t => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (show 0 ≤ neckRadius t from (Real.exp_pos _).le)]
  have h0 : ∀ p, K.label 0 (endNeck l c d p) = endLabels α l 1 p.2.2 *
      (endSense l * neckRadius (endSense l * c * p.1) * endDirection l p.2.1) := fun p =>
    congrArg (· * endRadial l c (p.1, p.2.1)) (h.left_eq p.2.2)
  have h1 : ∀ p, K.label 1 (endNeck l c d p) = endLabels α l 0 p.2.2 := fun p => h.right_eq p.2.2
  fin_cases l
  · obtain ⟨m, hm, hms, hmb⟩ := K.isLabelling.exists_relabel K.isLabelling finrank_neck
      K.isLocalFrameOn (endRelabel 0) continuous_id (fun _ => rfl) fun _ _ => rfl
    refine ⟨K.label, K.isLabelling, ![_, fun _ => 1], m,
      Fin.forall_fin_two.2 ⟨hρ, continuous_const⟩,
      Fin.forall_fin_two.2 ⟨fun p => (h0 p).trans ?_, fun p => (h1 p).trans ?_⟩, hm, hms, hmb⟩
    · show _ = (√(neckRadius (endSense 0 * c * p.1)) : ℂ) ^ 2 *
        (p.2.1 ^ (-1 : ℤ) * α 0 p.2.2 : Circle)
      rw [hρ2]
      simp [endLabels, endSense, endDirection, ← Circle.coe_inv_eq_conj]
      ring
    · show _ = (1 : ℂ) ^ 2 * (p.2.1 ^ (0 : ℤ) * α 1 p.2.2 : Circle)
      simp [endLabels]
  · have hA : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) (fun i => K.label (Equiv.swap 0 1 i)) K.region :=
      ⟨fun i => K.isLabelling.contMDiffOn _, fun i => K.isLabelling.ne_zero _⟩
    obtain ⟨m, hm, hms, hmb⟩ := hA.exists_swap K.isLabelling finrank_neck K.isLocalFrameOn
      fun i => by rw [Equiv.swap_apply_self]
    refine ⟨_, hA, ![fun _ => 1, fun p => Complex.I * _], m,
      Fin.forall_fin_two.2 ⟨continuous_const, continuous_const.mul hρ⟩,
      Fin.forall_fin_two.2 ⟨fun p => (h1 p).trans ?_, fun p => (h0 p).trans ?_⟩, hm, hms, hmb⟩
    · show _ = (1 : ℂ) ^ 2 * (p.2.1 ^ (0 : ℤ) * α 0 p.2.2 : Circle)
      simp [endLabels]
    · show _ = (Complex.I * (√(neckRadius (endSense 1 * c * p.1)) : ℂ)) ^ 2 *
        (p.2.1 ^ (-1 : ℤ) * α 1 p.2.2 : Circle)
      rw [mul_pow, hρ2]
      simp [endLabels, endSense, endDirection, ← Circle.coe_inv_eq_conj]
      ring
  · have hA : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) ![fun p => K.label 0 p * K.label 1 p, K.label 0]
        K.region :=
      ⟨Fin.forall_fin_two.2 ⟨contMDiffOn_complex_mul (K.isLabelling.contMDiffOn 0)
        (K.isLabelling.contMDiffOn 1), K.isLabelling.contMDiffOn 0⟩,
        Fin.forall_fin_two.2 ⟨fun p hp => mul_ne_zero (K.isLabelling.ne_zero 0 p hp)
          (K.isLabelling.ne_zero 1 p hp), K.isLabelling.ne_zero 0⟩⟩
    let s (p : hA.rootData.Cover) : K.isLabelling.rootData.Cover :=
      ⟨(p.1.1, ![hA.rootData.root 1 p, hA.rootData.root 0 p / hA.rootData.root 1 p]),
        Fin.forall_fin_two.2 ⟨RootData.root_sq 1 p, by
          refine (div_pow _ _ 2).trans ?_
          rw [RootData.root_sq, RootData.root_sq]
          exact mul_div_cancel_left₀ _ (K.isLabelling.ne_zero 0 _ p.1.1.2)⟩⟩
    have hsg : ∀ (g h : ℤˣ) (a b : ℂ), (g : ℤ) * a / ((h : ℤ) * b) =
        ((g * h ^ 1 : ℤˣ) : ℤ) * (a / b) := fun g h a b => by
      rcases Int.units_eq_one_or h with rfl | rfl <;> simp [mul_div_assoc, div_neg]
    have hs : Continuous s := RootData.isClosedEmbedding_val.isInducing.continuous_iff.2
      (RootData.continuous_proj.prodMk (continuous_pi (Fin.forall_fin_two.2
        ⟨RootData.continuous_root 1, (RootData.continuous_root 0).div (RootData.continuous_root 1)
          fun p => RootData.root_ne_zero _ _⟩)))
    obtain ⟨m, hm, hms, hmb⟩ := hA.exists_relabel K.isLabelling finrank_neck
      K.isLocalFrameOn (endRelabel 2) hs (fun _ => rfl) fun g p =>
        RootData.Cover.ext rfl (Fin.forall_fin_two.2 ⟨rfl, hsg _ _ _ _⟩)
    refine ⟨_, hA, ![fun p => (√(neckRadius (endSense 2 * c * p.1)) : ℝ) * α 1 p.2.2, _], m,
      Fin.forall_fin_two.2 ⟨hρ.mul (continuous_subtype_val.comp ((α 1).continuous.comp
        (continuous_snd.comp continuous_snd))), hρ⟩,
      Fin.forall_fin_two.2 ⟨fun p => (congrArg₂ (· * ·) (h0 p) (h1 p)).trans ?_,
        fun p => (h0 p).trans ?_⟩, hm, hms, hmb⟩
    · show _ = ((√(neckRadius (endSense 2 * c * p.1)) : ℂ) * α 1 p.2.2) ^ 2 *
        (p.2.1 ^ (1 : ℤ) * α 0 p.2.2 : Circle)
      rw [mul_pow, hρ2]
      simp [endLabels, endSense, endDirection]
      ring
    · show _ = (√(neckRadius (endSense 2 * c * p.1)) : ℂ) ^ 2 *
        (p.2.1 ^ (1 : ℤ) * α 1 p.2.2 : Circle)
      rw [hρ2]
      simp [endLabels, endSense, endDirection]
      ring

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

theorem SurfaceNeck.IsCopy.exists_mfderiv_endNeck (h : K.IsCopy α n u d) (l : Fin 3) {c : ℝ}
    (hc : 0 < c) (p : ℝ × CircleProduct R) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (p.1 = 0 → a = c / 2 ∧ b = 2 * Real.pi) ∧ ∀ i,
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (endNeck l c d) p
          (cylinderFrame (circleProductFrame n u) i p) =
        ∑ j, planeMatrix (normalField n p.2.2) (Matrix.diagonal ![a, b] *
          complexMatrix (endDirection l p.2.1)) i j •
            stableFrame planeFrame K.normal K.tangent j (endNeck l c d p) := by
  obtain ⟨a, b, ha, hb, hab, hD⟩ := exists_mfderiv_endRadial l hc (p.1, p.2.1)
  refine ⟨a, b, ha, hb, hab, fun i => ?_⟩
  set D := endDirection l p.2.1
  -- the map on the product with the circle
  let G : ℝ × Circle × R → ℂ × K := fun p => (endRadial l c (p.1, p.2.1), d p.2.2)
  have h1 := mfderiv_prodMap_cylinderFrame (I := 𝓡 3) (J := (𝓡 1).prod 𝓘(ℝ, ℂ))
    (f := circleProductFrame n u) (f' := circleSliceFrame n u) (p := p) (g := id)
    (φ := CircleProduct.toProd R) (hasDerivAt_id p.1)
    ((CircleProduct.toProd R).contMDiff.mdifferentiableAt (by simp))
    (fun i => mfderiv_mpullback (CircleProduct.toProd R).isLocalDiffeomorph _ _) i
  let q : ℝ × Circle × R := p
  have hGd : HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod (𝓡 2)) G q _ :=
    (((contMDiff_endRadial l c (q.1, q.2.1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hasMFDerivAt_fst q).prodMk ((hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q)))).prodMk
        (((h.isLocalDiffeomorph.contMDiff q.2.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
          ((hasMFDerivAt_snd q.2).comp q (hasMFDerivAt_snd q)))
  have hG : ∀ (x y : ℝ) (w : ℂ), (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
      (𝓘(ℝ, ℂ).prod (𝓡 2)) G q ((x, (y • turnField q.2.1, w)) :
        ℝ × EuclideanSpace ℝ (Fin 1) × ℂ) : ℂ × EuclideanSpace ℝ (Fin 2)) =
      (((a * x + b * y * Complex.I) * D : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d q.2.2 w) :=
    fun x y w => by
      rw [hGd.mfderiv]
      exact Prod.ext (hD x y) rfl
  have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (g := G)
    (f := Prod.map id (CircleProduct.toProd R)) p hGd.mdifferentiableAt
    ((contMDiff_id.prodMap (CircleProduct.toProd R).contMDiff).mdifferentiableAt (n := ∞) (by simp))
    (cylinderFrame (circleProductFrame n u) i p)
  rw [h1] at h2
  -- the linear map of the plane
  let L : ℂ →L[ℝ] ℂ :=
    (a • Complex.reCLM).smulRight D + (b • Complex.imCLM).smulRight (Complex.I * D)
  have hL : planeDeriv L 0 = Matrix.diagonal ![a, b] * complexMatrix D := by
    rw [planeDeriv, L.fderiv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, complexMatrix]
  have h5 := (K.isStableFrame.isPlaneAt (γ := L) (w := 0) L.contDiff.contDiffAt
    (d p.2.2)).mfderiv_eq i
  have h6 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (fun p : ℂ × K => (L p.1, p.2)) ((0 : ℂ), d p.2.2) _ :=
    (L.hasFDerivAt.hasMFDerivAt.comp ((0 : ℂ), d p.2.2)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) ((0 : ℂ), d p.2.2))).prodMk
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) ((0 : ℂ), d p.2.2))
  rw [h6.mfderiv, hL, h.normalField_eq] at h5
  refine h2.trans (Eq.trans ?_ h5)
  refine Fin.cases ?_ (fun k => ?_) i
  · refine (Eq.trans ?_ (hG 1 0 0)).trans
      (Prod.ext ?_ (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d p.2.2)))
    · exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod (𝓡 2)) G q)
        (Prod.ext rfl (Prod.ext (zero_smul ℝ _).symm rfl))
    · show ((a * (1 : ℝ) + b * (0 : ℝ) * Complex.I) * D : ℂ) = L 1
      simp [L]
  · refine (hG 0 (n k p.2.2) (u k p.2.2)).trans (Prod.ext ?_ (h.mfderiv_eq k p.2.2))
    show ((a * (0 : ℝ) + b * (n k p.2.2 : ℝ) * Complex.I) * D : ℂ) =
      L (K.normal k (d p.2.2) • Complex.I)
    rw [h.normal_eq]
    simp [L]
    ring

private theorem SurfaceNeck.IsCopy.contMDiff_endNeck (h : K.IsCopy β n u d) (l : Fin 3) (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (endNeck l c d) := by
  have h1 : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (CircleProduct.toProd R) :=
    (CircleProduct.toProd R).contMDiff
  exact ((contMDiff_endRadial l c).comp (contMDiff_fst.prodMk
    (contMDiff_fst.comp (h1.comp contMDiff_snd)))).prodMk
      (h.isLocalDiffeomorph.contMDiff.comp (contMDiff_snd.comp (h1.comp contMDiff_snd)))

/-- **The neck at the end `l`** is the product of the line and the slices of this end, with the
frame and the complex structure of the slices. -/
theorem SurfaceNeck.IsCopy.exists_isCylinderMap {l : Fin 3} (h : K.IsCopy (endLabels α l) n u d)
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    ∃ (Φ : ℝ × (circleProductRoots α l).Cover → K.piece.relabel (endRelabel l)) (c : ℝ), 0 < c ∧
      IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ ∧ Surjective Φ ∧
      (∀ p : ℝ × (circleProductRoots α l).Cover, K.base (Φ p) =
        (endSense l * neckRadius (endSense l * c * p.1) *
          endDirection l ((circleProductRoots α l).proj p.2).1,
        d ((circleProductRoots α l).proj p.2).2)) ∧
      ∀ ⦃P : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : P → ℝ⦄
        ⦃k : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) P⦄,
        IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
          P.frame univ τ (circleRotation α l n) k → Piece.IsPart (fun x => Φ (k.symm x)) ∧
            Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => circleNormal α l n (k.symm x).2)
              fun x => normalField K.normal (K.base x).2 := by
  obtain ⟨A, hA, r, m, hrc, hr, hm, hms, hmb⟩ := h.exists_endRoots (4 * Real.pi)
  have hc : 0 < 4 * Real.pi := by positivity
  set c := 4 * Real.pi with hc4
  let g : ℝ × CircleProduct R → ℂ × K := endNeck l c d
  choose a b ha hb hab hgD using h.exists_mfderiv_endNeck l hc
  have hdet : ∀ p, 0 < (planeMatrix (normalField n p.2.2) (Matrix.diagonal ![a p, b p] *
      complexMatrix (endDirection l p.2.1))).det := fun p => by
    rw [det_planeMatrix (hn.normalField_mul_self _), Matrix.det_mul, Matrix.det_diagonal,
      det_complexMatrix, norm_endDirection_eq_one, one_pow, Fin.prod_univ_two, mul_one]
    exact mul_pos (ha p) (hb p)
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g := fun p => by
    have h1 := isLocalFrameOn_cylinderFrame (isLocalFrameOn_circleProductFrame hn)
    have h2 := isLocalFrameOn_matrix_smul K.isLocalFrameOn (hdet p).ne'.isUnit
    exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall (h.contMDiff_endNeck l c)) (RootData.bijective_of_apply_eq
        (h1.generating (mem_univ p)) (h2.linearIndependent (mem_univ (g p)))
          (h2.generating (mem_univ (g p)))
            (L := (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p).toLinearMap) (hgD p))
  have hg0 : ∀ t, ‖(endSense l * neckRadius t : ℂ)‖ = neckRadius t := fun t => by
    have h1 : |endSense l| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, endSense_sq, one_pow]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ neckRadius t from (Real.exp_pos _).le)]
  have hg1 : ∀ p, ‖(g p).1‖ = neckRadius (endSense l * c * p.1) := fun p => by
    refine (norm_mul _ _).trans ?_
    rw [norm_endDirection_eq_one, mul_one, hg0]
  have hs : endSense l ≠ 0 := fun h => by simpa [h] using endSense_sq l
  have hgi : Injective g := fun p p' hp => by
    have h1 : p.1 = p'.1 := mul_left_cancel₀ (mul_ne_zero hs hc.ne')
      (injective_neckRadius (by rw [← hg1, hp, hg1]))
    have h2 : p.2.2 = p'.2.2 := h.bijective.1 (congrArg Prod.snd hp)
    have h3 : endRadial l c (p.1, p.2.1) = endRadial l c (p'.1, p'.2.1) := congrArg Prod.fst hp
    rw [h1] at h3
    exact Prod.ext h1 (Prod.ext (injective_endDirection l (mul_left_cancel₀ (mul_ne_zero
      (Complex.ofReal_ne_zero.2 hs) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')) h3)) h2)
  have hgU : range g = K.region := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ?_) ?_
    · show _ < ‖(g p).1‖ ∧ ‖(g p).1‖ < _
      rw [hg1]
      exact neckRadius_mem _
    · rintro ⟨z, s⟩ hz
      obtain ⟨x, rfl⟩ := h.bijective.2 s
      obtain ⟨t, ht⟩ := exists_neckRadius_eq hz.1 hz.2
      have h1 : (endSense l * neckRadius t : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hs)
        (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
      obtain ⟨y, hy⟩ := exists_endDirection_eq l (w := z / (endSense l * neckRadius t)) (by
        rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1), hg0, ht])
      refine ⟨(t / (endSense l * c), y, x), Prod.ext ?_ rfl⟩
      show endSense l * neckRadius (endSense l * c * (t / (endSense l * c))) * endDirection l y = z
      rw [mul_div_cancel₀ _ (mul_ne_zero hs hc.ne'), hy, mul_div_cancel₀ _ h1]
  obtain ⟨Φ, hΦ, hΦs, hΦb, hΦe⟩ := IsLabelling.exists_isCylinderMap (hA := hA)
    (hE := finrank_neck) (he := K.isLocalFrameOn) hg hgi hgU hrc hr
  have hΨ := hm.isPart.isCylinderMap_comp hΦ isOpen_univ
  have hΨb : ∀ p : ℝ × (circleProductRoots α l).Cover, K.base (m (Φ p)) =
      g (p.1, (circleProductRoots α l).proj p.2) := fun p => (hmb _).trans (hΦb p)
  have hΨe : ∀ (p : ℝ × (circleProductRoots α l).Cover) i,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (m ∘ Φ) p
        (cylinderFrame ((circleProductRoots α l).liftFrame (circleProductFrame n u)) i p) =
      ∑ j, planeMatrix (normalField n ((circleProductRoots α l).proj p.2).2)
        (Matrix.diagonal ![a (p.1, (circleProductRoots α l).proj p.2),
          b (p.1, (circleProductRoots α l).proj p.2)] *
            complexMatrix (endDirection l ((circleProductRoots α l).proj p.2).1)) i j •
              (K.piece.relabel (endRelabel l)).frame j (m (Φ p)) := fun p i => by
    refine (mfderiv_comp_apply p ((hm.contMDiff _).mdifferentiableAt (by simp))
      ((hΦ.contMDiffAt isOpen_univ (p := p) trivial).mdifferentiableAt (by simp)) _).trans ?_
    rw [hΦe (hgD (p.1, (circleProductRoots α l).proj p.2)), map_sum]
    simp only [map_smul, hm.mfderiv_frame]
  have hu : Piece.IsField (X := K.piece.relabel (endRelabel l))
      fun x => normalField K.normal (K.base x).2 :=
    ⟨K.isStableFrame.contMDiff_normalField.comp (contMDiff_snd.comp contMDiff_base),
      fun x => K.isStableFrame.normal_mul_self _, fun g x => congrArg
        (fun p : ℂ × K => normalField K.normal p.2) (base_smul (endRelabel l g) x)⟩
  refine ⟨m ∘ Φ, c, hc, hΨ, hms.comp hΦs, hΨb, fun P τ k hk => ?_⟩
  have hpos (p : ℝ × (circleProductRoots α l).Cover) : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
      ∀ i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (m ∘ Φ) p
        (cylinderFrame ((circleProductRoots α l).liftFrame (circleProductFrame n u)) i p) =
          ∑ j, A i j • (K.piece.relabel (endRelabel l)).frame j ((m ∘ Φ) p) :=
    ⟨_, hdet (p.1, (circleProductRoots α l).proj p.2), hΨe p⟩
  have h1 := hΨ.carriesField_comp_symm hk hpos (fun y => ⟨_, fun t ht => ?_, hΨe (0, y)⟩) hu
  · refine ⟨hΨ.isPart_comp_symm hk hpos, ?_⟩
    have h2 : (fun x => circleNormal α l n (k.symm x).2) =
        fun x => normalField K.normal (K.base (m (Φ (0, (k.symm x).2)))).2 := funext fun x => by
      rw [hΨb]
      exact (h.normalField_eq _).symm
    rw [h2]
    exact h1
  · obtain ⟨h2, h3⟩ := hab (0, (circleProductRoots α l).proj y) rfl
    set r := ((circleProductRoots α l).proj y).2
    set D := endDirection l ((circleProductRoots α l).proj y).1
    have h4 : circleRotation α l n y = planeMatrix (normalField n r) (complexMatrix D) :=
      normalRotation_eq_planeMatrix D r
    have h5 : Matrix.diagonal ![a (0, (circleProductRoots α l).proj y),
        b (0, (circleProductRoots α l).proj y)] =
          (2 * Real.pi) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [h2, h3, hc4]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      ring
    rw [h4, h5, Matrix.smul_mul, one_mul, planeMatrix_segment,
      det_planeMatrix (hn.normalField_mul_self _), smul_smul, ← add_smul, Matrix.det_smul,
      det_complexMatrix, norm_endDirection_eq_one, one_pow, mul_one]
    have h6 := mul_nonneg ht.1 (show 0 ≤ 2 * Real.pi - 1 by linarith [Real.pi_gt_three])
    exact pow_ne_zero _ (by linarith)

end FurtherProofs.PropertyP

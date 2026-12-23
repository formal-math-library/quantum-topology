/-
Strips of tori on product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Basic

/-!
# Strips of tori on product ends

A part of a three-manifold is the product of a line and a torus if it has coordinates in which two
elements of the group of a covering are the unit translations in two directions.  On an end which is
the product of a half line and the three-manifold this gives a strip of tori.

## Main definitions

* `FurtherProofs.PropertyP.TorusColumn J N G`: columns of tori.
* `FurtherProofs.PropertyP.TorusColumn.strip`: the strips.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module
open InstantonFloer (cylinderFrame cylinderFrame_zero cylinderFrame_succ)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {G : Type*} [Group G] [MulAction G N]

variable (J N G) in
/-- Coordinates on a part of a three-manifold, in which two elements of the group of the covering
are the unit translations in the last two directions. -/
structure TorusColumn where
  /-- The coordinates. -/
  coord : (Fin 3 → ℝ) → N
  /-- The translation in the second direction. -/
  first : G
  /-- The translation in the third direction. -/
  second : G
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) J ∞ coord
  coord_add_first (x : Fin 3 → ℝ) : coord (x + Pi.single 1 1) = first • coord x
  coord_add_second (x : Fin 3 → ℝ) : coord (x + Pi.single 2 1) = second • coord x
  exists_eq_pow (g : G) : ∃ m n : ℕ, g = first ^ m * second ^ n
  exists_eq_add {x y : Fin 3 → ℝ} : coord y = coord x →
    ∃ m n : ℤ, y = x + Pi.single 1 (m : ℝ) + Pi.single 2 (n : ℝ)

namespace TorusColumn

variable [IsManifold J ∞ N] (Ψ : TorusColumn J N G) {f : Fin 3 → (y : N) → TangentSpace J y}
  (hf : IsLocalFrameOn J E' ∞ f univ)

/-- The coordinate fields in the frame. -/
def sliceMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i k =>
  hf.coeff k (Ψ.coord x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord x (Pi.single i 1))

theorem mfderiv_coord (x : Fin 3 → ℝ) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord x (Pi.single i 1) =
      ∑ k, Ψ.sliceMatrix hf x i k • f k (Ψ.coord x) :=
  hf.coeff_sum_eq (fun _ => (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord x (Pi.single i 1) : E'))
    (mem_univ _)

theorem contDiff_sliceMatrix [FiniteDimensional ℝ E'] [BoundarylessManifold J N] (i k : Fin 3) :
    ContDiff ℝ ∞ fun x => Ψ.sliceMatrix hf x i k := by
  have h1 : ContDiff ℝ ∞ (formPullback hf Ψ.coord fun l _ => if l = k then (1 : ℍ[ℝ]) else 0) :=
    contDiffOn_univ.1 (contDiffOn_formPullback isOpen_univ
      Ψ.isLocalDiffeomorph.contMDiff.contMDiffOn fun _ => contMDiff_const)
  have h2 : ContDiff ℝ ∞ fun x => realPart (formPullback hf Ψ.coord
      (fun l _ => if l = k then (1 : ℍ[ℝ]) else 0) x (Pi.single i 1)) :=
    realPart.contDiff.comp (h1.clm_apply contDiff_const)
  convert h2 using 2 with x
  rw [formPullback_apply]
  simp [sliceMatrix]

theorem det_sliceMatrix_ne_zero (x : Fin 3 → ℝ) : (Ψ.sliceMatrix hf x).det ≠ 0 := fun h => by
  obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine hv (((Ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective ?_)
  have h1 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord x v = 0 := by
    refine (hf.coeff_sum_eq (fun _ => (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord x v : E'))
      (mem_univ (Ψ.coord x))).trans (Finset.sum_eq_zero fun k _ => ?_)
    exact (congrArg (· • f k (Ψ.coord x)) ((coeff_apply_eq_sum hf (Ψ.mfderiv_coord hf x) v k).trans
      (congrFun h0 k))).trans (zero_smul _ _)
  exact h1.trans (map_zero _).symm

/-- The coordinate fields of the product with a line in its frame. -/
def productMatrix (x : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Pi.single 0 1) fun i => Fin.cons 0 (Ψ.sliceMatrix hf x i))

theorem contDiff_productMatrix [FiniteDimensional ℝ E'] [BoundarylessManifold J N] (i k : Fin 4) :
    ContDiff ℝ ∞ fun x => Ψ.productMatrix hf x i k := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact contDiff_const
  · refine Fin.cases ?_ (fun k => ?_) k
    · exact contDiff_const
    · exact Ψ.contDiff_sliceMatrix hf i k

theorem det_productMatrix (x : Fin 3 → ℝ) :
    (Ψ.productMatrix hf x).det = (Ψ.sliceMatrix hf x).det := by
  have h : (Ψ.productMatrix hf x).submatrix Fin.succ Fin.succ = Ψ.sliceMatrix hf x := rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_,
    Fin.succAbove_zero, h]
  · simp [productMatrix]
  · simp [productMatrix]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The coordinates of the product with a line. -/
def productCoord (p : Fin 4 → ℝ) : ℝ × N :=
  (p 0, Ψ.coord fun k => p k.succ)

omit [IsManifold J ∞ N] in
theorem contMDiff_productCoord :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) ∞ Ψ.productCoord :=
  (contDiff_apply ℝ ℝ (0 : Fin 4)).contMDiff.prodMk
    (Ψ.isLocalDiffeomorph.contMDiff.comp (ContDiff.contMDiff (by fun_prop)))

theorem mfderiv_productCoord (p : Fin 4 → ℝ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) Ψ.productCoord p (Pi.single i 1) =
      ∑ k, Ψ.productMatrix hf (fun k => p k.succ) i k • cylinderFrame f k (Ψ.productCoord p) := by
  set L : (Fin 4 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.succ
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) (fun p : Fin 4 → ℝ => p 0) p
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) J (fun p => Ψ.coord (L p)) p
      ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord (L p)).comp L) :=
    ((Ψ.isLocalDiffeomorph (L p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      L.hasFDerivAt.hasMFDerivAt
  have h3 : mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) Ψ.productCoord p (Pi.single i 1) =
      ((Pi.single i 1 : Fin 4 → ℝ) 0,
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J Ψ.coord (L p) (L (Pi.single i 1)) : E')) :=
    congrArg (fun D : (Fin 4 → ℝ) →L[ℝ] ℝ × E' => D (Pi.single i 1)) (h1.prodMk h2).mfderiv
  have h4 : ∑ k, Ψ.productMatrix hf (L p) i k • cylinderFrame f k (Ψ.productCoord p) =
      (Ψ.productMatrix hf (L p) i 0,
        (∑ k : Fin 3, Ψ.productMatrix hf (L p) i k.succ • f k (Ψ.coord (L p)) : E')) := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (InstantonFloer.sum_smul_cons (E := E') (fun k => f k (Ψ.coord (L p))) _)
    exact Fin.cases rfl (fun _ => rfl) k
  refine h3.trans (Eq.trans ?_ h4.symm)
  refine Fin.cases ?_ (fun i => ?_) i
  · have h5 : L (Pi.single 0 1) = 0 := by
      ext k
      simp [L]
    have h6 : ∀ k : Fin 3, Ψ.productMatrix hf (L p) 0 k.succ = 0 := fun k => by
      simp [productMatrix]
    rw [h5]
    refine Prod.ext (by simp [productMatrix]) ((map_zero (mfderiv _ J Ψ.coord (L p))).trans ?_)
    simp only [h6]
    exact (Finset.sum_eq_zero fun k _ => zero_smul ℝ (f k (Ψ.coord (L p)) : E')).symm
  · have h5 : L (Pi.single i.succ 1) = Pi.single i 1 := by
      ext k
      simp [L, Pi.single_apply]
    rw [h5]
    exact Prod.ext (by simp [productMatrix]) (Ψ.mfderiv_coord hf (L p) i)

/-- **The strip of tori** on a product end which belongs to a column in the slices. -/
def strip [FiniteDimensional ℝ E'] [BoundarylessManifold J N] (h : IsProductEnd G f e τ R j) :
    TorusStrip e G where
  coord p := j (Ψ.productCoord p)
  matrix x := Ψ.productMatrix hf x * R (Ψ.coord x)
  first := Ψ.first
  second := Ψ.second
  contMDiffOn_coord := h.contMDiffOn.comp Ψ.contMDiff_productCoord.contMDiffOn fun p hp =>
    h.mem_source hp
  contDiff_matrix i k := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (Ψ.contDiff_productMatrix hf i l).mul
      ((h.contMDiff_turn l k).comp Ψ.isLocalDiffeomorph.contMDiff).contDiff
  det_matrix_ne_zero x := by
    rw [Matrix.det_mul, Ψ.det_productMatrix hf,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).2, mul_one]
    exact Ψ.det_sliceMatrix_ne_zero hf x
  mfderiv_coord {p} hp i := by
    have h1 := ((h.contMDiffAt (p := Ψ.productCoord p) hp).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p
        (Ψ.contMDiff_productCoord.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, Fin 4 → ℝ) I (fun p => j (Ψ.productCoord p)) p (Pi.single i 1) =
        mfderiv (𝓘(ℝ, ℝ).prod J) I j (Ψ.productCoord p)
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod J) Ψ.productCoord p (Pi.single i 1)) :=
      congrArg (fun D : (Fin 4 → ℝ) →L[ℝ] E => D (Pi.single i 1)) h1.mfderiv
    have h3 : ∀ k, mfderiv (𝓘(ℝ, ℝ).prod J) I j (Ψ.productCoord p)
        (cylinderFrame f k (Ψ.productCoord p)) = ∑ l, R (Ψ.coord fun k => p k.succ) k l •
          e l (j (Ψ.productCoord p)) := fun k => h.mfderiv_eq (Ψ.productCoord p) k hp
    rw [h2, Ψ.mfderiv_productCoord hf, map_sum]
    simp only [map_smul, h3, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  coord_add_first {p} hp := by
    have h1 : Ψ.productCoord (p + Pi.single 2 1) = (p 0, Ψ.first • Ψ.coord fun k => p k.succ) := by
      rw [← Ψ.coord_add_first]
      refine Prod.ext (by simp [productCoord]) (congrArg Ψ.coord ?_)
      ext k
      fin_cases k <;> simp
    rw [h1]
    exact h.smul _ _ _ hp
  coord_add_second {p} hp := by
    have h1 : Ψ.productCoord (p + Pi.single 3 1) = (p 0, Ψ.second • Ψ.coord fun k => p k.succ) := by
      rw [← Ψ.coord_add_second]
      refine Prod.ext (by simp [productCoord]) (congrArg Ψ.coord ?_)
      ext k
      fin_cases k <;> simp
    rw [h1]
    exact h.smul _ _ _ hp
  exists_eq_pow := Ψ.exists_eq_pow
  exists_eq_add {p p'} hp hp' hpp := by
    have h1 := j.injOn (h.mem_source hp') (h.mem_source hp) hpp
    obtain ⟨m, n, hmn⟩ := Ψ.exists_eq_add (congrArg Prod.snd h1)
    refine ⟨m, n, funext fun k => Fin.cases ?_ (fun k => ?_) k⟩
    · have h2 : p' 0 = p 0 := congrArg Prod.fst h1
      simpa using h2
    · refine (congrFun hmn k).trans ?_
      fin_cases k <;> simp

end TorusColumn

end FurtherProofs.PropertyP

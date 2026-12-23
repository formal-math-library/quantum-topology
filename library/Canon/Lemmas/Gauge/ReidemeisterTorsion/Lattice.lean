/-
The Reidemeister torsion of a triangulation from its integral cohomology.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Harmonic
import Canon.Lemmas.Torsion.BaseChange
import Canon.Lemmas.Torsion.LatticeTorsion
import Canon.Lemmas.Torsion.ExactSequenceTorsion

/-!
# The torsion of a simplicial complex from integral cohomology

Let `F` be a set of faces whose coboundary with constant coefficients squares to zero, such as
the faces of a complex outside a subcomplex.  In a basis of the real cohomology given by
harmonic cochains `Z q`, the square of the torsion is

`∏ q, (det U_q / |tors H^q|) ^ (2 * (-1) ^ q)`

where `H^q` is the integral cohomology and the columns of `U_q` are the coordinates in `Z q` of
a lattice basis of `H^q` modulo torsion (`Gauge.IsReidemeisterTorsion.sq_value_eq_prod`); in
coordinates `u q` of the integral cohomology it is the alternating product of the squared
covolumes (`Gauge.IsReidemeisterTorsion.sq_value_eq_prod_latticeVolume`).
-/

open Matrix

noncomputable section

namespace Module

variable (ι : Type*) [Finite ι]

/-- The standard basis of the lattice of a free group of integer vectors. -/
def piLatticeBasis : Basis ι ℤ ((ι → ℤ) ⧸ Submodule.torsion ℤ (ι → ℤ)) :=
  (Pi.basisFun ℤ ι).map (Submodule.quotEquivOfEqBot _
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)).symm

variable {ι}

/-- The coordinates of a vector in the standard basis of the lattice. -/
theorem piLatticeBasis_repr_mkQ (x : ι → ℤ) (i : ι) :
    (piLatticeBasis ι).repr ((Submodule.torsion ℤ (ι → ℤ)).mkQ x) i = x i := by
  simp [piLatticeBasis]

end Module

namespace Gauge.IsReidemeisterTorsion

variable {N : ℕ} {F : Finset (Finset (Fin N))} {R : Type*} [CommRing R]

variable (F R) in
/-- The coboundary with constant coefficients of rank one. -/
def constCoboundary (p q : ℕ) : Matrix (Face F p × Fin 1) (Face F q × Fin 1) R :=
  coboundary F (fun _ _ => 1) p q

variable (F) in
/-- The coboundary of integer cochains. -/
def coboundaryInt (q : ℕ) :
    (Face F q × Fin 1 → ℤ) →ₗ[ℤ] (Face F (q + 1) × Fin 1 → ℤ) :=
  (constCoboundary F ℤ (q + 1) q).mulVecLin

/-- The real coboundary is the integer one. -/
theorem constCoboundary_map (p q : ℕ) :
    (constCoboundary F ℤ p q).map (Int.cast : ℤ → ℝ) = constCoboundary F ℝ p q := by
  ext a b
  simp only [constCoboundary, coboundary, Matrix.map_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [Matrix.one_apply]

/-- The coboundary only goes one degree up. -/
theorem constCoboundary_eq_zero {p q : ℕ} (h : p ≠ q + 1) : constCoboundary F R p q = 0 := by
  ext a b
  refine Finset.sum_eq_zero fun v hv => if_neg fun e => h ?_
  have h₁ := a.1.2.2
  have h₂ := b.1.2.2
  rw [e, Finset.card_erase_of_mem hv] at h₂
  omega

/-- There are no faces of dimension `N` or more. -/
theorem isEmpty_face {q : ℕ} (h : N ≤ q) : IsEmpty (Face F q) :=
  ⟨fun s => by
    have := Finset.card_le_univ s.1
    rw [s.2.2, Fintype.card_fin] at this
    omega⟩

variable {k : ℕ → ℕ} (Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ)

variable (F) in
/-- The coboundary on the cochains of all degrees. -/
def totalCoboundary :
    Matrix (Σ p : Fin (N + 1), Face F p × Fin 1) (Σ p : Fin (N + 1), Face F p × Fin 1) ℝ :=
  fun a b => constCoboundary F ℝ a.1 b.1 a.2 b.2

/-- The chosen cochains of all degrees. -/
def totalCochains :
    Matrix (Σ p : Fin (N + 1), Face F p × Fin 1) (Σ p : Fin (N + 1), Fin (k p)) ℝ :=
  blockDiagonal' fun p : Fin (N + 1) => Z p

/-- The degree of an index of the cochains of all degrees. -/
abbrev sigmaDegree (ι : ℕ → Type*) : (Σ p : Fin (N + 1), ι p) → ℕ := fun a => a.1

/-- The part in one degree of a determinant is the determinant of the block of that degree. -/
theorem degDet_sigma {ι : ℕ → Type*} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]
    (q : Fin (N + 1)) (M : Matrix (Σ p : Fin (N + 1), ι p) (Σ p : Fin (N + 1), ι p) R) :
    degDet (fun a => sigmaDegree ι a = q) M = (M.submatrix (Sigma.mk q) (Sigma.mk q)).det := by
  let φ : ι q ≃ {a : Σ p : Fin (N + 1), ι p // sigmaDegree ι a = q} :=
    Equiv.ofBijective (fun i => ⟨⟨q, i⟩, rfl⟩) ⟨fun i j h => by simpa using h, by
      rintro ⟨⟨p, i⟩, h⟩
      obtain rfl : p = q := Fin.ext h
      exact ⟨i, rfl⟩⟩
  rw [degDet_eq_det_toBlock, ← det_submatrix_equiv_self φ]
  rfl

/-- The coboundary raises the degree. -/
theorem raisesDeg_totalCoboundary :
    RaisesDeg (sigmaDegree fun q => Face F q × Fin 1) (sigmaDegree fun q => Face F q × Fin 1) 1
      (totalCoboundary F) := fun a b h => by
  by_contra hne
  rw [totalCoboundary, constCoboundary_eq_zero hne] at h
  exact h rfl

/-- A block diagonal matrix keeps the degree. -/
theorem raisesDeg_blockDiagonal' {ι κ : ℕ → Type*}
    (M : ∀ p : Fin (N + 1), Matrix (ι p) (κ p) R) :
    RaisesDeg (sigmaDegree ι) (sigmaDegree κ) 0 (blockDiagonal' M) := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  by_contra hne
  exact h (blockDiagonal'_apply_ne M a b fun e => hne (congrArg Fin.val e))

/-- The square of the torsion is the Ray-Singer product of the cochains of all degrees. -/
theorem sq_value_eq_raySingerSq
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0) :
    (totalCoboundary F * (totalCoboundary F)ᵀ + (totalCoboundary F)ᵀ * totalCoboundary F +
        totalCochains Z * (totalCochains Z)ᵀ).det ≠ 0 ∧
      ((totalCochains Z)ᵀ * totalCochains Z).det ≠ 0 ∧
      value F (fun _ _ => 1) Z ^ 2 =
        raySingerSq (sigmaDegree fun q => Face F q × Fin 1) (sigmaDegree fun q => Fin (k q))
          (totalCoboundary F) (totalCochains Z) (N + 1) := by
  set D := totalCoboundary F with hD
  set T := totalCochains Z with hT
  have hTT : Tᵀ * T = blockDiagonal' fun p : Fin (N + 1) => (Z p)ᵀ * Z p := by
    rw [hT, totalCochains, blockDiagonal'_transpose, ← blockDiagonal'_mul]
  have hblockT : ∀ p : Fin (N + 1),
      (Tᵀ * T).submatrix (Sigma.mk p) (Sigma.mk p) = (Z p)ᵀ * Z p := fun p => by
    ext a b
    rw [hTT, submatrix_apply, blockDiagonal'_apply_eq]
  have hblock : ∀ p : Fin (N + 1),
      (D * Dᵀ + Dᵀ * D + T * Tᵀ).submatrix (Sigma.mk p) (Sigma.mk p) =
        laplacian F (fun _ _ => 1) p + Z p * (Z p)ᵀ := by
    intro p
    ext a b
    have h₁ : (Dᵀ * D) ⟨p, a⟩ ⟨p, b⟩ =
        ((constCoboundary F ℝ (p + 1) p)ᵀ * constCoboundary F ℝ (p + 1) p) a b := by
      simp only [mul_apply, transpose_apply, hD, totalCoboundary, Fintype.sum_sigma]
      by_cases hp : (p : ℕ) + 1 < N + 1
      · refine Finset.sum_eq_single (⟨(p : ℕ) + 1, hp⟩ : Fin (N + 1)) (fun q _ hq => ?_) (by simp)
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [constCoboundary_eq_zero fun e => hq (Fin.ext e)]
        simp
      · have := isEmpty_face (F := F) (q := (p : ℕ) + 1) (by omega)
        rw [Finset.univ_eq_empty (α := Face F ((p : ℕ) + 1) × Fin 1), Finset.sum_empty]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun x _ => ?_
        rw [constCoboundary_eq_zero (p := (q : ℕ)) fun e => hp (e ▸ q.2)]
        simp
    have h₂ : (D * Dᵀ) ⟨p, a⟩ ⟨p, b⟩ =
        (constCoboundary F ℝ p (p - 1) * (constCoboundary F ℝ p (p - 1))ᵀ) a b := by
      simp only [mul_apply, transpose_apply, hD, totalCoboundary, Fintype.sum_sigma]
      refine Finset.sum_eq_single (⟨(p : ℕ) - 1, by omega⟩ : Fin (N + 1)) (fun q _ hq => ?_)
        (by simp)
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [constCoboundary_eq_zero (q := (q : ℕ)) fun e => hq (Fin.ext (by simp [e]))]
      simp
    have h₃ : (T * Tᵀ) ⟨p, a⟩ ⟨p, b⟩ = (Z p * (Z p)ᵀ) a b := by
      rw [hT, totalCochains, blockDiagonal'_transpose, ← blockDiagonal'_mul,
        blockDiagonal'_apply_eq]
    rw [submatrix_apply, Matrix.add_apply, Matrix.add_apply, h₁, h₂, h₃, laplacian,
      Matrix.add_apply, Matrix.add_apply]
    unfold constCoboundary
    ring
  have gD := raisesDeg_totalCoboundary (F := F)
  have gT : RaisesDeg (sigmaDegree fun q => Face F q × Fin 1) (sigmaDegree fun q => Fin (k q)) 0
      T := raisesDeg_blockDiagonal' (ι := fun q => Face F q × Fin 1) (κ := fun q => Fin (k q))
    fun p : Fin (N + 1) => Z p
  have gM := (gD.isGraded_mul_transpose.add gD.isGraded_transpose_mul).add gT.isGraded_mul_transpose
  have hM : ∀ q : Fin (N + 1), degDet
      (fun a => sigmaDegree (fun q => Face F q × Fin 1) a = q) (D * Dᵀ + Dᵀ * D + T * Tᵀ) =
        (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det := fun q => by
    rw [degDet_sigma (ι := fun q => Face F q × Fin 1), hblock]
  have hG : ∀ q : Fin (N + 1), degDet (fun a => sigmaDegree (fun q => Fin (k q)) a = q)
      (Tᵀ * T) = ((Z q)ᵀ * Z q).det := fun q => by
    rw [degDet_sigma (ι := fun q => Fin (k q)), hblockT]
  refine ⟨?_, ?_, ?_⟩
  · rw [det_eq_prod_degDet gM (fun a => a.1.2)]
    exact Finset.prod_ne_zero_iff.2 fun q hq => (hM ⟨q, Finset.mem_range.1 hq⟩).trans_ne (hdet q).1
  · rw [det_eq_prod_degDet gT.isGraded_transpose_mul (fun a => a.1.2)]
    exact Finset.prod_ne_zero_iff.2 fun q hq => (hG ⟨q, Finset.mem_range.1 hq⟩).trans_ne (hdet q).2
  · have hterm : ∀ q, (((laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ^ ((exponent q : ℝ) / 2) *
        ((Z q)ᵀ * Z q).det ^ (((-1 : ℝ) ^ (q + 1) - exponent q) / 2))) ^ 2 =
        (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ^ ((-1 : ℤ) ^ (q + 1) * q) *
          ((Z q)ᵀ * Z q).det ^ ((-1 : ℤ) ^ (q + 1) - (-1 : ℤ) ^ (q + 1) * q) := fun q => by
      rw [mul_pow, ← Real.rpow_mul_natCast (posSemidef_laplacian_add F _ q (Z q)).det_nonneg,
        ← Real.rpow_mul_natCast (posSemidef_transpose_mul_self (Z q)).det_nonneg,
        ← Real.rpow_intCast, ← Real.rpow_intCast]
      congr 1 <;> (congr 1; simp [exponent])
    rw [value, ← Finset.prod_pow, Finset.prod_congr rfl fun q _ => hterm q, raySingerSq,
      Finset.prod_range_succ _ N]
    have hlast : IsEmpty (Face F N) := isEmpty_face le_rfl
    have hkN : IsEmpty (Fin (k N)) := by
      refine ⟨fun j => (hdet N).2 (det_eq_zero_of_row_eq_zero j fun i => ?_)⟩
      simp [mul_apply]
    have h₁ := hM (Fin.last N)
    have h₂ := hG (Fin.last N)
    simp only [Fin.val_last, det_isEmpty] at h₁ h₂
    rw [h₁, h₂]
    simp only [_root_.one_zpow, mul_one]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq' : q < N + 1 := (Finset.mem_range.1 hq).trans (Nat.lt_succ_self N)
    rw [hM ⟨q, hq'⟩, hG ⟨q, hq'⟩]

variable {H : ℕ → Type*} [∀ q, AddCommGroup (H q)] [∀ q, Module.Finite ℤ (H q)]
  {π : ∀ q, LinearMap.ker (coboundaryInt F q) →ₗ[ℤ] H q}

/-- The real cochains of integer cocycles. -/
def realCochains {m : ℕ} {q : ℕ} (z : Fin m → LinearMap.ker (coboundaryInt F q)) :
    Matrix (Face F q × Fin 1) (Fin m) ℝ :=
  fun a j => ((z j).1 a : ℝ)

/-- **The torsion from integral cohomology.**  For harmonic cochains `Z` and integer cocycles
`z` whose classes are bases of the lattices of the integral cohomology, the square of the
torsion is the alternating product of the squares of the determinants of the classes of `z` in
the basis `Z`, divided by the orders of the torsion groups. -/
theorem sq_value_eq_prod
    (hdd : ∀ q, constCoboundary F ℤ (q + 2) (q + 1) * constCoboundary F ℤ (q + 1) q = 0)
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    (hπ : ∀ q, Function.Surjective (π q))
    (hker : ∀ q, LinearMap.ker (π q) = (Module.coboundariesInt (coboundaryInt F) q).comap
      (LinearMap.ker (coboundaryInt F q)).subtype)
    (bH : ∀ q, Module.Basis (Fin (k q)) ℤ (H q ⧸ Submodule.torsion ℤ (H q)))
    {z : ∀ q, Fin (k q) → LinearMap.ker (coboundaryInt F q)}
    (hz : ∀ q j, (Submodule.torsion ℤ (H q)).mkQ (π q (z q j)) = bH q j) :
    value F (fun _ _ => 1) Z ^ 2 = ∏ q ∈ Finset.range (N + 1),
      (((((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ * realCochains (z q)).det /
        Nat.card (Submodule.torsion ℤ (H q))) ^ 2) ^ ((-1 : ℤ) ^ q) := by
  obtain ⟨hM, hγ, hval⟩ := sq_value_eq_raySingerSq Z hdet
  have hfree : ∀ q, Nat.card (Submodule.torsion ℤ (Face F q × Fin 1 → ℤ)) = 1 := fun q => by
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance]
    exact Nat.card_of_subsingleton 0
  have hD : Module.latticeMatrix (fun q => Module.piLatticeBasis (Face F q × Fin 1)) N
      (coboundaryInt F) (fun q i => Pi.single i 1) = totalCoboundary F := by
    ext a b
    obtain ⟨p, a⟩ := a
    obtain ⟨q, b⟩ := b
    simp only [Module.latticeMatrix, Module.latticeCoords, Module.piLatticeBasis_repr_mkQ,
      totalCoboundary]
    by_cases h : (q : ℕ) + 1 = p
    · rw [← constCoboundary_map]
      obtain ⟨p, hp⟩ := p
      subst h
      simp [coboundaryInt, Matrix.map_apply]
    · rw [Module.placeInDegree_of_ne h, constCoboundary_eq_zero fun e => h e.symm]
      simp
  have hZ₀ : (fun a b => Module.latticeCoords (fun q => Module.piLatticeBasis (Face F q × Fin 1))
      N b.1 ((z b.1 b.2 : LinearMap.ker (coboundaryInt F b.1)) : Face F b.1 × Fin 1 → ℤ) a :
      Matrix (Σ p : Fin (N + 1), Face F p × Fin 1) (Σ p : Fin (N + 1), Fin (k p)) ℝ) =
      totalCochains fun q => realCochains (z q) := by
    ext a b
    obtain ⟨p, a⟩ := a
    obtain ⟨q, b⟩ := b
    simp only [Module.latticeCoords, Module.piLatticeBasis_repr_mkQ, totalCochains]
    by_cases h : q = p
    · subst h
      simp [realCochains]
    · rw [Module.placeInDegree_of_ne fun e => h (Fin.ext e),
        blockDiagonal'_apply_ne _ _ _ fun e => h e.symm]
      simp
  obtain ⟨r, W, Q, hDd, hW, hZd, hDD, hDZ₀, hQ, hQ', hprod⟩ :=
    Module.exists_adapted_lattice (N := N) (bC := fun q => Module.piLatticeBasis (Face F q × Fin 1))
      (d := coboundaryInt F) (c := fun q i => Pi.single i 1)
      (fun q i => ((Module.piLatticeBasis (Face F q × Fin 1)).repr.injective (by
        ext j
        rw [Module.piLatticeBasis_repr_mkQ, Module.Basis.repr_self, Finsupp.single_eq_pi_single])))
      (fun q x => by
        rw [coboundaryInt, coboundaryInt, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hdd,
          zero_mulVec])
      (fun q hq => by
        have := isEmpty_face (F := F) hq
        infer_instance)
      hπ hker bH hz
  simp only [hD, hZ₀] at hDd hZd hDD hDZ₀ hQ hQ' hprod
  have gT : RaisesDeg (sigmaDegree fun q => Face F q × Fin 1) (sigmaDegree fun q => Fin (k q)) 0
      (totalCochains Z) := raisesDeg_blockDiagonal' (ι := fun q => Face F q × Fin 1)
    (κ := fun q => Fin (k q)) fun p : Fin (N + 1) => Z p
  have hDZ : totalCoboundary F * totalCochains Z = 0 := by
    ext ⟨p, a⟩ ⟨q, b⟩
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single q]
    · simpa [totalCochains, totalCoboundary, mul_apply] using
        congrFun (congrFun (hZ q p).1 a) b
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by
        rw [totalCochains, blockDiagonal'_apply_ne _ _ _ hx, mul_zero]
    · simp
  have hZD : (totalCochains Z)ᵀ * totalCoboundary F = 0 := by
    ext ⟨p, a⟩ ⟨q, b⟩
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single p]
    · simpa [totalCochains, totalCoboundary, mul_apply, mul_comm] using
        congrFun (congrFun (hZ p q).2 b) a
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by
        rw [transpose_apply, totalCochains, blockDiagonal'_apply_ne _ _ _ hx, zero_mul]
    · simp
  have h := raySingerSq_mul_gramProd (Z := totalCochains Z) (N := N + 1) hDd hW gT hZd hDD hDZ hZD
    hDZ₀ hM hγ hQ hQ' (fun a => a.1.2) (fun b => b.1.2) (fun b => Nat.succ_lt_succ b.1.2)
  rw [← hval] at h
  have hU : ((totalCochains Z)ᵀ * totalCochains Z)⁻¹ * (totalCochains Z)ᵀ *
      totalCochains (fun q => realCochains (z q)) = blockDiagonal' fun p : Fin (N + 1) =>
        ((Z p)ᵀ * Z p)⁻¹ * (Z p)ᵀ * realCochains (z p) := by
    rw [inv_eq_right_inv (B := blockDiagonal' fun p : Fin (N + 1) => ((Z p)ᵀ * Z p)⁻¹)]
    · simp only [totalCochains, blockDiagonal'_transpose, ← blockDiagonal'_mul]
    · simp only [totalCochains, blockDiagonal'_transpose, ← blockDiagonal'_mul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet _).2)]
      exact blockDiagonal'_one
  rw [hU] at h
  have hne : ∀ q, (Nat.card (Submodule.torsion ℤ (H q)) : ℝ) ≠ 0 := fun q =>
    Nat.cast_ne_zero.2 (Module.card_torsion_pos _).ne'
  simp only [hfree, Nat.cast_one, div_one] at hprod
  rw [gramProd, hprod, gramProd] at h
  rw [Finset.prod_congr rfl fun q _ => show (((((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ *
      realCochains (z q)).det / Nat.card (Submodule.torsion ℤ (H q))) ^ 2) ^ ((-1 : ℤ) ^ q) =
      ((((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ * realCochains (z q)).det ^ 2) ^ ((-1 : ℤ) ^ q) /
        ((Nat.card (Submodule.torsion ℤ (H q)) : ℝ) ^ 2) ^ ((-1 : ℤ) ^ q) by
    rw [div_pow, div_zpow], Finset.prod_div_distrib,
    eq_div_iff (Finset.prod_ne_zero_iff.2 fun q _ => zpow_ne_zero _ (pow_ne_zero _ (hne q))), h]
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨p, rfl⟩ : ∃ p : Fin (N + 1), (p : ℕ) = q := ⟨⟨q, Finset.mem_range.1 hq⟩, rfl⟩
  rw [degDet_sigma (ι := fun q => Fin (k q))]
  congr 1
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, show ∀ M : ∀ p : Fin (N + 1),
    Matrix (Fin (k p)) (Fin (k p)) ℝ, (blockDiagonal' M).submatrix (Sigma.mk p) (Sigma.mk p) = M p
    from fun M => Matrix.ext fun a b => blockDiagonal'_apply_eq M p a b, det_mul, det_transpose, sq]

/-- **The torsion as a product of covolumes.**  If `u q` gives the coordinates in the basis `Z q`
of the classes of the integer cocycles, the square of the torsion is the alternating product of
the squared covolumes of the integral cohomology in these coordinates. -/
theorem sq_value_eq_prod_latticeVolume
    (hdd : ∀ q, constCoboundary F ℤ (q + 2) (q + 1) * constCoboundary F ℤ (q + 1) q = 0)
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    (hπ : ∀ q, Function.Surjective (π q))
    (hker : ∀ q, LinearMap.ker (π q) = (Module.coboundariesInt (coboundaryInt F) q).comap
      (LinearMap.ker (coboundaryInt F q)).subtype)
    (u : ∀ q, H q →ₗ[ℤ] Fin (k q) → ℝ)
    (hu : ∀ q (z : LinearMap.ker (coboundaryInt F q)),
      u q (π q z) = (((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ) *ᵥ fun a => (z.1 a : ℝ))
    (bH : ∀ q, Module.Basis (Fin (k q)) ℤ (H q ⧸ Submodule.torsion ℤ (H q)))
    {c : ∀ q, Fin (k q) → H q} (hc : ∀ q j, (Submodule.torsion ℤ (H q)).mkQ (c q j) = bH q j) :
    value F (fun _ _ => 1) Z ^ 2 =
      ∏ q ∈ Finset.range (N + 1), Module.latticeVolume (u q) (c q) ^ ((-1 : ℤ) ^ q) := by
  choose z hz using fun q j => hπ q (c q j)
  rw [sq_value_eq_prod Z hdd hZ hdet hπ hker bH (z := z) fun q j => by rw [hz, hc]]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Module.latticeVolume]
  congr 4
  ext i j
  rw [Matrix.of_apply, ← hz, hu]
  rfl

end Gauge.IsReidemeisterTorsion

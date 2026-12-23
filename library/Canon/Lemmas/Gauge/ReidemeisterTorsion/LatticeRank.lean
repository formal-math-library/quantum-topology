/-
The lattices of integral cohomology in harmonic coordinates.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Lattice
import Canon.Lemmas.LinearAlgebra.IntegerKernel
import Canon.Lemmas.Torsion.Laplacian

/-!
# The lattices of integral cohomology in harmonic coordinates

The classes of integer cocycles span the real cohomology and are independent in it, so in the
coordinates of a basis of harmonic cochains the lattice of `H^q` has full rank
(`Gauge.IsReidemeisterTorsion.exists_latticeBasis`), and the square of the torsion is the
alternating product of its squared covolumes
(`Gauge.IsReidemeisterTorsion.exists_sq_value_eq_prod_latticeVolume`).
-/

open Matrix

noncomputable section

namespace Gauge.IsReidemeisterTorsion

variable {N : ℕ} {F : Finset (Finset (Fin N))} {k : ℕ → ℕ}
  (Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ)
  {H : ℕ → Type*} [∀ q, AddCommGroup (H q)] [∀ q, Module.Finite ℤ (H q)]
  {π : ∀ q, LinearMap.ker (coboundaryInt F q) →ₗ[ℤ] H q}

/-- **The lattice of the integral cohomology has full rank in harmonic coordinates.** -/
theorem exists_latticeBasis
    (hdd : ∀ q, constCoboundary F ℤ (q + 2) (q + 1) * constCoboundary F ℤ (q + 1) q = 0)
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    (hπ : ∀ q, Function.Surjective (π q))
    (hker : ∀ q, LinearMap.ker (π q) = (Module.coboundariesInt (coboundaryInt F) q).comap
      (LinearMap.ker (coboundaryInt F q)).subtype)
    (u : ∀ q, H q →ₗ[ℤ] Fin (k q) → ℝ)
    (hu : ∀ q (z : LinearMap.ker (coboundaryInt F q)),
      u q (π q z) = (((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ) *ᵥ fun a => (z.1 a : ℝ)) (q : ℕ) :
    ∃ (bH : Module.Basis (Fin (k q)) ℤ (H q ⧸ Submodule.torsion ℤ (H q))) (c : Fin (k q) → H q),
      (∀ j, (Submodule.torsion ℤ (H q)).mkQ (c j) = bH j) ∧
        Module.latticeVolume (u q) c ≠ 0 := by
  classical
  set P := ((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ
  set A := constCoboundary F ℝ (q + 1) q
  set B := constCoboundary F ℝ q (q - 1)
  have hG : IsUnit ((Z q)ᵀ * Z q).det := isUnit_iff_ne_zero.2 (hdet q).2
  have hPZ : P * Z q = 1 := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hG]
  have hAZ : A * Z q = 0 := (hZ q (q + 1)).1
  have hZB : (Z q)ᵀ * B = 0 := by
    rw [← transpose_transpose B, ← transpose_mul, (hZ q (q - 1)).2, transpose_zero]
  have hAB : A * B = 0 := by
    cases q with
    | zero => rw [show B = 0 from constCoboundary_eq_zero (by omega), Matrix.mul_zero]
    | succ p =>
      have h : (constCoboundary F ℤ (p + 2) (p + 1) * constCoboundary F ℤ (p + 1) p).map
          (Int.castRingHom ℝ) = 0 := by rw [hdd p, Matrix.map_zero _ (map_zero _)]
      rw [Matrix.map_mul] at h
      simp only [Int.coe_castRingHom, constCoboundary_map] at h
      exact h
  have : Module.Free ℤ (H q ⧸ Submodule.torsion ℤ (H q)) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (H q ⧸ Submodule.torsion ℤ (H q))
  choose c hc using fun j => Submodule.mkQ_surjective (Submodule.torsion ℤ (H q)) (b j)
  choose z hz using fun j => hπ q (c j)
  let Z₀ : Matrix (Face F q × Fin 1) _ ℝ := realCochains z
  have hU : ∀ i j, (P * Z₀) i j = u q (c j) i := fun i j => by
    rw [← hz, hu]
    rfl
  have hsurj : Function.Surjective (P * Z₀).mulVecLin := fun w => by
    have hmem := Matrix.mem_span_intKer (constCoboundary F ℤ (q + 1) q) (x := Z q *ᵥ w) (by
      rw [constCoboundary_map, mulVec_mulVec, hAZ, zero_mulVec])
    have hle : Submodule.span ℝ ((fun (v : Face F q × Fin 1 → ℤ) a => (v a : ℝ)) ''
        {v | constCoboundary F ℤ (q + 1) q *ᵥ v = 0}) ≤
          (LinearMap.range (P * Z₀).mulVecLin).comap P.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun j => (b.repr ((Submodule.torsion ℤ (H q)).mkQ (π q ⟨v, hv⟩)) j : ℝ), ?_⟩
      funext i
      have h := Module.real_coordinates_eq_sum (u q) b hc (π q ⟨v, hv⟩) i
      rw [hu] at h
      refine Eq.trans ?_ h.symm
      simp only [mulVecLin_apply, mulVec, dotProduct, hU, mul_comm]
    obtain ⟨e, he⟩ := hle hmem
    exact ⟨e, he.trans (by rw [mulVecLin_apply, mulVec_mulVec, hPZ, one_mulVec])⟩
  have hinj : Function.Injective (P * Z₀).mulVecLin := (injective_iff_map_eq_zero _).2 fun e he => by
    set y := Z₀ *ᵥ e with hy
    have hZy : (Z q)ᵀ *ᵥ y = 0 := by
      rw [← one_mulVec ((Z q)ᵀ *ᵥ y), ← mul_nonsing_inv _ hG, ← mulVec_mulVec,
        mulVec_mulVec _ ((Z q)ᵀ * Z q)⁻¹, hy, mulVec_mulVec _ P Z₀, show (P * Z₀) *ᵥ e = 0 from he,
        mulVec_zero]
    have hAy : A *ᵥ y = 0 := by
      have hcol : A * Z₀ = 0 := by
        ext a j
        have h := congrFun (show constCoboundary F ℤ (q + 1) q *ᵥ (z j).1 = 0 from
          LinearMap.mem_ker.1 (z j).2) a
        have h' := congrArg (Int.cast : ℤ → ℝ) h
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Pi.zero_apply, Int.cast_zero] at h'
        rw [Matrix.zero_apply, ← h', mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show A = _ from (constCoboundary_map (q + 1) q).symm]
        rfl
      rw [hy, mulVec_mulVec, hcol, zero_mulVec]
    obtain ⟨w, hw⟩ : ∃ w, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ) *ᵥ w = y :=
      ⟨(laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ)⁻¹ *ᵥ y, by
        rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet q).1), one_mulVec]⟩
    rw [show laplacian F (fun _ _ => 1) q = Aᵀ * A + B * Bᵀ from rfl, Matrix.add_mulVec,
      Matrix.add_mulVec] at hw
    have hZw : (Z q)ᵀ *ᵥ w = 0 := by
      have h := hZy
      rw [← hw, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZB,
        show (Z q)ᵀ * Aᵀ = 0 by rw [← transpose_mul, hAZ, transpose_zero], Matrix.zero_mul,
        Matrix.zero_mul, zero_mulVec, zero_add, zero_add, ← mulVec_mulVec] at h
      rw [← one_mulVec ((Z q)ᵀ *ᵥ w), ← nonsing_inv_mul _ hG, ← mulVec_mulVec, h, mulVec_zero]
    rw [← mulVec_mulVec (M := Z q), hZw, mulVec_zero, add_zero] at hw
    have hAA : Aᵀ *ᵥ (A *ᵥ w) = 0 := by
      refine (Torsion.mulVec_eq_zero_of_laplacian_mulVec_eq_zero Aᵀ
        (0 : Matrix (Face F (q + 1) × Fin 1) (Fin 1) ℝ) (A *ᵥ w) ?_).1
      rw [transpose_transpose, Matrix.zero_mul, add_zero, ← hAy, ← hw, mulVec_add, mulVec_mulVec,
        mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc A B, hAB, Matrix.zero_mul, zero_mulVec,
        add_zero, Matrix.mul_assoc]
    rw [← mulVec_mulVec w Aᵀ, hAA, zero_add, ← mulVec_mulVec] at hw
    let M : Matrix (Face F q × Fin 1) (_ ⊕ (Face F (q - 1) × Fin 1)) ℤ :=
      fromCols (Matrix.of fun a j => (z j).1 a) (constCoboundary F ℤ q (q - 1))
    have hmem := Matrix.mem_span_intKer M (x := Sum.elim e (-(Bᵀ *ᵥ w))) (by
      rw [show M.map (Int.cast : ℤ → ℝ) = fromCols Z₀ B by
        ext a (j | j)
        · rfl
        · exact congrFun (congrFun (constCoboundary_map q (q - 1)) a) j, fromCols_mulVec_sumElim,
        mulVec_neg, hw, add_neg_cancel])
    have hle : Submodule.span ℝ ((fun (v : _ ⊕ (Face F (q - 1) × Fin 1) → ℤ) j => (v j : ℝ)) ''
        {v | M *ᵥ v = 0}) ≤ LinearMap.ker (LinearMap.funLeft ℝ ℝ Sum.inl) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      have hv' : M *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = 0 := by
        rw [Sum.elim_comp_inl_inr]
        exact hv
      rw [fromCols_mulVec_sumElim, add_eq_zero_iff_eq_neg] at hv'
      have hmem' : (∑ j, v (Sum.inl j) • z j) ∈ LinearMap.ker (π q) := by
        rw [hker, Submodule.mem_comap, Submodule.subtype_apply]
        have hsum : ((∑ j, v (Sum.inl j) • z j : LinearMap.ker (coboundaryInt F q)) :
            Face F q × Fin 1 → ℤ) = (Matrix.of fun a j => (z j).1 a) *ᵥ (v ∘ Sum.inl) := by
          funext a
          simp [mulVec, dotProduct, mul_comm]
        rw [hsum, hv']
        cases q with
        | zero =>
          rw [show constCoboundary F ℤ 0 (0 - 1) = 0 from constCoboundary_eq_zero (by omega),
            zero_mulVec, neg_zero]
          exact Submodule.zero_mem _
        | succ p => exact ⟨-(v ∘ Sum.inr), by rw [map_neg]; rfl⟩
      have hzero : ∑ j, v (Sum.inl j) • b j = 0 := by
        have h := congrArg (Submodule.torsion ℤ (H q)).mkQ (LinearMap.mem_ker.1 hmem')
        simpa only [map_sum, map_zsmul, map_zero, hz, hc] using h
      refine LinearMap.mem_ker.2 (funext fun j => ?_)
      simp [LinearMap.funLeft_apply,
        Fintype.linearIndependent_iff.1 b.linearIndependent _ hzero j]
    exact LinearMap.mem_ker.1 (hle hmem)
  have hcard : Module.finrank ℤ (H q ⧸ Submodule.torsion ℤ (H q)) = k q := by
    simpa using (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq
  let e := finCongr hcard
  refine ⟨b.reindex e, fun j => c (e.symm j), fun j => by rw [hc, Module.Basis.reindex_apply], ?_⟩
  have hdetU : ((P * Z₀).submatrix id e.symm).det ≠ 0 := by
    refine fun h => ?_
    obtain ⟨x, hx, hx0⟩ := exists_mulVec_eq_zero_iff.2 h
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_id] at hx0
    have := hinj (hx0.trans (map_zero _).symm)
    exact hx (funext fun j => by simpa using congrFun this (e.symm j))
  rw [Module.latticeVolume, show (Matrix.of fun i j => u q (c (e.symm j)) i) =
    (P * Z₀).submatrix id e.symm from Matrix.ext fun i j => (hU i _).symm]
  exact pow_ne_zero _ (div_ne_zero hdetU
    (Nat.cast_ne_zero.2 (Module.card_torsion_pos _).ne'))

/-- **The torsion as a product of covolumes, with the lattice bases.** -/
theorem exists_sq_value_eq_prod_latticeVolume
    (hdd : ∀ q, constCoboundary F ℤ (q + 2) (q + 1) * constCoboundary F ℤ (q + 1) q = 0)
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    (hπ : ∀ q, Function.Surjective (π q))
    (hker : ∀ q, LinearMap.ker (π q) = (Module.coboundariesInt (coboundaryInt F) q).comap
      (LinearMap.ker (coboundaryInt F q)).subtype)
    (u : ∀ q, H q →ₗ[ℤ] Fin (k q) → ℝ)
    (hu : ∀ q (z : LinearMap.ker (coboundaryInt F q)),
      u q (π q z) = (((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ) *ᵥ fun a => (z.1 a : ℝ)) :
    ∃ (bH : ∀ q, Module.Basis (Fin (k q)) ℤ (H q ⧸ Submodule.torsion ℤ (H q)))
      (c : ∀ q, Fin (k q) → H q),
      (∀ q j, (Submodule.torsion ℤ (H q)).mkQ (c q j) = bH q j) ∧
        (∀ q, Module.latticeVolume (u q) (c q) ≠ 0) ∧
        value F (fun _ _ => 1) Z ^ 2 =
          ∏ q ∈ Finset.range (N + 1), Module.latticeVolume (u q) (c q) ^ ((-1 : ℤ) ^ q) := by
  choose bH c hc hne using exists_latticeBasis Z hdd hZ hdet hπ hker u hu
  exact ⟨bH, c, hc, hne, sq_value_eq_prod_latticeVolume Z hdd hZ hdet hπ hker u hu bH hc⟩

end Gauge.IsReidemeisterTorsion

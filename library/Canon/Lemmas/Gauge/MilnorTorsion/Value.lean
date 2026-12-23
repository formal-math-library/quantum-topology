/-
The torsion of a local system on a simplicial complex is Milnor's torsion.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Lemmas.Torsion.Milnor.Basic

/-!
# The torsion of a local system and Milnor's torsion

`Gauge.IsReidemeisterTorsion.value F g Z` is the torsion of the simplicial cochain complex of a
local system in the form of Ray and Singer.  It is Milnor's torsion of this complex, based by the
faces and the frames, in the basis of its cohomology given by the harmonic cocycles `Z`:

* `Gauge.IsReidemeisterTorsion.value_eq_prod_abs_det`: the alternating product of the determinants
  of adapted bases.
* `Gauge.IsReidemeisterTorsion.isMilnorTorsion_iff_eq_value`: the same for a cochain complex whose
  coboundary has the matrix of the local system.
* `Gauge.IsReidemeisterTorsion.exists_harmonic_cocycles`: every basis of the cohomology is given by
  harmonic cocycles.
-/

open Matrix

namespace Gauge.IsReidemeisterTorsion

variable {N r : ℕ} {k : ℕ → ℕ} {F : Finset (Finset (Fin N))}
  {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
  {Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ}

/-- The torsion is the product of the factors of Ray and Singer. -/
theorem value_eq_prod_raySingerFactor :
    value F g Z = ∏ q ∈ Finset.range N, Torsion.raySingerFactor (coboundary F g) Z q :=
  rfl

/-- There are no coboundaries from degree zero to itself. -/
theorem coboundary_zero_zero : coboundary F g 0 0 = 0 :=
  coboundary_eq_zero_of_ne F g (by decide)

/-- Consecutive coboundaries compose to zero, also in degree zero. -/
theorem coboundary_mul_coboundary_pred
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0) (q : ℕ) :
    coboundary F g (q + 1) q * coboundary F g q (q - 1) = 0 := by
  cases q with
  | zero => exact (congrArg _ coboundary_zero_zero).trans (Matrix.mul_zero _)
  | succ q => exact hd q

/-- **The torsion of a local system is Milnor's torsion.**  Let the columns of `Z q` be harmonic
cocycles whose classes are a basis of the cohomology, let `z q` be cocycles in the same classes,
and let the columns of `b q` be cochains of degree `q - 1` whose coboundaries are a basis of the
coboundaries of degree `q`.  The columns of `D b_q`, `z_q` and `b_{q+1}`, in any order, are a basis
of the cochains of degree `q`, and the torsion is the product of the absolute values of their
determinants to the power `(-1) ^ (q + 1)`. -/
theorem value_eq_prod_abs_det
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hZ : ∀ q p, coboundary F g p q * Z q = 0 ∧ (coboundary F g q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0)
    {β : ℕ → ℕ} {b : ∀ q, Matrix (Face F (q - 1) × Fin r) (Fin (β q)) ℝ}
    {z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ}
    (hb : ∀ q, Function.Injective (coboundary F g q (q - 1) * b q).mulVec)
    (hb' : ∀ q, ∃ R : Matrix (Fin (β q)) (Face F (q - 1) × Fin r) ℝ,
      coboundary F g q (q - 1) * b q * R = coboundary F g q (q - 1))
    (hz : ∀ q, ∃ u : Matrix (Face F (q - 1) × Fin r) (Fin (k q)) ℝ,
      z q = Z q + coboundary F g q (q - 1) * u)
    (e : ∀ q, Face F q × Fin r ≃ (Fin (β q) ⊕ Fin (k q)) ⊕ Fin (β (q + 1))) :
    value F g Z = ∏ q ∈ Finset.range N,
      |((fromCols (fromCols (coboundary F g q (q - 1) * b q) (z q)) (b (q + 1))).submatrix id
        (e q)).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
  have : IsEmpty (Face F N) := isEmpty_face_of_le F le_rfl
  exact Torsion.prod_raySingerFactor_eq_prod_abs_det (D := coboundary F g) coboundary_zero_zero
    (coboundary_mul_coboundary_pred hd) (fun q => (hZ q _).1) (fun q => (hZ q _).2)
    (fun q => (hdet q).1) (fun q => (hdet q).2) hb hb' hz e inferInstance

section Complex

universe v

variable {C : CochainComplex (ModuleCat.{v} ℝ) ℕ}
  {c : ∀ q, Module.Basis (Face F q × Fin r) ℝ (C.X q)}
  (hc : ∀ q x, (c (q + 1)).equivFun (C.d q (q + 1) x) =
    coboundary F g (q + 1) q *ᵥ (c q).equivFun x)

include hc in
/-- If the coboundary of a complex has the matrix of a local system in every degree, it has it
between any two degrees. -/
theorem equivFun_d_eq_coboundary_mulVec (p q : ℕ) (x : C.X q) :
    (c p).equivFun (C.d q p x) = coboundary F g p q *ᵥ (c q).equivFun x := by
  by_cases hpq : p = q + 1
  · subst hpq
    exact hc q x
  · rw [coboundary_eq_zero_of_ne F g hpq, Matrix.zero_mulVec, C.shape q p fun h => hpq (Eq.symm h)]
    exact map_zero _

include hc in
/-- **The torsion of a local system is Milnor's torsion of its cochain complex.**  Let `C` be a
cochain complex of real vector spaces with a basis `c q` of `C^q` indexed by the faces of dimension
`q` and the vectors of a frame, and let its coboundary have in these bases the matrix of a local
system.  Let the columns of `Z q` be the coordinates of cocycles in the classes `h q` that are
orthogonal to the coboundaries.  Milnor's torsion of the based complex `C` in the basis `h` of its
cohomology is the number `value F g Z`. -/
theorem isMilnorTorsion_iff_eq_value {h : ∀ q, Module.Basis (Fin (k q)) ℝ (C.homology q)}
    {ζ : ∀ q, Fin (k q) → C.cycles q} (hζ : ∀ q j, C.homologyπ q (ζ q j) = h q j)
    (hζZ : ∀ q j, (c q).equivFun (C.iCycles q (ζ q j)) = fun i => Z q i j)
    (hZ : ∀ q, (coboundary F g q (q - 1))ᵀ * Z q = 0) (t : ℝ) :
    Torsion.IsMilnorTorsion C c h t ↔ t = value F g Z := by
  refine Torsion.isMilnorTorsion_iff (equivFun_d_eq_coboundary_mulVec hc) hζ hζZ hZ (fun q hq => ?_) t
  have := isEmpty_face_of_le F hq
  exact (c q).equivFun.injective.subsingleton

include hc in
/-- **Harmonic cocycles exist.**  The classes of a basis of the cohomology of the complex have
representatives whose coordinates `Z q` are harmonic, and with them the determinants in the torsion
are not zero. -/
theorem exists_harmonic_cocycles (h : ∀ q, Module.Basis (Fin (k q)) ℝ (C.homology q)) :
    ∃ (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ) (ζ : ∀ q, Fin (k q) → C.cycles q),
      (∀ q j, C.homologyπ q (ζ q j) = h q j) ∧
      (∀ q j, (c q).equivFun (C.iCycles q (ζ q j)) = fun i => Z q i j) ∧
      (∀ q p, coboundary F g p q * Z q = 0 ∧ (coboundary F g q p)ᵀ * Z q = 0) ∧
      ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0 := by
  have hD := equivFun_d_eq_coboundary_mulVec hc
  obtain ⟨Z, ζ, h1, h2, h3⟩ := Torsion.exists_harmonic_cycles hD h
  refine ⟨Z, ζ, h1, h2, fun q p => ⟨?_, ?_⟩, fun q =>
    ⟨Torsion.det_laplacian_add_ne_zero hD h1 h2 q, Torsion.det_transpose_mul_self_ne_zero h1 h2 q⟩⟩
  · by_cases hpq : p = q + 1
    · subst hpq
      exact Torsion.mul_eq_zero_of_cycles hD h2 q
    · rw [coboundary_eq_zero_of_ne F g hpq, Matrix.zero_mul]
  · by_cases hpq : q = p + 1
    · subst hpq
      exact h3 (p + 1)
    · rw [coboundary_eq_zero_of_ne F g hpq, transpose_zero, Matrix.zero_mul]

end Complex

end Gauge.IsReidemeisterTorsion

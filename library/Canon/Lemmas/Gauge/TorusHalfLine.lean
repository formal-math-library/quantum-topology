/-
A connected submonoid of unitary matrices with simple Lie algebra that is not closed.
-/
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Mathlib.NumberTheory.Real.Irrational

/-!
# `SU(2)` times half of an irrational line on a torus

The diagonal matrices `diag (e^{ia}, e^{i√2 a})` with `a ≥ 0` are a connected monoid without
inverses, so its Lie algebra is zero and it is not closed.  The block diagonal matrices with one
block in it and one in `SU(2)` form a connected submonoid of `U(4)` with Lie algebra `su(2)`
which is not closed.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- The point of the torus on the line of slope `√2` with parameter `a`. -/
def torusLine (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![Complex.exp (a * Complex.I), Complex.exp ((√2 * a : ℝ) * Complex.I)]

theorem torusLine_add (a b : ℝ) : torusLine (a + b) = torusLine a * torusLine b := by
  rw [torusLine, torusLine, torusLine, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf

theorem torusLine_zero : torusLine 0 = 1 := by
  rw [torusLine, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The line does not come back to `1`. -/
theorem eq_zero_of_torusLine_eq_one {a : ℝ} (h : torusLine a = 1) : a = 0 := by
  have h0 : Complex.exp (a * Complex.I) = 1 := by
    simpa [torusLine] using congrFun (congrFun h 0) 0
  have h1 : Complex.exp ((√2 * a : ℝ) * Complex.I) = 1 := by
    simpa [torusLine] using congrFun (congrFun h 1) 1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h0
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 h1
  have hk' : a = k * (2 * Real.pi) := by
    simpa [Complex.ext_iff] using hk
  have hl' : √2 * a = l * (2 * Real.pi) := by
    simpa [Complex.ext_iff] using hl
  by_contra ha
  have hk0 : (k : ℝ) ≠ 0 := fun h => ha (by rw [hk', h, zero_mul])
  refine irrational_sqrt_two ⟨(l : ℚ) / k, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [hk'] at hl'
  have : (√2 * k - l) * (2 * Real.pi) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hpi

/-- The half line of parameters `a ≥ 0`, a monoid. -/
def torusHalfLine : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := torusLine '' Set.Ici 0
  one_mem' := ⟨0, Set.self_mem_Ici, torusLine_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_nonneg (Set.mem_Ici.1 ha) hb, torusLine_add a b⟩

theorem torusHalfLine_le_unitaryGroup : torusHalfLine ≤ unitaryGroup (Fin 2) ℂ := by
  rintro _ ⟨a, -, rfl⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, torusLine, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_conj, ← Complex.exp_add]

theorem lieAlgebra_torusHalfLine : lieAlgebra torusHalfLine = {0} := by
  refine Set.Subset.antisymm (fun X hX => ?_) ?_
  · rw [← lieAlgebra_bot (Fin 2)]
    intro t
    obtain ⟨a, ha, hat⟩ := hX t
    obtain ⟨b, hb, hbt⟩ := hX (-t)
    have h1 : torusLine (a + b) = 1 := by
      rw [torusLine_add, hat, hbt, neg_smul, Matrix.exp_neg]
      exact mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
    have := eq_zero_of_torusLine_eq_one h1
    have ha0 : a = 0 := by linarith [Set.mem_Ici.1 ha, Set.mem_Ici.1 hb]
    rw [← hat, ha0, torusLine_zero]
    exact one_mem _
  · rintro X rfl t
    simp [one_mem]

/-- `SU(2)` times the half line, as block diagonal matrices. -/
def halfLineExtension : Submonoid (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  (Submonoid.pi Set.univ ![specialUnitaryGroup (Fin 2) ℂ, torusHalfLine]).map
    (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ)

theorem mem_halfLineExtension_iff (Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Z ∈ halfLineExtension ↔ ∃ g : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ k, g k ∈ (![specialUnitaryGroup (Fin 2) ℂ, torusHalfLine] :
        Fin 2 → Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) k) ∧ Z = blockDiagonal g :=
  mem_map_blockDiagonalRingHom_pi _ Z

theorem halfLineExtension_le_unitaryGroup :
    halfLineExtension ≤ unitaryGroup (Fin 2 × Fin 2) ℂ := fun Z hZ => by
  obtain ⟨g, hg, rfl⟩ := (mem_halfLineExtension_iff Z).1 hZ
  refine blockDiagonal_mem_unitaryGroup fun k => ?_
  fin_cases k
  · exact (mem_specialUnitaryGroup_iff.1 (hg 0)).1
  · exact torusHalfLine_le_unitaryGroup (hg 1)

theorem isConnected_halfLineExtension :
    IsConnected (halfLineExtension : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := by
  have hS : IsConnected (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    haveI := simplyConnectedSpace_specialUnitaryGroup_two
    exact isConnected_iff_connectedSpace.2 inferInstance
  have hc : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × ℝ =>
      blockDiagonal ![p.1, torusLine p.2] := by
    refine Continuous.matrix_blockDiagonal (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_fst
    · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
  convert (hS.prod (isConnected_Ici (a := (0 : ℝ)))).image _ hc.continuousOn using 1
  ext Z
  rw [SetLike.mem_coe, mem_halfLineExtension_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha, hga⟩ := hg 1
    refine ⟨(g 0, a), ⟨hg 0, ha⟩, ?_⟩
    show blockDiagonal ![g 0, torusLine a] = blockDiagonal g
    congr 1
    funext k
    fin_cases k
    · rfl
    · exact hga
  · rintro ⟨⟨U, a⟩, ⟨hU, ha⟩, rfl⟩
    refine ⟨![U, torusLine a], fun k => ?_, rfl⟩
    fin_cases k
    · exact hU
    · exact ⟨a, ha, rfl⟩

theorem not_isClosed_halfLineExtension :
    ¬ IsClosed (halfLineExtension : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) := fun h => by
  have hc := isCompact_unitaryGroup.of_isClosed_subset h halfLineExtension_le_unitaryGroup
  have h1 : blockDiagonal ![1, torusLine 1] ∈ halfLineExtension := by
    refine (mem_halfLineExtension_iff _).2 ⟨_, fun k => ?_, rfl⟩
    fin_cases k
    · exact one_mem _
    · exact ⟨1, zero_le_one (α := ℝ), rfl⟩
  obtain ⟨b, hb, hb1, -⟩ := exists_inv_mem_of_isCompact
    (fun g hg => isUnit_of_mem_unitaryGroup (halfLineExtension_le_unitaryGroup hg)) hc h1
  obtain ⟨g, hg, rfl⟩ := (mem_halfLineExtension_iff b).1 hb
  rw [← blockDiagonal_mul, ← blockDiagonal_one] at hb1
  obtain ⟨a, ha, hga⟩ := hg 1
  have := congrFun (blockDiagonal_injective hb1) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.one_apply] at this
  rw [← hga, ← torusLine_add] at this
  have := eq_zero_of_torusLine_eq_one this
  linarith [Set.mem_Ici.1 ha]

/-- The embedding of the first block, linear over the reals. -/
def firstBlock : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun X := blockDiagonal (Pi.single 0 X)
  map_add' X Y := by rw [Pi.single_add, blockDiagonal_add]
  map_smul' c X := by rw [Pi.single_smul, blockDiagonal_smul, RingHom.id_apply]

theorem lieAlgebra_halfLineExtension :
    lieAlgebra halfLineExtension =
      firstBlock '' lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [lieAlgebra_blockDiagonal _ halfLineExtension mem_halfLineExtension_iff]
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨X 0, hX 0, ?_⟩
    show blockDiagonal (Pi.single 0 (X 0)) = blockDiagonal X
    congr 1
    funext k
    fin_cases k
    · simp
    · have : X 1 ∈ lieAlgebra torusHalfLine := hX 1
      rw [lieAlgebra_torusHalfLine, Set.mem_singleton_iff] at this
      simp [this]
  · rintro ⟨X, hX, rfl⟩
    refine ⟨Pi.single 0 X, fun k => ?_, rfl⟩
    fin_cases k
    · simpa using hX
    · show (Pi.single 0 X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) 1 ∈ lieAlgebra torusHalfLine
      rw [lieAlgebra_torusHalfLine]
      simp

theorem firstBlock_injective : Function.Injective firstBlock := fun X Y h => by
  simpa using congrFun (blockDiagonal_injective h) 0

theorem firstBlock_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    firstBlock X * firstBlock Y = firstBlock (X * Y) := by
  show blockDiagonal _ * blockDiagonal _ = blockDiagonal _
  rw [← blockDiagonal_mul]
  congr 1
  funext k
  fin_cases k <;> simp

theorem exists_mul_ne_mul_lieAlgebra_halfLineExtension :
    ∃ X ∈ lieAlgebra halfLineExtension, ∃ Y ∈ lieAlgebra halfLineExtension, X * Y ≠ Y * X := by
  rw [lieAlgebra_halfLineExtension]
  obtain ⟨X, hX, Y, hY, h⟩ := exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup_two
  refine ⟨_, ⟨X, hX, rfl⟩, _, ⟨Y, hY, rfl⟩, fun hc => h (firstBlock_injective ?_)⟩
  rw [← firstBlock_mul, ← firstBlock_mul, hc]

theorem eq_bot_or_eq_of_ideal_lieAlgebra_halfLineExtension
    (I : Submodule ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hI : (I : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ⊆ lieAlgebra halfLineExtension)
    (hid : ∀ X ∈ lieAlgebra halfLineExtension, ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ (I : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
      lieAlgebra halfLineExtension := by
  rw [lieAlgebra_halfLineExtension] at *
  have himg : (I : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
      firstBlock '' (I.comap firstBlock) := by
    refine Set.Subset.antisymm (fun Z hZ => ?_) (Set.image_subset_iff.2 fun X hX => hX)
    obtain ⟨X, -, rfl⟩ := hI hZ
    exact ⟨X, hZ, rfl⟩
  rcases eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup_two (I.comap firstBlock)
      (fun X hX => firstBlock_injective.mem_set_image.1 (hI hX))
      (fun X hX Y hY => by
        have := hid _ ⟨X, hX, rfl⟩ _ hY
        rw [firstBlock_mul, firstBlock_mul, ← map_sub] at this
        exact this) with h | h
  · left
    refine SetLike.coe_injective ?_
    rw [himg, h]
    simp
  · right
    rw [himg, h]

end Gauge

end

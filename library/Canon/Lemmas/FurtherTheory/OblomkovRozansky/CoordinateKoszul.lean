import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.Space

/-!
# The Koszul factorization of the coordinate of `X`

For `GL₁` the potential of `𝒳_2` vanishes, and the trace of `X` is a coordinate on which only `T_sc`
acts.  Multiplication by it is the differential of a factorization.

## Main definitions

* `FurtherTheory.coordinateKoszul`: the factorization.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

theorem potential_one (z : (configurationSpace 1 2).Point) : potential 1 z = 0 := by
  have hY : ∀ k, z.Y k = 0 := fun k => by
    ext i j
    rw [Subsingleton.elim i j]
    exact z.Y_strict k j j le_rfl
  simp [potential, hY]

/-- The character `λ² μ`. -/
def coordinateCharacter : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂˣ where
  toFun h := h.2.2.1 ^ 2 * h.2.2.2
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, mul_mul_mul_comm]

theorem coordinateCharacter_inv_mem : (fun h => ((coordinateCharacter h)⁻¹ : ℂ)) ∈
    equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := by
  have h₁ : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 2 => (h.2.2.1 : ℂ)⁻¹) ∈
      equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := Algebra.subset_adjoin (Or.inr (by simp))
  have h₂ : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 2 => (h.2.2.2 : ℂ)⁻¹) ∈
      equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := Algebra.subset_adjoin (Or.inr (by simp))
  convert mul_mem (pow_mem h₁ 2) h₂ using 1
  funext h
  simp [coordinateCharacter, mul_comm]

/-- The action `(a, b) ↦ (a, λ⁻² μ⁻¹ b)`. -/
def coordinateRep : Representation ℂ (EquivGroup (GL (Fin 1) ℂ) 1 2) (ℂ × ℂ) where
  toFun h := LinearMap.id.prodMap ((coordinateCharacter h : ℂ)⁻¹ • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_comm]

/-- Only `T_sc` acts. -/
theorem coordinateRep_eq_one {h : EquivGroup (GL (Fin 1) ℂ) 1 2} (h' : h.2.2 = 1) :
    coordinateRep h = 1 := by
  ext <;> simp [coordinateRep, coordinateCharacter, h']

theorem isRationalRep_coordinateRep : IsRationalRep (regularFunctions (Fin 1) ℂ) coordinateRep :=
  fun v => by
    convert add_mem (smul_vec_mem_regularMaps
        (Subalgebra.one_mem (equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2)) (v.1, (0 : ℂ)))
      (smul_vec_mem_regularMaps coordinateCharacter_inv_mem ((0 : ℂ), v.2)) using 1
    funext h
    ext <;> simp [coordinateRep]

/-- The multiplication by the trace of `X`, from the even to the odd part. -/
def coordinateMap (z : (configurationSpace 1 2).Point) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  z.X.trace • (LinearMap.inr ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)

theorem coordinateMap_apply (z : (configurationSpace 1 2).Point) (w : ℂ × ℂ) :
    coordinateMap z w = (0, z.X.trace * w.1) := by
  ext <;> simp [coordinateMap]

theorem coordinateMap_eq_zero {z : (configurationSpace 1 2).Point} (h : z.X.trace = 0) :
    coordinateMap z = 0 := by
  rw [coordinateMap, h, zero_smul]

theorem trace_smul (s : EquivGroup (GL (Fin 1) ℂ) 1 2) (z : (configurationSpace 1 2).Point) :
    (s • z).X.trace = ((s.2.2.1 : ℂ) ^ 2)⁻¹ * z.X.trace := by
  show (((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (s.1.val * z.X * (s.1⁻¹).val)).trace = _
  rw [Matrix.trace_smul, Matrix.trace_units_conj]
  simp

theorem trace_mem : (fun z : (configurationSpace 1 2).Point => z.X.trace) ∈
    (configurationSpace 1 2).ring := by
  rw [show (fun z : (configurationSpace 1 2).Point => z.X.trace) = fun z => z.X 0 0 from
    funext fun z => Matrix.trace_fin_one z.X]
  exact X_mem_configRing 0 0

theorem coordinateMap_smul (s : EquivGroup (GL (Fin 1) ℂ) 1 2)
    (z : (configurationSpace 1 2).Point) (w : ℂ × ℂ) :
    coordinateMap (s • z) (coordinateRep s w) =
      (s.2.2.2 : ℂ) • coordinateRep s (coordinateMap z w) := by
  have h₁ := s.2.2.1.ne_zero
  have h₂ := s.2.2.2.ne_zero
  ext
  · simp [coordinateMap, coordinateRep]
  · simp [coordinateMap, coordinateRep, coordinateCharacter, trace_smul]
    field_simp

/-- For `GL₁`, the factorization of zero with the multiplication by the coordinate of `X` as
differential. -/
def coordinateKoszul : MixedFactorization (configurationSpace 1 2) (potential 1) :=
  EquivariantFactorization.ofStrict (configurationSpace 1 2) _ coordinateRep
    isRationalRep_coordinateRep (LinearMap.id.prodMap (-LinearMap.id)) (fun w => by simp)
    (fun h w => by ext <;> simp [coordinateRep]) coordinateMap
    (fun w => by
      rw [show (fun z => coordinateMap z w) = fun z => z.X.trace • ((0 : ℂ), w.1) from
        funext fun z => by simp [coordinateMap]]
      exact smul_vec_mem_regularMaps trace_mem ((0 : ℂ), w.1))
    (fun z w => by simp [coordinateMap])
    (fun s z w => coordinateMap_smul _ z w)
    (fun a => (lt_irrefl _ (Subsingleton.elim a.row a.col ▸ a.row_lt_col)).elim)
    (fun z w => by simp [coordinateMap, potential_one z])

end FurtherTheory

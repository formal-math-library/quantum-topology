/-
The unitary matrices of size two with determinant one or minus one.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.SimpleGroup

/-!
# A group with two simply connected components

The unitary `2 × 2` matrices with determinant `1` or `-1` form a compact group
`Gauge.unitaryDetSign` with the Lie algebra of `SU(2)`.  Its components are `SU(2)` and
`i SU(2)`: every loop in it is contractible, but it is not simply connected, for it is not
connected.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace Gauge

/-- The group of the unitary `2 × 2` matrices with determinant `1` or `-1`. -/
def unitaryDetSign : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {U | U ∈ unitaryGroup (Fin 2) ℂ ∧ (U.det = 1 ∨ U.det = -1)}
  one_mem' := ⟨one_mem _, Or.inl det_one⟩
  mul_mem' := by
    rintro U V ⟨hU, hU'⟩ ⟨hV, hV'⟩
    refine ⟨mul_mem hU hV, ?_⟩
    rw [det_mul]
    rcases hU' with h | h <;> rcases hV' with h' | h' <;> simp [h, h']

/-- The unitary matrices with determinant `1` or `-1` are invertible. -/
theorem isUnit_of_mem_unitaryDetSign {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryDetSign) :
    IsUnit U :=
  isUnit_of_mem_unitaryGroup hU.1

/-- The group of the unitary `2 × 2` matrices with determinant `1` or `-1` is compact. -/
theorem isCompact_unitaryDetSign :
    IsCompact (unitaryDetSign : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h : (unitaryDetSign : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      (unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
        (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) ⁻¹' {1, -1} := rfl
  rw [h]
  exact isCompact_unitaryGroup.inter_right
    ((Set.toFinite _).isClosed.preimage continuous_id.matrix_det)

/-- The group of the unitary `2 × 2` matrices with determinant `1` or `-1` has the Lie algebra
of `SU(2)`. -/
theorem lieAlgebra_unitaryDetSign :
    lieAlgebra unitaryDetSign = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  ext X
  refine ⟨fun hX t => ?_, fun hX t => ?_⟩
  · obtain ⟨h1, h2⟩ := hX (t / 2)
    have h : NormedSpace.exp (t • X) =
        NormedSpace.exp ((t / 2) • X) * NormedSpace.exp ((t / 2) • X) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
    rw [h, mem_specialUnitaryGroup_iff, det_mul]
    refine ⟨mul_mem h1 h1, ?_⟩
    rcases h2 with h2 | h2 <;> simp [h2]
  · have h := mem_specialUnitaryGroup_iff.mp (hX t)
    exact ⟨h.1, Or.inl h.2⟩

/-- The group of the unitary `2 × 2` matrices with determinant `1` or `-1` is not connected. -/
theorem not_preconnectedSpace_unitaryDetSign : ¬ PreconnectedSpace unitaryDetSign := by
  intro h
  have hc : Continuous fun U : unitaryDetSign => (U : Matrix (Fin 2) (Fin 2) ℂ).det.re :=
    Complex.continuous_re.comp continuous_subtype_val.matrix_det
  have hD : (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryDetSign := by
    refine ⟨?_, Or.inr (by simp [det_diagonal])⟩
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have h0 : (0 : ℝ) ∈ Set.range fun U : unitaryDetSign =>
      (U : Matrix (Fin 2) (Fin 2) ℂ).det.re := by
    refine mem_range_of_exists_le_of_exists_ge hc ⟨⟨_, hD⟩, ?_⟩ ⟨1, ?_⟩
    · simp [det_diagonal]
    · simp
  obtain ⟨U, hU⟩ := h0
  rcases U.2.2 with h2 | h2 <;> simp [h2] at hU

/-- The group of the unitary `2 × 2` matrices with determinant `1` or `-1` is not simply
connected. -/
theorem not_simplyConnectedSpace_unitaryDetSign : ¬ SimplyConnectedSpace unitaryDetSign :=
  fun _ => not_preconnectedSpace_unitaryDetSign inferInstance

/-- The determinant is constant along a path of unitary matrices with determinant `1` or `-1`. -/
theorem det_eq_of_path_unitaryDetSign {U V : unitaryDetSign} (p : Path U V) (t : unitInterval) :
    (p t : Matrix (Fin 2) (Fin 2) ℂ).det = (U : Matrix (Fin 2) (Fin 2) ℂ).det := by
  have hc : Continuous fun s => (p s : Matrix (Fin 2) (Fin 2) ℂ).det :=
    (continuous_subtype_val.comp p.continuous).matrix_det
  have h := isPreconnected_univ.constant_of_mapsTo (Set.toFinite ({1, -1} : Set ℂ)).isDiscrete
    hc.continuousOn (fun s _ => (p s).2.2) (Set.mem_univ t) (Set.mem_univ 0)
  simpa using h

/-- Multiplication by a complex number `c` of norm one with `c ^ 2 = 1` or `c ^ 2 = -1`, as a map
from `SU(2)` to the group of the unitary `2 × 2` matrices with determinant `1` or `-1`. -/
def smulSpecialUnitary (c : ℂ) (hc : c * star c = 1) (hc2 : c ^ 2 = 1 ∨ c ^ 2 = -1) :
    C(specialUnitaryGroup (Fin 2) ℂ, unitaryDetSign) where
  toFun W := ⟨c • (W : Matrix (Fin 2) (Fin 2) ℂ), by
    obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.mp W.2
    refine ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hc, one_smul]
      exact mem_unitaryGroup_iff.mp h1
    · rwa [det_smul, h2, mul_one, Fintype.card_fin]⟩
  continuous_toFun := (continuous_subtype_val.const_smul c).subtype_mk _

/-- A unitary `2 × 2` matrix with determinant `c ^ 2` is `c` times a matrix of `SU(2)`. -/
theorem star_smul_mem_specialUnitaryGroup {c : ℂ} (hc : c * star c = 1)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hdet : U.det = c ^ 2) :
    star c • U ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, star_star, smul_mul_smul_comm, mul_comm, hc, one_smul]
    exact mem_unitaryGroup_iff.mp hU
  · rw [det_smul, hdet, Fintype.card_fin, ← mul_pow, mul_comm, hc, one_pow]

/-- The components of the group of the unitary `2 × 2` matrices with determinant `1` or `-1` are
simply connected: paths with the same ends are homotopic. -/
theorem homotopic_unitaryDetSign {U V : unitaryDetSign} (p q : Path U V) : p.Homotopic q := by
  obtain ⟨c, hc, hc2, hU⟩ : ∃ c : ℂ, c * star c = 1 ∧ (c ^ 2 = 1 ∨ c ^ 2 = -1) ∧
      (U : Matrix (Fin 2) (Fin 2) ℂ).det = c ^ 2 := by
    rcases U.2.2 with h | h
    · exact ⟨1, by simp, by simp, by simp [h]⟩
    · exact ⟨Complex.I, by simp, by simp, by simp [h]⟩
  have hV : (V : Matrix (Fin 2) (Fin 2) ℂ).det = c ^ 2 := by
    rw [← hU, ← det_eq_of_path_unitaryDetSign p 1, p.target]
  have hmem (r : Path U V) (t : unitInterval) :
      star c • (r t : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ :=
    star_smul_mem_specialUnitaryGroup hc (r t).2.1
      ((det_eq_of_path_unitaryDetSign r t).trans hU)
  let lift (r : Path U V) : Path
      (⟨_, star_smul_mem_specialUnitaryGroup hc U.2.1 hU⟩ : specialUnitaryGroup (Fin 2) ℂ)
      ⟨_, star_smul_mem_specialUnitaryGroup hc V.2.1 hV⟩ :=
    { toFun := fun t => ⟨_, hmem r t⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp r.continuous).const_smul (star c)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hsmul (W : unitaryDetSign) : c • star c • (W : Matrix (Fin 2) (Fin 2) ℂ) = W := by
    rw [smul_smul, hc, one_smul]
  have := simplyConnectedSpace_specialUnitaryGroup_two
  have h := ((SimplyConnectedSpace.paths_homotopic (lift p) (lift q)).map
    (smulSpecialUnitary c hc hc2)).pathCast (Subtype.ext (hsmul U).symm)
    (Subtype.ext (hsmul V).symm)
  have hlift (r : Path U V) : ((lift r).map (smulSpecialUnitary c hc hc2).continuous).cast
      (Subtype.ext (hsmul U).symm) (Subtype.ext (hsmul V).symm) = r :=
    Path.ext (funext fun t => Subtype.ext (hsmul (r t)))
  rwa [hlift, hlift] at h

end Gauge

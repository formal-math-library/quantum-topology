/-
State spaces over the integers and over the rationals.
-/
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# From integral to rational state spaces

The pairings of foams have integral coefficients, so the state space over `ℤ` embeds into the one
over `ℚ`, every rational class has an integral multiple in it, and the degrees agree.

* `GlFoam.symPolyRat`: an integral symmetric polynomial as a rational one.
* `GlFoam.StateSpace.toRat`: the map of state spaces, semilinear over `GlFoam.symPolyRat`.
* `GlFoam.StateSpace.toRat_injective`, `GlFoam.StateSpace.exists_zsmul_eq_toRat`: it is injective
  and onto up to integers.
* `GlFoam.StateSpace.toRat_mem_part_iff`: it reflects degrees.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

variable (N : ℕ)

/-- A symmetric polynomial with integer coefficients as one with rational coefficients. -/
noncomputable def symPolyRat : SymPoly N ℤ →+* SymPoly N ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ)).comp
      (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom).codRestrict _
    fun p e => by
      show MvPolynomial.rename e (MvPolynomial.map (Int.castRingHom ℚ) p.1) = _
      rw [← MvPolynomial.map_rename, p.2 e]
      rfl

/-- Rational coefficients lose nothing. -/
theorem symPolyRat_injective : Function.Injective (symPolyRat N) := fun _ _ h =>
  Subtype.ext (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    (congrArg Subtype.val h))

/-- The rational value of a foam is the integral one. -/
theorem symPolyRat_polynomialValue {α : Type} [DecidableEq α] (F : DecoratedFoam α) :
    symPolyRat N (F.polynomialValue N ℤ) = F.polynomialValue N ℚ := by
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom ℚ)
    (MvPolynomial.map (Int.castRingHom ℤ) (F.integralValue N).1) = _
  rw [MvPolynomial.map_map]
  congr 1

/-- A rational polynomial has a multiple by a non-zero integer with integral coefficients. -/
theorem exists_zsmul_eq_map (p : MvPolynomial (Fin N) ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ p', MvPolynomial.map (Int.castRingHom ℚ) p' = m • p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨a.den, by exact_mod_cast a.den_ne_zero, MvPolynomial.monomial d a.num, ?_⟩
    rw [MvPolynomial.map_monomial, ← map_zsmul]
    congr 1
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
    rfl
  | add p q hp hq =>
    obtain ⟨m, hm, p', hp⟩ := hp
    obtain ⟨m', hm', q', hq⟩ := hq
    refine ⟨m * m', mul_ne_zero hm hm', m' • p' + m • q', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hp, hq, smul_add, ← mul_smul, ← mul_smul, mul_comm m' m]

/-- A rational symmetric polynomial has a multiple by a non-zero integer with integral
coefficients, of the same degree and with as small a support. -/
theorem exists_zsmul_eq_symPolyRat (p : SymPoly N ℚ) :
    ∃ (m : ℤ) (p' : SymPoly N ℤ), m ≠ 0 ∧ symPolyRat N p' = m • p ∧
      (∀ d, p.1.IsHomogeneous d → p'.1.IsHomogeneous d) ∧
      (MvPolynomial.constantCoeff p.1 = 0 → MvPolynomial.constantCoeff p'.1 = 0) := by
  obtain ⟨m, hm, p', hp'⟩ := exists_zsmul_eq_map N p.1
  have hinj := MvPolynomial.map_injective (σ := Fin N) _ (Int.castRingHom ℚ).injective_int
  have hsym : p'.IsSymmetric := fun e => hinj <| by
    rw [MvPolynomial.map_rename, hp', map_zsmul, p.2 e]
  refine ⟨m, ⟨p', hsym⟩, hm, Subtype.ext hp', fun d hd => ?_, fun h0 => ?_⟩
  · refine MvPolynomial.IsHomogeneous.of_map (f := Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int ?_
    rw [hp']
    exact (MvPolynomial.homogeneousSubmodule (Fin N) ℚ d).smul_of_tower_mem m hd
  · have h := congrArg MvPolynomial.constantCoeff hp'
    rw [MvPolynomial.constantCoeff_map, map_zsmul, h0, smul_zero] at h
    exact (Int.castRingHom ℚ).injective_int (h.trans (map_zero _).symm)

namespace StateSpace

variable {N} {Γ Γ' : PlaneWeb}

/-- An integral combination of foams as a rational one. -/
noncomputable def combinationToRat (α : Type) :
    (α →₀ SymPoly N ℤ) →ₛₗ[symPolyRat N] α →₀ SymPoly N ℚ where
  toFun u := u.mapRange (symPolyRat N) (map_zero _)
  map_add' := Finsupp.mapRange_add fun a b => map_add (symPolyRat N) a b
  map_smul' a u := Finsupp.ext fun x => map_mul (symPolyRat N) a (u x)

/-- A single foam with a coefficient. -/
theorem combinationToRat_single {α : Type} (x : α) (a : SymPoly N ℤ) :
    combinationToRat α (Finsupp.single x a) = Finsupp.single x (symPolyRat N a) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- The pairing with rational coefficients extends the integral one. -/
theorem foamPairing_combinationToRat (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ)
    (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℤ) :
    foamPairing N ℚ Γ (combinationToRat _ u) (combinationToRat _ v) =
      symPolyRat N (foamPairing N ℤ Γ u v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | single F a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | single G b =>
      simp [combinationToRat_single, foamPairing, symPolyRat_polynomialValue]

/-- A combination of foams null over the integers is null over the rationals. -/
theorem ker_foamPairing_le_comap_combinationToRat (Γ : PlaneWeb) :
    LinearMap.ker (foamPairing N ℤ Γ) ≤
      (LinearMap.ker (foamPairing N ℚ Γ)).comap (combinationToRat _) := fun u hu => by
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun G b => ?_
  rw [← mul_one b, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
    ← map_one (symPolyRat N), ← combinationToRat_single, foamPairing_combinationToRat,
    LinearMap.mem_ker.1 hu]
  simp

/-- An integral class as a rational one. -/
noncomputable def toRat (N : ℕ) (Γ : PlaneWeb) : StateSpace N ℤ Γ →ₛₗ[symPolyRat N] StateSpace N ℚ Γ :=
  Submodule.mapQ _ _ (combinationToRat _) (ker_foamPairing_le_comap_combinationToRat Γ)

/-- The class of a foam. -/
theorem toRat_foamClass (F : FoamBetween PlaneWeb.empty Γ) :
    toRat N Γ (foamClass N ℤ F) = foamClass N ℚ F := by
  simp [toRat, foamClass, combinationToRat_single]

/-- **The integral state space embeds.** -/
theorem toRat_injective : Function.Injective (toRat N Γ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [toRat, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hx
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun G b => symPolyRat_injective N ?_
    rw [← foamPairing_combinationToRat, hx]
    simp

/-- The maps of foams commute with the passage to rational coefficients. -/
theorem toRat_foamMap (W : FoamBetween Γ Γ') (x : StateSpace N ℤ Γ) :
    toRat N Γ' (foamMap N ℤ W x) = foamMap N ℚ W (toRat N Γ x) := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp only [Submodule.Quotient.mk_add, map_add, hu, hu']
    | single F a =>
      simp [toRat, foamMap, combinationToRat_single]

/-- Every rational class has a multiple by a non-zero integer that is integral. -/
theorem exists_zsmul_eq_toRat (y : StateSpace N ℚ Γ) :
    ∃ (m : ℤ) (x : StateSpace N ℤ Γ), m ≠ 0 ∧ toRat N Γ x = m • y := by
  induction y using Submodule.Quotient.induction_on with
  | H u =>
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | add u u' hu hu' =>
      obtain ⟨m, x, hm, hx⟩ := hu
      obtain ⟨m', x', hm', hx'⟩ := hu'
      refine ⟨m * m', m' • x + m • x', mul_ne_zero hm hm', ?_⟩
      rw [map_add, map_zsmul, map_zsmul, hx, hx', Submodule.Quotient.mk_add, smul_add,
        ← mul_smul, ← mul_smul, mul_comm m' m]
    | single F a =>
      obtain ⟨m, a', hm, ha, -⟩ := exists_zsmul_eq_symPolyRat N a
      refine ⟨m, Submodule.Quotient.mk (Finsupp.single F a'), hm, ?_⟩
      rw [toRat, Submodule.mapQ_apply, combinationToRat_single, ha, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single]

/-- Degrees are kept. -/
theorem toRat_mem_part {j : ℤ} {x : StateSpace N ℤ Γ} (hx : x ∈ part N ℤ Γ j) :
    toRat N Γ x ∈ part N ℚ Γ j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, d, F, hp, hF, hj, rfl⟩ := hx
    refine Submodule.subset_span ⟨symPolyRat N p, d, F, hp.map _, hF, hj, ?_⟩
    rw [LinearMap.map_smulₛₗ, toRat_foamClass]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_zsmul]; exact (part N ℚ Γ j).smul_of_tower_mem a hx

/-- **A class has the degree of its rational image.** -/
theorem toRat_mem_part_iff {j : ℤ} {x : StateSpace N ℤ Γ} :
    toRat N Γ x ∈ part N ℚ Γ j ↔ x ∈ part N ℤ Γ j := by
  refine ⟨fun h => ?_, toRat_mem_part⟩
  have hx : x ∈ ⨆ i, part N ℤ Γ i := by rw [iSup_part]; trivial
  rw [iSup_split_single (part N ℤ Γ) j, Submodule.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have hb' : toRat N Γ b ∈ ⨆ (i) (_ : i ≠ j), part N ℚ Γ i := by
    clear h
    induction hb using Submodule.iSup_induction' with
    | mem i y hy =>
      rcases eq_or_ne i j with rfl | hi
      · simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hy
        rw [hy, map_zero]
        exact zero_mem _
      · rw [iSup_pos hi] at hy
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (toRat_mem_part hy))
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  rw [map_add, add_mem_cancel_left (toRat_mem_part ha)] at h
  have hb0 : toRat N Γ b = 0 := Submodule.disjoint_def.1 (iSupIndep_part N ℚ Γ j) _ h hb'
  rw [toRat_injective (hb0.trans (map_zero (toRat N Γ)).symm), add_zero]
  exact ha

end StateSpace

end GlFoam

/-
The theta functions of rank two on a surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Theta functions of rank two in genus two

The right-angled hexagon gives a point of Teichmüller space in genus two.  The moduli space of rank
two is there a projective space of dimension three, so that the theta functions of level `k` are the
forms of degree `k` in four variables.

## Main results

* `FurtherNotions.ThetaIdentification.isTeichmullerPoint_extensionRep`
* `FurtherNotions.ThetaIdentification.finrank_verlindeFibre`
* `FurtherNotions.ThetaIdentification.exists_linearEquiv_ne_smul`: a linear automorphism that keeps a
  linear form and is no scalar.
* `FurtherNotions.ThetaIdentification.exists_toModuli_ne`: two irreducible classes.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection Module QuantumRep.SUn
open scoped MatrixGroups

namespace FurtherNotions.ThetaIdentification

/-- The group of the right-angled hexagon gives a point of Teichmüller space. -/
theorem isTeichmullerPoint_extensionRep : IsTeichmullerPoint Hexagon.extensionRep :=
  ⟨Hexagon.extensionRep_centre, Hexagon.extensionRep_comap_center,
    Hexagon.discreteTopology_range_extensionRep,
    (mul_pos two_pos Real.pi_pos).trans Hexagon.extensionArea_bounds.1⟩

/-- The number of the monomials of degree `d` in `n` variables. -/
theorem finrank_homogeneousSubmodule (n d : ℕ) :
    finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ d) = n.multichoose d := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have hfin : {m : Fin n →₀ ℕ | m.degree = d} =
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag d : Set (Fin n →₀ ℕ)) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hfin, LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _),
    finrank_finsupp_self]
  simp [Finset.card_finsuppAntidiag_nat_eq_multichoose]

variable (Q : QuantumModuli 2 2 0) (k : ℕ+) {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  (hh : IsTeichmullerPoint h)

/-- **The theta functions of rank two in genus two**: at level `k` they have the dimension
`(k + 3) (k + 2) (k + 1) / 6`. -/
theorem finrank_verlindeFibre :
    finrank ℂ (Q.verlindeFibre k h hh) = ((k : ℕ) + 3).choose 3 := by
  obtain ⟨F⟩ := (hasProjectiveFrames_genusTwo Q).nonempty h hh
  have := nonempty_irrTotal Q
  rw [F.finrank_verlindeFibre rfl, finrank_homogeneousSubmodule, Nat.multichoose_eq,
    show 4 + (k : ℕ) - 1 = k + 3 by omega, Nat.choose_symm_add]

/-- The theta functions of rank two in genus two are no line. -/
theorem two_le_finrank_verlindeFibre : 2 ≤ finrank ℂ (Q.verlindeFibre k h hh) := by
  rw [finrank_verlindeFibre]
  exact (show 2 ≤ (1 + 3).choose 3 by decide).trans
    (Nat.choose_le_choose 3 (Nat.add_le_add_right (one_le (a := k)) 3))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On a space of dimension at least two a linear form has a zero that is not zero. -/
theorem exists_ne_zero_apply_eq_zero (hV : 2 ≤ finrank ℂ V) (μ : Dual ℂ V) :
    ∃ v, v ≠ 0 ∧ μ v = 0 := by
  by_contra! h0
  have : FiniteDimensional ℂ V := .of_finrank_pos (by omega)
  have h1 := LinearMap.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero μ).2 fun v hv => by_contra fun h => h0 v h hv)
  rw [finrank_self] at h1
  omega

/-- A space of dimension at least two has an automorphism that keeps a linear form and is no
scalar. -/
theorem exists_linearEquiv_ne_smul (hV : 2 ≤ finrank ℂ V) (μ : Dual ℂ V) :
    ∃ T : V ≃ₗ[ℂ] V, (∀ v, μ (T v) = μ v) ∧ ∀ a : ℂ, ∃ v, T v ≠ a • v := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (by omega)
  obtain ⟨v, hv, hμ⟩ := exists_ne_zero_apply_eq_zero hV μ
  obtain ⟨f, hf, hfv : f v = 0⟩ := exists_ne_zero_apply_eq_zero (V := Dual ℂ V)
    (hV.trans_eq Subspace.dual_finrank_eq.symm) (Dual.eval ℂ V v)
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hf
  refine ⟨LinearEquiv.transvection hfv, fun u => ?_, fun a => ?_⟩
  · simp [LinearMap.transvection.apply, hμ]
  · by_contra! h1
    have h2 : v = a • v := by simpa [LinearMap.transvection.apply, hfv] using h1 v
    have ha : a = 1 := by_contra fun ha => hv ((smul_eq_zero.1
      (show (a - 1) • v = 0 by rw [sub_smul, ← h2, one_smul, sub_self])).resolve_left
        (sub_ne_zero.2 ha))
    have h3 := h1 w
    rw [ha, one_smul, LinearEquiv.transvection.apply, add_eq_left] at h3
    exact hv ((smul_eq_zero.1 h3).resolve_left hw)

/-- In rank and genus two there are two irreducible classes. -/
theorem exists_toModuli_ne : ∃ ρ ρ' : IrreducibleRep 2 2 0, ρ.toModuli ≠ ρ'.toModuli := by
  by_contra! h0
  obtain ⟨Q⟩ := nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p₀⟩ := nonempty_irrTotal Q
  obtain ⟨s, hs, hs0⟩ := exists_ne_zero_apply_eq_zero
    (two_le_finrank_verlindeFibre Q 1 isTeichmullerPoint_extensionRep)
    ((LinearMap.proj p₀).comp (Submodule.subtype _))
  refine hs (Subtype.ext (funext fun p => ?_))
  obtain ⟨ρ, hρ, hp⟩ := p.2
  obtain ⟨ρ₀, hρ₀, hp₀⟩ := p₀.2
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 p₀.1).1
    (hp.symm.trans ((congrArg Subtype.val (h0 ⟨ρ, hρ⟩ ⟨ρ₀, hρ₀⟩)).trans hp₀))
  have h1 : s.1 p₀ = 0 := hs0
  rw [← s.2.1.2 c p p₀ hc, h1, zero_mul]
  rfl

end FurtherNotions.ThetaIdentification

end

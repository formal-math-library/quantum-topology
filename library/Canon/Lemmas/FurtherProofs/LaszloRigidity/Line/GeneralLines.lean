/-
Almost all lines through the flat bundles of a torus consist of irreducible bundles.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.General
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.End
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Existence

/-!
# Lines through the bundles of a torus

Almost all bundles of a torus of monomial representations are in general position.  All bundles on
the lines through them are flat, unitary and irreducible, and those at the ends are monomial.

## Main results

* `LaszloRigidity.ae_prod_lineCharacter_ne`: products of the characters over two cosets.
* `LaszloRigidity.ae_exists_isIrreducibleLine`: the lines consist of irreducible bundles.
-/

open Complex Set Filter Topology FlatConnection Matrix QuantumRep.SUn MeasureTheory
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge LaszloRoute
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} [NeZero N] {h : SurfaceGroupExtension g →* SL(2, ℝ)} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V]
  [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] {ι : RelatorGroup g →* SL(2, ℝ)}
  {d : ZMod N} {ρ₀ : IrreducibleRep g N d} {x : Fin g × Fin 2}

/-- **Products of the characters over two cosets** differ at almost all points of a torus. -/
theorem ae_prod_lineCharacter_ne (hg : 2 ≤ g) (hc : IsProperCocompact ι)
    (hρ : IsMonomial ρ₀ (rotationHom N x))
    (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x)) (p : {p : Fin N × Fin N // p.1 ≠ p.2})
    (k : ZMod N) :
    ∀ᵐ a ∂μ, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ c ∉ AddSubgroup.zmultiples k,
      ∏ y : AddSubgroup.zmultiples k,
          lineCharacter (isMonomial_torusRep hρ ha) (lineSheet p (c + y)) p.1.1 ≠
        ∏ y : AddSubgroup.zmultiples k,
          lineCharacter (isMonomial_torusRep hρ ha) (lineSheet p y) p.1.1 := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Fin g, l ≠ x.1 := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne x.1
  have hlx : (l, (0 : Fin 2)) ≠ x := fun h => hl (congrArg Prod.fst h)
  let γ : (exponentSum N x).ker := ⟨PresentedGroup.of (l, 0), by
    rw [MonoidHom.mem_ker, exponentSum_of, if_neg hlx]⟩
  let L (c : ZMod N) : V →ₗ[ℝ] ℝ := (∑ y : AddSubgroup.zmultiples k,
    phaseDifference γ.1 (lineSheet p (c + y)) (lineSheet p y)).comp
      (form.toLinearMap.restrictScalars ℝ)
  have hp : Function.Injective (lineSheet p) := fun a b h =>
    sub_right_injective ((ZMod.finEquiv N).symm.injective h)
  have hL : ∀ c ∉ AddSubgroup.zmultiples k, L c ≠ 0 := fun c hcH h0 => by
    obtain ⟨q, hq⟩ := exists_form_sub_eq (σ := rotationHom N x) hc x.1
      (fun i y hi => rotationHom_of_ne fun h => hi (congrArg Prod.fst h)) (Equiv.ext fun m =>
        (ZMod.finEquiv N).injective (by
          simp only [Equiv.Perm.mul_apply, finEquiv_rotationHom]
          ring)) fun _ => Pi.single (lineSheet p c) 1
    have h2 : ∀ y : AddSubgroup.zmultiples k,
        phaseDifference γ.1 (lineSheet p (c + y)) (lineSheet p y) q = if y = 0 then 1 else 0 :=
      fun y => by
        refine (hq l 0 hl _ _).trans ?_
        rw [Pi.single_apply, Pi.single_apply, if_neg (c := lineSheet p y = lineSheet p c)
          fun h => hcH (hp h ▸ y.2 : c ∈ AddSubgroup.zmultiples k), sub_zero]
        exact if_congr (by rw [hp.eq_iff, add_eq_left, ZeroMemClass.coe_eq_zero]) rfl rfl
    have h1 := LinearMap.congr_fun h0 (form.symm q)
    simp [L, h2] at h1
  have h3 : ∀ᵐ a ∂μ, ∀ c ∉ AddSubgroup.zmultiples k, exp (L c a * I) ≠
      (∏ y : AddSubgroup.zmultiples k, (lineCharacter hρ (lineSheet p y) p.1.1 γ : ℂ)) /
        ∏ y : AddSubgroup.zmultiples k, (lineCharacter hρ (lineSheet p (c + y)) p.1.1 γ : ℂ) := by
    refine ae_all_iff.2 fun c => ?_
    by_cases hcH : c ∈ AddSubgroup.zmultiples k
    · exact .of_forall fun a h => (h hcH).elim
    · exact (ae_iff.2 (by simpa using measure_setOf_exp_eq μ (hL c hcH) _)).mono fun a h _ => h
  filter_upwards [h3] with a h3 ha c hcH h4
  refine h3 c hcH ((eq_div_iff (Finset.prod_ne_zero_iff.2 fun y _ => Circle.coe_ne_zero _)).2 ?_)
  let f (j : Fin N) : ℝ := phaseDifference γ.1 j p.1.1 (form a)
  have hf : ∀ j, (lineCharacter (isMonomial_torusRep hρ ha) j p.1.1 γ : ℂ) =
      exp (f j * I) * lineCharacter hρ j p.1.1 γ := fun j => by
    rw [coe_lineCharacter, coe_lineCharacter]
    exact entryFactor_torusRep hρ ha ((ker_exponentSum (N := N) x).le γ.2) j _
  have h5 : ∏ y : AddSubgroup.zmultiples k, (exp (f (lineSheet p (c + y)) * I) *
      lineCharacter hρ (lineSheet p (c + y)) p.1.1 γ) = ∏ y : AddSubgroup.zmultiples k,
        (exp (f (lineSheet p y) * I) * lineCharacter hρ (lineSheet p y) p.1.1 γ) := by
    have h5 := congrArg (Circle.coeHom : Circle →* ℂ) (DFunLike.congr_fun h4 γ)
    rw [MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply, map_prod, map_prod] at h5
    exact (Finset.prod_congr rfl fun y _ => (hf _).symm).trans
      (h5.trans (Finset.prod_congr rfl fun y _ => hf _))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h5
  have h6 : exp (L c a * I) * ∏ y : AddSubgroup.zmultiples k, exp (f (lineSheet p y) * I) =
      ∏ y : AddSubgroup.zmultiples k, exp (f (lineSheet p (c + y)) * I) := by
    have h7 : L c a = ∑ y : AddSubgroup.zmultiples k,
        (f (lineSheet p (c + y)) - f (lineSheet p y)) := by
      simp [L, f, phaseDifference]
    rw [← exp_sum, ← exp_sum, ← exp_add, h7, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    push_cast
    rw [Finset.sum_sub_distrib, sub_add_cancel]
  rw [← h6, mul_right_comm, mul_comm] at h5
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun y _ => exp_ne_zero _) h5

/-- **Almost all lines through the bundles of a torus consist of irreducible bundles.** -/
theorem ae_exists_isIrreducibleLine (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hc : IsProperCocompact ι) (hρ : IsMonomial ρ₀ (rotationHom N x))
    (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom N x))
    (hgen : ∀ᵐ a ∂μ, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ p,
      IsGeneralLine h (isMonomial_torusRep hρ ha) p) :
    ∀ᵐ a ∂μ, IsIrreducible (torusTuple ρ₀ (form a)) → ∀ p, ∃ ρ ρ',
      ρ 0 = torusRep ρ₀ (form a) ∧ IsMonomial ρ' (rotationHom N x) ∧
        IsIrreducibleLine h p ρ ρ' := by
  choose S hS h1 using exists_finite_isModification_endWord (N := N) hg hh x
  have h2 : ∀ᵐ a ∂μ, ∀ p, ∀ ha : IsIrreducible (torusTuple ρ₀ (form a)), ∀ i j, i ≠ j →
      kerPhase (isMonomial_torusRep hρ ha) i j ∉ S p :=
    ae_all_iff.2 fun p => ae_kerPhase_notMem μ hg hc hρ form (hS p).countable
  filter_upwards [hgen, h2] with a h3 h4 ha p
  obtain ⟨ρ', hρ', h5⟩ := h1 p _ (isMonomial_torusRep hρ ha) (h4 p ha)
  obtain ⟨ρ, h6, h7⟩ := exists_isIrreducibleLine hg hh (h3 ha p) h5
  exact ⟨ρ, ρ', h6, hρ', h7⟩

end LaszloRigidity

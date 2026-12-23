/-
The periods of a torus of monomial representations, some of which may be reducible.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Diagonal
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Reducible

/-!
# Periods of a torus of monomial representations

The parameters of the forms with trivial phases translate a torus of monomial representations into
itself, up to twists and conjugations with diagonal matrices.  They are a cocompact group, so a
holomorphic function of the irreducible representations with these periods is constant.

## Main results

* `LaszloRigidity.exists_torusRep_add_eq`: the periods.
* `LaszloRigidity.exists_eq_const_torus`: periodic functions are constant.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups Real

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} [NeZero n] {d : ZMod n}

/-- Values that differ from those of a representation by roots of unity and a diagonal matrix are
those of a conjugate of a twist. -/
theorem exists_tuple_conjugate_twistRep {ρ : IrreducibleRep g n d} {a : Tuple g n}
    {M : Fin g × Fin 2 → ℤ} {δ : Fin n → ℝ} (ha : ∀ y i j, (a y).1 i j =
      exp ((2 * π * (M y / n + (δ i - δ j)) : ℝ) * I) * (tuple ρ y).1 i j) :
    ∃ (χ : Fin g × Fin 2 → ZMod n) (κ : Fin n → ℝ) (hκ : ∑ j, κ j = 0),
      tuple (conjugate ⟨phaseMatrix κ, phaseMatrix_mem hκ⟩ (twistRep χ ρ)) = a := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  refine ⟨fun y => M y, fun j => 2 * π * (δ j - (∑ k, δ k) / n), ?_, funext fun y =>
    Subtype.ext (Matrix.ext fun i j => ?_)⟩
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (NeZero.ne _), sub_self, mul_zero]
  have h1 : (((M y : ZMod n).val : ℕ) : ℂ) = _ :=
    congrArg (Int.cast : ℤ → ℂ) ((ZMod.val_intCast (M y)).trans (Int.emod_def _ _))
  change values (tuple _) y i j = _
  rw [values_tuple, holonomy_conjugate, holonomy_twistRep_of, star_phaseMatrix]
  simp only [phaseMatrix]
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, ← values_tuple, ha, smul_eq_mul]
  change _ * (_ * (tuple ρ y).1 i j) * _ = _
  rw [← mul_assoc, mul_right_comm, ← exp_add, ← exp_add]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨-(M y / n), ?_⟩
  push_cast at h1 ⊢
  rw [h1]
  field_simp
  ring

variable {ι : RelatorGroup g →* SL(2, ℝ)} {ρ₀ : IrreducibleRep g n d}

omit [NeZero n] in
/-- The representation of the torus with given values. -/
theorem torusRep_eq {σ : RelatorGroup g →* Equiv.Perm (Fin n)} (hρ : IsMonomial ρ₀ σ)
    {q : permutedForms ι σ} {ρ : IrreducibleRep g n d} (h : tuple ρ = torusTuple ρ₀ q) :
    torusRep ρ₀ q = ρ := irreducibleRep_ext fun y => by
  rw [← values_tuple, ← values_tuple, h, tuple_torusRep hρ (h ▸ isIrreducible_tuple _)]

/-- **The periods of the torus**: the translation by a form with trivial phases is a twist, up to
conjugation with a diagonal matrix. -/
theorem exists_torusRep_add_eq {σ : RelatorGroup g →* Equiv.Perm (Fin n)} (hρ : IsMonomial ρ₀ σ)
    {p q : permutedForms ι σ} (hp : HasTrivialPhases p) (hq : IsIrreducible (torusTuple ρ₀ q)) :
    ∃ (χ : Fin g × Fin 2 → ZMod n) (κ : Fin n → ℝ) (hκ : ∑ j, κ j = 0), torusRep ρ₀ (q + p) =
      conjugate ⟨phaseMatrix κ, phaseMatrix_mem hκ⟩ (twistRep χ (torusRep ρ₀ q)) := by
  obtain ⟨M, δ, hM⟩ := hp
  obtain ⟨χ, κ, hκ, h⟩ := exists_tuple_conjugate_twistRep (ρ := torusRep ρ₀ q)
    (a := torusTuple ρ₀ (q + p)) (M := fun y => -(M (PresentedGroup.of y)).toAdd) (δ := δ)
    fun y i j => by
      rw [tuple_torusRep hρ hq, torusTuple_apply, torusTuple_apply, ← mul_assoc, ← exp_add]
      by_cases hij : i = σ (PresentedGroup.of y) j
      · subst hij
        obtain ⟨m, hm⟩ := hM (PresentedGroup.of y) j
        have h1 := formPhase_add_smul 1 q p (PresentedGroup.of y) (σ (PresentedGroup.of y) j)
        rw [one_smul, one_mul, hm, Fintype.card_fin] at h1
        rw [h1]
        congr 1
        rw [exp_eq_exp_iff_exists_int]
        refine ⟨m, ?_⟩
        push_cast
        ring
      · have h1 : (tuple ρ₀ y).1 i j = 0 := by
          have h2 := hρ (FreeGroup.of y) i j hij
          rwa [← values_tuple] at h2
        rw [h1, mul_zero, mul_zero]
  exact ⟨χ, κ, hκ, torusRep_eq hρ h⟩

universe u

variable {V F : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : Fin g × Fin 2}

/-- The parameters of the forms with trivial phases. -/
def torusPeriods (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x)) : Submodule ℤ V where
  carrier := {a | HasTrivialPhases (form a)}
  add_mem' {a b} ha hb := by
    have h1 := HasTrivialPhases.smul_add ha hb 1
    rwa [Int.cast_one, one_smul, ← map_add] at h1
  zero_mem' := by
    show HasTrivialPhases (form 0)
    rw [map_zero]
    exact hasTrivialPhases_zero
  smul_mem' c a ha := by
    have h1 := HasTrivialPhases.smul_add ha hasTrivialPhases_zero c
    rwa [add_zero, show (c : ℝ) • form a = c • form a from
      Subtype.ext (funext fun z => funext fun j => by simp), ← map_zsmul] at h1

/-- The periods span the space of the parameters. -/
theorem span_torusPeriods (h : IsProperCocompact ι)
    (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x)) :
    Submodule.span ℝ (torusPeriods form : Set V) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have h1 : form a ∈ Submodule.span ℝ
      {q : permutedForms ι (rotationHom n x) | HasTrivialPhases q} := by
    rw [span_hasTrivialPhases (i := 0) h fun j =>
      have ⟨w, hw⟩ := exists_word_rotation x 0 j
      ⟨_, hw⟩]
    trivial
  rw [← form.symm_apply_apply a]
  generalize form a = p at h1
  induction h1 using Submodule.span_induction with
  | mem q hq =>
    refine Submodule.subset_span ?_
    show HasTrivialPhases (form (form.symm q))
    rwa [LinearEquiv.apply_symm_apply]
  | zero => simp
  | add p q _ _ hp hq => exact map_add form.symm p q ▸ add_mem hp hq
  | smul c q _ hq =>
    rw [show c • q = (c : ℂ) • q from Subtype.ext (funext fun z => funext fun j => by simp),
      map_smul, Complex.coe_smul]
    exact Submodule.smul_mem _ c hq

variable [FiniteDimensional ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Functions on the torus are constant** when they are periodic and holomorphic at the
irreducible representations. -/
theorem exists_eq_const_torus (h : IsProperCocompact ι) (hg : 2 ≤ g) (hgn : ¬(g = 2 ∧ n = 2))
    (hρ : IsMonomial ρ₀ (rotationHom n x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x))
    {f : V → F} (hf : ∀ a, IsIrreducible (torusTuple ρ₀ (form a)) → DifferentiableAt ℂ f a)
    (hper : ∀ a l, HasTrivialPhases (form l) → IsIrreducible (torusTuple ρ₀ (form a)) →
      IsIrreducible (torusTuple ρ₀ (form (a + l))) → f (a + l) = f a) :
    ∃ c, ∀ a, IsIrreducible (torusTuple ρ₀ (form a)) → f a = c := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨K, hK, hKΛ⟩ := exists_isCompact_of_span (span_torusPeriods h form)
  obtain ⟨c, hc⟩ := (isThin_reducible form h hg hgn hρ).exists_eq_const (f := f)
    (fun a ha => (hf a (not_not.1 ha)).differentiableWithinAt) hK fun a =>
      have ⟨l, hl, hal⟩ := hKΛ a
      ⟨l, hal, fun b hb hb' => hper b l hl (not_not.1 hb) (not_not.1 hb')⟩
  exact ⟨c, fun a ha => hc a (not_not.2 ha)⟩

end LaszloRigidity

end

import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationFunctors
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Adjoints
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Flag
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Slice

/-!
# The adjoints of the restriction to the upper space

The upper space is reached from `𝒳_2` by one equation at a time, so the restriction of
factorizations to it has a right adjoint, and that has one too: the twisted restriction.

## Main definitions

* `FurtherTheory.upperAdjunction`: the adjunction of the restriction and the push-forward.

## Main results

* `FurtherTheory.exists_upperExtension`: both adjunctions.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

theorem Equation.hasTwistedAdjoints {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {Z S : BorelSpace G R₀ n ℓ} (E : Equation Z S) : HasTwistedAdjoints E.incl E.twist 1 :=
  ⟨E.twist_mem, fun _ hF hs => E.exists_adjoints hF hs⟩

variable {n : ℕ}

/-- The character of the line of the equation at `a`. -/
def normalWeight (a : Root n 1) : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  entryCharacter a * ((MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹

theorem hasTwistedAdjoints_entryLocus (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    HasTwistedAdjoints ((configurationSpace n 2).inclusion (entryLocus A hA))
      (∏ a ∈ A, normalWeight a) A.card := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact hasTwistedAdjoints_inclusion _ fun z a ha => absurd ha (Finset.notMem_empty a)
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      rw [← Finset.mul_prod_erase A _ ha, ← Finset.card_erase_add_one ha, add_comm]
      exact (entryStep (hA := hA) ha hB).hasTwistedAdjoints.comp (ih _ (Finset.erase_ssubset ha) hB)

theorem entryLocus_univ : entryLocus Finset.univ isWideClosed_univ = upperLocus n :=
  SetLike.ext fun z => ⟨fun (h : ∀ a ∈ Finset.univ, slicedEntry a z = 0) i j hij =>
    h ⟨0, j, i, hij⟩ (Finset.mem_univ _), fun h a _ => h a.row_lt_col⟩

theorem prod_normalWeight : ∏ a : Root n 1, normalWeight a = normalCharacter n :=
  MonoidHom.ext fun h => Units.ext (by
    rw [coe_normalCharacter, MonoidHom.finsetProd_apply, Units.coe_prod]
    exact Finset.prod_congr rfl fun a _ => by
      simp [normalWeight, entryCharacter_apply])

variable (n) in
/-- The restriction of factorizations to the upper space has a right adjoint, whose right adjoint is
the twisted restriction. -/
theorem exists_upperExtension :
    ∃ R, Nonempty ((upperInclusion n).pullbackHomotopy (F := potential n) ⊣ R) ∧
      Nonempty (R ⊣ upperRestrictionHomotopy n) := by
  have h := (hasTwistedAdjoints_entryLocus (Finset.univ : Finset (Root n 1))
    isWideClosed_univ).of_eq entryLocus_univ
  rw [prod_normalWeight, Finset.card_univ, ← card_root_eq_finrank] at h
  obtain ⟨_, h⟩ := h
  exact h (potential n) (potential_mem n) potential_smul

variable (n) in
/-- The restriction of factorizations to the points where `Ad_{g₁}⁻¹ X` is upper triangular has a
right adjoint, the push-forward. -/
theorem exists_upperPushForward :
    ∃ R : LargeHomotopyCategory (upperSpace n)
        (fun z => potential n ((upperInclusion n).toFun z)) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false),
      Nonempty ((upperInclusion n).pullbackHomotopy ⊣ R) :=
  let ⟨R, h, _⟩ := exists_upperExtension n
  ⟨R, h⟩

variable (n) in
/-- The adjunction of the restriction and the push-forward. -/
def upperAdjunction :
    (upperInclusion n).pullbackHomotopy (F := potential n) ⊣ (exists_upperPushForward n).choose :=
  (exists_upperPushForward n).choose_spec.some

end FurtherTheory

/-
The 1-morphism from the strict to the crossed half-braiding of an element of order two.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.IsingSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossingCells

/-!
# Objects of charge one between odd pairs

In the delooping of a fermion, a central object of charge one is a 1-morphism from the strict odd
pair of an element of order two to the crossed one. All its cells are multiples of crossings.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_hom_crossedPair`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping HigherFusion StatementNotions Supercocycle Supersimplex

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F}

/-- **The strict pair has a 1-morphism to the crossed one** over a central object of charge one. -/
theorem exists_hom_crossedPair (hF : F.IsIsing) {K : Type w} [Group K] {c : CentralInvolution K}
    {x : AssociatorCochain c} [InverseLines P x] {u : K} {b : K → ZMod 2} (h₁ : x.IsTrivialAt 1)
    (hb : x.IsMark b) (hu : x.IsTrivialAt u) (h : u * u = 1) {σ : M} (hσ : F.HasCharge 1 σ)
    (hs : Simple σ) (hP : P.IsCentral hσ) :
    ∃ φ : (strictPair P h₁ hu h b).Hom (crossedPair P h₁ hb hu h), φ.onOdd = absorbHom hσ u := by
  obtain ⟨r⟩ := hF.nonempty_retract hσ hs
  have c₁ (m n : K) : x.charge 1 m n = 0 ∧ x.charge m 1 n = 0 := ⟨h₁.left m n, h₁.middle m n⟩
  have c₂ (m n : K) : x.charge u m n = 0 ∧ x.charge m u n = 0 := ⟨hu.left m n, hu.middle m n⟩
  have c₃ (m n : K) : x.charge (c.elt * u) m n = 0 ∧ x.charge m (c.elt * u) n = 0 :=
    ⟨(hu.charge_involution_mul m n).1, (hu.charge_involution_mul m n).2.1⟩
  have hA (k : FermionDelooping F c) : Crosses (b k.elt) (absorbCell P hb hu hσ) k
      (root (lift (b k.elt))) := P.hasCrossing_absorb hσ (b k.elt)
  have hI (k : FermionDelooping F c) := crosses_idCell (strictCells P h₁ (x := x)).app (b k.elt) k
  have hz (k : FermionDelooping F c) : (root (lift (b k.elt)) : ℂ) ≠ 0 := Units.ne_zero _
  let α : CellOver (tensorAssociator P x) (tensorFamily (strictCells P h₁).app
    (strictCells P hu).app) (strictCells P hu).app (strictMul P (one_mul u)) :=
      (strictPair P h₁ hu h b).actCell
  let α' : CellOver (tensorAssociator P x) (tensorFamily (strictCells P h₁).app
    (crossedCells P hb hu).app) (crossedCells P hb hu).app (strictMul P (one_mul (c.elt * u))) :=
      (crossedPair P h₁ hb hu h).actCell
  let μ : CellOver (tensorAssociator P x) (tensorFamily (strictCells P hu).app
    (strictCells P hu).app) (strictCells P h₁).app (strictMul P h) :=
      (strictPair P h₁ hu h b).mulCell
  let μ' : CellOver (tensorAssociator P x) (tensorFamily (crossedCells P hb hu).app
    (crossedCells P hb hu).app) (strictCells P h₁).app
      (strictMul P (involution_mul_mul_self hu h)) := (crossedPair P h₁ hb hu h).mulCell
  let ψ : CellOver (tensorAssociator P x) (strictCells P hu).app (strictCells P hu).app
    (loop F ⟨u⟩) := (strictPair P h₁ hu h b).loopCell
  let ψ' : CellOver (tensorAssociator P x) (crossedCells P hb hu).app (crossedCells P hb hu).app
    (loop F ⟨c.elt * u⟩) := (crossedPair P h₁ hb hu h).loopCell
  have hα (k : FermionDelooping F c) : Crosses (b k.elt) α k 1 :=
    (value_lineIso (Value.exists_units (α k)).1 1).crosses (by simp)
  have hα' (k : FermionDelooping F c) : Crosses (b k.elt) α' k 1 :=
    (value_lineIso (Value.exists_units (α' k)).1 1).crosses (by simp)
  have hμ (k : FermionDelooping F c) : Crosses (b k.elt) μ k 1 :=
    (value_lineIso (Value.exists_units (μ k)).1 1).crosses (by simp)
  have hμ' (k : FermionDelooping F c) : Crosses (b k.elt) μ' k (root (2 * lift (b k.elt))) :=
    (value_lineIso (Value.exists_units (μ' k)).1 (root (-(2 * lift (b k.elt))))).crosses (by
      rw [← Units.val_mul, ← root_add, add_neg_cancel, root_zero]
      simp)
  have hψ (k : FermionDelooping F c) : Crosses (b k.elt) ψ k 1 :=
    (value_loopCell hu b k).crosses (by simp)
  have hψ' (k : FermionDelooping F c) : Crosses (b k.elt) ψ' k 1 :=
    (value_lineIso (Value.exists_units (ψ' k)).1 1).crosses (by simp [sign_mul_self])
  have e₁ (k : FermionDelooping F c) : Crosses (b k.elt) (compCell α (absorbCell P hb hu hσ)) k
      (root (lift (b k.elt))) := by
    simpa using (hα k).comp (hA k)
  have e₂ (k : FermionDelooping F c) : Crosses (b k.elt) (compCell
      (tensorCell (idCell _) (absorbCell P hb hu hσ)) α') k (root (lift (b k.elt))) := by
    simpa using ((hI k).tensor c₁ c₁ rfl hσ (hA k)).comp (hα' k)
  have m₁ (k : FermionDelooping F c) : Crosses (b k.elt) (compCell μ (idCell _)) k 1 := by
    simpa using (hμ k).comp (hI k)
  have m₂ (k : FermionDelooping F c) : Crosses (b k.elt) (compCell
      (tensorCell (absorbCell P hb hu hσ) (absorbCell P hb hu hσ)) μ') k 1 := by
    have h₂ := ((hA k).tensor c₂ c₃ rfl hσ (hA k)).comp (hμ' k)
    have h₃ : (root (lift (b k.elt)) * (root (lift (b k.elt)) * sign (1 * b k.elt)) *
        root (2 * lift (b k.elt)) : ℂ) = 1 := by
      have h₈ : (8 : ZMod 8) = 0 := rfl
      have h₉ (l : ZMod 8) : l + (l + 2 * (2 * l)) + 2 * l = 0 := by linear_combination l * h₈
      rw [one_mul, sign_eq_root, ← Units.val_mul, ← root_add, ← Units.val_mul, ← root_add,
        ← Units.val_mul, ← root_add, h₉, root_zero, Units.val_one]
    exact h₃ ▸ h₂
  have l₁ (k : FermionDelooping F c) : Crosses (b k.elt) (compCell ψ (absorbCell P hb hu hσ)) k
      (root (lift (b k.elt))) := by
    simpa using (hψ k).comp (hA k)
  have l₂ (k : FermionDelooping F c) : Crosses (b k.elt) (compCell (absorbCell P hb hu hσ) ψ') k
      (root (lift (b k.elt))) := by
    simpa using (hA k).comp (hψ' k)
  have hz' (k : FermionDelooping F c) : (1 : ℂ) ≠ 0 := one_ne_zero
  let r' : Retract (𝟙_ M ⊗ 𝟙_ M) ((σ ⊗ σ) ⊗ 𝟙_ M) := r.map (tensorRight (𝟙_ M))
  exact ⟨{ onUnit := 𝟙 _
           isEquivalence := Bicategory.isEquivalence_id _
           unitCell := idCell _
           unit_natural := FarTopology.Fusion.cellNatural_idCell _
           unit_monoidal := FarTopology.Fusion.cellMonoidal_idCell _
           onOdd := absorbHom hσ u
           oddCell := absorbCell P hb hu hσ
           odd_natural := cellNatural_absorbCell P hb hu hσ hP
           odd_monoidal := cellMonoidal_absorbCell P hb hu hσ
           act := homIso (ρ_ (𝟙_ M ⊗ σ)).symm
           act_compatible := cellCompatible_of_crosses (fun k => b k.elt) hz e₁ e₂ _
           mul := ⟨r'.i, r'.r, r'.retract⟩
           mul_compatible := cellCompatible_of_crosses (fun k => b k.elt) hz' m₁ m₂ _
           mul_compatible' := cellCompatible_of_crosses (fun k => b k.elt) hz' m₂ m₁ _
           absorb := homIso (β_ _ _ ≪≫ P.absorb hσ 1)
           absorb_compatible := cellCompatible_of_crosses (fun k => b k.elt) hz l₁ hA _
           absorb' := homIso (P.absorb hσ 1)
           absorb'_compatible := cellCompatible_of_crosses (fun k => b k.elt) hz l₂ hA _ }, rfl⟩

end FurtherProofs.EmergentFermions.FermionDelooping

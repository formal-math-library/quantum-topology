import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleErasing
import Canon.Lemmas.FurtherTheorems.TangleCobordism.StepMap

/-!
# Erasing a mark of a tangle and of its closure

The map of marked tangle diagrams that erases a mark, tensored with the identity outside, erases
this mark of the closed diagrams: the odd generator of one arc becomes zero, and the other factors
are kept.

## Main results

* `FurtherTheorems.TangleCobordism.ClosureDatum.Extends.map_smul_of_erase`,
  `FurtherTheorems.TangleCobordism.ClosureDatum.Extends.map_arcUp_of_erase`,
  `FurtherTheorems.TangleCobordism.ClosureDatum.Extends.exists_isLinkIdentityAt`: the map of the
  closures.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism.ClosureDatum.Extends

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X Y : Σ P : Diagram.PD, P.Orientation}
  {D₀ D D' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking Y} {c : ClosureDatum D₀ D m}
  {c' : ClosureDatum D₀ D' m'} {E : ErasedArc D D'} {γ₀ : D'.Index n}
  {F : m.Chain n →ₗ[ℚ] m'.Chain n} (hF : c.Extends c' (E.erase γ₀) F)
include hF

/-- The odd generator of the arc becomes zero. -/
theorem map_arcUp_of_erase {i : Fin m.linkArcs.length}
    (hi : c.factor.symm (.inr (.inr (.inl E.arc))) = .inr (.inl i)) (v : m.Chain n) :
    F (m.arcUp n i v) = 0 := by
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, add_zero]
  | h₂ γ q v => rw [ClosureDatum.arcUp_glue hi, hF, E.erase_arcUp, map_zero]

variable {ρ : m.MarkVar → m'.MarkVar} (h₀ : ∀ z, ρ (c.mark₀ z) = c'.mark₀ z)
  (h₁ : ∀ z, ρ (c.mark₁ z) = c'.mark₁ (E.mark z))
include h₀ h₁

/-- The map is linear over the map of the marks. -/
theorem map_smul_of_erase (q : MvPolynomial m.MarkVar ℚ) (v : m.Chain n) :
    F (q • v) = rename ρ q • F v := by
  have e := map_rename_smul (f := F) (x := id) (y := ρ) (fun x v => ?_) q v
  · rwa [rename_id] at e
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := c.exists_mark x
    · rw [h₀]
      exact hF.map_mark₀ z v
    · rw [h₁]
      exact hF.map_mark₁ (fun v => by rw [E.erase_smul, rename_X]) v

/-- The other factors are kept. -/
theorem exists_isLinkIdentityAt {i : Fin m.linkArcs.length}
    (hi : c.factor.symm (.inr (.inr (.inl E.arc))) = .inr (.inl i)) {r : m.Position}
    (hr : r ≠ .inr (.inl i)) : ∃ r', m'.kind r' = m.kind r ∧ m'.ends r' = (m.ends r).map ρ ∧
      IsLinkIdentityAt 0 0 F r r' := by
  obtain ⟨s | s, rfl⟩ := c.factor.symm.surjective r
  · refine ⟨c'.factor.symm (.inl s), by rw [c.kind₀, c'.kind₀], ?_,
      hF.isLinkIdentityAt_inl (map_gradingChain (E.isHomogeneous_erase γ₀)) s⟩
    rw [c.ends₀, c'.ends₀, List.map_reverse, List.map_map]
    exact congrArg _ (List.map_congr_left fun z _ => (h₀ z).symm)
  · obtain ⟨_ | s, rfl⟩ := E.factor.symm.surjective s
    · exact absurd (by rw [E.factor_symm_inl, hi]) hr
    · refine ⟨c'.factor.symm (.inr s), by rw [c.kind₁, c'.kind₁, E.kind_symm], ?_,
        hF.isLinkIdentityAt_inr (E.isIdentityAt_erase γ₀ s)⟩
      rw [c.ends₁, c'.ends₁, E.ends_eq, List.map_map, List.map_map]
      exact List.map_congr_left fun z _ => (h₁ z).symm

end FurtherTheorems.TangleCobordism.ClosureDatum.Extends

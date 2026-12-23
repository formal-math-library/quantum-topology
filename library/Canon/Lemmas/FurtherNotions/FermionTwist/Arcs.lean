import Canon.Lemmas.FurtherNotions.FermionTwist.EndTimes

/-!
# The arcs of a bordism

## Main results

* `FurtherNotions.exists_opposite_end`: the ends of a bordism are joined in pairs by the components of
  its core.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S}

/-- The ends of a bordism are joined in pairs by the components of its core: one end of each pair is
a start and the other one is not, there are no other ends on the component, and the spin structure
is trivial on it. -/
theorem exists_opposite_end (B : LineBordism Y₀ Y₁) (s : S.space) : ∃ σ : End B s → End B s,
    (∀ e, σ (σ e) = e) ∧ (∀ e, (σ e).sign = -e.sign) ∧
    (∀ e, (σ e).point ∈ connectedComponent e.point) ∧
    ∀ e, ∃ h : (signs B.family B.core).spinors (fun x => B.family.proj x.1) ℝ s,
      (∀ x, h.1 x = 0 ∨ h.1 x = 1 ∨ h.1 x = -1) ∧ ∀ e', h.1 e'.point ≠ 0 ↔ e' = e ∨ e' = σ e := by
  let K := {x : B.core // B.family.proj x.1 = s}
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (B.isProperMap_core.isCompact_preimage (isCompact_singleton (x := s)))
  let τ : SignSystem K := {
    sign x y := (signs B.family B.core).sign x.1 y.1
    sign_self x := (signs B.family B.core).sign_self x.1
    sign_mul x := (continuous_subtype_val.continuousAt.eventually
      ((signs B.family B.core).sign_mul x.1)).mono fun _ =>
        continuous_subtype_val.continuousAt.eventually }
  have key (e : End B s) :
      ∃! e' : End B s, e'.sign = -e.sign ∧ e'.point ∈ connectedComponent e.point := by
    obtain ⟨_, ⟨⟨e', rfl, he'⟩, h⟩, hu⟩ :=
      (fibreClock B s).existsUnique_end (x := e.point) (η := e.sign) ⟨e, rfl, rfl⟩
    exact ⟨e', ⟨he', h⟩, fun e'' ⟨h₁, h₂⟩ =>
      End.eq_of_sign_eq (hu _ ⟨⟨e'', rfl, h₁⟩, h₂⟩) (h₁.trans he'.symm)⟩
  choose σ hσ hu using key
  have hσ' (e) : σ (σ e) = e := (hu (σ e) e ⟨by rw [(hσ e).1, neg_neg],
    connectedComponent_eq (hσ e).2 ▸ mem_connectedComponent⟩).symm
  refine ⟨σ, hσ', fun e => (hσ e).1, fun e => (hσ e).2, fun e => ?_⟩
  obtain ⟨h, h₁, h₂, h₃⟩ := (fibreClock B s).exists_spinor τ (x := e.point) (η := e.sign)
    ⟨e, rfl, rfl⟩
  refine ⟨⟨h, h₁⟩, h₂, fun e' => (h₃ _).trans ⟨fun h => ?_, ?_⟩⟩
  · by_cases hs : e'.sign = -e.sign
    · exact .inr (hu e e' ⟨hs, h⟩)
    · have hs' : e'.sign = e.sign := (Int.units_ne_iff_eq_neg.1 hs).trans (neg_neg _)
      exact .inl ((hσ' e').symm.trans ((congrArg σ (hu e (σ e') ⟨hs' ▸ (hσ e').1,
        connectedComponent_eq h ▸ (hσ e').2⟩)).trans (hσ' e)))
  · rintro (rfl | rfl)
    exacts [mem_connectedComponent, (hσ e).2]

end FurtherNotions

end

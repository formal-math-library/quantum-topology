/-
Circles with dual circles that bound in a handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodySystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCubes

/-!
# Dual circles in a handlebody

Some circles of a surface have dual circles that bound in a handlebody. After surgery on one of them
the others have dual circles that bound in the handlebody before the handle.

## Main definitions

* `FurtherProofs.FloerNaturality.Body.HasDuals`: circles with dual ones that bound.

## Main results

* `FurtherProofs.FloerNaturality.Cut.bounds_of_bounds_add`: circles off the circle of a cut;
* `FurtherProofs.FloerNaturality.Body.HasDuals.after`: the other circles after surgery.
-/

noncomputable section

open Set Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- A curve off the circle of a cut, after surgery. -/
theorem Cut.exists_curve (K : Cut F) {γ : SimpleClosedCurve (𝓡 2) F}
    (hγ : Disjoint γ.range K.curve.range) : ∃ γ' : SimpleClosedCurve (𝓡 2) K.base,
      (∀ t, γ' t = K.cap.toFun (γ t)) ∧ γ'.range = K.cap.toFun '' γ.range :=
  K.cap.exists_curve_toFun γ (disjoint_left.1 hγ)

/-- A curve off the circle of a cut that bounds with one more handle bounds after surgery. -/
theorem Cut.bounds_of_bounds_add (b : Option K.Dual) {V : Body K.base} (hV : V.Normal)
    {γ : SimpleClosedCurve (𝓡 2) F} {γ' : SimpleClosedCurve (𝓡 2) K.base}
    (hγ : Disjoint γ.range K.curve.range) (hr : K.cap.toFun '' γ.range = γ'.range)
    (h : (add b V).Bounds γ) : V.Bounds γ' := by
  obtain ⟨e, he⟩ : ∃ e : K.Dual, K.rim b = K.curve ∨ K.rim b = e.curve := by
    obtain _ | e := b
    · exact ⟨K.nonempty_dual.some, .inl rfl⟩
    · exact ⟨e, .inr rfl⟩
  obtain ⟨ρ, h1, h2⟩ := e.exists_lifts (QuotientGroup.mk' V)
  have h3 : Body.Bounds ρ.ker (K.rim b) := by
    rcases he with he | he
    · exact he ▸ h1.bounds
    · exact he ▸ h2
  have h4 := add_le_ker h3 (fun p q hp => h1.apply_eq p q fun t ht => hp t (.inl ht))
    (QuotientGroup.ker_mk' V).ge
  exact ((h1.bounds_iff hγ hr).2 (h.mono h4)).mono (QuotientGroup.ker_mk' V).le

/-- Each circle in `A` has a dual circle that bounds in the handlebody and is off the others. -/
def Body.HasDuals (U : Body F) (A : Set (Set F)) : Prop :=
  ∀ S ∈ A, ∃ γ δ : SimpleClosedCurve (𝓡 2) F, γ.range = S ∧ F.point ∉ δ.range ∧ U.Bounds δ ∧
    γ.IsTransverse δ ∧ (∃ x, S ∩ δ.range = {x}) ∧ ∀ S' ∈ A, S' ≠ S → Disjoint δ.range S'

namespace Body.HasDuals

variable {A : Set (Set F)}

/-- The dual circle of a cut. -/
theorem exists_dual {U : Body F} (h : U.HasDuals A) (hK : K.curve.range ∈ A) :
    ∃ e : K.Dual, U.Bounds e.curve ∧
      ∀ S ∈ A, S ≠ K.curve.range → Disjoint e.curve.range S := by
  obtain ⟨γ, δ, hγ, hw, hδ, ht, hx, hA⟩ := h _ hK
  exact ⟨⟨δ, hw, ht.of_range_eq hγ.symm rfl, hx⟩, hδ, hA⟩

/-- **The other circles after surgery** on one of them. -/
theorem after {e : K.Dual} {U : Body K.base} (hU : U.Normal) (h : (K.addDual e U).HasDuals A)
    (hK : K.curve.range ∈ A) (hA : ∀ S ∈ A, S ≠ K.curve.range → Disjoint S K.curve.range) :
    U.HasDuals (K.after A) := by
  rintro _ ⟨S, ⟨hS, hSK⟩, rfl⟩
  obtain ⟨γ, δ, rfl, hw, hδ, ht, ⟨x, hx⟩, hdis⟩ := h S hS
  have hγ' := hA _ hS hSK
  have hδ' := hdis _ hK (Ne.symm hSK)
  obtain ⟨γ₁, hγt, hγ₁⟩ := K.exists_curve hγ'
  obtain ⟨δ₁, hδt, hδ₁⟩ := K.exists_curve hδ'
  refine ⟨γ₁, δ₁, hγ₁, ?_, Cut.bounds_of_bounds_add (some e) hU hδ' hδ₁.symm hδ,
    CutAndCap.isTransverse_toFun ht (disjoint_left.1 hγ') (disjoint_left.1 hδ') hγt hδt,
    ⟨K.cap.toFun x, ?_⟩, ?_⟩
  · rw [hδ₁]
    rintro ⟨y, hy, hyw⟩
    exact hw (K.cap.leftInvOn.injOn (disjoint_left.1 hδ' hy) K.notMem hyw ▸ hy)
  · rw [hδ₁]
    exact (K.cap.leftInvOn.injOn.image_inter (disjoint_left.1 hγ') (disjoint_left.1 hδ')).symm.trans
      ((congrArg _ hx).trans image_singleton)
  · rintro _ ⟨S, ⟨hS', hSK'⟩, rfl⟩ hne
    rw [hδ₁]
    exact K.disjoint_image_toFun hδ' (hA S hS' hSK')
      (hdis S hS' fun h => hne (congrArg (K.cap.toFun '' ·) h))

end Body.HasDuals

end FurtherProofs.FloerNaturality

end

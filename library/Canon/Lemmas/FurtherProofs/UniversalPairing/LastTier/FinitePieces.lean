/-
Finitely many pieces up to conjugation.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Isometries.Finite
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Places

/-!
# Finitely many pieces

A group acts on its points and on its pieces by conjugation.  A connected space has finitely many
pieces when its fundamental group has finitely many pieces up to conjugation.  Isomorphic lattices
have finitely many isomorphisms up to conjugation, so the isomorphisms of a lattice group with the
conjugates of finitely many subgroups are finitely many up to conjugation.

## Main definitions

* `UniversalPairing.GroupSet.IsFiniteAt`: finitely many points up to conjugation.

## Main results

* `UniversalPairing.GroupPieces.finite_spacePiece`: the pieces of a space.
* `UniversalPairing.IsLatticeGroup.exists_finite_range_eq`: the isomorphisms of a lattice group.
* `UniversalPairing.GroupSet.isFiniteAt_of_hom`: pieces that are homomorphisms with marks.
-/

open Function Hyperbolic Hyperbolic.HalfSpaceModel

namespace UniversalPairing

/-- **Finitely many points up to conjugation.** -/
def GroupSet.IsFiniteAt (W : GroupSet) (Γ : Type) [Group Γ] : Prop :=
  ∃ F : Set (W.Pt Γ), F.Finite ∧ ∀ w, ∃ g : Γ, W.map (MulAut.conj g) w ∈ F

/-- **A connected space has finitely many pieces** when its fundamental group has finitely many
pieces up to conjugation. -/
theorem GroupPieces.finite_spacePiece {C : Type} {W : GroupPoints C} {O Q : Type}
    (L : GroupPieces W O Q) {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (h : L.IsFiniteAt (FundamentalGroup X x)) : Finite (L.SpacePiece X) := by
  obtain ⟨F, hF, hF'⟩ := h
  have := hF.to_subtype
  refine .of_surjective (fun a : F => L.spacePiece a.1) fun b => ?_
  obtain ⟨a, rfl⟩ := L.spacePiece_surjective x b
  obtain ⟨g, hg⟩ := hF' a
  exact ⟨⟨_, hg⟩, (L.spacePiece_eq_iff.2 ⟨g, rfl⟩).symm⟩

variable {Γ Q : Type} [Group Γ] [Group Q]

/-- **Finitely many isomorphisms** of a lattice group with a given subgroup, up to conjugation. -/
theorem IsLatticeGroup.exists_finite_range_eq (hQ : IsLatticeGroup Q) (K : Subgroup Γ) :
    ∃ F : Set (Q →* Γ), F.Finite ∧ ∀ θ : Q →* Γ, Injective θ → θ.range = K →
      ∃ g : Γ, (MulAut.conj g).toMonoidHom.comp θ ∈ F := by
  by_cases h : ∃ θ : Q →* Γ, Injective θ ∧ θ.range = K
  · obtain ⟨θ₀, h₀, rfl⟩ := h
    obtain ⟨r, hr, hΓ⟩ := hQ.exists_lattice
    have := hQ.fg
    obtain ⟨F, hF, hF'⟩ := exists_finite_mulEquiv le_rfl r hr r hr hΓ hΓ
    refine ⟨(fun φ : Q ≃* Q => θ₀.comp φ.toMonoidHom) '' F, hF.image _, fun θ hθ e => ?_⟩
    let φ : Q ≃* Q := (θ.ofInjective hθ).trans
      ((MulEquiv.subgroupCongr e).trans (θ₀.ofInjective h₀).symm)
    have hφ : ∀ x, θ₀ (φ x) = θ x := fun x =>
      congrArg Subtype.val ((θ₀.ofInjective h₀).apply_symm_apply _)
    obtain ⟨ψ, hψ, k, hk⟩ := hF' φ
    refine ⟨θ₀ k, ψ, hψ, MonoidHom.ext fun x => ?_⟩
    change θ₀ (ψ x) = θ₀ k * θ x * (θ₀ k)⁻¹
    rw [hk, map_mul, map_mul, map_inv, hφ]
  · exact ⟨∅, Set.finite_empty, fun θ h1 h2 => (h ⟨θ, h1, h2⟩).elim⟩

/-- Pieces that are homomorphisms `e a` with marks `m a` are finitely many up to conjugation when
this holds for the homomorphisms, and each of them has finitely many marks. -/
theorem GroupSet.isFiniteAt_of_hom {L : GroupSet} {M : Type*} (e : L.Pt Γ → Q →* Γ) (m : L.Pt Γ → M)
    (hinj : Injective fun a => (e a, m a))
    (he : ∀ (g : Γ) a, e (L.map (MulAut.conj g) a) = (MulAut.conj g).toMonoidHom.comp (e a))
    {F : Set (Q →* Γ)} (hF : F.Finite)
    (h : ∀ a, ∃ g : Γ, (MulAut.conj g).toMonoidHom.comp (e a) ∈ F)
    (hm : ∀ θ, {y | ∃ a, e a = θ ∧ m a = y}.Finite) : L.IsFiniteAt Γ := by
  refine ⟨{a | e a ∈ F}, ?_, fun a => (h a).imp fun g hg => ?_⟩
  · refine Set.Finite.of_finite_image (f := fun a => (e a, m a)) ?_ hinj.injOn
    refine (hF.biUnion fun θ _ => (hm θ).image (Prod.mk θ)).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Set.mem_biUnion ha ⟨m a, ⟨a, rfl, rfl⟩, rfl⟩
  · change e _ ∈ F
    rwa [he]

end UniversalPairing

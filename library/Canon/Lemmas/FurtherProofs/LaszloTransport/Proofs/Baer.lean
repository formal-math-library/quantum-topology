/-
Diffeomorphisms of a uniformised surface with an equivariant lift are isotopic to the identity.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.Covering.DeckAutomorphism
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniformisation

/-!
# Baer's theorem on uniformised surfaces

A diffeomorphism of the quotient of the upper half-plane by a surface group acts trivially on the
fundamental group if it has a lift that commutes with the group, and is then smoothly isotopic to
the identity by Baer's theorem.

## Main results

* `LaszloTransport.mem_smoothIsotopicToOne_of_lift`.
-/

open LaszloRoute Surface UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

namespace LaszloTransport

/-- A homeomorphism of a closed surface of positive genus with a simply connected covering is
isotopic to the identity if it has a lift that commutes with the deck transformations. -/
theorem isotopicThrough_one_of_lift {S E G : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [SimplyConnectedSpace E] [Group G] [MulAction G E] {g : ℕ} (hS : IsOfType S g 0 0)
    (hg : 1 ≤ g) {p : E → S} (hp : IsQuotientCoveringMap p G) (f : S ≃ₜ S) {F : C(E, E)}
    (hpF : ∀ z, p (F z) = f (p z)) (hF : ∀ (a : G) z, F (a • z) = a • F z) :
    Homeomorph.IsotopicThrough ⊤ f 1 := by
  obtain ⟨z⟩ := (inferInstance : Nonempty E)
  let γ := PathConnectedSpace.somePath (F z) z
  let δ : Path (f (p z)) (p z) := (γ.map hp.continuous).cast (hpF z).symm rfl
  refine hS.isotopicThrough_one_of_conj hg f δ 1 fun a =>
    (hp.fundamentalGroupEquiv ⟨z, rfl⟩).injective (MulOpposite.unop_injective ?_)
  rw [map_one, MulAut.one_apply]
  exact hp.fundamentalGroupToMulOpposite_conj_map (φ := (f : C(S, S))) hpF (α := id) hF ⟨z, rfl⟩ γ δ
    (fun _ => rfl) a

/-- **Baer's theorem on a uniformised surface.**  A diffeomorphism of a surface of genus at least
two is smoothly isotopic to the identity if it has a lift to the upper half-plane that commutes with
the group of the surface. -/
theorem mem_smoothIsotopicToOne_of_lift {g : ℕ} (hg : 2 ≤ g) (S : BordismB.ClosedOrientedManifold 2)
    (hS : IsOfType S.carrier g 0 0) {Γ : Subgroup SL(2, ℝ)} {P : ℂ → S.carrier}
    (hP : IsSmoothUniformisation S Γ P) (f : diffeoGroup S.orientation (∅ : Set S.carrier))
    {F : ℍ → ℍ} (hF : Continuous F) (hPF : ∀ z, P (F z) = (f : S.carrier ≃ₜ S.carrier) (P z))
    (heq : ∀ a ∈ Γ, ∀ z, F (a • z) = a • F z) :
    f ∈ smoothIsotopicToOne S.orientation (∅ : Set S.carrier) := by
  have hg1 : 1 ≤ g := by omega
  have h := isotopicThrough_one_of_lift hS hg1 hP.isQuotientCoveringMap (f : S.carrier ≃ₜ S.carrier)
    (F := ⟨F, hF⟩) hPF fun a => heq a a.2
  refine (QuotientGroup.eq_one_iff _).1 ((ClosedOriented.bijective_toHomeoMod
    ⟨S.orientation, hS⟩ hg1).injective ?_)
  rw [map_one, toHomeoMod_mk, QuotientGroup.eq_one_iff, Homeomorph.mem_isotopicToOne]
  exact isotopicThrough_homeoGroup_of_top h

end LaszloTransport

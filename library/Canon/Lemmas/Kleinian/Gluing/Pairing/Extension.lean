/-
Extending a map of the chamber of a class to its filled domain along a homomorphism of its group.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileChamber

/-!
# Extension from the chamber to the filled domain

The translates of the chamber of a class by its group cover the filled domain. A map of the
chamber that commutes with the symmetries along a homomorphism of the group, and whose values on
the circle of a kept plane are fixed by the image of its reflection, extends in one way to a map
of the filled domain that is equivariant along the homomorphism; the extension is continuous if
the map is, since near each point only finitely many translates are needed.

## Main results

* `Kleinian.Gluing.Pairing.exists_extension`: the extension.
* `Kleinian.Gluing.Pairing.continuousOn_extension`: its continuity.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.RightAngledWalls
open scoped OnePoint

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι : Type*} {P : RightAngledWalls ι} {K A : Set ι}
  {π πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hA : P.IsForgottenClass π K A πA)
  (θ : ↥(P.tileStab K A πA) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
  {m : OnePoint ℂ → OnePoint ℂ}

include hA in
/-- The images of one point of the chamber read in two translates agree. -/
theorem sphereMap_map_eq (hπ : P.IsPermutedBy π) (hK : (P.restrict K).IsPermutedBy π)
    (hsymm : ∀ a : P.tileStab K A πA, (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ πA →
      ∀ c ∈ P.tileChamber K A, m (sphereMap a c) = sphereMap (θ a) (m c))
    (hrefl : ∀ a : P.tileStab K A πA, ∀ k ∈ P.orthogonalPlanes K A,
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (P.wall k).refl → ∀ c ∈ P.tileChamber K A,
        (P.wall k).idealValue c = 0 → sphereMap (θ a) (m c) = m c)
    (g : P.tileStab K A πA) {c d : OnePoint ℂ} (hc : c ∈ P.tileChamber K A)
    (hd : d ∈ P.tileChamber K A) (h : sphereMap g c = d) : sphereMap (θ g) (m c) = m d := by
  obtain ⟨a, ha, w, hmem, e, hfix⟩ :=
    hA.exists_eq_mul_of_nonneg hπ hK g.2 hc (h ▸ hd.2)
  have key : ∀ u ∈ Subgroup.closure ((fun k => (P.wall k).refl) ''
      {k ∈ P.orthogonalPlanes K A | (P.wall k).idealValue c = 0}),
      ∃ hu : u ∈ P.tileStab K A πA, sphereMap (θ ⟨u, hu⟩) (m c) = m c := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | one => exact ⟨one_mem _, by rw [show (⟨1, _⟩ : P.tileStab K A πA) = 1 from rfl,
        map_one, sphereMap_one]⟩
    | mem u hu =>
      obtain ⟨k, ⟨hk, hk0⟩, rfl⟩ := hu
      exact ⟨Subgroup.mem_sup_right (P.refl_mem_restrict_group hk), hrefl _ k hk rfl c hc hk0⟩
    | mul u v _ _ hu hv =>
      obtain ⟨hu, eu⟩ := hu
      obtain ⟨hv, ev⟩ := hv
      refine ⟨mul_mem hu hv, ?_⟩
      rw [← MulMemClass.mk_mul_mk _ _ _ hu hv, map_mul, sphereMap_mul, ev, eu]
    | inv u _ hu =>
      obtain ⟨hu, eu⟩ := hu
      refine ⟨inv_mem hu, ?_⟩
      conv_lhs => rw [← eu]
      rw [show (⟨u⁻¹, _⟩ : P.tileStab K A πA) = (⟨u, hu⟩ : P.tileStab K A πA)⁻¹ from rfl,
        map_inv, sphereMap_inv_apply]
  obtain ⟨hw', hθw⟩ := key w hmem
  have ha' : a ∈ P.tileStab K A πA := Subgroup.mem_sup_left ha
  obtain rfl : g = (⟨a, ha'⟩ : P.tileStab K A πA) * ⟨w, hw'⟩ := Subtype.ext e
  rw [map_mul, sphereMap_mul, hθw, ← hsymm ⟨a, ha'⟩ ha c hc, ← h, Subgroup.coe_mul,
    sphereMap_mul, hfix]

include hA in
/-- **Extension to the filled domain.** A map of the chamber that commutes with the symmetries
along a homomorphism and is fixed by the images of the reflections in the kept planes on their
circles extends to a map of the filled domain equivariant along the homomorphism. -/
theorem exists_extension (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π)
    (hsymm : ∀ a : P.tileStab K A πA, (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ πA →
      ∀ c ∈ P.tileChamber K A, m (sphereMap a c) = sphereMap (θ a) (m c))
    (hrefl : ∀ a : P.tileStab K A πA, ∀ k ∈ P.orthogonalPlanes K A,
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (P.wall k).refl → ∀ c ∈ P.tileChamber K A,
        (P.wall k).idealValue c = 0 → sphereMap (θ a) (m c) = m c) :
    ∃ F : OnePoint ℂ → OnePoint ℂ,
      (∀ g : P.tileStab K A πA, ∀ c ∈ P.tileChamber K A,
        F (sphereMap g c) = sphereMap (θ g) (m c)) ∧
      ∀ g : P.tileStab K A πA, ∀ x ∈ P.filledDomain K A πA,
        F (sphereMap g x) = sphereMap (θ g) (F x) := by
  have key : ∀ x, ∃ y, ∀ g : P.tileStab K A πA, ∀ c ∈ P.tileChamber K A,
      sphereMap g c = x → sphereMap (θ g) (m c) = y := fun x => by
    by_cases h : ∃ g₀ : P.tileStab K A πA, ∃ c₀ ∈ P.tileChamber K A, sphereMap g₀ c₀ = x
    · obtain ⟨g₀, c₀, hc₀, rfl⟩ := h
      refine ⟨sphereMap (θ g₀) (m c₀), fun g c hc hgc => ?_⟩
      have h' : sphereMap (↑(g₀⁻¹ * g) : UpperHalfSpace ≃ᵢ UpperHalfSpace) c = c₀ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, sphereMap_mul, hgc, sphereMap_inv_apply]
      rw [← sphereMap_map_eq hA θ hπ hK hsymm hrefl (g₀⁻¹ * g) hc hc₀ h', map_mul, map_inv,
        sphereMap_mul, sphereMap_apply_inv]
    · exact ⟨x, fun g c hc hgc => absurd ⟨g, c, hc, hgc⟩ h⟩
  choose F hF' using key
  have hF : ∀ g : P.tileStab K A πA, ∀ c ∈ P.tileChamber K A,
      F (sphereMap g c) = sphereMap (θ g) (m c) := fun g c hc => (hF' _ g c hc rfl).symm
  refine ⟨F, hF, fun g x hx => ?_⟩
  obtain ⟨h, hh, c, hc, rfl⟩ := hA.exists_sphereMap_eq hP hx
  have h2 := hF (g * ⟨h, hh⟩) c hc
  rw [Subgroup.coe_mul, sphereMap_mul, map_mul, sphereMap_mul, ← hF ⟨h, hh⟩ c hc] at h2
  exact h2

include hA in
/-- **The extension is continuous** on the filled domain if the map of the chamber is. -/
theorem continuousOn_extension (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) (hm : ContinuousOn m (P.tileChamber K A))
    {F : OnePoint ℂ → OnePoint ℂ} (hF : ∀ g : P.tileStab K A πA, ∀ c ∈ P.tileChamber K A,
      F (sphereMap g c) = sphereMap (θ g) (m c)) :
    ContinuousOn F (P.filledDomain K A πA) := by
  intro x hx
  obtain ⟨S, hS, hSsub, hnhds⟩ := hA.exists_finite_cover hP hx
  refine ContinuousAt.continuousWithinAt (ContinuousWithinAt.continuousAt ?_ hnhds)
  rw [ContinuousWithinAt, nhdsWithin_biUnion hS, tendsto_iSup]
  refine fun g => tendsto_iSup.2 fun hg => ?_
  have hgS := hSsub hg
  by_cases hxg : x ∈ sphereMap g '' P.tileChamber K A
  · have hmaps : MapsTo (sphereMap g⁻¹) (sphereMap g '' P.tileChamber K A)
        (P.tileChamber K A) := by
      rintro _ ⟨c, hc, rfl⟩
      rwa [sphereMap_inv_apply]
    have hEq : EqOn F (fun y => sphereMap (θ ⟨g, hgS⟩) (m (sphereMap g⁻¹ y)))
        (sphereMap g '' P.tileChamber K A) := by
      rintro _ ⟨c, hc, rfl⟩
      simpa only [sphereMap_inv_apply] using hF ⟨g, hgS⟩ c hc
    exact (((continuous_sphereMap _).comp_continuousOn
      (hm.comp (continuous_sphereMap g⁻¹).continuousOn hmaps)).congr hEq) x hxg
  · refine continuousWithinAt_of_notMem_closure fun hcl => hxg ?_
    have hclosed : IsClosed (sphereMap g⁻¹ ⁻¹'
        {y | ∀ k ∈ P.orthogonalPlanes K A, 0 ≤ (P.wall k).idealValue y}) := by
      refine IsClosed.preimage (continuous_sphereMap _) ?_
      simp only [ofPred_forall]
      refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
      simp only [← not_lt]
      exact (P.wall k).isOpen_cap.isClosed_compl
    refine ⟨sphereMap g⁻¹ x, ?_, sphereMap_apply_inv g x⟩
    rw [← hA.filledDomain_inter_eq hP hπ hK]
    refine ⟨?_, closure_minimal ?_ hclosed hcl⟩
    · rw [← sphereMap_image_filledDomain (inv_mem hgS)]
      exact mem_image_of_mem _ hx
    · rintro _ ⟨c, hc, rfl⟩
      rw [mem_preimage, sphereMap_inv_apply]
      exact hc.2

end Kleinian.Gluing.Pairing

/-
The class of the chain maps of moves that keep the surface.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.SideLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ChainSurfaceClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.CarriedMaps

/-!
# Chain maps on one surface as a class of isomorphisms

Suppose that all vertices have positive genus, and that any two composites of chain maps of moves
that keep the surface are homotopic when they have the same ends.  Then these composites are the
isomorphisms of a system over the sides.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSurfaceIso`: the isomorphisms of such composites.
* `FurtherProofs.FloerNaturality.HasSurfaceSystem`: the assumptions.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceMap.push`: composites are carried to composites.
* `FurtherProofs.FloerNaturality.HasSurfaceSystem.isChainSurfaceClass`: the class.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' n'' : FloerVertex X f s}

section Push

variable {d : BasedDiffeomorphism X X}

open FloerVertex in
/-- **Composites on one surface are carried to such composites.** -/
theorem IsSurfaceMap.push (hs : d.PushesForward s s) {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsSurfaceMap n n' φ) : IsSurfaceMap (n.push d hs) (n'.push d hs) (pushHom hs φ) := by
  induction h with
  | @lower n n' σ φ hφ =>
    obtain ⟨G, hG, hG', hGm⟩ := hφ
    refine .lower (n := n.push d hs) (n' := n'.push d hs) (σ.push hs) _ ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      AreHomotopic.push_levelMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | @upper n n' σ φ hφ =>
    obtain ⟨G, hG, hG', hGm⟩ := hφ
    refine .upper (n := n.push d hs) (n' := n'.push d hs) (σ.push hs) _ ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      AreHomotopic.push_levelMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | @record n n' h hh φ hφ =>
    exact .record (n := n.push d hs) (n' := n'.push d hs) h ⟨isImageDiagram_refl_push hh.1, hh.2⟩ _
      (AreHomotopic.push_levelMap hs hφ _ fun _ _ _ => rfl)
  | @continuation n J hJ φ hφ =>
    obtain ⟨U, hU, T, K, hK, hreg, hom⟩ := hφ
    rw [continuationChainMap_eq_levelMap] at hom
    refine .continuation (n := n.push d hs) (J := J) (hJ := hJ) _ ⟨U, hU, T, K, hK, hreg, ?_⟩
    rw [continuationChainMap_eq_levelMap (n.push d hs).diagram f s K]
    exact AreHomotopic.push_levelMap hs hom _ fun _ _ _ => rfl
  | @perturbation n n' hp h hh φ hφ =>
    exact .perturbation (n := n.push d hs) (n' := n'.push d hs)
      (areJoinedByRegularChoices_push hs hp) h (isImageDiagram_refl_push hh) _
      (AreHomotopic.push_levelMap hs hφ _ fun _ _ _ => rfl)
  | symm _ ψ hψ ih => exact ih.symm _ (IsHomotopyInverse.push hs hψ)
  | @trans n n' n'' φ φ' _ _ ih ih' =>
    rw [pushHom_comp (n' := n')]
    exact ih.trans ih'

end Push

section Category

variable {R : Type*} [CommRing R] {C C' : VariableComplex R}

/-- Every morphism is the class of a chain map. -/
theorem exists_eq_homMk (m : C ⟶ C') :
    ∃ (φ : C.carrier →ₗ[R] C'.carrier) (h : _), m = VariableComplex.homMk φ h := by
  obtain ⟨⟨φ, h⟩, rfl⟩ := Quotient.exists_rep m
  exact ⟨φ, h, rfl⟩

/-- Chain maps of inverse morphisms are homotopy inverses. -/
theorem isEquivariantHomotopyInverse_of_iso (m : C ≅ C') {φ : C.carrier →ₗ[R] C'.carrier}
    {ψ : C'.carrier →ₗ[R] C.carrier} {h : _} {h' : _} (hφ : m.hom = VariableComplex.homMk φ h)
    (hψ : m.inv = VariableComplex.homMk ψ h') :
    IsEquivariantHomotopyInverse C.variableMap C.differential C'.variableMap C'.differential φ ψ :=
  ⟨h, h', (VariableComplex.homMk_eq_iff (h'.comp h) .id).1 (by
      rw [← VariableComplex.homMk_comp h h', ← hφ, ← hψ, m.hom_inv_id]; rfl),
    (VariableComplex.homMk_eq_iff (h.comp h') .id).1 (by
      rw [← VariableComplex.homMk_comp h' h, ← hφ, ← hψ, m.inv_hom_id]; rfl)⟩

end Category

/-- The isomorphisms, up to homotopy, of composites on one surface. -/
def IsSurfaceIso (n n' : FloerVertex X f s) (m : vertexComplex n ≅ vertexComplex n') : Prop :=
  ∃ φ h, IsSurfaceMap n n' φ ∧
    m.hom = VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h

variable (f s) in
/-- All vertices have positive genus, and composites on one surface with the same ends are
homotopic. -/
structure HasSurfaceSystem : Prop where
  genus_pos : ∀ n : FloerVertex X f s, 0 < n.diagram.genus
  homotopic : ∀ {n n' : FloerVertex X f s} {φ φ'}, IsSurfaceMap n n' φ → IsSurfaceMap n n' φ' →
    n.AreHomotopic n' φ φ'

namespace HasSurfaceSystem

variable (H : HasSurfaceSystem f s)
include H

/-- Isomorphisms of composites on one surface are determined by their ends. -/
theorem eq_of_isSurfaceIso {m m' : vertexComplex n ≅ vertexComplex n'} (h : IsSurfaceIso n n' m)
    (h' : IsSurfaceIso n n' m') : m = m' := by
  obtain ⟨φ, hφ, hc, e⟩ := h
  obtain ⟨φ', hφ', hc', e'⟩ := h'
  exact Iso.ext (e.trans (((VariableComplex.homMk_eq_iff hφ hφ').2
    (H.homotopic hc hc')).trans e'.symm))

/-- **The composites on one surface** form a class of isomorphisms. -/
theorem isChainSurfaceClass : IsChainSurfaceClass (IsSurfaceIso (f := f) (s := s)) where
  symm {n n' m} := by
    rintro ⟨φ, hφ, hc, e⟩
    obtain ⟨ψ, hψ, e'⟩ := exists_eq_homMk m.inv
    exact ⟨ψ, hψ, hc.symm ψ (isEquivariantHomotopyInverse_of_iso m e e'), e'⟩
  trans {n n' n'' m m'} := by
    rintro ⟨φ, hφ, hc, e⟩ ⟨φ', hφ', hc', e'⟩
    refine ⟨φ' ∘ₗ φ, hφ'.comp hφ, hc.trans hc', ?_⟩
    rw [Iso.trans_hom, e, e']
    rfl
  push {n n' m d} hs := by
    rintro ⟨φ, hφ, hc, e⟩
    refine ⟨FloerVertex.pushHom hs φ, (FloerVertex.AreHomotopic.push hs hφ.homotopic).1,
      hc.push hs, ?_⟩
    rw [pushComplexIso, Iso.trans_hom, Iso.trans_hom, e]
    rfl
  of_joined {n n' m h} hp hh := by
    rintro ⟨hc, e⟩
    exact ⟨_, hc, .perturbation hp h hh _ hc.homotopic, e⟩
  tautologicalIso_id {n n'} h := by
    obtain ⟨k, hk⟩ := h
    have hc := isEquivariantChainMap_matchingMap (BasedDiffeomorphism.pushesForward_id s) hk
    exact ⟨_, hc, .record k hk _ hc.homotopic, tautologicalIso_hom _ hk⟩
  exists_of_lowerBody_eq n n' h :=
    let ⟨φ, _, hφ, hψ⟩ := areSurfaceLinked_of_lowerBody_eq (H.genus_pos n) h
    ⟨VariableComplex.isoMk hψ, φ, _, hφ, rfl⟩

end HasSurfaceSystem

end FurtherProofs.FloerNaturality

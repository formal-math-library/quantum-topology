/-
Chain maps of labelled states that are proportional on homology.
-/
import Canon.Bridge.Proofs.LevineZemke.PointCalculus
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StateClasses

/-!
# Proportional chain maps

Two chain maps of labelled states are proportional if both are, on homology, multiples of a third
one.  The scalars may be zero.

## Main definitions

* `Canon.LinkHomology.AreProportional`: proportional chain maps.

## Main results

* `Canon.LinkHomology.AreProportional.comp`: composites.
* `Canon.LinkHomology.AreProportional.exists_stateClassMap`: the maps on classes.
-/

noncomputable section

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {D D' D'' : LinkDiagram}

/-- The chain maps `f` and `g` are **proportional**: on homology both are multiples of one chain
map. -/
def AreProportional (f g : Chains R D →ₗ[R] Chains R D') : Prop :=
  ∃ (G : Chains R D →ₗ[R] Chains R D') (x y : R),
    khovanovDifferential R D' ∘ₗ G = G ∘ₗ khovanovDifferential R D ∧
      EqOnHomology R f (x • G) ∧ EqOnHomology R g (y • G)

/-- Composites of proportional chain maps are proportional. -/
theorem AreProportional.comp {f g : Chains R D →ₗ[R] Chains R D'}
    {f' g' : Chains R D' →ₗ[R] Chains R D''} (h' : AreProportional f' g') (h : AreProportional f g)
    (hf' : khovanovDifferential R D'' ∘ₗ f' = f' ∘ₗ khovanovDifferential R D')
    (hg' : khovanovDifferential R D'' ∘ₗ g' = g' ∘ₗ khovanovDifferential R D') :
    AreProportional (f' ∘ₗ f) (g' ∘ₗ g) := by
  obtain ⟨G, x, y, hG, hf, hg⟩ := h
  obtain ⟨G', x', y', hG', hx', hy'⟩ := h'
  have key : ∀ {u : Chains R D →ₗ[R] Chains R D'} {u' : Chains R D' →ₗ[R] Chains R D''} {a a' : R},
      khovanovDifferential R D'' ∘ₗ u' = u' ∘ₗ khovanovDifferential R D' →
      EqOnHomology R u (a • G) → EqOnHomology R u' (a' • G') →
        EqOnHomology R (u' ∘ₗ u) ((a * a') • (G' ∘ₗ G)) := fun hu' h h' => by
    refine (h.comp_left hu').trans ?_
    rw [LinearMap.comp_smul, mul_smul, ← LinearMap.smul_comp]
    exact (h'.comp_right hG).smul _
  exact ⟨G' ∘ₗ G, x * x', y * y', by
    rw [← LinearMap.comp_assoc, hG', LinearMap.comp_assoc, hG, LinearMap.comp_assoc],
    key hf' hf hx', key hg' hg hy'⟩

/-- **Proportional chain maps** act on the classes of cycles by multiples of one map. -/
theorem AreProportional.exists_stateClassMap {f g : Chains R D →ₗ[R] Chains R D'}
    (h : AreProportional f g)
    (hf : khovanovDifferential R D' ∘ₗ f = f ∘ₗ khovanovDifferential R D)
    (hg : khovanovDifferential R D' ∘ₗ g = g ∘ₗ khovanovDifferential R D) :
    ∃ (U : StateClasses R D →ₗ[R] StateClasses R D') (x y : R), ∀ i j, ∀ c ∈ cycleClasses R D i j,
      stateClassMap f hf c = x • U c ∧ stateClassMap g hg c = y • U c := by
  obtain ⟨G, x, y, hG, hx, hy⟩ := h
  have hs : ∀ a : R, khovanovDifferential R D' ∘ₗ (a • G) =
      (a • G) ∘ₗ khovanovDifferential R D := fun a => by
    rw [LinearMap.comp_smul, hG, LinearMap.smul_comp]
  refine ⟨stateClassMap G hG, x, y, fun i j c hc => ⟨(hx.stateClassMap_eq hf (hs x) hc).trans ?_,
    (hy.stateClassMap_eq hg (hs y) hc).trans ?_⟩⟩ <;>
  · obtain ⟨z, -, rfl⟩ := hc
    rfl

end Canon.LinkHomology

end

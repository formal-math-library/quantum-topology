/-
Mirror images of graph manifold codes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code

/-!
# Mirror images of codes

A space with coordinates on its boundary torus that is made of the pieces of a rooted tree is, with
the direction of the second coordinate reversed, made of the pieces of the mirror image of the
tree, in which all gluings are conjugated by the reflection.

## Main definition and results

* `GraphManifold.Code.mirror`: the mirror image.
* `GraphManifold.Code.Realises.mirror`: its realisations.
-/

open Topology Manifold3 Metric

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The gluing conjugated by the reflection `(u, v) ↦ (u, v⁻¹)`. -/
def Gluing.mirror (A : Gluing) : Gluing :=
  ⟨!![A.1 0 0, -A.1 0 1; -A.1 1 0, A.1 1 1], by
    have := A.2
    rw [Matrix.det_fin_two] at this
    rw [Matrix.det_fin_two_of, neg_mul_neg, this]⟩

/-- The mirror image of a rooted tree. -/
def Code.mirror : Code → Code
  | .solid => .solid
  | .node A s B t => .node A.mirror s.mirror B.mirror t.mirror

theorem Gluing.monomialMap_mirror (A : Gluing) (x : Circle × Circle) :
    Torus.monomialMap A.mirror.1 x =
      ((Torus.monomialMap A.1 (x.1, x.2⁻¹)).1, (Torus.monomialMap A.1 (x.1, x.2⁻¹)).2⁻¹) := by
  simp [Gluing.mirror, Torus.monomialMap_apply, mul_comm]

theorem Code.mirror_eq_solid_iff {c : Code} : c.mirror = .solid ↔ c = .solid := by
  cases c <;> simp [Code.mirror]

theorem Code.IsReduced.mirror {c : Code} (h : c.IsReduced) : c.mirror.IsReduced := by
  induction c with
  | solid => trivial
  | node A s B t hs ht =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨fun h => h1 (Code.mirror_eq_solid_iff.1 h), hs h2,
      fun h => h3 (Code.mirror_eq_solid_iff.1 h), ht h4⟩

private theorem range_comp_flip {X Y : Type*} (j : X × Circle → Y) :
    Set.range (fun x : X × Circle => j (x.1, x.2⁻¹)) = Set.range j :=
  ((Equiv.refl X).prodCongr (Equiv.inv Circle)).surjective.range_comp j

theorem IsAttached.mirror {M : Type u} [TopologicalSpace M] {j : holedAnnulus 1 × Circle → M}
    {i : Fin 3} {A : Gluing} {K : Set M} {f : Circle × Circle → K} (h : IsAttached j i A K f) :
    IsAttached (fun x => j (x.1, x.2⁻¹)) i A.mirror K fun x => f (x.1, x.2⁻¹) where
  isClosed := h.isClosed
  range_inter_eq := by
    rw [range_comp_flip j, h.range_inter_eq, ← range_comp_flip (j ∘ pantsTorus i)]
    rfl
  apply_eq x := by
    rw [h.apply_eq, A.monomialMap_mirror]
    simp [pantsTorus]

/-- **The mirror image is realised** with the direction of the second coordinate reversed. -/
theorem Code.Realises.mirror {c : Code} {M : Type u} [TopologicalSpace M] {φ : Circle × Circle → M}
    (h : c.Realises M φ) : c.mirror.Realises M fun x => φ (x.1, x.2⁻¹) := by
  induction c generalizing M with
  | solid =>
    obtain ⟨e, he⟩ := h
    exact ⟨((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle)).trans e, fun z w => he z w⁻¹⟩
  | node A s B t hs ht =>
    obtain ⟨j, K, L, f, g, hj, hK, hsK, hL, htL, hKL, hcov, rfl⟩ := h
    refine ⟨fun x => j (x.1, x.2⁻¹), K, L, _, _,
      hj.comp ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle)).isClosedEmbedding,
      hK.mirror, hs hsK, hL.mirror, ht htL, hKL, ?_, rfl⟩
    rw [range_comp_flip j, hcov]

end FurtherProofs.GraphManifold

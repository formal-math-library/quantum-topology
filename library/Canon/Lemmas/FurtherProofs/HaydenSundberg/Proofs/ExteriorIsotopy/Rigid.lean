/-
Topological rigidity of irreducible 3-manifolds relative to the boundary.
-/
import Canon.Manifold3.Waldhausen.Proofs

/-!
# Rigidity of irreducible 3-manifolds relative to the boundary

A homeomorphism of a compact connected orientable irreducible 3-manifold that fixes the homotopy
class of every path between boundary points is isotopic to the identity relative to the boundary:
Waldhausen's uniqueness, read through a smooth model of the manifold.

## Main results

* `FurtherProofs.HaydenSundberg.isIsotopicToIdRel_of_fixesPathClasses`
-/

noncomputable section

open Set Canon
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Fixing path classes is kept by a homeomorphism of the space. -/
theorem fixesPathClasses_conj {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) {A : Set M} {B : Set N} (hAB : ∀ x, e x ∈ B ↔ x ∈ A) {f : M ≃ₜ M}
    (hf : FixesPathClasses A (f : C(M, M))) :
    FixesPathClasses B ((e.symm.trans (f.trans e) : N ≃ₜ N) : C(N, N)) := by
  intro x hx y hy p
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  let q : Path x y :=
    (p.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  obtain ⟨hfx, hfy, h⟩ := hf x ((hAB x).1 hx) y ((hAB y).1 hy) q
  have hx' : e (f (e.symm (e x))) = e x := by
    rw [e.symm_apply_apply]; exact congrArg e hfx
  have hy' : e (f (e.symm (e y))) = e y := by
    rw [e.symm_apply_apply]; exact congrArg e hfy
  refine ⟨hx', hy', ?_⟩
  have h' := h.map (e : C(M, N))
  have h1 : (q.map (e : C(M, N)).continuous) = p := Path.ext (funext fun t => by simp [q])
  rw [h1] at h'
  exact h'

/-- Being isotopic to the identity relative to a set is kept by a homeomorphism of the space. -/
theorem isIsotopicToIdRel_conj {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) {A : Set M} {B : Set N} (hAB : ∀ x, x ∈ A → e x ∈ B) {f : M ≃ₜ M}
    (hf : IsIsotopicToIdRel B (e.symm.trans (f.trans e))) : IsIsotopicToIdRel A f := by
  obtain ⟨F, h, h0, h1, hB⟩ := hf
  refine ⟨((Homeomorph.refl _).prodCongr e).trans (F.trans ((Homeomorph.refl _).prodCongr e.symm)),
    fun p => h _, fun x => ?_, fun x => ?_, fun s x hx => ?_⟩
  · simp [h0]
  · simp [h1]
  · simp [hB s (e x) (hAB x hx)]

/-- **Rigidity relative to the boundary.**  A homeomorphism of a compact connected orientable
irreducible 3-manifold with non-empty boundary that fixes the classes of the paths between
boundary points is isotopic to the identity relative to the boundary. -/
theorem isIsotopicToIdRel_of_fixesPathClasses {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hirr : IsIrreducible M) (hor : IsOrientableManifold 3 M)
    (hbd : (manifoldBoundary 3 M).Nonempty) {f : M ≃ₜ M}
    (hf : FixesPathClasses (manifoldBoundary 3 M) (f : C(M, M))) :
    IsIsotopicToIdRel (manifoldBoundary 3 M) f := by
  obtain ⟨P, _, _, _, _, _, _, o, h, hk, hb, hP, hr, hne, e, he⟩ := hirr.exists_sideModel hor hbd
  exact isIsotopicToIdRel_conj e (fun x hx => (he x).2 hx)
    (Chartwise.isIsotopicallyRigid_of_discsRetreat o hk hb hP hr hne _
      (fixesPathClasses_conj e he hf))

end FurtherProofs.HaydenSundberg

end

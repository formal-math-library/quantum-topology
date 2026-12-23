/-
Isotopies of the boundary torus of the manifolds of a tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar

/-!
# Isotopies of the boundary torus

Whether a space is made of the pieces of a rooted tree depends on the parametrisation of its
boundary torus only up to isotopy: an isotopy of the torus is carried out in a collar.

## Main results

* `GraphManifold.Code.Realises.isotopy`: change of the parametrisation by an isotopy.
-/

open unitInterval

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- An isotopy of a compact Hausdorff space is one homeomorphism of the product with the
interval. -/
theorem exists_homeomorph_of_isotopy {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {H : X × I → X} (hH : Continuous H) (hb : ∀ t, Function.Bijective fun x => H (x, t)) :
    ∃ e : X × I ≃ₜ X × I, ∀ q, e q = (H q, q.2) := by
  have h : Function.Bijective fun q : X × I => (H q, q.2) := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · obtain ⟨x, t⟩ := p
      obtain ⟨y, s⟩ := q
      obtain ⟨e1, rfl : t = s⟩ := Prod.ext_iff.1 e
      rw [(hb t).1 e1]
    · obtain ⟨x, hx⟩ := (hb q.2).2 q.1
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  exact ⟨(hH.prodMk continuous_snd).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ h),
    fun _ => rfl⟩

/-- **Isotopies of the boundary torus are absorbed.**  If the parametrisation of the boundary torus
of a space made of the pieces of a tree is changed by the end of an isotopy, then the space is still
made of these pieces. -/
theorem Code.Realises.isotopy {s : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : s.Realises M φ) {H : (Circle × Circle) × I → Circle × Circle}
    (hH : Continuous H) (h0 : ∀ x, H (x, 0) = x) (hb : ∀ t, Function.Bijective fun x => H (x, t)) :
    s.Realises M fun x => φ (H (x, 1)) := by
  obtain ⟨a, c, hac, h1⟩ := h.exists_collar
  obtain ⟨E, hE⟩ := exists_homeomorph_of_isotopy hH hb
  obtain ⟨e, -, he⟩ := hac.exists_homeomorph hac (Homeomorph.refl _) E (fun _ => rfl) fun x => by
    rw [hE, h0]
  convert h.congr e using 1
  exact funext fun x => by
    rw [Function.comp_apply, ← h1 x, he, hE, h1]

end FurtherProofs.GraphManifold

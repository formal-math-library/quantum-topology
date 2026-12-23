/-
Maps of link homology induced by isomorphisms of marked complexes in the homotopy category.
-/
import Canon.Lemmas.Checks.KhovanovRozansky.InducedComposites
import Canon.Lemmas.KhovanovRozansky.InsideEquivalence

/-!
# The maps of homology of isomorphisms in the homotopy category

When every component without crossings is marked, a morphism of marked complexes and an inverse of
it up to homotopy induce inverse maps of link homology.  So an isomorphism in the homotopy category
induces a bijective map, and when that map is zero, there is only one morphism between the
homologies.

## Main results

* `KhovanovRozansky.DiscMatching.Induces.comp_eq_id`: inverse maps of homology.
* `KhovanovRozansky.LinkMarking.IsHomotopyEquivalence.bijective`: isomorphisms in the homotopy
  category induce bijective maps.
* `KhovanovRozansky.LinkMarking.IsHomotopyEquivalence.subsingleton_hom`: when such a map is zero,
  all morphisms between the homologies agree.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum

namespace KhovanovRozansky

open DiscMatching

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
  {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
  {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
    ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}

/-- Two morphisms of marked complexes whose composite is homotopic to the identity induce maps of
homology whose composite is the identity. -/
theorem DiscMatching.Induces.comp_eq_id (hm : ∀ l, 0 < L.marking.loopMarks l)
    {h : L.marking'.Chain n →ₗ[ℚ] L.marking.Chain n}
    (hinv : L.marking.IsNullHomotopic n (h ∘ₗ g - LinearMap.id))
    {ψ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)}
    (hφ : L.Induces n p 0 0 g φ) (hψ : L.symm.Induces n p 0 0 h ψ) : ψ ∘ₗ φ = LinearMap.id := by
  obtain ⟨m, m', P, M⟩ := L
  have hc := Checks.KhovanovRozansky.induces_comp (P'' := ⊥) (M'' := ⊥) hφ hψ
  rw [CharTwo.add_self_eq_zero, add_zero] at hc
  have hi := Checks.KhovanovRozansky.induces_id (n := n) (m := m) (P := ⊥) (M := ⊥)
  have hN := (isNullHomotopic_iff_of_allInside (P := (⊥ : m.Position ≃. m.Position))
    (M := (⊥ : m.MarkVar ≃. m.MarkVar)) (fun _ => rfl) fun _ => rfl).2 hinv
  have h1 := hi.of_isNullHomotopic hm hc.1 hi.1 (c := 1) (by rwa [one_smul])
  rw [one_smul] at h1
  exact Induces.eq (L := (⟨m, m, ⊥, ⊥⟩ : DiscMatching X X)) hm hc h1

/-- An isomorphism of marked complexes in the homotopy category induces a bijective map of
homology. -/
theorem LinkMarking.IsHomotopyEquivalence.bijective (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hg : L.marking.IsHomotopyEquivalence n L.marking' p g)
    (hφ : L.Induces n p 0 0 g φ) : Function.Bijective φ := by
  obtain ⟨-, h, hh, h₁, h₂⟩ := hg
  obtain ⟨ψ, hψ, -⟩ := existsUnique_induces (L := L.symm) hm' hm hh
  exact Function.bijective_iff_has_inverse.2
    ⟨ψ, LinearMap.congr_fun (Induces.comp_eq_id hm h₁ hφ hψ),
      LinearMap.congr_fun (Induces.comp_eq_id (L := L.symm) hm' h₂ hψ hφ)⟩

/-- When an isomorphism of marked complexes in the homotopy category induces zero, both homologies
are zero and there is only one morphism between them. -/
theorem LinkMarking.IsHomotopyEquivalence.subsingleton_hom (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hg : L.marking.IsHomotopyEquivalence n L.marking' p g)
    (h0 : L.Induces n p 0 0 g 0) : Subsingleton (homologyObject n X ⟶ homologyObject n Y) := by
  have h1 := (hg.bijective hm hm' h0).1
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep a
  obtain ⟨b, rfl⟩ := Quot.exists_rep b
  exact congrArg (Quot.mk _) (Subtype.ext (LinearMap.ext fun x => by
    rw [h1 (a₁ := x) (a₂ := 0) rfl, map_zero, map_zero]))

end KhovanovRozansky

end

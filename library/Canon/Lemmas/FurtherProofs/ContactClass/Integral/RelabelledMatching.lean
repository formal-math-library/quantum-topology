/-
Matchings of hat complexes with other names of the generators.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.MatchingMap

/-!
# Matchings with other names of the generators

A chain map of hat complexes that cancels a matching still does so after the generators of either
complex have got other names, and the matching keeps the same sets of generators.

## Main results

* `FurtherProofs.ContactClass.isMatching_relabel`: the matching.
* `FurtherProofs.ContactClass.KeepsMatching.relabel`: the sets that it keeps.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels FloerTheory HeegaardFloer Function

noncomputable section

namespace FurtherProofs.ContactClass

variable {R : Type*} [CommRing R] {G G' G₁ G₁' Q : Type*} {e : G ⊕ (Q ⊕ Q) ≃ G'}
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R} {T : Set G} {T' : Set G'}

/-- Convolutions do not depend on the names of the generators in the middle. -/
private theorem convolve_comp {A B : Type*} (σ : G₁ ≃ G) (a : A → G → ℤ → R) (b : G → B → ℤ → R)
    (x : A) (y : B) (n : ℤ) :
    convolve (fun (x : A) (z : G₁) => a x (σ z)) (fun z (y : B) => b (σ z) y) x y n =
      convolve a b x y n :=
  finsum_comp_equiv σ (f := fun z => ∑ k ∈ Finset.Icc 0 n, a x z k * b z y (n - k))

/-- **Matchings with other names of the generators.** -/
theorem isMatching_relabel (σ : G₁ ≃ G) (σ' : G₁' ≃ G') (h : IsMatching e c c' f Flavour.hat) :
    IsMatching ((σ.sumCongr (.refl (Q ⊕ Q))).trans (e.trans σ'.symm)) (fun x y => c (σ x) (σ y))
      (fun x y => c' (σ' x) (σ' y)) (fun x y => f (σ x) (σ' y)) Flavour.hat where
  neg_source _ _ := h.neg_source _ _
  neg_target _ _ := h.neg_target _ _
  neg _ _ := h.neg _ _
  square := funext₃ fun x y n => (convolve_comp σ' (fun x z => c' (σ' x) z)
    (fun z y => c' z (σ' y)) x y n).trans (congrFun₃ h.square (σ' x) (σ' y) n)
  comm := funext₃ fun x y n => (convolve_comp σ' (fun x z => f (σ x) z)
    (fun z y => c' z (σ' y)) x y n).trans ((congrFun₃ h.comm (σ x) (σ' y) n).trans
      (convolve_comp σ (fun x z => c (σ x) z) (fun z y => f z (σ' y)) x y n).symm)
  partner x := by simpa using h.partner (σ x)
  pair q := by simpa using h.pair q
  steps := by
    have key : ∀ a b : G₁ ⊕ Q, (b ≠ a ∧ blockCoeff (fun x y => f (σ x) (σ' y))
        (fun x y => c' (σ' x) (σ' y)) ((matchingSplit G₁ Q).trans
          ((σ.sumCongr (.refl (Q ⊕ Q))).trans (e.trans σ'.symm))) a b 0 ≠ 0) →
        b.map σ id ≠ a.map σ id ∧
          blockCoeff f c' ((matchingSplit G Q).trans e) (a.map σ id) (b.map σ id) 0 ≠ 0 := by
      refine fun a b ⟨hn, hne⟩ =>
        ⟨fun h => hn (Sum.map_injective.2 ⟨σ.injective, injective_id⟩ h), ?_⟩
      rcases a with x | q <;> rcases b with y | q' <;> simpa [blockCoeff, matchingSplit] using hne
    exact .inr ⟨(Set.finite_singleton (0 : ℤ)).bddBelow, fun a ha => h.steps.elim
      (fun h' => h'.2.2.2 (a.map σ id) (ha.lift _ fun a b hab =>
        ⟨0, .inl (key a b hab).1, (key a b hab).2⟩))
      fun h' => h'.2 (a.map σ id) (ha.lift _ key)⟩

/-- **The sets that a matching keeps** with other names of the generators. -/
theorem KeepsMatching.relabel (σ : G₁ ≃ G) (σ' : G₁' ≃ G') (h : KeepsMatching e c' f T T') :
    KeepsMatching ((σ.sumCongr (.refl (Q ⊕ Q))).trans (e.trans σ'.symm))
      (fun x y => c' (σ' x) (σ' y)) (fun x y => f (σ x) (σ' y)) (σ ⁻¹' T) (σ' ⁻¹' T') where
  map _ hx _ hy := h.map _ hx _ hy
  differential _ hx _ hy := h.differential _ hx _ hy
  partner x hx := h.partner (σ x) (by simpa using hx)
  pair q hq := by simpa using h.pair q (by simpa using hq)

end FurtherProofs.ContactClass

end

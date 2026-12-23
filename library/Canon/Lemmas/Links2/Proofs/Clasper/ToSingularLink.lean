/-
Links with arcs as singular links without double points.
-/
import Canon.Lemmas.Links2.Proofs.Clasper.SingularProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Vassiliev
import Canon.Published2.ProperLink

/-!
# Links as singular links

`Canon.ProperLink.toSingular` regards a link of the proofs as a singular link without double points,
and `Published2.ProperLink.toSingularLink` does the same with an official link.  Both keep the
circles and the arcs, so the singular links of a link in the two forms are the same.

## Main results

* `Published2.Links.SingularProperLink.isSame_toSingular_iff`: a link is an official link exactly
  when its singular link is that of the official link.
* `Published2.Links.SingularProperLink.isSame_toSingular_iff_exists`,
  `Published2.Links.SingularProperLink.isSame_toSingularLink_iff_exists`: so the singular links of
  links correspond to each other.
-/

open Clasper Published2.ProperLink
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SingularProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}

/-- **The two passages to singular links agree**: an official link is a link of the proofs exactly
when its official singular link is the singular link of the proofs. -/
theorem isSame_toSingular_iff {γ : Link J M P c} {L : Canon.ProperLink J M c a} :
    IsSame (toSingularLink γ) L.toSingular ↔ ProperLink.IsSame γ L :=
  ⟨fun h => ⟨h.circle, h.arc⟩, fun h => ⟨h.circle, h.arc⟩⟩

/-- An official singular link is the singular link of a link `L` of the proofs exactly when it is
the official singular link of an official link that is `L`. -/
theorem isSame_toSingular_iff_exists {S : SingularLink J M P c} {L : Canon.ProperLink J M c a} :
    IsSame S L.toSingular ↔ ∃ γ : Link J M P c, ProperLink.IsSame γ L ∧ S = toSingularLink γ := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := S.exists_link_iff.2
      (h.doublePoints_eq.symm.trans L.doublePoints_toSingular)
    obtain rfl : S = toSingularLink γ := SingularLink.ext hγ.symm
    exact ⟨γ, isSame_toSingular_iff.1 h, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact isSame_toSingular_iff.2 h

/-- A singular link of the proofs is the official singular link of a link `γ` exactly when it is the
singular link of a link of the proofs that is `γ`. -/
theorem isSame_toSingularLink_iff_exists {γ : Link J M P c} {S : Canon.SingularProperLink J M c a} :
    IsSame (toSingularLink γ) S ↔
      ∃ L : Canon.ProperLink J M c a, ProperLink.IsSame γ L ∧ S = L.toSingular := by
  constructor
  · intro h
    have hS : ∀ p q : Canon.ComponentParam c a, p.IsValid → q.IsValid →
        p.point S.circle S.arc = q.point S.circle S.arc → p.IsSame q := fun p q hp hq e => by
      by_contra hne
      have hx : p.point S.circle S.arc ∈ S.doublePoints :=
        (Set.Finite.mem_toFinset _).2 ⟨p, q, hp, hq, hne, rfl, e.symm⟩
      rw [h.doublePoints_eq] at hx
      exact absurd hx (Finset.notMem_empty _)
    exact ⟨⟨S.circle, S.arc, S.isProperImmersionFamily,
      fun i j s t e => (hS (.inl i, s) (.inl j, t) trivial trivial e).imp_left Sum.inl.inj,
      fun i j s hs t ht e => (hS (.inr i, s) (.inr j, t) hs ht e).imp Sum.inr.inj Eq.symm,
      fun i j s t ht e => Sum.inl_ne_inr (hS (.inl i, s) (.inr j, t) trivial ht e).1⟩,
      ⟨h.circle, h.arc⟩, rfl⟩
  · rintro ⟨L, h, rfl⟩
    exact isSame_toSingular_iff.2 h

end Published2.Links.SingularProperLink

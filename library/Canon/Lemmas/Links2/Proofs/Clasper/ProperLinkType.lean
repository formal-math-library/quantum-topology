import Canon.Lemmas.Links2.Proofs.Clasper.ProperLink
import Canon.Other.Proofs.FiniteType.Goussarov.ProperVassiliev

/-!
# Isotopy classes of links with arcs

`Canon.ProperLinkType` is the set of the classes of the links of the proofs under isotopy relative
to the ends of the arcs, and `Canon.ProperLink.type` sends a link to its class.  Officially links
are compared within one pattern of ends, by `Clasper.Link.Equivalent`.  A class of the proofs is a
pattern together with an official class of links of this pattern.

## Main results

* `Published2.Links.ProperLink.type_eq_type_iff`: links have the same class in the proofs exactly
  when they are officially equivalent.
* `Published2.Links.ProperLink.existsUnique_properLinkType_equiv`: in a manifold with smooth
  boundary the sets of classes are the same.
-/

open Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- Two links of the proofs have the same class exactly when they are isotopic. -/
theorem type_eq_type_iff_isIsotopic {L L' : Canon.ProperLink J M c a} :
    L.type = L'.type ↔ L.IsIsotopic L' :=
  Quot.eq.trans (Relation.EqvGen.is_equivalence _).eqvGen_iff

/-- **The class of a link.**  Two links of the proofs that are official links of one pattern have
the same class exactly when they are officially equivalent. -/
theorem type_eq_type_iff {γ γ' : Link J M P c} {L L' : Canon.ProperLink J M c a} (h : IsSame γ L)
    (h' : IsSame γ' L') : L.type = L'.type ↔ γ.Equivalent γ' :=
  type_eq_type_iff_isIsotopic.trans (h.isIsotopic_iff h')

/-- Isotopic links of the proofs that are official links have the same pattern. -/
theorem pattern_eq_of_isIsotopic {P' : Fin a × Bool → M} {γ : Link J M P c} {γ' : Link J M P' c}
    (h : γ.toProperLink.IsIsotopic γ'.toProperLink) : P = P' := by
  obtain ⟨Φ, Ψ, -, -, -, hend, -, h01⟩ := Canon.ProperLink.isIsotopic_iff_isotopyStep.1 h
  funext ⟨i, b⟩
  rw [← (isSame_toProperLink γ).arc_fromEnd, ← (isSame_toProperLink γ').arc_fromEnd]
  cases b
  · simpa [fromEnd] using (hend i 1).1.symm.trans (h01 i 0 (by simp)).2
  · simpa [fromEnd] using (hend i 1).2.symm.trans (h01 i 1 (by simp)).2

/-- Official equivalence of links is an equivalence relation. -/
theorem equivalence_equivalent : Equivalence (Link.Equivalent (I := J) (P := P) (c := c)) where
  refl γ := (type_eq_type_iff (isSame_toProperLink γ) (isSame_toProperLink γ)).1 rfl
  symm {γ γ'} h := (type_eq_type_iff (isSame_toProperLink γ') (isSame_toProperLink γ)).1
    ((type_eq_type_iff (isSame_toProperLink γ) (isSame_toProperLink γ')).2 h).symm
  trans {γ γ' γ''} h h' := (type_eq_type_iff (isSame_toProperLink γ) (isSame_toProperLink γ'')).1
    (((type_eq_type_iff (isSame_toProperLink γ) (isSame_toProperLink γ')).2 h).trans
      ((type_eq_type_iff (isSame_toProperLink γ') (isSame_toProperLink γ'')).2 h'))

/-- **The set of classes.**  In a manifold with smooth boundary the classes of the proofs are the
pairs of a pattern and an official class of links of this pattern: exactly one bijection sends the
class of every link to the official class of the same link. -/
theorem existsUnique_properLinkType_equiv {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] (a c : ℕ) :
    ∃! e : Canon.ProperLinkType (𝓡∂ n) N c a ≃
        Σ P : Fin a × Bool → N, Quot (Link.Equivalent (I := 𝓡∂ n) (P := P) (c := c)),
      ∀ (P : Fin a × Bool → N) (γ : Link (𝓡∂ n) N P c) (L : Canon.ProperLink (𝓡∂ n) N c a),
        IsSame γ L → e L.type = ⟨P, Quot.mk _ γ⟩ := by
  let f : (Σ P : Fin a × Bool → N, Quot (Link.Equivalent (I := 𝓡∂ n) (P := P) (c := c))) →
      Canon.ProperLinkType (𝓡∂ n) N c a := fun x => Quot.lift (fun γ => γ.toProperLink.type)
    (fun γ γ' => (type_eq_type_iff (isSame_toProperLink γ) (isSame_toProperLink γ')).2) x.2
  have hf (P : Fin a × Bool → N) (γ : Link (𝓡∂ n) N P c) (L : Canon.ProperLink (𝓡∂ n) N c a)
      (h : IsSame γ L) : f ⟨P, Quot.mk _ γ⟩ = L.type :=
    type_eq_type_iff_isIsotopic.2 (h.isIsotopic_toProperLink.symm _ _)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨P, ⟨γ⟩⟩ ⟨P', ⟨γ'⟩⟩ h
      obtain rfl := pattern_eq_of_isIsotopic (type_eq_type_iff_isIsotopic.1 h)
      exact congrArg (Sigma.mk P) (Quot.sound
        ((type_eq_type_iff (isSame_toProperLink γ) (isSame_toProperLink γ')).1 h))
    · rintro ⟨L⟩
      obtain ⟨P, γ, h⟩ := exists_isSame L
      exact ⟨⟨P, Quot.mk _ γ⟩, hf P γ L h⟩
  have he (P : Fin a × Bool → N) (γ : Link (𝓡∂ n) N P c) (L : Canon.ProperLink (𝓡∂ n) N c a)
      (h : IsSame γ L) : (Equiv.ofBijective f hbij).symm L.type = ⟨P, Quot.mk _ γ⟩ :=
    (Equiv.ofBijective f hbij).symm_apply_eq.2 (hf P γ L h).symm
  refine ⟨(Equiv.ofBijective f hbij).symm, he, fun e he' => Equiv.ext ?_⟩
  rintro ⟨L⟩
  obtain ⟨P, γ, h⟩ := exists_isSame L
  exact (he' P γ L h).trans (he P γ L h).symm

end Published2.Links.ProperLink

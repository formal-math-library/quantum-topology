import Canon.Bridge.Proofs.Clasper.BraidBall
import Canon.Lemmas.Links3.Proofs.Clasper.ArcLink

/-!
# Stanford's equivalence of links by pure braid commutators

Some proofs put the braid of a word in place of straight strands inside an embedded ball,
`Canon.ProperLink.IsPkPrimeEquivalent`. Officially a geometric braid of any shape is put into an
embedded cylinder, `Clasper.Link.PEquivalentUpToIsotopy`. The two relations are the same, for each
term of the lower central series of the pure braid groups.

## Main result

* `Published3.Links.isPkPrimeEquivalent_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {a c k : ℕ}

/-- Isotopic links of the proofs have arcs with the same ends. -/
theorem ends_eq_of_isIsotopic {L L' : Canon.ProperLink J M c a} (h : L.IsIsotopic L') (i : Fin a) :
    L.arc i 0 = L'.arc i 0 ∧ L.arc i 1 = L'.arc i 1 := by
  have e := congrFun (congrArg Canon.ProperLinkType.ends (Quot.sound h : L.type = L'.type)) i
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **`P'_k`-equivalence.** Two links in an oriented 3-manifold with smooth boundary are
`P'_k`-equivalent in the sense of the proofs exactly when they run through the curves of two
official links of one pattern that are `P'_k`-equivalent. -/
theorem isPkPrimeEquivalent_iff (hJ : HasBoundaryFunctions J M) (o : Canon.ManifoldOrientation J M)
    (L L' : Canon.ProperLink J M c a) :
    L.IsPkPrimeEquivalent o k L' ↔
      ∃ (P : Fin a × Bool → M) (γ γ' : Clasper.Link J M P c),
        SameCurves γ.curves L.circle L.arc ∧ SameCurves γ'.curves L'.circle L'.arc ∧
          γ.PEquivalentUpToIsotopy k γ' := by
  have key : ∀ {P : Fin a × Bool → M} {γ γ' : Clasper.Link J M P c},
      SameCurves γ.curves L.circle L.arc → SameCurves γ'.curves L'.circle L'.arc →
        (L.IsPkPrimeEquivalent o k L' ↔ γ.PEquivalentUpToIsotopy k γ') := by
    intro P γ γ' h h'
    rw [Clasper.Link.pEquivalentUpToIsotopy_iff_isPkPrimeEquivalent
      (o := Manifold.Orientation.ofOther o), Manifold.Orientation.toOther_ofOther]
    constructor
    · rintro ⟨g, g', h₁, h₂, hg⟩
      exact ⟨g, g', .trans _ _ _ h.isIsotopic h₁, .trans _ _ _ h₂ (.symm _ _ h'.isIsotopic), hg⟩
    · rintro ⟨g, g', h₁, h₂, hg⟩
      exact ⟨g, g', .trans _ _ _ (.symm _ _ h.isIsotopic) h₁, .trans _ _ _ h₂ h'.isIsotopic, hg⟩
  refine ⟨fun hL => ?_, fun ⟨P, γ, γ', h, h', hγ⟩ => (key h h').2 hγ⟩
  obtain ⟨γ, h⟩ := exists_link_sameCurves (P := fun e => L.arc e.1 (if e.2 then 1 else 0)) hJ L
    fun i => by simp
  obtain ⟨γ', h'⟩ := exists_link_sameCurves (P := fun e => L.arc e.1 (if e.2 then 1 else 0)) hJ L'
    fun i => by
      obtain ⟨g, g', h₁, h₂, n, w, hw, -, e, -, -, -, hag⟩ := hL
      obtain ⟨-, h0, h1, -⟩ := hag.2 i
      have e₁ := ends_eq_of_isIsotopic h₁ i
      have e₂ := ends_eq_of_isIsotopic h₂ i
      exact ⟨by simp [← e₂.1, h0, e₁.1], by simp [← e₂.2, h1, e₁.2]⟩
  exact ⟨_, γ, γ', h, h', (key h h').1 hL⟩

end Published3.Links

import Canon.Lemmas.GeometricCanonicalBasis.CellDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FrameDimension
import Canon.Lemmas.GeometricCanonicalBasis.WordPaving

/-!
# Morphisms of odd degree between the complexes `L_ν`

The morphisms between the direct images of the constant sheaves of two schemes of stable flags are
counted by the cells of the scheme of pairs of stable flags, and these contribute in even degrees.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u}
  [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {d : I → ℕ} {m m' : ℕ} {n : ℤ}
  (hn : Odd n)

include hℓ hn

/-- There are no morphisms of odd degree between the direct images of the constant sheaves of two
schemes of stable flags. -/
theorem eq_zero_of_odd_of_isGood {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}
    (hν : IsGood ℓ k (flagMap out inn k d ν)) (hν' : IsGood ℓ k (flagMap out inn k d ν'))
    (h : ∀ i, ∑ r, ν' r i = d i)
    (f : (AdicComplex.pushforward ℓ (flagMap out inn k d ν)).obj (AdicComplex.constant ℓ _) ⟶
      ((AdicComplex.pushforward ℓ (flagMap out inn k d ν')).obj (AdicComplex.constant ℓ _))⟦n⟧) :
    f = 0 := by
  choose e he using fun i => exists_monotone_level (h i)
  obtain ⟨ψ, hψ, h⟩ := exists_pairPaving
    (IsPullback.of_hasPullback (flagMap out inn k d ν) (flagMap out inn k d ν')) he
  have := hν'.isProper
  obtain ⟨_, h'⟩ := finrank_hom_pushforward_constant hℓ
    (IsPullback.of_hasPullback (flagMap out inn k d ν) (flagMap out inn k d ν')) hν
    (repSpace out inn k d ↘ Spec (.of k)) hψ (D := fun _ => ChartIndex out inn ν') (fun p => by
      obtain ⟨φ, hφ, hover, -, hfac⟩ := exists_flagChart (out := out) (inn := inn) (k := k)
        p.1.equiv
      obtain ⟨g, hg⟩ := hfac (ψ p ≫ pullback.snd _ _) _ (h p).2.snd
      refine ⟨inferInstance, inferInstance, φ, g, hφ, hg, ?_⟩
      rw [← hover, ← Category.assoc, hg, ← (h p).1, Category.assoc (ψ p ≫ _)]) n
  have := Module.finrank_zero_iff.1 (h'.trans (Nat.card_eq_zero.2 (.inl ⟨fun p =>
    Int.not_even_iff_odd.2 hn (p.2 ▸ even_two_mul _)⟩)))
  exact Subsingleton.elim _ _

/-- The complex `L_ν` has no endomorphisms of odd degree. -/
theorem flagComplex_eq_zero_of_odd {ν : Fin m → I × ℕ}
    (hν : IsGood ℓ k (flagMap out inn k d (flagType ν))) (h : ∑ r, flagType ν r = d)
    (f : flagComplex out inn k ℓ d ν ⟶ (flagComplex out inn k ℓ d ν)⟦n⟧) : f = 0 := by
  obtain ⟨e⟩ := nonempty_iso_flagComplex out inn k ℓ d _ h rfl
  let L := (AdicComplex.pushforward ℓ (flagMap out inn k d (flagType ν))).obj (.constant ℓ _)
  obtain ⟨g, hg⟩ := (homShiftEquiv (PadicAlgCl ℓ) L L (add_comm n _)).surjective
    (e.inv ≫ f ≫ e.hom⟦n⟧' )
  rw [eq_zero_of_odd_of_isGood hℓ hn hν hν (fun i => by rw [← h, Finset.sum_apply]) g,
    map_zero] at hg
  rw [← cancel_epi e.inv, ← cancel_mono (e.hom⟦n⟧' ), Category.assoc, ← hg, comp_zero, zero_comp]

end ComparisonTheorems.GeometricCanonicalBasis

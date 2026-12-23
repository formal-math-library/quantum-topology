/-
Discs over an unknot with two positive punctures.
-/
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FiniteCounts

/-!
# Discs with two positive punctures

The product on the enhanced knot contact homology of an unknot is not zero.  So for all generic data
some disc with two positive punctures has a sign.

## Main results

* `KnotContact.LinkChoices.exists_isProductDisc_unknot`
-/

open Multiplicative

noncomputable section

namespace KnotContact.LinkChoices

variable {K : SpaceKnot} {D : LinkChoices K}

/-- The product of two chains of lowest degree is zero, if the products of all chords are. -/
private theorem lowestProduct_eq_zero (hD : D.HasFiniteCounts)
    (h : ∀ (a : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 1),
      product hD ⟨a.1, a.2.1⟩ ⟨c.1, c.2.1⟩ = 0)
    (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))
    (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    lowestProduct hD x y = 0 := by
  classical
  have h0 : mu hD (fromLowest x) (fromLowest y) = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    show _ * product hD _ _ * _ = 0
    rw [h, mul_zero, zero_mul]
  rw [lowestProduct, h0, map_zero, map_zero]

/-- The class `1 + m` of an unknot is not zero. -/
theorem one_add_torusClass_ne_zero (hK : K.IsotopicB Knot.unknot) (hD : D.HasFiniteCounts) :
    (1 + torusClass (dA hD) (ofAdd (0, 1)) : RingKK hD) ≠ 0 := fun h => by
  rw [← torusRingHom_of, ← map_one (torusRingHom hD), ← map_add,
    torusRingHom_eq_zero_iff hD hK] at h
  let s : Multiplicative (ℤ × ℤ) →* ℤ :=
    (Units.coeHom ℤ).comp (.mk' (fun γ => (-1 : ℤˣ) ^ (toAdd γ).1) fun γ δ => zpow_add _ _ _)
  have h1 := map_dvd (MonoidAlgebra.lift ℤ ℤ _ s) h
  rw [map_mul, map_add, map_add, map_one, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of] at h1
  norm_num [s] at h1

variable (D)

/-- **Some disc over an unknot with two positive punctures has a sign**, for all generic data. -/
theorem exists_isProductDisc_unknot (hK : K.IsotopicB Knot.unknot) :
    ∃ (a : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 1)
      (E : LinkDisc K D.point D.acs) (σ : ℤˣ), IsProductDisc a.1 c.1 E ∧
        E.HasSign D.cap (insertedCocap D.cap D.cocap) σ := by
  obtain ⟨hD, -⟩ := D.isWellDefined
  obtain ⟨x, y, -, -, -, -, hxy⟩ := exists_generators_unknot hD hK
  by_contra! h
  have h0 (a : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 1) :
      product hD ⟨a.1, a.2.1⟩ ⟨c.1, c.2.1⟩ = 0 := by
    obtain ⟨n, E, σ, w, h1, -, -, h2⟩ :=
      (hD.count_product ⟨a.1, a.2.1⟩ ⟨c.1, c.2.1⟩).exists.choose_spec
    rcases n.eq_zero_or_pos with rfl | hn
    · exact h2.trans (by simp)
    · exact absurd (h1 ⟨0, hn⟩).2.1 (h a c _ _ (h1 ⟨0, hn⟩).1)
  exact one_add_torusClass_ne_zero hK hD (hxy.symm.trans (lowestProduct_eq_zero hD h0 x y))

end KnotContact.LinkChoices

end

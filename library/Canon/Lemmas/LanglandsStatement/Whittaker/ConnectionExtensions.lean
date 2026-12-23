import Canon.Lemmas.Algebra.Homology.LocalProjectiveDimension
import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorFractions

/-!
# Extensions of connections vanish above the dimension

On a smooth affine scheme over a field of characteristic zero whose differentials have rank at most
`d`, a connection has no extensions by modules over the operators in degrees greater than `d`. There
need not be coordinates: there are some on a cover, the operators of its members are fractions of
operators, and the projective dimension is local.

## Main results

* `DerivedGeometry.CoordinateSystem.hasProjectiveDimensionLT_of_finite`: with coordinates.
* `DerivedGeometry.ext_eq_zero_of_rankAtStalk_le`: **the vanishing.**
-/

noncomputable section

open CategoryTheory Abelian DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor.Spencer

universe u

namespace DerivedGeometry

attribute [local instance] SmoothCrystals.functionsModule

variable {k C : Type u} [Field k] [CharZero k] [CommRing C] [Algebra k C] [Algebra.Smooth k C]

/-- Over an algebra with coordinates a connection has projective dimension at most their number. -/
theorem CoordinateSystem.hasProjectiveDimensionLT_of_finite {n : ℕ}
    (c : CoordinateSystem k C (Fin n)) (M : ModuleCat.{u} (differentialOperators k C))
    [Module.Finite C M] : HasProjectiveDimensionLT M (n + 1) := by
  have : IsRegularRing C := (Algebra.smooth_iff_isRegularRing k C).1 inferInstance
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  exact .mk fun i hi L => DifferentialFrame.ext_eq_zero_of_hasCharDimLE c.differentialFrame
    c.isCoordinate_differentialFrame (fun _ _ => inferInstance)
    (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P)
    (c.differentialFrame.hasCharDimLE_of_finite (fun _ _ => rfl) c.ringKrullDim_le) hi L

/-- **Extensions of a connection vanish above the dimension.** -/
theorem ext_eq_zero_of_rankAtStalk_le {d : ℕ}
    (hd : ∀ p : PrimeSpectrum C, Module.rankAtStalk (R := C) Ω[C⁄k] p ≤ d)
    (M L : ModuleCat.{u} (differentialOperators k C)) [Module.Finite C M] {i : ℕ} (hi : d < i)
    (z : Ext.{u} M L i) : z = 0 := by
  have hC (g : C) : Algebra.FormallyEtale C (Localization.Away g) :=
    .of_isLocalization (Submonoid.powers g)
  have hC' (g : C) : Algebra.Smooth k (Localization.Away g) := .comp k C _
  -- coordinates on a finite cover
  have hs : Ideal.span {g : C | ∃ n ≤ d, Nonempty (CoordinateSystem k (Localization.Away g)
      (Fin n))} = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, H⟩ := exists_coordinateSystem_away (k := k) m
    obtain ⟨n, ⟨c⟩⟩ := H (Localization.Away f)
    refine hf (hle (Ideal.subset_span ⟨n, ?_, ⟨c⟩⟩))
    obtain ⟨q, hq⟩ : (⟨m, hm.isPrime⟩ : PrimeSpectrum C) ∈
        Set.range (PrimeSpectrum.comap (algebraMap C (Localization.Away f))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ f]
      exact hf
    have hq' := Module.rankAtStalk_isBaseChange ((isLocalizedModule_iff_isBaseChange
      (Submonoid.powers f) (Localization.Away f)
        (KaehlerDifferential.map k k C (Localization.Away f))).1 inferInstance) q
    have : Module.Free (Localization.Away f) Ω[Localization.Away f⁄k] := .of_basis c.basis
    have : Nontrivial (Localization.Away f) := q.nontrivial
    rw [Module.rankAtStalk_eq_finrank_of_free, hq, Pi.natCast_apply,
      Module.finrank_eq_card_basis c.basis, Fintype.card_fin] at hq'
    exact hq'.le.trans (hd _)
  obtain ⟨s, hs', hs⟩ := (Ideal.span_eq_top_iff_finite _).1 hs
  have : Module.Finite (differentialOperators k C) M := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := C) (M := M)
    refine ⟨t, top_unique fun x _ => ?_⟩
    exact Submodule.span_induction (fun y hy => Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ => add_mem) (fun c y _ hy => Submodule.smul_mem _ (mulOperator c) hy)
      (ht.ge (Submodule.mem_top (x := x)))
  have := RingHom.IsFractionsAt.hasProjectiveDimensionLT (D := differentialOperators k C)
    (φ := (mulOperator (k := k) (A := C)).toRingHom) (s := s)
    (E := fun g => differentialOperators k (Localization.Away g))
    (ε := fun g => extendOperator k C (Localization.Away g)) hs
    (fun g _ => isFractionsAt_extendOperator g) s.finite_toSet
    (fun g _ L => ⟨_, exists_isFractionsAt g L⟩) (fun g hg => ?_) (M := M) (d := d) fun g hg => ?_
  · exact z.eq_zero_of_hasProjectiveDimensionLT (d + 1) hi
  · obtain ⟨n, -, ⟨c⟩⟩ := hs' hg
    exact c.isNoetherianRing_differentialOperators.1
  · obtain ⟨n, hn, ⟨c⟩⟩ := hs' hg
    obtain ⟨v, hv⟩ := exists_isFractionsAt (k := k) (B := Localization.Away g) g M
    have : Module.Finite (Localization.Away g) ((inverseImage k C (Localization.Away g)).obj M) :=
      .equiv (inverseImageFunctions M).symm
    have := c.hasProjectiveDimensionLT_of_finite ((inverseImage k C (Localization.Away g)).obj M)
    exact ⟨_, v, hv, hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by omega)⟩

end DerivedGeometry

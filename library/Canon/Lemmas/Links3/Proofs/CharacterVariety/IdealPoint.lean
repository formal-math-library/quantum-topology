import Canon.Bridge.Proofs.CharacterVariety.Curve
import Canon.Other.Proofs.Lemmas.CharacterVariety.SmoothModelPoint

/-!
# Ideal points of curves

Some proofs give an irreducible curve by a prime ideal `P` of an algebra `R` over `ℂ`, and a point
of its smooth projective model by a valuation ring `O` of the residue field of `P`.  The curve is an
official one, with the same function field, and the ideal points are the official ones.

## Main results

* `Published3.Links.IdealPoints.isIdealPoint_vanishingIdeal_iff`: the ideal points of an official
  curve.
* `Published3.Links.IdealPoints.isIdealPoint_iff`: every ideal point of a prime ideal is an ideal
  point of an official curve.
-/

open AlgebraicSet Canon.CharacterVariety
open TopologicalSpace (IrreducibleCloseds)

namespace Published3.Links.IdealPoints

universe u

section Curve

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} {A : Subalgebra k (V → k)}

/-- The zeros of a prime ideal above the ideal of a curve lie on the curve. -/
theorem zeroLocus_subset_carrier (C : Curve A) {Q : Ideal A} (h : vanishingIdeal A C.carrier ≤ Q) :
    zeroLocus A (Q : Set A) ⊆ C.carrier :=
  (zeroLocus_anti A h).trans (zeroLocus_vanishingIdeal_of_isClosed A C.isClosed).subset

/-- The zeros of a prime ideal above the ideal of a curve, as an irreducible closed subset of the
curve. -/
def curveZeroLocus (C : Curve A) (Q : Ideal A) [Q.IsPrime] (h : vanishingIdeal A C.carrier ≤ Q) :
    letI := zariskiTopology A
    IrreducibleCloseds C.carrier :=
  letI := zariskiTopology A
  { carrier := Subtype.val ⁻¹' zeroLocus A (Q : Set A)
    isIrreducible' := by
      have hQ := C.isIrreducible_zeroLocus_of_le A Q h
      obtain ⟨x, hx⟩ := hQ.1
      refine ⟨⟨⟨x, zeroLocus_subset_carrier C h hx⟩, hx⟩, ?_⟩
      rintro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
      obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hv
      obtain ⟨z, hz, hzU, hzW⟩ := hQ.2 U W hU hW ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
      exact ⟨⟨z, zeroLocus_subset_carrier C h hz⟩, hz, hzU, hzW⟩
    isClosed' := (isClosed_zeroLocus A _).preimage continuous_subtype_val }

/-- The coordinate ring of a curve has Krull dimension one. -/
theorem ringKrullDim_quotient_vanishingIdeal (C : Curve A) :
    ringKrullDim (A ⧸ vanishingIdeal A C.carrier) = 1 := by
  let _ := zariskiTopology A
  let g : PrimeSpectrum.zeroLocus (vanishingIdeal A C.carrier : Set A) ↪o
      (IrreducibleCloseds C.carrier)ᵒᵈ :=
    OrderEmbedding.ofMapLEIff
      (fun p => OrderDual.toDual (curveZeroLocus C p.1.asIdeal p.2)) fun p q => by
        refine ⟨fun h => ?_, fun h x hx => zeroLocus_anti A h hx⟩
        change p.1.asIdeal ≤ q.1.asIdeal
        rw [← C.vanishingIdeal_zeroLocus_of_le A p.1.isPrime.isRadical p.2,
          ← C.vanishingIdeal_zeroLocus_of_le A q.1.isPrime.isRadical q.2]
        exact vanishingIdeal_anti A fun x hx =>
          h (show (⟨x, zeroLocus_subset_carrier C q.2 hx⟩ : C.carrier) ∈ _ from hx)
  have hg : Function.Surjective g := OrderDual.toDual.surjective.forall.2 fun W => by
    have hW := W.isIrreducible'.image Subtype.val continuous_subtype_val.continuousOn
    refine ⟨⟨⟨_, vanishingIdeal_isPrime A _ hW⟩,
      vanishingIdeal_anti A (Subtype.coe_image_subset _ _)⟩,
      congrArg OrderDual.toDual (IrreducibleCloseds.ext ?_)⟩
    change Subtype.val ⁻¹' zeroLocus A (vanishingIdeal A _ : Set A) = _
    rw [zeroLocus_vanishingIdeal_of_isClosed A
      (C.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed'),
      Subtype.val_injective.preimage_image]
    rfl
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso
    ((vanishingIdeal A C.carrier).primeSpectrumQuotientOrderIsoZeroLocus.trans
      (RelIso.ofSurjective g hg)), Order.krullDim_orderDual]
  exact C.dim_eq_one

end Curve

/-- The ideal of an official curve is the ideal of a curve in the sense of the proofs. -/
theorem isCurve_vanishingIdeal {V : Type*} {A : Subalgebra ℂ (V → ℂ)} (C : Curve A) :
    IsCurve (vanishingIdeal A C.carrier) where
  isPrime := inferInstance
  finiteType := C.finiteType
  dim_eq_one := ringKrullDim_quotient_vanishingIdeal C

/-- **Ideal points of a curve.** For an official curve, the ideal points in the sense of the proofs
are the local rings of the official ideal points. -/
theorem isIdealPoint_vanishingIdeal_iff {V : Type u} {A : Subalgebra ℂ (V → ℂ)} (C : Curve A)
    {O : ValuationSubring C.functionField} :
    IsIdealPoint (vanishingIdeal A C.carrier) O ↔
      ∃ x : Place ℂ C.functionField, C.IsIdealPoint x ∧ x.ring = O := by
  constructor
  · intro h
    exact ⟨⟨O, h.algebraMap_mem, h.isDiscreteValuationRing⟩, h.exists_pole, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨isCurve_vanishingIdeal C, x.algebraMap_mem, x.ring_ne_top⟩, hx⟩

/-- The isomorphism of the coordinate rings of a curve and of its preimage under a surjective
homomorphism. -/
noncomputable def quotientComapEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R]
    [Algebra ℂ S] {f : R →ₐ[ℂ] S} (hf : Function.Surjective f) {P : Ideal R} {Q : Ideal S}
    (h : P = Q.comap f.toRingHom) : (R ⧸ P) ≃ₐ[ℂ] S ⧸ Q :=
  AlgEquiv.ofBijective (Ideal.quotientMapₐ Q f h.le)
    ⟨Ideal.quotientMap_injective' (H := h.le) h.ge, Ideal.quotientMap_surjective (H := h.le) hf⟩

/-- Ideal points in the sense of the proofs correspond along a surjective homomorphism. -/
theorem isIdealPoint_comap_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    {f : R →ₐ[ℂ] S} (hf : Function.Surjective f) {P : Ideal R} [P.IsPrime] {Q : Ideal S}
    [Q.IsPrime] (h : P = Q.comap f.toRingHom) {O : ValuationSubring Q.ResidueField} :
    IsIdealPoint P (O.comap (Ideal.ResidueField.map P Q f.toRingHom h)) ↔ IsIdealPoint Q O := by
  have hsurj : Function.Surjective (Ideal.ResidueField.map P Q f.toRingHom h) :=
    ((RingHom.surjectiveOnStalks_of_surjective hf).residueFieldMap_bijective P Q h).2
  have hc : ∀ c : ℂ, Ideal.ResidueField.map P Q f.toRingHom h (algebraMap ℂ _ c) =
      algebraMap ℂ _ c := (Ideal.ResidueField.mapₐ P Q f h).commutes
  have hr : ∀ r : R, IsRegularAt P (O.comap (Ideal.ResidueField.map P Q f.toRingHom h)) r ↔
      IsRegularAt Q O (f r) := fun r =>
    iff_of_eq (congrArg (· ∈ O) (Ideal.ResidueField.map_algebraMap P Q f.toRingHom h r))
  constructor
  · intro hO
    have := hO.isCurve.finiteType
    obtain ⟨r, hr'⟩ := hO.exists_pole
    exact ⟨⟨⟨‹_›, Algebra.FiniteType.equiv ‹_› (quotientComapEquiv hf h),
      (ringKrullDim_eq_of_ringEquiv (quotientComapEquiv hf h).toRingEquiv).symm.trans
        hO.isCurve.dim_eq_one⟩, fun c => hc c ▸ hO.algebraMap_mem c,
      fun hT => hO.ne_top (hT ▸ rfl)⟩, f r, fun h' => hr' ((hr r).2 h')⟩
  · intro hO
    have := hO.isCurve.finiteType
    obtain ⟨s, hs⟩ := hO.exists_pole
    obtain ⟨r, rfl⟩ := hf s
    refine ⟨⟨⟨‹_›, Algebra.FiniteType.equiv ‹_› (quotientComapEquiv hf h).symm,
      (ringKrullDim_eq_of_ringEquiv (quotientComapEquiv hf h).toRingEquiv).trans
        hO.isCurve.dim_eq_one⟩, fun c => ?_, fun hT => hO.ne_top (top_le_iff.1 fun z _ => ?_)⟩,
      r, fun h' => hs ((hr r).1 h')⟩
    · exact ValuationSubring.mem_comap.2 (hc c ▸ hO.algebraMap_mem c)
    · obtain ⟨w, rfl⟩ := hsurj z
      exact ValuationSubring.mem_comap.1 (hT ▸ ValuationSubring.mem_top w)

/-- Every curve in the sense of the proofs is an official one. -/
theorem exists_curve {R : Type u} [CommRing R] [Algebra ℂ R] {P : Ideal R} (hP : IsCurve P) :
    ∃ (V : Type u) (A : Subalgebra ℂ (V → ℂ)) (C : Curve A) (f : R →ₐ[ℂ] A),
      Function.Surjective f ∧ P = (vanishingIdeal A C.carrier).comap f.toRingHom := by
  have := hP.isPrime
  have := hP.finiteType
  let ev : (R ⧸ P) →ₐ[ℂ] ((R ⧸ P) →ₐ[ℂ] ℂ) → ℂ := AlgHom.pi fun φ => φ
  have hev : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun b hb => by
    have hJ : IsJacobsonRing (R ⧸ P) := isJacobsonRing_of_finiteType (A := ℂ)
    rw [← Ideal.mem_bot, ← hJ.out Ideal.isPrime_bot.isRadical, Ideal.jacobson, Submodule.mem_sInf]
    rintro m ⟨-, hm⟩
    have : Ideal.IsMaximal m := hm
    obtain ⟨φ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
    exact congrFun hb φ
  let e : (R ⧸ P) ≃ₐ[ℂ] ev.range := AlgEquiv.ofInjective ev hev
  have hdom : IsDomain ev.range := e.symm.toMulEquiv.isDomain _
  have hdim : ringKrullDim ev.range = 1 :=
    (ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv).trans hP.dim_eq_one
  have hft : Algebra.FiniteType ℂ ev.range := Algebra.FiniteType.equiv ‹_› e
  have hle : Ring.KrullDimLE 1 ev.range := Ring.krullDimLE_iff.2 hdim.le
  have hmax : ¬ (⊥ : Ideal ev.range).IsMaximal := fun h => by
    have h₀ := ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 h)
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot ev.range), hdim] at h₀
    exact one_ne_zero h₀
  obtain ⟨C, -, hC⟩ := exists_curve_of_isPrime ev.range
    (fun ψ => ⟨ψ.comp e.toAlgHom, e.surjective.forall.2 fun b => rfl⟩)
    (fun x y hxy => AlgHom.ext fun b => hxy (e b)) ⊥ hmax
    fun Q hQ hlt => Ideal.isMaximal_of_isPrime_of_ne_bot Q hlt.ne'
  refine ⟨_, ev.range, C, e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ P),
    e.surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  rw [hC]
  ext r
  simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem]

/-- **Ideal points of a prime ideal.** A valuation ring `O` is an ideal point of a prime ideal `P`
of an algebra `R` over `ℂ`, in the sense of the proofs, exactly when `R` maps onto the regular
functions around an official curve `C`, the ideal `P` consists of the functions that vanish on `C`,
and `O` is the local ring of an official ideal point of `C`. -/
theorem isIdealPoint_iff {R : Type u} [CommRing R] [Algebra ℂ R] (P : Ideal R) [P.IsPrime]
    {O : ValuationSubring P.ResidueField} :
    IsIdealPoint P O ↔ ∃ (V : Type u) (A : Subalgebra ℂ (V → ℂ)) (C : Curve A) (f : R →ₐ[ℂ] A)
      (h : P = (vanishingIdeal A C.carrier).comap f.toRingHom) (x : Place ℂ C.functionField),
      Function.Surjective f ∧ C.IsIdealPoint x ∧
        x.ring.comap (Ideal.ResidueField.map P _ f.toRingHom h) = O := by
  constructor
  · intro hO
    obtain ⟨V, A, C, f, hf, h⟩ := exists_curve hO.isCurve
    let e := RingEquiv.ofBijective _
      ((RingHom.surjectiveOnStalks_of_surjective hf).residueFieldMap_bijective P _ h)
    have hOe : (O.comap e.symm.toRingHom).comap (Ideal.ResidueField.map P _ f.toRingHom h) = O := by
      ext z
      exact iff_of_eq (congrArg (· ∈ O) (e.symm_apply_apply z))
    rw [← hOe, isIdealPoint_comap_iff hf, isIdealPoint_vanishingIdeal_iff] at hO
    obtain ⟨x, hx, hxO⟩ := hO
    exact ⟨V, A, C, f, h, x, hf, hx, hxO ▸ hOe⟩
  · rintro ⟨V, A, C, f, h, x, hf, hx, rfl⟩
    exact (isIdealPoint_comap_iff hf h).2 ((isIdealPoint_vanishingIdeal_iff C).2 ⟨x, hx, rfl⟩)

end Published3.Links.IdealPoints

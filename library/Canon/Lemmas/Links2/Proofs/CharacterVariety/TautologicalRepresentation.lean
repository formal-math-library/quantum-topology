import Canon.Bridge.Proofs.Manifold3.IdealPointSurface
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Canon.Lemmas.CharacterVariety.CoordinateRings

/-!
# The tautological representation of a curve of representations

The official tautological representation `CharacterVariety.curveTautologicalRep D` belongs to an
irreducible affine curve `D` of representations of a group in `SL₂(ℂ)`.  The proofs attach a
tautological representation `Canon.CharacterVariety.tautologicalRepresentation Q` to every prime
ideal `Q` of the universal representation algebra.  Curves of representations are the same as the
prime ideals `Q` whose quotient is a finitely generated algebra of dimension one, and for these the
two representations agree.

## Main results

* `Published2.Links.CharacterVariety.existsUnique_curve_vanishingIdeal_eq`: prime ideals of
  dimension one in a ring of functions are the vanishing ideals of curves.
* `Published2.Links.CharacterVariety.existsUnique_curve_tautologicalRepresentation`: the
  tautological representations agree.
-/

open AlgebraicSet Topology
open scoped MatrixGroups

namespace Published2.Links.CharacterVariety

section Curves

/-- In a noetherian domain of dimension one an element other than zero lies in finitely many maximal
ideals. -/
theorem finite_setOf_isMaximal_mem {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Ring.KrullDimLE 1 B] {b : B} (hb : b ≠ 0) : {𝔪 : Ideal B | 𝔪.IsMaximal ∧ b ∈ 𝔪}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {b})).subset ?_
  rintro 𝔪 ⟨h𝔪, hb𝔪⟩
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le (J := 𝔪)
    ((Ideal.span_singleton_le_iff_mem _).2 hb𝔪)
  have := h𝔭.1.1
  have h0 : 𝔭 ≠ ⊥ := fun h =>
    hb (Ideal.mem_bot.1 (h ▸ h𝔭.1.2 (Ideal.mem_span_singleton_self b)))
  exact (Ideal.isMaximal_of_isPrime_of_ne_bot 𝔭 h0).eq_of_le h𝔪.ne_top hle ▸ h𝔭

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} (A : Subalgebra k (V → k))
  (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
  (hsurj : ∀ φ : A →ₐ[k] k, ∃ x : V, ∀ f : A, φ f = (f : V → k) x)
  {B : Type*} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] {π : A →ₐ[k] B}
  (hπ : Function.Surjective π)

include hsurj in
/-- The kernel of a homomorphism of the regular functions onto a finitely generated domain is the
vanishing ideal of its zero locus, if every homomorphism to the field is the value at a point. -/
theorem vanishingIdeal_zeroLocus_ker :
    vanishingIdeal A (zeroLocus A (RingHom.ker π : Set A)) = RingHom.ker π := by
  refine le_antisymm (fun f hf => ?_) fun f hf x hx => hx f hf
  refine (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_).eq_zero
  obtain ⟨x, hx⟩ := hsurj (φ.comp π)
  refine (hx f).trans (hf x fun g hg => (hx g).symm.trans ?_)
  rw [AlgHom.comp_apply, RingHom.mem_ker.1 hg, map_zero]

include hsep hsurj hπ in
/-- **Curves and prime ideals of dimension one.**  Let the regular functions on a set separate its
points, and let every homomorphism from them to the field be the value at a point.  Then the kernel
of a homomorphism onto a finitely generated domain of dimension one is the vanishing ideal of
exactly one irreducible affine curve. -/
theorem existsUnique_curve_vanishingIdeal_eq (hdim : ringKrullDim B = 1) :
    ∃! C : Curve A, vanishingIdeal A C.carrier = RingHom.ker π := by
  have hI := vanishingIdeal_zeroLocus_ker A hsurj (π := π)
  set Z := zeroLocus A (RingHom.ker π : Set A) with hZ
  have hle {x : V} (hx : x ∈ Z) : RingHom.ker π ≤ vanishingIdeal A {x} :=
    fun f hf => (mem_vanishingIdeal_singleton A).2 (hx f hf)
  have hcomap {x : V} (hx : x ∈ Z) :
      ((vanishingIdeal A {x}).map π).comap π = vanishingIdeal A {x} := by
    rw [Ideal.comap_map_of_surjective' _ hπ, sup_eq_left]
    exact hle hx
  have hinf : Z.Infinite := fun hfin => by
    have hle : (hfin.toFinset.inf fun x => vanishingIdeal A {x}) ≤ RingHom.ker π := fun f hf => by
      refine hI.le fun x hx => ?_
      exact (mem_vanishingIdeal_singleton A).1
        ((Submodule.mem_finsetInf).1 hf x (by simpa using hx))
    obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.inf_le' (RingHom.ker_isPrime π)).1 hle
    have hm := vanishingIdeal_singleton_isMaximal A x
    rw [hm.eq_of_le (RingHom.ker_isPrime π).ne_top hx,
      Ideal.Quotient.maximal_ideal_iff_isField_quotient] at hm
    have hB := (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toMulEquiv.isField hm
    rw [ringKrullDim_eq_zero_of_isField hB] at hdim
    exact zero_ne_one hdim
  have hfin (f : A) (hf : f ∉ vanishingIdeal A Z) : (Z ∩ zeroLocus A {f}).Finite := by
    rw [hI] at hf
    have hnoeth : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    have hdim' : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.2 hdim.le
    refine Set.Finite.of_finite_image (f := fun x => (vanishingIdeal A {x}).map π)
      ((finite_setOf_isMaximal_mem (b := π f) hf).subset ?_) fun x hx y hy hxy => ?_
    · rintro _ ⟨x, ⟨hxZ, hxf⟩, rfl⟩
      have hne : (vanishingIdeal A {x}).map π ≠ ⊤ := fun h => by
        have h' := hcomap hxZ
        rw [h, Ideal.comap_top] at h'
        exact (vanishingIdeal_singleton_isMaximal A x).ne_top h'.symm
      exact ⟨(Ideal.map_eq_top_or_isMaximal_of_surjective _ hπ
        (vanishingIdeal_singleton_isMaximal A x)).resolve_left hne,
        Ideal.mem_map_of_mem _ ((mem_vanishingIdeal_singleton A).2 (hxf f rfl))⟩
    · refine vanishingIdeal_singleton_injective A hsep ?_
      rw [← hcomap hx.1, ← hcomap hy.1]
      exact congrArg _ hxy
  have hpt := isClosed_singleton_of_separates A hsep
  refine ⟨{ carrier := Z
            isClosed := isClosed_zeroLocus A _
            dim_eq_one := dim_eq_one_of_infinite A hinf hfin fun x _ => hpt x
            isIrreducible := isIrreducible_of_infinite A hinf hfin
            finiteType := by
              rw [hI]
              exact .equiv ‹_› (Ideal.quotientKerAlgEquivOfSurjective hπ).symm
            existsUnique_eval := existsUnique_eval_of_isClosed A hsep hsurj
              (isClosed_zeroLocus A _) }, hI, fun C hC => ?_⟩
  have h : C.carrier = Z := by
    rw [hZ, ← hC, zeroLocus_vanishingIdeal_of_isClosed A C.isClosed]
  cases C
  subst h
  rfl

end Curves

open _root_.CharacterVariety

variable {G : Type*} [Group G]

/-- A homomorphism of the universal representation algebra to a finitely generated domain kills the
functions that vanish at every representation over the complex numbers. -/
theorem ker_toCoordinateRing_le {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (π : Canon.CharacterVariety.representationRing G →ₐ[ℂ] B) :
    RingHom.ker (toCoordinateRing G) ≤ RingHom.ker π := by
  intro f hf
  refine (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun φ => ?_).eq_zero
  let ρ : G →* SL(2, ℂ) := Canon.CharacterVariety.representationEquiv (φ.comp π)
  let ev : coordinateRing G →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) ρ).comp (coordinateRing G).val
  have h : φ.comp π = ev.comp (toCoordinateRing G) :=
    Canon.CharacterVariety.representationRing_algHom_ext fun g i j => by
      rw [AlgHom.comp_apply ev, toCoordinateRing_universalMatrix]
      rfl
  rw [← AlgHom.comp_apply, h, AlgHom.comp_apply, RingHom.mem_ker.1 hf, map_zero]

/-- The kernel of a homomorphism of the universal representation algebra onto a finitely generated
domain of dimension one is the ideal of exactly one curve of representations. -/
theorem existsUnique_liftIdeal_eq {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] {π : Canon.CharacterVariety.representationRing G →ₐ[ℂ] B}
    (hπ : Function.Surjective π) (hdim : ringKrullDim B = 1) :
    ∃! D : Curve (coordinateRing G), liftIdeal D = RingHom.ker π := by
  let π' : coordinateRing G →ₐ[ℂ] B :=
    AlgHom.liftOfSurjective (toCoordinateRing G) toCoordinateRing_surjective π
      (ker_toCoordinateRing_le π)
  have hπ' (f) : π' (toCoordinateRing G f) = π f :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  obtain ⟨D, hD, huniq⟩ := existsUnique_curve_vanishingIdeal_eq (coordinateRing G)
    coordinateRing.eq_of_forall_apply_eq coordinateRing.exists_forall_eq_apply (π := π')
    (fun b => let ⟨f, hf⟩ := hπ b; ⟨_, (hπ' f).trans hf⟩) hdim
  have key (D : Curve (coordinateRing G)) :
      liftIdeal D = RingHom.ker π ↔
        vanishingIdeal (coordinateRing G) D.carrier = RingHom.ker π' := by
    have h : RingHom.ker π = (RingHom.ker π').comap (toCoordinateRing G).toRingHom := by
      ext f
      exact (hπ' f).congr_left.symm
    rw [h]
    exact (Ideal.comap_injective_of_surjective _ toCoordinateRing_surjective).eq_iff
  exact ⟨D, (key D).2 hD, fun D' hD' => huniq D' ((key D').1 hD')⟩

/-- The ideal of a curve of representations, in the universal representation algebra, determines the
curve, and every prime ideal whose quotient is a finitely generated algebra of dimension one is the
ideal of a curve of representations. -/
theorem bijective_liftIdeal : Function.Bijective fun D : Curve (coordinateRing G) =>
    (⟨liftIdeal D, isCurve_liftIdeal D⟩ :
      {Q : Ideal (Canon.CharacterVariety.representationRing G) //
        Canon.CharacterVariety.IsCurve Q}) := by
  refine Function.bijective_iff_existsUnique _ |>.2 fun ⟨Q, hQ⟩ => ?_
  have := hQ.isPrime
  have := hQ.finiteType
  obtain ⟨D, hD, huniq⟩ :=
    existsUnique_liftIdeal_eq (B := Canon.CharacterVariety.representationRing G ⧸ Q)
      (π := Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective hQ.dim_eq_one
  have hker : RingHom.ker (Ideal.Quotient.mkₐ ℂ Q) = Q :=
    Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem
  exact ⟨D, Subtype.ext (hD.trans hker),
    fun D' hD' => huniq D' ((congrArg Subtype.val hD').trans hker.symm)⟩

/-- **The two tautological representations agree** for curves of representations.  Every prime ideal
`Q` of the universal representation algebra whose quotient is a finitely generated algebra of
dimension one is the ideal of exactly one irreducible affine curve `D` of representations.  An
isomorphism of the residue field of `Q` with the field of rational functions on `D` carries the
tautological representation of `Q` to that of `D`. -/
theorem existsUnique_curve_tautologicalRepresentation
    (Q : Ideal (Canon.CharacterVariety.representationRing G)) [Q.IsPrime]
    (hQ : Canon.CharacterVariety.IsCurve Q) :
    ∃! D : Curve (coordinateRing G), liftIdeal D = Q ∧
      ∃ e : Q.ResidueField ≃+* D.functionField,
        (∀ f, e (algebraMap _ _ f) = algebraMap _ _ (toCoordinateRing G f)) ∧
        ∀ γ, Matrix.SpecialLinearGroup.map e.toRingHom
          (Canon.CharacterVariety.tautologicalRepresentation Q γ) = curveTautologicalRep D γ := by
  obtain ⟨D, hD⟩ := bijective_liftIdeal.2 ⟨Q, hQ⟩
  obtain rfl : liftIdeal D = Q := congrArg Subtype.val hD
  exact ⟨D, ⟨rfl, functionFieldEquiv D, toFunctionField_algebraMap D, map_functionFieldEquiv D⟩,
    fun D' hD' => bijective_liftIdeal.1 (Subtype.ext hD'.1)⟩

end Published2.Links.CharacterVariety

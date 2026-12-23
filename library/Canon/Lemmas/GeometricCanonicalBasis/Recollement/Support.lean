import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleCover
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex
import Canon.Lemmas.GeometricCanonicalBasis.SupportDimension

/-!
# Constructible complexes on a closed subscheme and on its open complement

A complex is constructible if its restrictions to a closed subscheme and to the open complement are,
and similarly for the support condition. So direct images from closed subschemes and extensions by
zero from open subschemes keep both properties.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z U : Scheme.{u}}

section IsCompl

variable {i : Z ⟶ X} {j : U ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j]
  (h : IsCompl (Set.range i) (Set.range j)) {K : AdicComplex ℓ X}
include h

/-- A complex is constructible if its restrictions to a closed subscheme and to the open complement
are. -/
theorem isConstructible_complex_of_isCompl [QuasiCompact j]
    (h₁ : ((AdicComplex.pullback ℓ i).obj K).IsConstructible)
    (h₂ : ((AdicComplex.pullback ℓ j).obj K).IsConstructible) : K.IsConstructible := by
  let Z' (b : Bool) : Scheme.{u} := if b then Z else U
  let i' (b : Bool) : Z' b ⟶ X := match b with | true => i | false => j
  have (b : Bool) : IsImmersion (i' b) := match b with
    | true => inferInstanceAs (IsImmersion i)
    | false => inferInstanceAs (IsImmersion j)
  have (b : Bool) : QuasiCompact (i' b) := match b with
    | true => inferInstanceAs (QuasiCompact i)
    | false => inferInstanceAs (QuasiCompact j)
  have hi (x : X) : ∃ b, x ∈ Set.range (i' b) := by
    obtain hx | hx := h.codisjoint.top_le (Set.mem_univ x)
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  exact isConstructible_complex_of_isImmersion i' hi fun b ↦ match b with
    | true => h₁
    | false => h₂

/-- A constructible complex satisfies the support condition if its restrictions to a closed
subscheme and to the open complement do. -/
theorem supportLE_of_isCompl [NoetherianSpace X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℤ} (hK : K.IsConstructible)
    (h₁ : AdicComplex.SupportLE ((AdicComplex.pullback ℓ i).obj K) n)
    (h₂ : AdicComplex.SupportLE ((AdicComplex.pullback ℓ j).obj K) n) : K.SupportLE n :=
  (supportLE_iff_forall f hK).2 fun m x hx ↦ by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := h.codisjoint.top_le (Set.mem_univ x)
    exacts [isZero_of_supportLE_pullback f i h₁ hx, isZero_of_supportLE_pullback f j h₂ hx]

end IsCompl

/-- The zero complex satisfies every support condition. -/
theorem supportLE_of_isZero {K : AdicComplex ℓ X} (hK : IsZero K) (n : ℤ) : K.SupportLE n :=
  fun i d hd ↦ by
    rw [support_eq_empty_iff.2 (Functor.map_isZero _ hK), topologicalKrullDim_of_isEmpty] at hd
    exact absurd hd (WithBot.bot_lt_coe _).not_ge

section Closed

variable [NoetherianSpace X] (i : Z ⟶ X) [IsClosedImmersion i]

/-- A closed subscheme of a noetherian scheme has an open complement, whose inclusion is
quasi-compact. -/
theorem exists_isCompl_of_isClosedImmersion :
    ∃ U : X.Opens, QuasiCompact U.ι ∧ IsCompl (Set.range i) (Set.range U.ι) := by
  let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : NoetherianSpace U := U.ι.isEmbedding.isInducing.noetherianSpace
  exact ⟨U, quasiCompact_of_noetherianSpace_source _, U.range_ι ▸ isCompl_compl⟩

/-- Direct images from a closed subscheme vanish on schemes that do not meet it. -/
theorem isZero_pullback_pushforward_of_disjoint {Y : Scheme.{u}} (g : Y ⟶ X)
    (h : Disjoint (Set.range g) (Set.range i)) (K : AdicComplex ℓ Z) :
    IsZero ((AdicComplex.pullback ℓ g).obj ((AdicComplex.pushforward ℓ i).obj K)) := by
  obtain ⟨U, hU, hi⟩ := exists_isCompl_of_isClosedImmersion i
  rw [← IsOpenImmersion.lift_fac U.ι g (hi.disjoint_left_iff.1 h)]
  exact ((AdicComplex.pullback ℓ _).map_isZero ((isRecollement hi).isZero_obj K)).of_iso
    ((AdicComplex.pullbackComp ℓ _ _).symm.app _)

variable {K : AdicComplex ℓ Z} (hK : K.IsConstructible)
include hK

/-- Direct images of constructible complexes from a closed subscheme are constructible. -/
theorem isConstructible_pushforward_of_isClosedImmersion :
    AdicComplex.IsConstructible ((AdicComplex.pushforward ℓ i).obj K) := by
  obtain ⟨U, hU, h⟩ := exists_isCompl_of_isClosedImmersion i
  exact isConstructible_complex_of_isCompl h (isConstructible_complex_of_iso
    ((asIso (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit).symm.app K) hK)
    (isConstructible_of_isZero_complex ((isRecollement h).isZero_obj K))

/-- Direct images from a closed subscheme keep the support condition. -/
theorem supportLE_pushforward_of_isClosedImmersion {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℤ} (hK' : K.SupportLE n) :
    AdicComplex.SupportLE ((AdicComplex.pushforward ℓ i).obj K) n := by
  obtain ⟨U, hU, h⟩ := exists_isCompl_of_isClosedImmersion i
  exact supportLE_of_isCompl h f (isConstructible_pushforward_of_isClosedImmersion i hK)
    (supportLE_of_iso ((asIso (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit).symm.app K)
      hK') (supportLE_of_isZero ((isRecollement h).isZero_obj K) n)

end Closed

section Open

variable (j : U ⟶ X) [IsOpenImmersion j]

variable [QuasiCompact j] {K : AdicComplex ℓ U} (hK : K.IsConstructible)
include hK

/-- Extensions by zero of constructible complexes are constructible. -/
theorem isConstructible_extendByZero :
    AdicComplex.IsConstructible ((AdicComplex.extendByZero ℓ j).obj K) := by
  obtain ⟨Z, i, hi, h⟩ := exists_isCompl_range j
  exact isConstructible_complex_of_isCompl h
    (isConstructible_of_isZero_complex ((isRecollement h).isZero_obj_leftAdjoint
      (AdicComplex.extendByZeroAdjunction ℓ j) K))
    (isConstructible_complex_of_iso
      ((asIso (AdicComplex.extendByZeroAdjunction ℓ j).unit).app K) hK)

/-- Extensions by zero keep the support condition. -/
theorem supportLE_extendByZero [NoetherianSpace X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℤ} (hK' : K.SupportLE n) :
    AdicComplex.SupportLE ((AdicComplex.extendByZero ℓ j).obj K) n := by
  obtain ⟨Z, i, hi, h⟩ := exists_isCompl_range j
  exact supportLE_of_isCompl h f (isConstructible_extendByZero j hK)
    (supportLE_of_isZero ((isRecollement h).isZero_obj_leftAdjoint
      (AdicComplex.extendByZeroAdjunction ℓ j) K) n)
    (supportLE_of_iso ((asIso (AdicComplex.extendByZeroAdjunction ℓ j).unit).app K) hK')

end Open

end ComparisonTheorems.GeometricCanonicalBasis

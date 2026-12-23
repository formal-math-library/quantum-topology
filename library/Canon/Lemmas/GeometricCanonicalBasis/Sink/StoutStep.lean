import Canon.Lemmas.GeometricCanonicalBasis.DirectSummand
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support
import Canon.Lemmas.GeometricCanonicalBasis.Sink.ClosedPart
import Canon.Lemmas.GeometricCanonicalBasis.StoutExtension

/-!
# Stout perverse sheaves without morphisms to a family on a closed subscheme

Let `M` be a family of stout perverse sheaves with support in a closed subscheme, and let `K` be a
complex that is stout on the open complement and whose two parts on the closed subscheme are built
from shifts of members of `M`. If there are no morphisms of degree at most zero between `K` and the
members of `M`, then `K` is a stout perverse sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ObjectProperty ZeroObject

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z U : Scheme.{u}}

variable {i : Z ⟶ X} {j : U ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact j]
  [(AdicComplex.pushforward ℓ i).IsLeftAdjoint] {k : Type u} [Field k]

open AdicComplex in
/-- Let `M` be a family of stout perverse sheaves on a closed subscheme, without morphisms of
negative degree, and let `K` be stout on the open complement. If the two parts of `K` on the closed
subscheme are built from shifts of members of `M`, and if there are no morphisms of degree at most
zero between `K` and the members of `M`, then `K` is a stout perverse sheaf. -/
theorem isStout_of_retractClosure (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [NoetherianSpace X]
    (h : IsCompl (Set.range i) (Set.range j)) {ι : Type*} {M : ι → AdicComplex ℓ X}
    (hM : IsSimpleMinded M) (hM' : ∀ c, (M c).IsStout)
    (hi : ∀ c, IsIso ((pullbackPushforwardAdjunction ℓ i).unit.app (M c))) {K : AdicComplex ℓ X}
    (hj : ((pullback ℓ j).obj K).IsStout)
    (h₁ : (extensionClosure (shiftsIn M Set.univ)).retractClosure
      ((pushforward ℓ i).obj ((pullback ℓ i).obj K)))
    (h₂ : (extensionClosure (shiftsIn M Set.univ)).retractClosure
      ((pushforward ℓ i).obj ((upperShriek ℓ i).obj K)))
    (hKM : ∀ c, ∀ n ≤ (0 : ℤ), ∀ f : K ⟶ (M c)⟦n⟧, f = 0)
    (hMK : ∀ c, ∀ n ≤ (0 : ℤ), ∀ f : M c ⟶ K⟦n⟧, f = 0) : K.IsStout := by
  have e := asIso ((pullbackPushforwardAdjunction ℓ i).counit.app ((pullback ℓ i).obj K))
  have hK : K.IsConstructible := by
    refine isConstructible_complex_of_isCompl h (isConstructible_complex_of_iso e
      (AdicComplex.IsConstructible.pullback ?_ i)) hj.isPerverse.isConstructible
    exact (retractClosure_le_iff _ _).2 (extensionClosure_le (shiftsIn_le fun c n _ ↦
      isConstructible_shift (hM' c).isPerverse.isConstructible n)) _ h₁
  refine isStout_of_recollement s h hK hj ?_ fun L f hL hL' ↦ ?_
  · let P : ObjectProperty (AdicComplex ℓ X) := fun K ↦ K.SupportLE (-1)
    have : P.IsClosedUnderIsomorphisms := ⟨fun e ↦ supportLE_of_iso e⟩
    have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
      have h := supportLE_of_distTriang s hT h₁ h₃
      exact h
    have : P.ContainsZero := ⟨0, isZero_zero _, supportLE_of_isZero (isZero_zero _) _⟩
    obtain ⟨Y, hY, ⟨r⟩⟩ := hM.retractClosure_unit (a := 0) _ hi h₁ hKM
    have hP (c : ι) (n : ℤ) (hn : n ∈ Set.Ioi 0) : P ((M c)⟦n⟧) := by
      have hn : 0 ≤ -1 + n := by have : 0 < n := hn; omega
      have h := supportLE_shift_iff.2 (supportLE_mono hn (hM' c).isPerverse.supportLE)
      exact h
    have hY' : P Y := extensionClosure_le (shiftsIn_le hP) Y hY
    exact supportLE_of_iso e (supportLE_pullback_of_isImmersion s i (supportLE_of_retract r hY'))
  · have hshift {A B : AdicComplex ℓ X} {n : ℤ} (h : ∀ f : A⟦-n⟧ ⟶ B, f = 0) (f : A ⟶ B⟦n⟧) :
        f = 0 := by
      apply (shiftFunctor _ (-n)).map_injective
      rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg B n).hom, zero_comp]
      exact h _
    have hshift' {A B : AdicComplex ℓ X} {n : ℤ} (h : ∀ f : A ⟶ B⟦-n⟧, f = 0) (f : A⟦n⟧ ⟶ B) :
        f = 0 := by
      apply (shiftFunctor _ (-n)).map_injective
      rw [Functor.map_zero, ← cancel_epi (shiftShiftNeg A n).inv, comp_zero]
      exact h _
    obtain ⟨Y, hY, ⟨r⟩⟩ := hM.retractClosure_counit (a := -1) _ (upperShriekAdjunction ℓ i) hi h₂
      fun c n hn ↦ hshift' (hMK c (-n) (by omega))
    have hP (c : ι) (n : ℤ) (hn : n ∈ Set.Iic (-1)) :
        (ObjectProperty.singleton ((pushforward ℓ i).obj L)).rightOrthogonal ((M c)⟦n⟧) := by
      rintro B g ⟨⟩
      have hn : 0 ≤ -1 + -n := by have : n ≤ -1 := hn; omega
      have h₃ := supportLE_pushforward_of_isClosedImmersion i hL s hL'
      have h₄ := isConstructible_pushforward_of_isClosedImmersion i hL
      refine hshift (fun g ↦ ?_) g
      exact (hM' c).isPerverse.eq_zero _ g (isConstructible_shift h₄ _)
        (supportLE_shift_iff.2 (supportLE_mono hn h₃))
    have hY' := extensionClosure_le (shiftsIn_le hP) Y hY
    apply (pushforward ℓ i).map_injective
    rw [Functor.map_zero, ← cancel_mono r.i, zero_comp]
    exact hY' _ ⟨()⟩

end ComparisonTheorems.GeometricCanonicalBasis

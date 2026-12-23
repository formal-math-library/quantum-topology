import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex
import Canon.Lemmas.GeometricCanonicalBasis.Stout
import Canon.Lemmas.GeometricCanonicalBasis.SupportDimension

/-!
# Stout perverse sheaves over an open subscheme and its complement

A constructible complex is a stout perverse sheaf if its restriction to an open subscheme is one and
if its two restrictions to the closed complement satisfy the strict support condition and its dual.

## Main results

* `IsRecollement.eq_zero_of_map_eq_zero`: morphisms that vanish on the open subspace.
* `AdicComplex.isStout_of_recollement`: the criterion.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {D D₁ D₂ : Type*} [Category* D] [Category* D₁] [Category* D₂] [Preadditive D]
  [Preadditive D₁] [Preadditive D₂] [HasShift D ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  [HasZeroObject D] [HasZeroObject D₁] [HasZeroObject D₂]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D₁ n).Additive]
  [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D] [Pretriangulated D₁]
  [Pretriangulated D₂] {L : D ⥤ D₁} {I : D₁ ⥤ D} {R : D ⥤ D₂} {J : D₂ ⥤ D} {adj : L ⊣ I}
  {adj' : R ⊣ J} [L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated]
  [J.CommShift ℤ]

/-- A morphism that vanishes on the open subspace is zero if there are no morphisms between the
parts on the closed subspace. -/
theorem IsRecollement.eq_zero_of_map_eq_zero (h : IsRecollement adj adj') {S : D ⥤ D₁}
    (adj'' : I ⊣ S) {K K' : D} {f : K ⟶ K'} (hf : R.map f = 0)
    (hS : ∀ g : L.obj K ⟶ S.obj K', g = 0) : f = 0 := by
  obtain ⟨δ, hT⟩ := h.exists_triangle_unit adj'' K'
  have hf' : f ≫ adj'.unit.app K' = 0 := (adj'.homEquiv _ _).symm.injective <| by
    simp [Adjunction.homEquiv_counit, hf]
  obtain ⟨g, hg⟩ : ∃ g : K ⟶ I.obj (S.obj K'), f = g ≫ adj''.counit.app K' :=
    Triangle.coyoneda_exact₂ _ hT f hf'
  have : g = 0 := (adj.homEquiv _ _).symm.injective ((hS _).trans (hS _).symm)
  rw [hg, this, zero_comp]

end

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z U : Scheme.{u}} {k : Type u} [Field k]

namespace AdicComplex

/-- A constructible complex is a stout perverse sheaf if its restriction to an open subscheme is one
and if its two restrictions to the closed complement satisfy the strict support condition and its
dual. -/
theorem isStout_of_recollement (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [NoetherianSpace X]
    {i : Z ⟶ X} {j : U ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact j]
    [(pushforward ℓ i).IsLeftAdjoint] (h : IsCompl (Set.range i) (Set.range j))
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) (hj : ((pullback ℓ j).obj K).IsStout)
    (hi : AdicComplex.SupportLE ((pullback ℓ i).obj K) (-1))
    (hi' : ∀ (L : AdicComplex ℓ Z) (f : L ⟶ (upperShriek ℓ i).obj K), L.IsConstructible →
      L.SupportLE 0 → f = 0) : K.IsStout := by
  have hsupp {M : AdicComplex ℓ X} {n : ℤ} (hM : M.IsConstructible)
      (h₁ : AdicComplex.SupportLE ((pullback ℓ i).obj M) n)
      (h₂ : AdicComplex.SupportLE ((pullback ℓ j).obj M) n) : M.SupportLE n :=
    (supportLE_iff_forall s hM).2 fun m x hx ↦ by
      obtain ⟨z, rfl⟩ | ⟨u, rfl⟩ := h.codisjoint.top_le (Set.mem_univ x)
      exacts [isZero_of_supportLE_pullback s i h₁ hx, isZero_of_supportLE_pullback s j h₂ hx]
  have hpull {M : AdicComplex ℓ X} {n : ℤ} (hM : M.SupportLE n) :
      AdicComplex.SupportLE ((pullback ℓ i).obj M) n ∧
        AdicComplex.SupportLE ((pullback ℓ j).obj M) n :=
    ⟨supportLE_pullback_of_isImmersion s i hM, supportLE_pullback_of_isImmersion s j hM⟩
  have hzero {L : AdicComplex ℓ X} {f : L ⟶ K} (hL : L.IsConstructible) (hL' : L.SupportLE 0)
      (hf : (pullback ℓ j).map f = 0) : f = 0 :=
    (isRecollement h).eq_zero_of_map_eq_zero (upperShriekAdjunction ℓ i) hf
      fun g ↦ hi' _ g (hL.pullback i) (hpull hL').1
  refine ⟨⟨hK, hsupp hK (supportLE_mono (by decide) hi) hj.isPerverse.supportLE,
    fun L f hL hL' ↦ hzero hL (supportLE_mono (by decide) hL') ?_⟩,
    fun hK ↦ hj.not_isZero ((pullback ℓ j).map_isZero hK), fun {L C} f g k hT hL hL' hf ↦ ?_⟩
  · exact hj.isPerverse.eq_zero _ _ (hL.pullback j) (hpull hL').2
  · refine hsupp ?_ ?_ ?_
    · exact ObjectProperty.ext_of_isTriangulatedClosed₃ (AdicComplex.IsConstructible (X := X)) _ hT
        hL hK
    · have h₁ := supportLE_of_distTriang (i ≫ s) (rot_of_distTriang _ ((pullback ℓ
        i).map_distinguished _ hT)) hi (supportLE_shift_iff.2 (hpull hL').1)
      exact h₁
    · exact hj.supportLE ((pullback ℓ j).map f) _ _ ((pullback ℓ j).map_distinguished _ hT)
        (hL.pullback j) (hpull hL').2 fun h ↦ hf (hzero hL hL' h)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

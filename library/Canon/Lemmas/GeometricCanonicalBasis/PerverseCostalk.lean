import Canon.Lemmas.GeometricCanonicalBasis.Costalk
import Canon.Lemmas.GeometricCanonicalBasis.NormalCurve

/-!
# Perverse sheaves in terms of points

Let `X` be a scheme of finite type over a field. A constructible complex `K` on `X` is perverse if,
at every point `x`, it lies in degrees at most `-dim x`, and in degrees at least `-dim x` with
supports in the closure of `x`. The converse holds if the complexes `i^! K` are constructible, where
`i` runs through the closed immersions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{u}} [IsNoetherian X] {K : AdicComplex ℓ X}

/-- Let `i` be a closed immersion such that `i^! K` is constructible. If `i^! K` lies in degrees at
least `m` at the generic point, then it does so near the generic point. -/
theorem isCostalkGE_of_isConstructible [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i] {m : ℤ}
    (hK : ((AdicComplex.upperShriek ℓ i).obj K).IsConstructible)
    (h : ∀ n < m, IsZero ((AdicSheaf.pullback ℓ (Z.fromSpecResidueField (genericPoint Z))).obj
      ((Plus.homologyFunctor _ n).obj ((AdicComplex.upperShriek ℓ i).obj K)))) :
    K.IsCostalkGE (i (genericPoint Z)) m := by
  have : NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  let M := (AdicComplex.upperShriek ℓ i).obj K
  obtain ⟨a, ha⟩ := M.property
  obtain ⟨U, hU, hU'⟩ := exists_forall_isZero_pullback (Set.finite_Ico a m) fun n hn hη ↦ by
    obtain ⟨y, hy, h'⟩ := (mem_support_iff (hK.2 n)).1 hη
    obtain rfl := (hy.antisymm (genericPoint_specializes y)).eq
    exact h' (h n hn.2)
  obtain ⟨V, rfl⟩ : ∃ V : X.Opens, i ⁻¹ᵁ V = U := by
    obtain ⟨V, hV, h⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.1 U.2
    exact ⟨⟨V, hV⟩, Opens.ext h⟩
  obtain ⟨e⟩ := AdicComplex.nonempty_pullback_upperShriek_iso
    (isPullback_morphismRestrict i V).flip K
  have : ((AdicComplex.pullback ℓ (i ⁻¹ᵁ V).ι).obj M).IsGE m := (plus_isGE_iff _ m).2 fun n hn ↦ by
    by_cases hn' : a ≤ n
    · exact hU' n ⟨hn', hn⟩
    · have : M.IsGE a := ⟨ha.1⟩
      exact (Functor.map_isZero _ ((plus_isGE_iff M a).1 this n (by lia))).of_iso
        ((AdicComplex.pullbackHomologyIso ℓ _ n).app M)
  refine ⟨V, _, i ∣_ V, inferInstance, hU, fun y ↦ ?_, Plus.TStructure.t.isGE_of_iso e m⟩
  rw [mem_range_morphismRestrict_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ (genericPoint_specializes z).map i.continuous, fun h ↦ ?_⟩
  exact h.mem_closed i.isClosedEmbedding.isClosed_range ⟨_, rfl⟩

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

include s

/-- A constructible complex is perverse if it lies in the right degrees at every point, also with
supports in the closure of the point. -/
theorem isPerverse_of_isCostalkGE (hK : K.IsConstructible) (h : K.SupportLE 0)
    (h' : ∀ x, K.IsCostalkGE x (-pointDim x)) : K.IsPerverse :=
  ⟨hK, h, fun _ f hL hL' ↦ eq_zero_of_isCostalkGE (fun x ↦ -pointDim x) h' hL
    (fun x ↦ (isLEAt_of_supportLE s hL' x).mono (by lia)) f⟩

/-- Let `K` be perverse and let `i` be the inclusion of a closed subscheme of dimension at most `d`.
If `i^! K` is constructible, then it lies in degrees at least `-d`. -/
theorem AdicComplex.IsPerverse.isGE_upperShriek (hK : K.IsPerverse) (i : Z ⟶ X)
    [IsClosedImmersion i] {d : ℕ} (hd : topologicalKrullDim Z ≤ d)
    (hi : ((AdicComplex.upperShriek ℓ i).obj K).IsConstructible) :
    ((AdicComplex.upperShriek ℓ i).obj K).IsGE (-d) := by
  refine isGE_of_truncLTι_eq_zero Plus.TStructure.t
    (((AdicComplex.upperShriekAdjunction ℓ i).homEquiv _ _).symm.injective ?_)
  have h₁ := isConstructible_truncLT hi (-d)
  have h₂ := supportLE_of_isLE hd (n := -1) (Plus.TStructure.t.isLE_truncLT_obj
    ((AdicComplex.upperShriek ℓ i).obj K) (-d) (-1 - d) (by lia))
  have h₃ (f : (AdicComplex.pushforward ℓ i).obj ((Plus.TStructure.t.truncLT (-d)).obj
      ((AdicComplex.upperShriek ℓ i).obj K)) ⟶ K) : f = 0 :=
    hK.eq_zero _ f (isConstructible_pushforward_of_isClosedImmersion i h₁)
      (supportLE_pushforward_of_isClosedImmersion i h₁ s h₂)
  exact (h₃ _).trans (h₃ _).symm

end ComparisonTheorems.GeometricCanonicalBasis

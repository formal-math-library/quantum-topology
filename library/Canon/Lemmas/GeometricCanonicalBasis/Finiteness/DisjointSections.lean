/-
Direct images along a morphism that has finitely many disjoint sections covering its source.
-/
import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.GenericallyLisse
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex
import Canon.Lemmas.GeometricCanonicalBasis.Support

/-!
# Direct images along a union of sections

If a scheme over `S` is a finite disjoint union of closed sections, up to nilpotent functions, then
the direct image of a complex is built from the restrictions to the sections. So it is lisse if they
are.

## Main results

* `AdicComplex.prop_pushforward_of_sections`: direct images along a union of sections.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z S : Scheme.{u}}

/-- An open and closed subscheme is quasi-compact over the scheme. -/
theorem quasiCompact_of_isClosed (j : Y ⟶ X) [IsOpenImmersion j] (h : IsClosed (Set.range j)) :
    QuasiCompact j :=
  ⟨fun _ _ hU ↦ (Topology.IsClosedEmbedding.mk j.isOpenEmbedding.toIsEmbedding
    h).isCompact_preimage hU⟩

namespace AdicComplex

instance isClosedUnderIsomorphisms_isLisse :
    ObjectProperty.IsClosedUnderIsomorphisms (IsLisse (ℓ := ℓ) (X := X)) :=
  ⟨fun e ⟨⟨n, _⟩, h⟩ ↦ ⟨⟨n, Plus.TStructure.t.isLE_of_iso e n⟩, fun i ↦
    ObjectProperty.prop_of_iso AdicSheaf.IsLisse ((Plus.homologyFunctor _ i).mapIso e) (h i)⟩⟩

/-- The inverse image along a morphism that factors through `f` is lisse if the one along `f` is. -/
theorem IsLisse.pullback_of_comp_eq {K : AdicComplex ℓ X} {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X}
    (w : g ≫ f = k) (hK : ((AdicComplex.pullback ℓ f).obj K).IsLisse) :
    ((AdicComplex.pullback ℓ k).obj K).IsLisse :=
  ObjectProperty.prop_of_iso IsLisse ((pullbackComp' w).symm.app K) (hK.pullback g)

/-- Let `τ i` be finitely many disjoint closed sections of `q` that cover its source. The direct
image of a complex along `q` has a property that is closed under extensions if the inverse images
along the sections have it. -/
theorem prop_pushforward_of_sections {P : ObjectProperty (AdicComplex ℓ S)}
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [P.IsTriangulatedClosed₂] {q : X ⟶ S}
    {ι : Type*} [Finite ι] {τ : ι → (S ⟶ X)} [∀ i, IsClosedImmersion (τ i)]
    (hτ : ∀ i, τ i ≫ q = 𝟙 S)
    (hd : Pairwise fun i j ↦ Disjoint (Set.range (τ i)) (Set.range (τ j)))
    (hc : ∀ x, ∃ i, x ∈ Set.range (τ i)) {K : AdicComplex ℓ X}
    (hK : ∀ i, P ((pullback ℓ (τ i)).obj K)) : P ((pushforward ℓ q).obj K) := by
  classical
  have hz {i j : ι} (hij : i ≠ j) (M : AdicComplex ℓ S) :
      IsZero ((pullback ℓ (τ i)).obj ((pushforward ℓ (τ j)).obj M)) := by
    obtain ⟨U, hU⟩ := exists_isCompl_range_ι (τ j)
    have h (i : ι) (hij : i ≠ j) : Set.range (τ i) ⊆ Set.range U.ι :=
      hU.compl_eq ▸ (hd hij).subset_compl_right
    have hU' : Set.range U.ι = ⋃ i ∈ {i | i ≠ j}, Set.range (τ i) := by
      refine (Set.iUnion₂_subset h).antisymm' fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := hc x
      exact Set.mem_iUnion₂.2 ⟨i, fun hij ↦ hU.disjoint.le_bot ⟨hij ▸ hi, hx⟩, hi⟩
    have : QuasiCompact U.ι := quasiCompact_of_isClosed _ (hU' ▸ (Set.toFinite _).isClosed_biUnion
      fun i _ ↦ (τ i).isClosedEmbedding.isClosed_range)
    exact ((pullback ℓ _).map_isZero ((isRecollement hU).isZero_obj M)).of_iso
      ((pullbackComp' (IsOpenImmersion.lift_fac U.ι (τ i) (h i hij))).app _)
  -- induction on the set of sections that meet the support
  have key (T : Finset ι) : ∀ K : AdicComplex ℓ X, (∀ i, P ((pullback ℓ (τ i)).obj K)) →
      (∀ i ∉ T, IsZero ((pullback ℓ (τ i)).obj K)) → P ((pushforward ℓ q).obj K) := by
    induction T using Finset.induction_on with
    | empty =>
      intro K _ h
      have : IsZero K := (plus_isZero_iff _).2 fun n ↦ isZero_of_finite τ hc fun i ↦
        ((Plus.homologyFunctor _ n).map_isZero (h i (Finset.notMem_empty i))).of_iso
          ((pullbackHomologyIso ℓ (τ i) n).app K).symm
      exact P.prop_of_isZero (Functor.map_isZero _ this)
    | insert j T hj ih =>
      intro K hK h
      obtain ⟨F, f, g, hT⟩ := distinguished_cocone_triangle₁
        ((pullbackPushforwardAdjunction ℓ (τ j)).unit.app K)
      have h₁ : IsZero ((pullback ℓ (τ j)).obj F) := isZero_fibre _ hT
      have h₂ {i : ι} (hi : i ≠ j) : IsIso ((pullback ℓ (τ i)).map f) :=
        (Triangle.isZero₃_iff_isIso₁ _ ((pullback ℓ (τ i)).map_distinguished _ hT)).1 (hz hi _)
      refine P.ext_of_isTriangulatedClosed₂ _ ((pushforward ℓ q).map_distinguished _ hT)
        (ih F (fun i ↦ ?_) fun i hi ↦ ?_)
          (P.prop_of_iso ((pushforwardComp' (hτ j) ≪≫ pushforwardId ℓ).symm.app _) (hK j))
      · by_cases hi : i = j
        · exact P.prop_of_isZero (hi ▸ h₁)
        · have := h₂ hi
          exact P.prop_of_iso (asIso ((pullback ℓ (τ i)).map f)).symm (hK i)
      · by_cases hij : i = j
        · exact hij ▸ h₁
        · have := h₂ hij
          exact (h i (by simp [hi, hij])).of_iso (asIso ((pullback ℓ (τ i)).map f))
  have := Fintype.ofFinite ι
  exact key Finset.univ K hK fun i hi ↦ (hi (Finset.mem_univ i)).elim

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

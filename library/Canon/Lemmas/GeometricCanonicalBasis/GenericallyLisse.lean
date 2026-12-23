import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex

/-!
# Constructible complexes are generically lisse

A constructible complex on an integral scheme is lisse on a nonempty open subscheme: there it is
bounded and its cohomology sheaves are lisse.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

/-- A dominant immersion into a reduced scheme is an open immersion. -/
theorem isOpenImmersion_of_isDominant (i : Z ⟶ X) [IsImmersion i] [IsDominant i] [IsReduced X] :
    IsOpenImmersion i := by
  have h : Surjective i.liftCoborder := ⟨fun x ↦ by
    obtain ⟨z, hz⟩ | hx := coborder_eq_union_closure_compl.subset x.2
    · exact ⟨z, Subtype.ext ((congrArg (fun f : Z ⟶ X ↦ f z) i.liftCoborder_ι).trans hz)⟩
    · exact absurd (i.denseRange x.1) hx⟩
  have := isIso_of_isClosedImmersion_of_surjective i.liftCoborder
  rw [← i.liftCoborder_ι]
  infer_instance

/-- A constructible sheaf on an integral scheme is lisse on a neighbourhood of the generic point. -/
theorem exists_isLisse_pullback [IsReduced X] [IrreducibleSpace X] {F : AdicSheaf ℓ X}
    (hF : F.IsConstructible) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ ((AdicSheaf.pullback ℓ U.ι).obj F).IsLisse := by
  obtain ⟨n, Z, i, hi, hc, h⟩ := hF
  obtain ⟨j, hj⟩ := hc (genericPoint X)
  have : IsDominant (i j) := ⟨fun x ↦ closure_mono (Set.singleton_subset_iff.2 hj)
    ((genericPoint_spec X).ge (Set.mem_univ x))⟩
  have := isOpenImmersion_of_isDominant (i j)
  refine ⟨(i j).opensRange, hj, ?_⟩
  rw [← (i j).isoOpensRange_inv_comp]
  exact isLisse_pullback_comp _ (h j)

namespace AdicComplex

/-- A complex of sheaves of `ℚ̄_ℓ`-modules is lisse if it is bounded and its cohomology sheaves are
lisse. -/
def IsLisse (K : AdicComplex ℓ X) : Prop :=
  (∃ n : ℤ, K.IsLE n) ∧ ∀ i, AdicSheaf.IsLisse ((Plus.homologyFunctor _ i).obj K)

/-- Inverse images of lisse complexes are lisse. -/
theorem IsLisse.pullback {K : AdicComplex ℓ X} (hK : K.IsLisse) (f : Y ⟶ X) :
    ((AdicComplex.pullback ℓ f).obj K).IsLisse :=
  isLE_and_forall_pullback f AdicSheaf.IsLisse (fun _ hF ↦ hF.pullback f) hK

end AdicComplex

instance [IrreducibleSpace X] :
    ObjectProperty.IsTriangulated (AdicComplex.IsLisse (ℓ := ℓ) (X := X)) :=
  isTriangulated_of_homology AdicSheaf.IsLisse

/-- **Constructible complexes are generically lisse**: a constructible complex on an integral scheme
is lisse on a neighbourhood of the generic point. -/
theorem AdicComplex.IsConstructible.exists_isLisse_pullback [IsReduced X] [IrreducibleSpace X]
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ ((AdicComplex.pullback ℓ U.ι).obj K).IsLisse := by
  obtain ⟨⟨b, hb⟩, hK⟩ := hK
  obtain ⟨a, ha⟩ := K.property
  choose U hU h using fun i ↦ GeometricCanonicalBasis.exists_isLisse_pullback (hK i)
  let V : X.Opens := ⟨⋂ i ∈ Set.Icc a b, U i,
    (Set.finite_Icc a b).isOpen_biInter fun i _ ↦ (U i).2⟩
  refine ⟨V, Set.mem_iInter₂.2 fun i _ ↦ hU i, isLE_and_forall_pullback V.ι
    (P := fun F ↦ ((AdicSheaf.pullback ℓ V.ι).obj F).IsLisse) AdicSheaf.IsLisse (fun _ h ↦ h)
      ⟨⟨b, hb⟩, fun i ↦ ?_⟩⟩
  by_cases hi : i ∈ Set.Icc a b
  · have hV : V ≤ U i := Set.biInter_subset_of_mem hi
    rw [← X.homOfLE_ι hV]
    exact isLisse_pullback_comp _ (h i)
  · have : IsZero ((Plus.homologyFunctor _ i).obj K) := by
      obtain hi | hi := not_and_or.1 hi
      · exact (plus_isGE_iff K a).1 ⟨ha.1⟩ i (not_le.1 hi)
      · exact (plus_isLE_iff K b).1 hb i (not_le.1 hi)
    exact ObjectProperty.prop_of_isZero AdicSheaf.IsLisse (Functor.map_isZero _ this)

end ComparisonTheorems.GeometricCanonicalBasis

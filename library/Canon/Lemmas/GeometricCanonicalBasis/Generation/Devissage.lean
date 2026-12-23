import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.GeometricCanonicalBasis.GenericallyLisse
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support

/-!
# Dévissage of constructible complexes

Every constructible complex on a noetherian scheme is built from direct images of complexes on
integral closed subschemes that are a lisse sheaf on an affine open subscheme and vanish on its
complement.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

section Truncation

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

open Plus.TStructure in
/-- A bounded complex belongs to a triangulated subcategory if its cohomology does. -/
theorem prop_of_homology (P : ObjectProperty (Plus C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {K : Plus C} {b : ℤ} (hb : K.IsLE b)
    (h : ∀ n, P ((Plus.singleFunctor C n).obj ((Plus.homologyFunctor C n).obj K))) : P K := by
  obtain ⟨a, ha⟩ : ∃ a, K.IsGE a := by
    obtain ⟨a, ha⟩ := K.property
    exact ⟨a, ⟨ha.1⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b < a + m := ⟨(b + 1 - a).toNat, by omega⟩
  induction m generalizing b K with
  | zero => exact P.prop_of_isZero (t.isZero K b a (by simpa using hm))
  | succ m ih =>
    refine P.ext_of_isTriangulatedClosed₂ _ (t.triangleLTGE_distinguished b K) ?_ ?_
    · have : t.IsLE ((t.truncLT b).obj K) (b - 1) := t.isLE_truncLT_obj _ _ _ (by lia)
      refine ih this (fun n ↦ ?_) (inferInstanceAs (t.IsGE ((t.truncLT b).obj K) a))
        (by push_cast at hm; lia)
      by_cases hn : n < b
      · have := isIso_homologyMap_truncLTι (K := K) hn
        exact P.prop_of_iso ((Plus.singleFunctor C n).mapIso
          (asIso ((Plus.homologyFunctor C n).map ((t.truncLTι b).app K)))).symm (h n)
      · exact P.prop_of_isZero (Functor.map_isZero _ ((plus_isLE_iff _ _).1 this n (by lia)))
    · obtain ⟨A, ⟨e⟩⟩ := exists_iso_plusSingleFunctor_obj (K := (t.truncGE b).obj K) b
      have := isIso_homologyMap_truncGEπ K (le_refl b)
      exact P.prop_of_iso ((Plus.singleFunctor C b).mapIso
        (asIso ((Plus.homologyFunctor C b).map ((t.truncGEπ b).app K)) ≪≫
          (Plus.homologyFunctor C b).mapIso e ≪≫
            (singleFunctorCompHomologyFunctorIso C b).app A) ≪≫ e.symm) (h b)

end Truncation

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A triangulated subcategory `P` of the complexes on an integral noetherian scheme contains all
constructible complexes if it contains the direct images of the constructible complexes on smaller
closed subschemes and the complexes that are a lisse sheaf on an affine open subscheme and vanish on
its complement. -/
theorem AdicComplex.IsConstructible.prop_of_isIntegral {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] (P : ObjectProperty (AdicComplex ℓ Z)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ {D : Scheme.{u}} (i : D ⟶ Z) [IsClosedImmersion i] {U : Z.Opens} [Nonempty U]
      {K : AdicComplex ℓ Z} {F : AdicSheaf ℓ U}, IsAffineOpen U → IsCompl (Set.range i) U →
        IsZero ((AdicComplex.pullback ℓ i).obj K) → F.IsLisse →
          Nonempty ((AdicComplex.pullback ℓ U.ι).obj K ≅ (Plus.singleFunctor _ 0).obj F) → P K)
    (h' : ∀ {D : Scheme.{u}} (i : D ⟶ Z) [IsClosedImmersion i] {K : AdicComplex ℓ D},
      Set.range i ≠ Set.univ → K.IsConstructible → P ((AdicComplex.pushforward ℓ i).obj K))
    {K : AdicComplex ℓ Z} (hK : K.IsConstructible) : P K := by
  obtain ⟨⟨b, hb⟩, hK⟩ := hK
  refine prop_of_homology P hb fun n ↦ ?_
  let F := (Plus.homologyFunctor _ n).obj K
  let M := (Plus.singleFunctor _ 0).obj F
  refine P.prop_of_iso (((Plus.singleFunctors _).shiftIso (-n) n 0 (by lia)).app F)
    (P.le_shift (-n) M ?_)
  obtain ⟨V, hx, hF⟩ := GeometricCanonicalBasis.exists_isLisse_pullback (hK n)
  obtain ⟨U, hU, hxU, (hUV : U ≤ V)⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  let D := Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set Z)ᶜ, U.2.isClosed_compl⟩
  have hi : Set.range D.subschemeι = (U : Set Z)ᶜ := by
    rw [D.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hD : IsCompl (Set.range D.subschemeι) (U : Set Z) := hi ▸ isCompl_compl.symm
  have hR := isRecollement (ℓ := ℓ) (i := D.subschemeι) (j := U.ι)
    (by rwa [Scheme.Opens.range_ι])
  obtain ⟨N, f, g, hT⟩ := distinguished_cocone_triangle₁
    ((AdicComplex.pullbackPushforwardAdjunction ℓ D.subschemeι).unit.app M)
  have hf : IsIso ((AdicComplex.pullback ℓ U.ι).map f) := (Triangle.isZero₃_iff_isIso₁ _
    ((AdicComplex.pullback ℓ U.ι).map_distinguished _ hT)).1 (hR.isZero_obj _)
  refine P.ext_of_isTriangulatedClosed₂ _ hT (h D.subschemeι hU hD (isZero_fibre _ hT)
    (hF.pullback (Z.homOfLE hUV)) ⟨@asIso _ _ _ _ _ hf ≪≫
      (AdicComplex.pullbackSingleIso ℓ U.ι 0).app F ≪≫ (Plus.singleFunctor _ 0).mapIso
        (eqToIso (by simp) ≪≫ ((AdicSheaf.pullbackComp ℓ (Z.homOfLE hUV) V.ι).app F).symm)⟩)
    (h' D.subschemeι ?_ ?_)
  · rw [hi, Ne, Set.compl_univ_iff]
    exact Set.nonempty_iff_ne_empty.1 ⟨_, hxU⟩
  · exact (isConstructible_single (hK n) 0).pullback _

/-- A triangulated subcategory `P` of the complexes on a noetherian scheme contains all
constructible complexes if it contains the direct images of the complexes on integral closed
subschemes that are a lisse sheaf on an affine open subscheme and vanish on its complement. -/
theorem AdicComplex.IsConstructible.induction {X : Scheme.{u}} [IsNoetherian X]
    (P : ObjectProperty (AdicComplex ℓ X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ {Z D : Scheme.{u}} (i : Z ⟶ X) (k : D ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion k]
      [IsIntegral Z] {U : Z.Opens} [Nonempty U] {K : AdicComplex ℓ Z} {F : AdicSheaf ℓ U},
        IsAffineOpen U → IsCompl (Set.range k) U → IsZero ((AdicComplex.pullback ℓ k).obj K) →
          F.IsLisse → Nonempty ((AdicComplex.pullback ℓ U.ι).obj K ≅
            (Plus.singleFunctor _ 0).obj F) → P ((AdicComplex.pushforward ℓ i).obj K))
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) : P K := by
  suffices H : ∀ (T : Closeds X) {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
      {K : AdicComplex ℓ Z}, Set.range i = T → K.IsConstructible →
        P ((AdicComplex.pushforward ℓ i).obj K) from
    P.prop_of_iso ((AdicComplex.pushforwardId ℓ).app K) (H ⊤ (𝟙 X) (by simp) hK)
  intro T
  induction T using WellFoundedLT.induction with | ind T ih => ?_
  intro Z i _ K hT hK
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have := QuasiCompact.compactSpace_of_compactSpace i
  have : IsNoetherian Z := {}
  have ih' {D : Scheme.{u}} (k : D ⟶ Z) [IsClosedImmersion k] (hk : Set.range k ≠ Set.univ)
      {M : AdicComplex ℓ D} (hM : M.IsConstructible) :
      P ((AdicComplex.pushforward ℓ i).obj ((AdicComplex.pushforward ℓ k).obj M)) := by
    refine P.prop_of_iso ((AdicComplex.pushforwardComp ℓ k i).app M).symm
      (ih ⟨Set.range (k ≫ i), (k ≫ i).isClosedEmbedding.isClosed_range⟩ ?_ _ rfl hM)
    have h := i.isClosedEmbedding.injective.image_strictMono (Set.ssubset_univ_iff.2 hk)
    rw [Set.image_univ, ← Set.range_comp, hT] at h
    exact h
  obtain hZ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty Z
  · exact P.prop_of_isZero (Functor.map_isZero _ ((plus_isZero_iff _).2 fun n ↦
      isZero_of_finite (fun _ : Fin 0 ↦ 𝟙 Z) (fun x ↦ isEmptyElim x) nofun))
  have hx := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨o, ho, ⟨y, hy⟩, ho'⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hx
  obtain ⟨η, hη⟩ := QuasiSober.sober hx.1 (isClosed_of_mem_irreducibleComponents _ hx)
  obtain ⟨Z₁, i₁, _, _, h₁⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
  have := LocallyOfFiniteType.isLocallyNoetherian i₁
  have := QuasiCompact.compactSpace_of_compactSpace i₁
  have : IsNoetherian Z₁ := {}
  obtain ⟨N, f, g, hN⟩ := distinguished_cocone_triangle₁
    ((AdicComplex.pullbackPushforwardAdjunction ℓ i₁).unit.app K)
  have hN' : N.IsConstructible :=
    ObjectProperty.ext_of_isTriangulatedClosed₁ AdicComplex.IsConstructible _ hN hK
      (isConstructible_pushforward_of_isClosedImmersion i₁ (hK.pullback i₁))
  refine (P.inverseImage (AdicComplex.pushforward ℓ i)).ext_of_isTriangulatedClosed₂ _ hN ?_ ?_
  · let U : Z.Opens := ⟨o, ho⟩
    let D := Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set Z)ᶜ, U.2.isClosed_compl⟩
    have hD : Set.range D.subschemeι = (U : Set Z)ᶜ := by
      rw [D.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hR := isRecollement (ℓ := ℓ) (i := D.subschemeι) (j := U.ι)
      (by rw [Scheme.Opens.range_ι, hD]; exact isCompl_compl.symm)
    have := hR.isIso_unit_app (K := N) ?_
    · refine P.prop_of_iso ((AdicComplex.pushforward ℓ i).mapIso (@asIso _ _ _ _ _ this)).symm
        (ih' D.subschemeι ?_ (hN'.pullback D.subschemeι))
      rw [hD, Ne, Set.compl_univ_iff]
      exact Set.nonempty_iff_ne_empty.1 ⟨y, hy⟩
    · let p := pullback.snd i₁ U.ι
      have hp : IsZero ((AdicComplex.pullback ℓ p).obj ((AdicComplex.pullback ℓ U.ι).obj N)) :=
        ((AdicComplex.pullback ℓ (pullback.fst i₁ U.ι)).map_isZero (isZero_fibre _ hN)).of_iso
          ((AdicComplex.pullbackComp ℓ p U.ι).app N ≪≫ eqToIso (by rw [← pullback.condition]) ≪≫
            ((AdicComplex.pullbackComp ℓ (pullback.fst i₁ U.ι) i₁).app N).symm)
      refine (plus_isZero_iff _).2 fun n ↦ isZero_of_finite (fun _ : Fin 1 ↦ p)
        (fun u ↦ ⟨0, ?_⟩) fun _ ↦ ((Plus.homologyFunctor _ n).map_isZero hp).of_iso
          ((AdicComplex.pullbackHomologyIso ℓ p n).app _).symm
      rw [Scheme.Pullback.range_snd, h₁, hη.def]
      exact ho' u.2
  · refine (hK.pullback i₁).prop_of_isIntegral ((P.inverseImage
      (AdicComplex.pushforward ℓ i)).inverseImage (AdicComplex.pushforward ℓ i₁)) ?_ ?_
    · intro D k _ U _ M F hU hD hM hF e
      exact P.prop_of_iso ((AdicComplex.pushforwardComp ℓ i₁ i).app M).symm
        (h (i₁ ≫ i) k hU hD hM hF e)
    · intro D k _ M hk hM
      refine P.prop_of_iso ((AdicComplex.pushforward ℓ i).mapIso
        ((AdicComplex.pushforwardComp ℓ k i₁).app M)).symm (ih' (k ≫ i₁) (fun h ↦ hk ?_) hM)
      refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨d, hd⟩ := h.ge (Set.mem_univ (i₁ z))
      exact ⟨d, i₁.isClosedEmbedding.injective hd⟩

end ComparisonTheorems.GeometricCanonicalBasis

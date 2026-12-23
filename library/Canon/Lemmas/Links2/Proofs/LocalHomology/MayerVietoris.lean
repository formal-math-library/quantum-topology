import Canon.Lemmas.Links2.Proofs.LocalHomology.ExtendConnecting
import Canon.Lemmas.Links2.Proofs.LocalHomology.Maps
import Canon.Models.LocalHomologyPairs
import Canon.Published2.LocalHomology.MayerVietoris

/-!
# The relative Mayer–Vietoris sequences agree

The proofs build the relative Mayer–Vietoris sequence of two subsets of a space from all singular
chains, in degrees `ℕ`, and take for the chains of both complements together the chains of the
simplices that lie in one of them.  The official sequence is built from the normalized chains, in
degrees `ℤ`, and the last quotient is by the image of the chains of both complements.

The projection onto the normalized chains is a map between the two short exact sequences, and a
quasi-isomorphism on relative chains.  So it carries each map of one sequence, also the connecting
homomorphism, to the map of the other.

## Main results

* `Published2.Links.LocalMayerVietoris.restrictChains_comp_compare`: the restrictions of relative
  chains agree, under the quasi-isomorphism `compare`.
* `Published2.Links.LocalMayerVietoris.restrictBoth_lhIso`, `restrictDiff_middleEquiv`: the maps of
  the two sequences agree.
* `Published2.Links.LocalMayerVietoris.lhIso_relδ`: the connecting homomorphisms agree.
* `Published2.Links.LocalMayerVietoris.relMayerVietoris_iff`: one sequence can be completed to an
  exact one exactly when the other can.
-/

universe u

open CategoryTheory Limits HomologicalComplex TopCat LocalHomologyPairs

namespace Published2.Links.LocalMayerVietoris

section Quotient

variable {C : Type*} [Category C] [Abelian C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') {K L K' L' : HomologicalComplex C c} (f : K ⟶ L)
  (f' : K' ⟶ L') [Mono f'] (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ f')

/-- The map of quotients, with the degrees extended by zero. -/
noncomputable def quotientMap : (cokernel f).extend e ⟶ cokernel (extendMap f' e) :=
  extendMap (cokernel.map f f' a b w) e ≫ (cokernelExtendMapIso e f').inv

/-- The map of quotients is induced by the map of the two complexes. -/
theorem π_quotientMap : extendMap (cokernel.π f) e ≫ quotientMap e f f' a b w =
    extendMap b e ≫ cokernel.π (extendMap f' e) := by
  rw [quotientMap, ← Category.assoc, Iso.comp_inv_eq, ← extendMap_comp, cokernel.π_desc,
    extendMap_comp, Category.assoc, cokernel_π_cokernelExtendMapIso_hom]

/-- The map of quotients is a quasi-isomorphism if the maps of both complexes are. -/
theorem quasiIso_quotientMap [Mono f] (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (quotientMap e f f' a b w) := by
  have h := SingularHomology.quasiIso_cokernel_map f f' a b w ha hb
  have := (quasiIso_extendMap_iff (cokernel.map f f' a b w) e).2 h
  exact quasiIso_comp _ _

/-- The map of quotients on homology. -/
theorem homologyMap_quotientMap {j : ι} {j' : ι'} (hj : e.f j = j') [Mono f] :
    ((cokernel f).extendHomologyIso e hj).inv ≫ homologyMap (quotientMap e f f' a b w) j' =
      homologyMap (cokernel.map f f' a b w) j ≫ (homologyCokernelExtendMapIso e f' hj).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, homologyCokernelExtendMapIso_hom,
    ← homologyMap_comp_assoc, quotientMap, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    extendHomologyIso_hom_naturality]

/-- Maps of quotients of one complex commute with comparisons of the quotients. -/
theorem extendMap_comp_eq {X Q₁ Q₂ : HomologicalComplex C c} {X' Q₁' Q₂' : HomologicalComplex C c'}
    {π₁ : X ⟶ Q₁} {π₂ : X ⟶ Q₂} {r : Q₁ ⟶ Q₂} (hr : π₁ ≫ r = π₂) {T : X.extend e ⟶ X'}
    {π₁' : X' ⟶ Q₁'} {π₂' : X' ⟶ Q₂'} {r' : Q₁' ⟶ Q₂'} (hr' : π₁' ≫ r' = π₂')
    {θ₁ : Q₁.extend e ⟶ Q₁'} {θ₂ : Q₂.extend e ⟶ Q₂'} (h₁ : extendMap π₁ e ≫ θ₁ = T ≫ π₁')
    (h₂ : extendMap π₂ e ≫ θ₂ = T ≫ π₂') (hπ : Epi (extendMap π₁ e)) :
    extendMap r e ≫ θ₂ = θ₁ ≫ r' := by
  subst hr hr'
  rw [← cancel_epi (extendMap π₁ e), ← Category.assoc, ← extendMap_comp, h₂, reassoc_of% h₁]

end Quotient

section Biproduct

variable {C : Type*} [Category C] [Abelian C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') {A B : HomologicalComplex C c}

/-- A morphism out of the extension of a biproduct is determined on the two summands. -/
theorem hom_ext_extend_biprod {Z : HomologicalComplex C c'} {φ ψ : (A ⊞ B).extend e ⟶ Z}
    (h₁ : extendMap biprod.inl e ≫ φ = extendMap biprod.inl e ≫ ψ)
    (h₂ : extendMap biprod.inr e ≫ φ = extendMap biprod.inr e ≫ ψ) : φ = ψ := by
  have key : ∀ χ : (A ⊞ B).extend e ⟶ Z, χ =
      extendMap biprod.fst e ≫ extendMap biprod.inl e ≫ χ +
        extendMap biprod.snd e ≫ extendMap biprod.inr e ≫ χ := by
    intro χ
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← extendMap_comp,
      ← extendMap_comp, ← extendMap_add, biprod.total, extendMap_id, Category.id_comp]
  rw [key φ, key ψ, h₁, h₂]

/-- If two morphisms into `S` are jointly epimorphic, a morphism out of `S` vanishes when it does so
on both, also after extending the degrees. -/
theorem extendMap_comp_eq_zero {S X : HomologicalComplex C c} {p₁ : A ⟶ S} {p₂ : B ⟶ S}
    (hp : Epi (biprod.desc p₁ p₂)) {s : S ⟶ X} {Z : HomologicalComplex C c'} {t : X.extend e ⟶ Z}
    (h₁ : extendMap (p₁ ≫ s) e ≫ t = 0) (h₂ : extendMap (p₂ ≫ s) e ≫ t = 0) :
    extendMap s e ≫ t = 0 := by
  have : Epi (extendMap (biprod.desc p₁ p₂) e) :=
    inferInstanceAs (Epi ((e.extendFunctor C).map (biprod.desc p₁ p₂)))
  rw [← cancel_epi (extendMap (biprod.desc p₁ p₂) e), comp_zero]
  refine hom_ext_extend_biprod e ?_ ?_
  · rw [← Category.assoc, ← extendMap_comp, biprod.inl_desc, ← Category.assoc, ← extendMap_comp, h₁,
      comp_zero]
  · rw [← Category.assoc, ← extendMap_comp, biprod.inr_desc, ← Category.assoc, ← extendMap_comp, h₂,
      comp_zero]

/-- The first square of a comparison of short complexes with a biproduct in the middle. -/
theorem comp_lift_eq {X : HomologicalComplex C c} {X' A' B' : HomologicalComplex C c'}
    {a : X ⟶ A} {b : X ⟶ B} {a' : X' ⟶ A'} {b' : X' ⟶ B'} {θ : X.extend e ⟶ X'}
    {θ₁ : A.extend e ⟶ A'} {θ₂ : B.extend e ⟶ B'} (h₁ : extendMap a e ≫ θ₁ = θ ≫ a')
    (h₂ : extendMap b e ≫ θ₂ = θ ≫ b') :
    θ ≫ biprod.lift a' b' = extendMap (biprod.lift a b) e ≫
      biprod.lift (extendMap biprod.fst e ≫ θ₁) (extendMap biprod.snd e ≫ θ₂) := by
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.lift_fst, ← Category.assoc,
      ← extendMap_comp, biprod.lift_fst, h₁]
  · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.lift_snd, ← Category.assoc,
      ← extendMap_comp, biprod.lift_snd, h₂]

/-- The second square of a comparison of short complexes with a biproduct in the middle. -/
theorem lift_comp_desc_eq {Y : HomologicalComplex C c} {Y' A' B' : HomologicalComplex C c'}
    {a : A ⟶ Y} {b : B ⟶ Y} {a' : A' ⟶ Y'} {b' : B' ⟶ Y'} {θ : Y.extend e ⟶ Y'}
    {θ₁ : A.extend e ⟶ A'} {θ₂ : B.extend e ⟶ B'} (h₁ : extendMap a e ≫ θ = θ₁ ≫ a')
    (h₂ : extendMap b e ≫ θ = θ₂ ≫ b') :
    biprod.lift (extendMap biprod.fst e ≫ θ₁) (extendMap biprod.snd e ≫ θ₂) ≫
        biprod.desc a' (-b') = extendMap (biprod.desc a (-b)) e ≫ θ := by
  rw [biprod.lift_desc, Category.assoc, Preadditive.comp_neg, Category.assoc, ← h₁, ← h₂,
    biprod.desc_eq, Preadditive.comp_neg, extendMap_add, Preadditive.add_comp, extendMap_comp,
    Category.assoc]
  have hneg : extendMap (-(biprod.snd ≫ b)) e = -(extendMap (biprod.snd : A ⊞ B ⟶ B) e ≫
      extendMap b e) := by
    rw [← extendMap_comp]
    exact (e.extendFunctor C).map_neg
  rw [hneg, Preadditive.neg_comp, Category.assoc]

end Biproduct

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- The projection of all relative singular chains onto the normalized ones, in degrees `ℤ`. -/
noncomputable def compare (K : Set M) :
    (cokernel (complIncl R K)).extend ComplexShape.embeddingDownNatToInt ⟶
      relativeSingularChains R (pair (of M) Kᶜ) :=
  quotientMap ComplexShape.embeddingDownNatToInt ((singularChainFunctor R).map (pair (of M) Kᶜ).hom)
    ((normalizedSingularChainFunctorNat R).map (pair (of M) Kᶜ).hom)
    ((toNormalizedSingularChains R).app (of ↥Kᶜ)) ((toNormalizedSingularChains R).app (of M))
    ((toNormalizedSingularChains R).naturality (pair (of M) Kᶜ).hom)

/-- The projection of all singular chains onto the normalized ones, in degrees `ℤ`. -/
noncomputable def toNormalized (X : TopCat.{u}) :
    ((singularChainFunctor R).obj X).extend ComplexShape.embeddingDownNatToInt ⟶
      (normalizedSingularChainFunctor R).obj X :=
  extendMap ((toNormalizedSingularChains R).app X) ComplexShape.embeddingDownNatToInt

/-- The comparison of relative chains is induced by the projection onto the normalized chains. -/
theorem π_compare (K : Set M) :
    extendMap (cokernel.π (complIncl R K)) ComplexShape.embeddingDownNatToInt ≫ compare R K =
      toNormalized R (of M) ≫ cokernel.π (inclusionChains R (of M) Kᶜ) :=
  π_quotientMap _ _ _ _ _ _

/-- The comparison of the relative chains is a quasi-isomorphism. -/
theorem quasiIso_compare (K : Set M) : QuasiIso (compare R K) :=
  have : Mono ((singularChainFunctor R).map (pair (of M) Kᶜ).hom) := mono_complIncl R K
  quasiIso_quotientMap _ _ _ _ _ _ (quasiIso_toNormalizedSingularChains_app R _)
    (quasiIso_toNormalizedSingularChains_app R _)

/-- The comparison of the local homology modules is that of the relative chains. -/
theorem lhIso_hom (K : Set M) (k : ℕ) :
    (LocalHomology.lhIso R K k).hom =
      ((cokernel (complIncl R K)).extendHomologyIso ComplexShape.embeddingDownNatToInt
        (j := k) (j' := (k : ℤ)) rfl).inv ≫ homologyMap (compare R K) k :=
  have : Mono ((singularChainFunctor R).map (pair (of M) Kᶜ).hom) := mono_complIncl R K
  (homologyMap_quotientMap ComplexShape.embeddingDownNatToInt
    ((singularChainFunctor R).map (pair (of M) Kᶜ).hom)
    ((normalizedSingularChainFunctorNat R).map (pair (of M) Kᶜ).hom)
    ((toNormalizedSingularChains R).app (of ↥Kᶜ)) ((toNormalizedSingularChains R).app (of M))
    ((toNormalizedSingularChains R).naturality (pair (of M) Kᶜ).hom) (j := k) rfl).symm

/-- The projection onto the relative chains, in degrees `ℤ`, is an epimorphism. -/
instance epi_extendMap_π (K : Set M) :
    Epi (extendMap (cokernel.π (complIncl R K)) ComplexShape.embeddingDownNatToInt) :=
  (extendCokernelShortComplex_shortExact ComplexShape.embeddingDownNatToInt (complIncl R K)).epi_g

/-- The official restriction of relative chains is induced by the identity of the space. -/
theorem π_restrictChains {K L : Set M} (h : K ⊆ L) :
    cokernel.π (inclusionChains R (of M) Lᶜ) ≫
        Published2.LocalHomology.restrictChains R (of M) h =
      cokernel.π (inclusionChains R (of M) Kᶜ) :=
  (cokernel.π_desc _ _ _).trans (Category.id_comp _)

/-- **The restrictions of relative chains agree.** -/
theorem restrictChains_comp_compare {K L : Set M} (h : K ⊆ L) :
    extendMap (LocalHomologyPairs.restrictChains R h) ComplexShape.embeddingDownNatToInt ≫
        compare R K =
      compare R L ≫ Published2.LocalHomology.restrictChains R (of M) h :=
  extendMap_comp_eq ComplexShape.embeddingDownNatToInt (π_cokRestr _ _ _ _)
    (π_restrictChains R h) (π_compare R L) (π_compare R K) (epi_extendMap_π R L)

section Row

open SingularExcision

variable (K₁ K₂ : Set M)

/-- The comparison of singular chains is natural for the inclusion of a complement. -/
theorem extendMap_complIncl_comp (K : Set M) :
    extendMap (complIncl R K) ComplexShape.embeddingDownNatToInt ≫ toNormalized R (of M) =
      toNormalized R (of ↥Kᶜ) ≫ inclusionChains R (of M) Kᶜ :=
  (extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · ComplexShape.embeddingDownNatToInt)
    ((toNormalizedSingularChains R).naturality (pair (of M) Kᶜ).hom)).trans (extendMap_comp _ _ _))

/-- The chains of a complement vanish in a quotient by a larger complex. -/
theorem extendMap_complIncl_comp_eq_zero {K : Set M} {Z : ChainComplex (ModuleCat.{u} R) ℤ}
    (q : (normalizedSingularChainFunctor R).obj (of M) ⟶ Z)
    (hq : inclusionChains R (of M) Kᶜ ≫ q = 0) :
    extendMap (complIncl R K) ComplexShape.embeddingDownNatToInt ≫ toNormalized R (of M) ≫ q =
      0 :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (extendMap_complIncl_comp R K)).trans
    ((Category.assoc _ _ _).trans ((congrArg (toNormalized R (of ↥Kᶜ) ≫ ·) hq).trans comp_zero)))

/-- The chains of the first complement vanish in the quotient by the chains of both. -/
theorem inclusionChains_comp_π_left :
    inclusionChains R (of M) K₁ᶜ ≫ cokernel.π (sumChainsMap R (of M) K₁ᶜ K₂ᶜ) = 0 :=
  (congrArg (· ≫ _) (biprod.inl_desc _ _).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (biprod.inl ≫ ·) (cokernel.condition _)).trans comp_zero))

/-- The chains of the second complement vanish in the quotient by the chains of both. -/
theorem inclusionChains_comp_π_right :
    inclusionChains R (of M) K₂ᶜ ≫ cokernel.π (sumChainsMap R (of M) K₁ᶜ K₂ᶜ) = 0 :=
  (congrArg (· ≫ _) (biprod.inr_desc _ _).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (biprod.inr ≫ ·) (cokernel.condition _)).trans comp_zero))

/-- The official projection onto the quotient by the chains of both complements kills the small
chains. -/
theorem extendMap_smallChainsι_comp :
    extendMap (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)
        ComplexShape.embeddingDownNatToInt ≫ toNormalized R (of M) ≫
          cokernel.π (sumChainsMap R (of M) K₁ᶜ K₂ᶜ) = 0 := by
  refine extendMap_comp_eq_zero ComplexShape.embeddingDownNatToInt
    (MayerVietorisExact.mvSq_shortExact R (X := M) K₁ᶜ K₂ᶜ).epi_g ?_ ?_
  · exact (congrArg (fun f => extendMap f ComplexShape.embeddingDownNatToInt ≫ _)
      (chainsInl_comp_smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)).trans
        (extendMap_complIncl_comp_eq_zero R _ (inclusionChains_comp_π_left R K₁ K₂))
  · exact (congrArg (fun f => extendMap f ComplexShape.embeddingDownNatToInt ≫ _)
      (chainsInr_comp_smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)).trans
        (extendMap_complIncl_comp_eq_zero R _ (inclusionChains_comp_π_right R K₁ K₂))

instance mono_smallChainsι : Mono (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ) :=
  mono_chainComplexMap _ _ fun _ => Subtype.val_injective

/-- The comparison of the quotients by the chains of both complements. -/
noncomputable def smallCompare :
    (cokernel (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)).extend
        ComplexShape.embeddingDownNatToInt ⟶
      cokernel (sumChainsMap R (of M) K₁ᶜ K₂ᶜ) :=
  (cokernelExtendMapIso ComplexShape.embeddingDownNatToInt _).inv ≫
    cokernel.desc _ (toNormalized R (of M) ≫ cokernel.π (sumChainsMap R (of M) K₁ᶜ K₂ᶜ))
      (extendMap_smallChainsι_comp R K₁ K₂)

/-- This comparison is induced by the projection onto the normalized chains. -/
theorem π_smallCompare :
    extendMap (cokernel.π (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ))
        ComplexShape.embeddingDownNatToInt ≫ smallCompare R K₁ K₂ =
      toNormalized R (of M) ≫ cokernel.π (sumChainsMap R (of M) K₁ᶜ K₂ᶜ) := by
  rw [smallCompare, ← cokernel_π_cokernelExtendMapIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    cokernel.π_desc]
  rfl

/-- The projections onto the quotient by the chains of both complements agree. -/
theorem extendMap_cokRestr_comp {K : Set M}
    (p : (TopCat.singularChainComplex R).obj (TopPair.ofSubset (X := of M) Kᶜ).snd ⟶
      TopCat.smallChainComplex R (of M) ![K₁ᶜ, K₂ᶜ])
    (h : p ≫ smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ = complIncl R K)
    (c : relativeSingularChains R (pair (of M) Kᶜ) ⟶ cokernel (sumChainsMap R (of M) K₁ᶜ K₂ᶜ))
    (hc : cokernel.π (inclusionChains R (of M) Kᶜ) ≫ c = cokernel.π _) :
    extendMap (cokRestr _ _ p h) ComplexShape.embeddingDownNatToInt ≫ smallCompare R K₁ K₂ =
      compare R K ≫ c :=
  extendMap_comp_eq ComplexShape.embeddingDownNatToInt (π_cokRestr _ _ _ _) hc (π_compare R K)
    (π_smallCompare R K₁ K₂) (epi_extendMap_π R K)

/-- The comparison of the short exact sequences. -/
noncomputable def rowMap :
    ExtendConnecting.extendShortComplex ComplexShape.embeddingDownNatToInt (relRow R K₁ K₂) ⟶
      mayerVietorisShortComplex R (of M) K₁ K₂ where
  τ₁ := compare R (K₁ ∪ K₂)
  τ₂ := biprod.lift (extendMap biprod.fst ComplexShape.embeddingDownNatToInt ≫ compare R K₁)
    (extendMap biprod.snd ComplexShape.embeddingDownNatToInt ≫ compare R K₂)
  τ₃ := smallCompare R K₁ K₂
  comm₁₂ := comp_lift_eq ComplexShape.embeddingDownNatToInt
    (restrictChains_comp_compare R Set.subset_union_left)
    (restrictChains_comp_compare R Set.subset_union_right)
  comm₂₃ := lift_comp_desc_eq ComplexShape.embeddingDownNatToInt
    (extendMap_cokRestr_comp R K₁ K₂ _ _ _ ((cokernel.π_desc _ _ _).trans (Category.id_comp _)))
    (extendMap_cokRestr_comp R K₁ K₂ _ _ _ ((cokernel.π_desc _ _ _).trans (Category.id_comp _)))

variable {K₁ K₂}

/-- The two comparisons of the quotient by the chains of both complements with the relative chains
of the intersection agree. -/
theorem relSmallMap_comp : extendMap (relSmallMap R K₁ K₂) ComplexShape.embeddingDownNatToInt ≫
    compare R (K₁ ∩ K₂) = smallCompare R K₁ K₂ ≫ mayerVietorisComparison R (of M) K₁ K₂ :=
  extendMap_comp_eq ComplexShape.embeddingDownNatToInt (π_cokRestr _ _ _ _) (cokernel.π_desc _ _ _)
    (π_smallCompare R K₁ K₂) (π_compare R (K₁ ∩ K₂))
    (extendCokernelShortComplex_shortExact ComplexShape.embeddingDownNatToInt
      (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)).epi_g

/-- The connecting homomorphisms of the two relative Mayer–Vietoris sequences agree, as morphisms of
modules. -/
theorem ofHom_relδ_comp (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    ModuleCat.ofHom (relδ R hK₁ hK₂ k) ≫ (LocalHomology.lhIso R (K₁ ∪ K₂) k).hom =
      (LocalHomology.lhIso R (K₁ ∩ K₂) (k + 1)).hom ≫
        ModuleCat.ofHom (Published2.LocalHomology.connecting R (M := of M) hK₁ hK₂ k) := by
  have h₁ := (quasiIsoAt_iff_isIso_homologyMap (relSmallMap R K₁ K₂) (k + 1)).1
    ((quasiIso_relSmallMap R hK₁ hK₂).quasiIsoAt (k + 1))
  have h₂ := (quasiIsoAt_iff_isIso_homologyMap (mayerVietorisComparison R (of M) K₁ K₂)
    ((k : ℤ) + 1)).1 ((Published2.RelativeMayerVietoris.quasiIso_mayerVietorisComparison R (of M)
      hK₁ hK₂).quasiIsoAt ((k : ℤ) + 1))
  rw [lhIso_hom, lhIso_hom]
  exact ExtendConnecting.inv_comp_δ_comp_extendHomologyIso_inv ComplexShape.embeddingDownNatToInt
    (relMV_shortExact R K₁ K₂) (Published2.RelativeMayerVietoris.shortExact_map_extendFunctor
      ComplexShape.embeddingDownNatToInt (relMV_shortExact R K₁ K₂))
    (Published2.RelativeMayerVietoris.mayerVietorisShortComplex_shortExact R (of M) K₁ K₂)
    (rowMap R K₁ K₂) (i := k + 1) (j := k) (i' := (k : ℤ) + 1) (j' := k) rfl rfl rfl rfl
    (relSmallMap R K₁ K₂) (mayerVietorisComparison R (of M) K₁ K₂) h₁ h₂ (compare R (K₁ ∩ K₂))
    (relSmallMap_comp R)

end Row

section Maps

variable (K₁ K₂ : Set M)

/-- The restrictions of local homology agree. -/
theorem lhIso_restrict {K L : Set M} (h : K ⊆ L) (k : ℕ) (a : LH R M L k) :
    (LocalHomology.lhIso R K k).hom (restrict R h k a) =
      localHomologyRestrict R (of M) h k ((LocalHomology.lhIso R L k).hom a) :=
  LocalHomology.lhIso_lhMap_id R h k a

/-- The comparison of the middle terms. -/
noncomputable def middleEquiv (k : ℕ) : (LH R M K₁ k × LH R M K₂ k) ≃ₗ[R]
    (relativeSingularHomologyFunctor R (k : ℤ)).obj (pair (of M) K₁ᶜ) ×
      (relativeSingularHomologyFunctor R (k : ℤ)).obj (pair (of M) K₂ᶜ) :=
  (LocalHomology.lhIso R K₁ k).toLinearEquiv.prodCongr (LocalHomology.lhIso R K₂ k).toLinearEquiv

/-- **The first maps of the two relative Mayer–Vietoris sequences agree.** -/
theorem restrictBoth_lhIso (k : ℕ) (a : LH R M (K₁ ∪ K₂) k) :
    Published2.LocalHomology.restrictBoth R (of M) K₁ K₂ k
        ((LocalHomology.lhIso R (K₁ ∪ K₂) k).hom a) =
      middleEquiv R K₁ K₂ k (relDiff R K₁ K₂ k a) :=
  Prod.ext (lhIso_restrict R _ k a).symm (lhIso_restrict R _ k a).symm

/-- **The second maps of the two relative Mayer–Vietoris sequences agree.** -/
theorem restrictDiff_middleEquiv (k : ℕ) (a : LH R M K₁ k × LH R M K₂ k) :
    Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ k (middleEquiv R K₁ K₂ k a) =
      (LocalHomology.lhIso R (K₁ ∩ K₂) k).hom (relSum R K₁ K₂ k a) := by
  refine Eq.trans ?_ (map_sub (LocalHomology.lhIso R (K₁ ∩ K₂) k).hom.hom _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· - ·) (lhIso_restrict R _ k a.1) (lhIso_restrict R _ k a.2)).symm
  exact (sub_eq_add_neg _ _).symm

/-- **The connecting homomorphisms of the two relative Mayer–Vietoris sequences agree.** -/
theorem lhIso_relδ {K₁ K₂ : Set M} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ)
    (a : LH R M (K₁ ∩ K₂) (k + 1)) :
    (LocalHomology.lhIso R (K₁ ∪ K₂) k).hom (relδ R hK₁ hK₂ k a) =
      Published2.LocalHomology.connecting R (M := of M) hK₁ hK₂ k
        ((LocalHomology.lhIso R (K₁ ∩ K₂) (k + 1)).hom a) :=
  ConcreteCategory.congr_hom (ofHom_relδ_comp R hK₁ hK₂ k) a

/-- An epimorphism of chain complexes is surjective on homology in degree `0`. -/
theorem surjective_homologyMap_zero {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) [Epi f] :
    Function.Surjective (homologyMap f 0) :=
  (ModuleCat.epi_iff_surjective _).1 (MayerVietorisExact.epi_homologyMap_zero
    (S := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
    { exact := ShortComplex.exact_kernel f })

/-- The second map of the sequence is surjective in degree `0`. -/
theorem surjective_relSum_zero : Function.Surjective (relSum R K₁ K₂ 0) := by
  intro b
  have : Epi (LocalHomologyPairs.restrictChains R (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁)) :=
    @epi_of_epi_fac _ _ _ _ _ _ _ _ coequalizer.π_epi (π_cokRestr _ _ _ _)
  obtain ⟨a, ha⟩ := surjective_homologyMap_zero R
    (LocalHomologyPairs.restrictChains R (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁)) b
  refine ⟨(a, 0), ?_⟩
  have h : restrict R (Set.inter_subset_left : K₁ ∩ K₂ ⊆ K₁) 0 a = b := by
    rw [restrict_eq]
    exact ha
  exact (congrArg₂ (· - ·) h (map_zero (restrict R Set.inter_subset_right 0))).trans (sub_zero b)

/-- The comparison of the local homology modules, with any name of the degree in `ℤ`. -/
noncomputable def degreeEquiv (K : Set M) {k : ℕ} {n : ℤ} (hn : (k : ℤ) = n) :
    LH R M K k ≃ₗ[R] (relativeSingularHomologyFunctor R n).obj (pair (of M) Kᶜ) :=
  (LocalHomology.lhIso R K k ≪≫ eqToIso (by rw [hn])).toLinearEquiv

/-- The first maps agree, with any name of the degree. -/
theorem restrictBoth_comp {k : ℕ} {n : ℤ} (hn : (k : ℤ) = n) :
    Published2.LocalHomology.restrictBoth R (of M) K₁ K₂ n ∘ₗ
        (degreeEquiv R (K₁ ∪ K₂) hn).toLinearMap =
      ((degreeEquiv R K₁ hn).prodCongr (degreeEquiv R K₂ hn)).toLinearMap ∘ₗ
        relDiff R K₁ K₂ k := by
  subst hn
  exact LinearMap.ext (restrictBoth_lhIso R K₁ K₂ k)

/-- The second maps agree, with any name of the degree. -/
theorem restrictDiff_comp {k : ℕ} {n : ℤ} (hn : (k : ℤ) = n) :
    Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ n ∘ₗ
        ((degreeEquiv R K₁ hn).prodCongr (degreeEquiv R K₂ hn)).toLinearMap =
      (degreeEquiv R (K₁ ∩ K₂) hn).toLinearMap ∘ₗ relSum R K₁ K₂ k := by
  subst hn
  exact LinearMap.ext (restrictDiff_middleEquiv R K₁ K₂ k)

/-- In a degree `k`, one of the sequences is exact exactly when the other one is. -/
theorem exact_iff {k : ℕ} {n : ℤ} (hn : (k : ℤ) = n) (hn' : ((k + 1 : ℕ) : ℤ) = n + 1)
    {δ : LH R M (K₁ ∩ K₂) (k + 1) →ₗ[R] LH R M (K₁ ∪ K₂) k}
    {δ' : (relativeSingularHomologyFunctor R (n + 1)).obj (pair (of M) (K₁ ∩ K₂)ᶜ) →ₗ[R]
      (relativeSingularHomologyFunctor R n).obj (pair (of M) (K₁ ∪ K₂)ᶜ)}
    (h : δ' ∘ₗ (degreeEquiv R (K₁ ∩ K₂) hn').toLinearMap =
      (degreeEquiv R (K₁ ∪ K₂) hn).toLinearMap ∘ₗ δ) :
    (Function.Exact (Published2.LocalHomology.restrictBoth R (of M) K₁ K₂ n)
        (Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ n) ∧
      Function.Exact (Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ (n + 1)) δ' ∧
      Function.Exact δ' (Published2.LocalHomology.restrictBoth R (of M) K₁ K₂ n)) ↔
    Function.Exact (relDiff R K₁ K₂ k) (relSum R K₁ K₂ k) ∧
      Function.Exact (relSum R K₁ K₂ (k + 1)) δ ∧ Function.Exact δ (relDiff R K₁ K₂ k) :=
  and_congr (Function.Exact.iff_of_ladder_linearEquiv (restrictBoth_comp R K₁ K₂ hn)
      (restrictDiff_comp R K₁ K₂ hn))
    (and_congr (Function.Exact.iff_of_ladder_linearEquiv (restrictDiff_comp R K₁ K₂ hn') h)
      (Function.Exact.iff_of_ladder_linearEquiv h (restrictBoth_comp R K₁ K₂ hn)))

/-- The second map of the official sequence is surjective in the degrees up to `0`. -/
theorem surjective_restrictDiff {n : ℤ} (hn : n ≤ 0) :
    Function.Surjective (Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ n) := by
  rcases hn.lt_or_eq with hn | hn
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_relativeSingularHomologyFunctor_obj_pair_of_neg R (of M) (K₁ ∩ K₂)ᶜ hn)
    exact fun b => ⟨0, Subsingleton.elim _ _⟩
  · have hn : ((0 : ℕ) : ℤ) = n := hn.symm
    intro b
    obtain ⟨a, ha⟩ := surjective_relSum_zero R K₁ K₂ ((degreeEquiv R (K₁ ∩ K₂) hn).symm b)
    exact ⟨_, (LinearMap.congr_fun (restrictDiff_comp R K₁ K₂ hn) a).trans
      ((congrArg (degreeEquiv R (K₁ ∩ K₂) hn) ha).trans (LinearEquiv.apply_symm_apply _ b))⟩

/-- **The relative Mayer–Vietoris sequence of the proofs is exact exactly when the official one
is**, for suitable connecting homomorphisms.  For closed subsets these are the official ones, by
`lhIso_relδ`. -/
theorem relMayerVietoris_iff : RelMayerVietoris R K₁ K₂ ↔
    ∃ δ : ∀ n : ℤ, (relativeSingularHomologyFunctor R (n + 1)).obj
        (pair (of M) (K₁ ∩ K₂)ᶜ) →ₗ[R]
          (relativeSingularHomologyFunctor R n).obj (pair (of M) (K₁ ∪ K₂)ᶜ),
      ∀ n : ℤ, Function.Exact (Published2.LocalHomology.restrictBoth R (of M) K₁ K₂ n)
          (Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ n) ∧
        Function.Exact (Published2.LocalHomology.restrictDiff R (of M) K₁ K₂ (n + 1)) (δ n) ∧
        Function.Exact (δ n) (Published2.LocalHomology.restrictBoth R (of M) K₁ K₂ n) := by
  constructor
  · rintro ⟨δ, hδ⟩
    let δ' : ∀ n : ℤ, (relativeSingularHomologyFunctor R (n + 1)).obj
        (pair (of M) (K₁ ∩ K₂)ᶜ) →ₗ[R]
          (relativeSingularHomologyFunctor R n).obj (pair (of M) (K₁ ∪ K₂)ᶜ)
      | .ofNat k => (degreeEquiv R (K₁ ∪ K₂) rfl).toLinearMap ∘ₗ δ k ∘ₗ
          (degreeEquiv R (K₁ ∩ K₂) (Nat.cast_succ k)).symm.toLinearMap
      | .negSucc _ => 0
    refine ⟨δ', fun n => ?_⟩
    rcases n with k | k
    · refine (exact_iff R K₁ K₂ (k := k) rfl (Nat.cast_succ k) (δ := δ k) ?_).2 (hδ k)
      refine LinearMap.ext fun a => ?_
      exact congrArg (fun b => degreeEquiv R (K₁ ∪ K₂) rfl (δ k b))
        (LinearEquiv.symm_apply_apply _ a)
    · have hz : ∀ A : Set M, Subsingleton
          ((relativeSingularHomologyFunctor R (Int.negSucc k)).obj (pair (of M) A)) := fun A =>
        ModuleCat.subsingleton_of_isZero (isZero_relativeSingularHomologyFunctor_obj_pair_of_neg R
          (of M) A (Int.negSucc_lt_zero k))
      have h₁ := hz (K₁ ∪ K₂)ᶜ
      have h₂ := hz K₁ᶜ
      have h₃ := hz K₂ᶜ
      have h₄ := hz (K₁ ∩ K₂)ᶜ
      exact ⟨fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩,
        fun y => ⟨fun _ => surjective_restrictDiff R K₁ K₂ (Int.negSucc_lt_zero k) y,
          fun _ => rfl⟩, fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
            fun _ => Subsingleton.elim _ _⟩⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨fun k => (degreeEquiv R (K₁ ∪ K₂) rfl).symm.toLinearMap ∘ₗ δ k ∘ₗ
      (degreeEquiv R (K₁ ∩ K₂) (Nat.cast_succ k)).toLinearMap, fun k =>
        (exact_iff R K₁ K₂ rfl (Nat.cast_succ k) ?_).1 (hδ k)⟩
    exact LinearMap.ext fun a => ((degreeEquiv R (K₁ ∪ K₂) (k := k) rfl).apply_symm_apply
      (δ k (degreeEquiv R (K₁ ∩ K₂) (Nat.cast_succ k) a))).symm

end Maps

end Published2.Links.LocalMayerVietoris

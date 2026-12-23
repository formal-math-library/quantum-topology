import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushReduction
import Mathlib.Topology.NoetherianSpace

/-!
# Pushes of crystals bounded on strata

A crystal on a scheme that is bounded by `m - 2 r` on a non-empty open part of each irreducible
closed subset, `r` bounding the dimension of the fibres of that part under a proper map, pushes to
a crystal bounded by `m`, given the bound on pushes by the dimension of fibres.

## Main results

* `LanglandsTheory.exists_isIrreducible_stratum`: a non-empty closed subset of a Noetherian space is
  irreducible on a non-empty open part.
* `LanglandsTheory.fieldBound_push_of_irreducible_strata`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack TopologicalSpace

noncomputable section

namespace LanglandsTheory

/-- A non-empty closed subset of a Noetherian space contains an irreducible closed subset which
agrees with it on an open set meeting that subset. -/
theorem exists_isIrreducible_stratum {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    {Z : Set α} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ T V : Set α, IsClosed T ∧ IsIrreducible T ∧ IsOpen V ∧ (T ∩ V).Nonempty ∧ T ⊆ Z ∧
      Z ∩ V ⊆ T := by
  obtain ⟨S, hfin, hcl, hirr, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  obtain ⟨T, hT⟩ := hfin.exists_maximal (Set.nonempty_iff_ne_empty.2 fun h => by simp [h] at hne)
  have hrest : (S \ {T}).Finite := hfin.sdiff
  refine ⟨T, (⋃₀ (S \ {T}))ᶜ, hcl T hT.1, hirr T hT.1, ?_, ?_, Set.subset_sUnion_of_mem hT.1,
    fun x hx => ?_⟩
  · rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact hrest.isClosed_biUnion fun W hW => hcl W hW.1
  · by_contra h
    rw [Set.inter_compl_nonempty_iff, not_not] at h
    obtain ⟨W, hW, hTW⟩ := isIrreducible_iff_sUnion_isClosed.1 (hirr T hT.1) hrest.toFinset
      (fun W hW => hcl W (hrest.mem_toFinset.1 hW).1) (by rwa [hrest.coe_toFinset])
    obtain ⟨hWS, hne'⟩ := hrest.mem_toFinset.1 hW
    exact hne' (Set.mem_singleton_iff.2 (hT.eq_of_ge hWS hTW))
  · obtain ⟨W, hW, hxW⟩ := hx.1
    by_cases h : W = T
    · exact h ▸ hxW
    · exact absurd ⟨W, ⟨hW, h⟩, hxW⟩ hx.2

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushing along a proper map a crystal bounded on strata.**  If pushes along a proper map raise
bounds by at most twice the dimension of the fibres of the support and a crystal is bounded by
`m - 2 r` at the field points over a non-empty open part of each irreducible closed subset, `r`
bounding the dimension of the fibres of that part, its push is bounded by `m`. -/
theorem fieldBound_push_of_irreducible_strata {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    [IsProper f.left] (hY : IsSeparatedFiniteType Y)
    (hbound : ∀ (Z : Set X.left), IsLocallyClosed Z → ∀ r : ℕ,
      (∀ y, topologicalKrullDim ↥(Z ∩ f.left ⁻¹' {y}) ≤ r) → ∀ l : ℤ,
        pushBound f Z l (l + 2 * (r : ℤ)))
    {m : ℤ} {M : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (h : ∀ Z : Set X.left, IsClosed Z → IsIrreducible Z → ∃ (V : Set X.left) (r : ℕ),
      IsOpen V ∧ (Z ∩ V).Nonempty ∧ (∀ y, topologicalKrullDim ↥(Z ∩ V ∩ f.left ⁻¹' {y}) ≤ r) ∧
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R → IsFieldAlgebra R →
          ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Z ∩ V →
            ∀ n, m - 2 * (r : ℤ) < n →
              ∀ a, ((valueTuple _ M.as.as p).obj a).toDGModule.HomologyVanishes n)
    {N : qcohHo.obj (op ((schemeDeRham k).obj Y))}
    (η : M ⟶ (sheafPullback ((schemeDeRham k).map f)).obj N)
    (hη : (sheafPullback ((schemeDeRham k).map f)).IsUniversalArrowTo η) :
    fieldBound ((schemeDeRham k).obj Y) m N := by
  obtain ⟨hsep, hft, hqc⟩ := IsSeparatedFiniteType.of_isProper f hY
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  choose V r hV hne hdim hval using h
  refine fieldBound_push_of_strata (BasedFunctor.id _) (𝟙 _) ((schemeDeRham k).map f)
    (exists_universalArrow_schemeDeRham_of_isProper f hY)
    (fun M h => isZero_of_forall_fieldBound M h)
    (Q := fun M' : qcohHo.obj (op ((schemeDeRham k).obj X)) =>
      ∀ Z hZ hirr (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R → IsFieldAlgebra R →
          ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Z ∩ V Z hZ hirr →
            ∀ n, m - 2 * (r Z hZ hirr : ℤ) < n →
              ∀ a, ((valueTuple _ M'.as.as p).obj a).toDGModule.HomologyVanishes n)
    (fun _ _ hM h Z hZ hirr R p hp hR hpV n hn => hM R p hp hR n (h Z hZ hirr R p hp hR hpV n hn))
    isClosed_univ (fun Z _ hZ hne' => ?_) (fun Z hZ hirr => hval Z hZ hirr)
    (fun R p hp hR hpe d => ?_) η hη
  · obtain ⟨T, W, hT, hTirr, hW, hTW, hTZ, hZW⟩ := exists_isIrreducible_stratum hZ hne'
    refine ⟨V T hT hTirr ∩ W, (hV T hT hTirr).inter hW,
      (hTirr.2 _ _ (hV T hT hTirr) hW (hne T hT hTirr) hTW).mono
        (Set.inter_subset_inter_left _ hTZ), fun M' hM' hM₀ N' η' hη' => ?_⟩
    have hsub : Z ∩ (V T hT hTirr ∩ W) ⊆ T ∩ V T hT hTirr :=
      fun x hx => ⟨hZW ⟨hx.1, hx.2.2⟩, hx.2.1⟩
    have hoff : ZeroAtFieldPoints (X₀ := X) (U := (schemeDeRham k).obj X)
        (W := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X))
        (BasedFunctor.id _) (𝟙 _) (T ∩ V T hT hTirr)ᶜ M' :=
      fun R p hp hR hpV => hM₀ R p hp hR
        (pointsOver_mono _ _ (Set.compl_subset_compl.2 hsub) hpV)
    have hm' : fieldBound ((schemeDeRham k).obj X) (m - 2 * (r T hT hTirr : ℤ)) M' := by
      intro R p hp hR n hn
      have hT' := Kashiwara.cutOut_pointsLandingIn (X₀ := X) (BasedFunctor.id _)
        (U := Tᶜ) hT.isOpen_compl
      have hV' := Kashiwara.cutOut_pointsLandingIn (X₀ := X) (BasedFunctor.id _)
        (U := V T hT hTirr) (hV T hT hTirr)
      rcases hT'.mem_or_mem_of_isField (𝟙 _) hp hR.1 with hpT | hpT
      · rcases hV'.mem_or_mem_of_isField (𝟙 _) hp hR.1 with hpV | hpV
        · exact hoff R p hp hR
            (pointsOver_mono _ _ (Set.compl_subset_compl.2 Set.inter_subset_right) hpV) n
        · exact hM' T hT hTirr R p hp hR
            (Set.subset_inter (fun x hx => Set.notMem_compl_iff.1 (hpT hx)) hpV) n hn
      · exact hoff R p hp hR
          (pointsOver_mono _ _ (Set.compl_subset_compl.2 Set.inter_subset_left) hpT) n
    have hb := hbound (T ∩ V T hT hTirr) (hT.isLocallyClosed.inter (hV T hT hTirr).isLocallyClosed)
      (r T hT hTirr) (hdim T hT hTirr) (m - 2 * (r T hT hTirr : ℤ)) M' hoff hm' N' η' hη'
    rwa [sub_add_cancel] at hb
  · obtain ⟨b, hb⟩ := Prestack.exists_hasElementUnder
      (G := (Scheme.schemePoints (CommRingCat.of k)).obj X) (𝟙 _) hp
    have hc : ClassicalPrestack.classicalPointAt p =
        ((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk (reducedComponents R) b :=
      congrArg nerveEquiv hb
    rw [mem_pointsOver_id_iff, Set.compl_univ, hc] at hpe
    have key : ∀ A : CommAlgCat.{u} (CommRingCat.of k),
        IsEmpty ((algSpec (CommRingCat.of k)).obj (op A)).left → Subsingleton A :=
      fun A h => PrimeSpectrum.isEmpty_iff_subsingleton.1 h
    have := key _ (Set.range_eq_empty_iff.1 (Set.subset_empty_iff.1 hpe))
    obtain ⟨M₀, hM₀⟩ := Prestack.exists_valueTuple_eq M.as.as hp
    obtain ⟨e, he, he', hde⟩ :=
      (@toReducedComponents_eq_zero_iff ↑(CommRingCat.of k)
        (CommRingCat.instCommRingObjForgetRingHomCarrier (R := CommRingCat.of k)) _ R 1).1
        (@Subsingleton.elim _ this _ _)
    rw [one_pow] at hde
    erw [hM₀]
    exact fun _ => DGModule.homologyVanishes_of_d_eq_one he' hde M₀.toDGModule d

end LanglandsTheory

end

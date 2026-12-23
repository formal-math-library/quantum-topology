/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveKill
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.Conclusion
import Canon.Lemmas.KTheory.FHT.RingProductLevel
import Canon.Lemmas.KTheory.FHT.TorusInjective

/-!
# The conclusion of the theorem from the data over the alcove

Let a normal form of the cells over the alcove of the torus coordinate the twisted group as the
cokernel of the complex of the alcove, let the Weyl groups act with their signs on the classes of
the open alcove, and let the push-forward of a representation restrict to the torus as the class
of the antisymmetrisation of its shifted character, with one sign for all.  Then restriction to
the torus is injective, which gives unique products and the value of each push-forward, and the
twisted group is the Verlinde ring.

## Main results

* `KTheory.ConjugationTwisting.exists_ringEquiv_of_alcoveData`: the conclusion.
-/

noncomputable section

open Module Set LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex LieStrata
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] [LocallyCompactSpace (Conjugation G)] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {r : ℕ} {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))}
  {e : (Σ j, Fin (N j)) ≃ ↥b.support} {k : Fin r → ℕ} {K : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] {P : Type} [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {B : LieAlgebra.Basis (Σ j, Fin (N j)) H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsFactorFrame (matrixSubmonoid G) φ C B θ) {P' : Type*} [TopologicalSpace P']
  [MulAction hF.toIsCompactFrame.torusGroup P']
  {τ' : CompactOperatorBundle hF.toIsCompactFrame.torusGroup
    (WithTrivialAction hF.toIsCompactFrame.torusGroup hF.toIsCompactFrame.alcoveSystem.alcove) K
    P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong hF.toIsCompactFrame.torusGroup.subtype τ' τ
    hF.toIsCompactFrame.alcoveSlice Fm)
  {Λ : ((Σ j, Fin (N j)) → ℝ) → τ.SplittingClass hF.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (hF.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, Fin (N j)) → ℝ) ≃ₗ[ℝ] ((Σ j, Fin (N j)) → ℝ))
    (hg : ∀ y, hF.toIsCompactFrame.torusElement (A y) =
      g * hF.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, Fin (N j)) → ℤ, ∃ m' : (Σ j, Fin (N j)) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)

include hF hb hΛ hΛ₀

-- the parts of the group and of the alcove are compared by unfolding
set_option maxHeartbeats 800000 in
set_option linter.unusedSectionVars false in
/-- **The conclusion from the data over the alcove.** -/
theorem exists_ringEquiv_of_alcoveData (hC : ∀ j, (C j).IsSimple)
    (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hpt : ∀ y, torusPoint B φ y = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (hτ : HasLevel φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber))
    {d : ℕ} (hd : ∑ j, Fintype.card (Fin (N j)) ≤ d)
    (hde : Even (d + ∑ j, Fintype.card (Fin (N j))))
    {μ : MultiplicationIso τ} {S : SpinOrientation G d}
    {sg : Finset (Σ j, Option (Fin (N j))) → (Σ j, Option (Fin (N j))) → ℤ}
    {ec : ∀ Q a, ((∀ j, Fin (N j) → ℤ) →₀ ℤ) →+ τ'.PartK (hF.torusCell Q) a}
    (hnf : hF.IsAlcoveNormalForm Fm (Λ 0) sg ec)
    {p : τ.PartK (stratum (hF.alcoveSkeleton hF.toIsCompactFrame.classPoint_smul)
      (∑ j, Fintype.card (Fin (N j)))) d →+ ((∀ j, Fin (N j) → ℤ) →₀ ℤ)}
    (hcoord : hF.IsTopCoordinate hb (ec ∅ d) p)
    (Θ : (((∀ j, Fin (N j) → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) ≃+
      τ.TwistedKDegree d)
    (hΘ : hF.IsTopMap τ d p (Θ.toAddMonoidHom.comp
      (relations (invariants C (shiftedLevelInt C k))).mkQ.toAddMonoidHom))
    (hsign : hF.ActsWithSigns τ ((hF.alcoveClass hb d).comp (ec ∅ d)))
    {δ : ℤ} (hδ : δ * δ = 1)
    (value : ∀ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (f : AddMonoidAlgebra ℤ (∀ j, Fin (N j) → ℤ)), Continuous V →
      Verlinde.AlcoveComplex.IsInvariant C f →
      (∀ y, (V (hF.toIsCompactFrame.torusElement y)).trace =
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) →
      ∀ w, IsPushforwardOfSplitClass τ S V w → hF.restrictClass τ d w =
        (hF.toIsCompactFrame.torusTwisting τ).pushTop
          (hF.toIsCompactFrame.isOpen_torusImage hF.isOpen_cellSet_empty) d
          (hF.alcoveClass hb d (ec ∅ d (δ • antisymmetrization C (rhoShift C f))))) :
    (∀ u v : τ.TwistedKDegree d, ∃! w, IsTubeProduct τ μ S u v w) ∧
      ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree d,
        (∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
        ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
          (V : G →* Matrix (Fin m) (Fin m) ℂ)
          (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
          (lam : Dual ℂ H),
          (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
          (∀ (g : G) (g' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
            (g' : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' g' = V g) →
          IsHighestWeightRepresentation H b φ V' lam →
          ∀ y, IsPushforwardOfSplitClass τ S V y ↔ y = Φ (Verlinde.levelClass C k x) := by
  have ha : ∀ y, toMatrix G (hF.toIsCompactFrame.torusElement y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) :=
    fun y => (hF.toIsCompactFrame.toMatrix_torusElement y).trans (hpt y)
  have hlev : HasLevel φ H C e τ (shiftedLevelInt C k) := by
    have he : (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) = shiftedLevelInt C k :=
      funext fun j => by simp [shiftedLevelInt, shiftedLevel]
    rwa [← he]
  have hne : ∀ j, shiftedLevelInt C k j ≠ 0 := fun j => by
    simp only [shiftedLevelInt, shiftedLevel, CartanDatum.dualCoxeterNumber]
    omega
  obtain ⟨ℓ, hℓ, hk'⟩ := hF.exists_monodromies hpt hlev
  obtain ⟨hsame, hother⟩ := hlev.monodromy_eq ha hℓ
  have hind := linearIndependent_levelTranslations hC hne hsame hother
  obtain ⟨m', hm'⟩ := hde.two_dvd
  have hinj : Function.Injective (hF.restrictClass τ d) :=
    hF.injective_restrictClass hb hC hcoord Θ hΘ hsign hsame hother fun g hg =>
      IsFactorFrame.IsAlcoveNormalForm.mem_translationRelations_of_pushTop hF hb hΛ hΛ₀ hℓ hk'
        hind hnf (d := d) (m' := m') (by rwa [Fintype.card_sigma])
        (by rw [Fintype.card_sigma, hm']) g hg
  refine exists_ringEquiv_of_values hC h hG hτ ha Θ hδ (fun m V f hV hf htr w hw => hinj ?_)
    (fun m m' V W U hV hW hU u v w hu hv hw => hτ.isTubeProduct_kronecker hG h
      (fun j => by simp only [CartanDatum.dualCoxeterNumber]; omega) μ S m m' V W U hV hW hU u v w
      hu hv hw)
    fun hw hw' => hF.toIsCompactFrame.eq_of_isTubeProduct
      hF.toIsCompactFrame.isProperMap_torusPart_val
      (hF.injectiveInDegree_of_restrictClass hinj) hw hw'
  refine (value m V f hV hf htr w hw).trans ?_
  refine Eq.trans ?_ (((congrArg (δ • ·) (hF.restrictClass_eq_antisymmetrization hb (ec ∅ d) hsign
    hcoord hΘ (rhoShift C f))).symm.trans (map_zsmul (hF.restrictClass τ d) δ _).symm))
  exact (congrArg ((hF.toIsCompactFrame.torusTwisting τ).pushTop _ d)
    ((congrArg (hF.alcoveClass hb d) (map_zsmul (ec ∅ d) δ _)).trans (map_zsmul _ δ _))).trans
      (map_zsmul _ δ _)

end KTheory.ConjugationTwisting

end

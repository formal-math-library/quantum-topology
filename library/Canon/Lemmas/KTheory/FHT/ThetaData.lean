/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveNormalForm
import Canon.Lemmas.KTheory.FHT.AlcoveTower
import Canon.Lemmas.KTheory.FHT.Degree
import Canon.Lemmas.KTheory.FHT.ThetaRestrict
import Canon.Lemmas.KTheory.FHT.TorusCoordinates

/-!
# The twisted group as a quotient, tied to the open alcove

A twisting of a positive level pulls back to the alcove of the maximal torus, where its cells have
a normal form.  The complex of the group is then that of the invariants, so in a degree of the
parity of the rank, above the rank, the twisted group is the quotient of the functions on the
weights by the relations of the walls, by a map that is read on the cell of the open alcove.

## Main definitions

* `LieStrata.IsFactorFrame.HasThetaData`: the pull-back, the normal form and the isomorphism.

## Main results

* `LieStrata.IsFactorFrame.exists_thetaData`: their existence.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000
-- the linter of section variables takes minutes on the terms of these groups
set_option linter.unusedSectionVars false
-- as for the vertices, the actions on the parts are those of invariant parts
attribute [local instance high] SubMulAction.mulAction SMulMemClass.continuousSMul

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X H P Δ X' P' κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
  [TopologicalSpace X'] [MulAction Δ X'] [ContinuousSMul Δ X'] [T2Space X']
  [LocallyCompactSpace X'] [TopologicalSpace P'] [MulAction Δ P']
  {τ' : CompactOperatorBundle Δ X' H P'} {inc : Δ →* G} {g : X' → X} {F : P' → P}
  (hb : IsBundleMapAlong inc τ' τ g F) [Fintype ι] [Fintype κ] {j m : ℕ}

include hb

/-- Classes of a point of a convex body that come from the body and have given weights at one
frame over the point have them at all frames. -/
private theorem hasPartWeights_of_convex (hacont : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (hinc : Continuous inc) (hinj : Injective inc) (hrangeinc : range inc = range a)
    {γ : (κ → ℝ) → X} {Λ : (κ → ℝ) → τ.SplittingClass a} (hΛ : IsSplittingField γ univ Λ)
    {c : X' → κ → ℝ} (hc : IsEmbedding c) (hG : ∀ (d : Δ) x, c (d • x) = c x) {s : Set (κ → ℝ)}
    (hs : Convex ℝ s) (hsc : IsCompact s) (hsi : (interior s).Nonempty) (hsr : s ⊆ range c)
    (hgc : ∀ x, c x ∈ s → g x = γ (c x)) {A T : SubMulAction Δ X'}
    (hA : (A : Set X') = c ⁻¹' s) [Subsingleton T] {x : X'} {z : κ → ℝ} (hxz : c x = z)
    (hT : (T : Set X') = {x}) (hsub : MapsTo id (T : Set X') A)
    (hp : IsProperMap (hsub.restrict id (T : Set X') A)) {hj : j = 2 * m}
    {Φ : Type*} {t : Φ → τ'.PartK T j} {w : Φ → (ι → ℤ) →₀ ℤ}
    (hsurj : ∀ f, ∃ u, τ'.isBundleMap_id.pullK hsub hp j u = t f) (q : τ'.frames T)
    (hw : ∀ f, HasPointWeights a (Λ (c x)) inc (fun e => F e.1) q
      ((τ'.restrict T).pointEquiv q hj (t f)).1 (w f)) :
    HasPartWeights τ (Λ z) inc F T hj t w := fun _ q' f => by
  subst hxz
  exact (hsurj f).elim fun u hu => hu ▸ hΛ.hasPointWeights_of_convex hb hacont ha_add ha_int hinc
    hinj hrangeinc hc hG hs hsc hsi hsr hgc hA hT hT hsub hp hsub hp hj u q q' hu (hw f)

omit hb [IsTopologicalGroup G] [T2Space G] [T2Space X'] [LocallyCompactSpace X'] [Fintype κ] in
/-- Classes equal to classes with given weights have these weights. -/
private theorem hasPartWeights_of_eq {T : SubMulAction Δ X'} {hj : j = 2 * m}
    {Φ : Type*} {t t' : Φ → τ'.PartK T j} {w : Φ → (ι → ℤ) →₀ ℤ} {C : τ.SplittingClass a}
    (ht : ∀ f, t f = t' f) (hw : HasPartWeights τ C inc F T hj t w) :
    HasPartWeights τ C inc F T hj t' w := fun _ q f => by
  rw [← ht f]
  exact hw ‹_› q f

end KTheory.CompactOperatorBundle

namespace LieStrata.IsFactorFrame

universe u v w

variable {J : Type u} [Fintype J] [DecidableEq J] {I : J → Type v} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K : Type*} {P : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) K P)

include h

/-- The alcove as a map for the torus into the torus. -/
def alcoveToTorus : EquivariantMap h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove)
    h.toIsCompactFrame.torusPart :=
  ⟨⟨fun y => h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ),
    h.toIsCompactFrame.continuous_torusMap.comp continuous_subtype_val⟩, fun g y =>
    (h.toIsCompactFrame.torusPart_smul g (h.toIsCompactFrame.torusMap (y.out : _))).symm⟩

set_option maxHeartbeats 800000 in
-- the parts over the alcove and of the group are compared by unfolding
/-- The pull-back `τ'` of the twisting to the alcove, the normal form `e` of its cells along the
field `Λ`, and the isomorphism `Θ` of the quotient by the relations of the walls with the twisted
group in degree `d`, tied to the open alcove by the coordinate `p`. -/
def HasThetaData (Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement)
    (k : J → ℤ) (d : ℕ) [LocallyCompactSpace (Conjugation G)] : Prop :=
  ∃ (P' : Type (max u v w)) (_ : TopologicalSpace P') (_ : MulAction h.toIsCompactFrame.torusGroup P')
    (τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P')
    (Fm : P' → P)
    (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ
      h.toIsCompactFrame.alcoveSlice Fm)
    (sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ)
    (e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a)
    (p : τ.PartK (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul)
      (∑ j, Fintype.card (I j))) d →+ ((∀ j, I j → ℤ) →₀ ℤ))
    (Θ : (((∀ j, I j → ℤ) →₀ ℤ) ⧸ relations (invariants C k)) ≃+ τ.TwistedKDegree d),
    h.IsAlcoveNormalForm Fm (Λ 0) sg e ∧ h.IsTopCoordinate hb (e ∅ d) p ∧
      h.IsTopMap τ d p (Θ.toAddMonoidHom.comp (relations (invariants C k)).mkQ.toAddMonoidHom)

variable {τ}
variable {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)

section Frames

variable {P' : Type*} [TopologicalSpace P'] [MulAction h.toIsCompactFrame.torusGroup P']
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)

include hb hΛ

set_option maxHeartbeats 800000 in
-- the parts over the alcove and of the group are compared by unfolding
/-- The weights at a vertex do not depend on the frame. -/
theorem IsVertexWeights.hasPartWeights {v : Finset (Σ j, Option (I j))}
    (hN : v.card = ∑ j, Fintype.card (I j)) {a m : ℕ} {ha : a = 2 * m}
    {t : ((∀ j, I j → ℤ) →₀ ℤ) →+
      τ'.PartK (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v) a}
    (hw : h.IsVertexWeights Fm Λ hN ha t) {z : (Σ j, I j) → ℝ} (hz : z ∈ h.cellSet v) :
    HasPartWeights τ (Λ z) (h.toIsCompactFrame.torusGroup).subtype Fm
      (h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v) ha t
      fun f => f.mapDomain Sigma.uncurry := by
  have := h.compactSpace_alcove
  have := h.subsingleton_alcoveCell hN
  refine hw.elim fun y hy => hy.elim fun q hq => ?_
  have hT : ((h.alcoveCell (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v :
      SubMulAction h.toIsCompactFrame.torusGroup
        (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove)) :
      Set (WithTrivialAction h.toIsCompactFrame.torusGroup
        h.toIsCompactFrame.alcoveSystem.alcove)) = {y} :=
    Set.ext fun u => ⟨fun hu => h.isEmbedding_alcoveCoord.injective
      (h.subsingleton_cellSet hN hu hq.1), fun hu => (show u = y from hu) ▸ hq.1⟩
  exact hasPartWeights_of_convex hb h.toIsCompactFrame.continuous_torusElement
    h.toIsCompactFrame.torusElement_add h.toIsCompactFrame.torusElement_intCast
    (continuous_subgroupSubtype _) Subtype.val_injective Subtype.range_coe hΛ
    (c := h.alcoveCoord) h.isEmbedding_alcoveCoord h.toIsCompactFrame.alcoveCoord_smul
    h.toIsCompactFrame.alcoveSystem.convex_alcove h.toIsCompactFrame.alcoveSystem.isCompact_alcove
    h.interior_alcove_nonempty h.alcove_subset_range_out (fun _ _ => rfl)
    (A := h.alcovePart (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul) rfl
    (h.subsingleton_cellSet hN hq.1 hz) hT
    (h.alcoveCell_subset (f := h.alcoveCoord) h.toIsCompactFrame.alcoveCoord_smul v)
    (h.isProperMap_inclusion_vertex hN)
    (fun f => (h.bijective_pullK_alcove_point h.toIsCompactFrame.alcoveCoord_smul
      h.isEmbedding_alcoveCoord h.alcove_subset_range_out τ' hT _ _ a).2 (t f)) q hq.2

end Frames

variable (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
  (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
    (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
    fun y' => (ℓ y y' : ℝ))
  {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
    Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)

include hΛ hΛ₀ hℓ hk

set_option maxHeartbeats 1600000 in
-- the parts over the alcove and of the group are compared by unfolding
/-- **The twisted group as a quotient, tied to the open alcove.** -/
theorem exists_thetaData [LocallyCompactSpace (Conjugation G)] [CompactSpace (Conjugation G)]
    (hC : ∀ j, (C j).IsSimple) (hk₀ : ∀ j, 0 < k j) {d : ℕ} (hd : ∑ j, Fintype.card (I j) ≤ d)
    (hde : Even (d + ∑ j, Fintype.card (I j)))
    (hpos : 0 < ∑ j, Fintype.card (I j) → ∑ j, Fintype.card (I j) < d) :
    h.HasThetaData τ Λ k d := by
  have := h.compactSpace_alcove
  obtain ⟨c, j, rfl, hc, hce, hj, heven⟩ : ∃ c j, c + j = d ∧ ∑ j, Fintype.card (I j) ≤ c ∧
      Even c ∧ (0 < ∑ j, Fintype.card (I j) → 0 < j) ∧
      Even (∑ j, Fintype.card (I j) + j) := by
    rcases Nat.even_or_odd (∑ j, Fintype.card (I j)) with he | ho
    · refine ⟨_, d - ∑ j, Fintype.card (I j), Nat.add_sub_cancel' hd, le_rfl, he,
        fun hN => Nat.sub_pos_of_lt (hpos hN), ?_⟩
      rw [Nat.add_sub_cancel' hd]
      exact (Nat.even_add.1 hde).2 he
    · obtain ⟨t, ht⟩ := ho
      obtain ⟨s, hs⟩ := hde
      have := hpos (by omega)
      exact ⟨2 * t + 2, d - (2 * t + 2), by omega, by omega, ⟨t + 1, by omega⟩, fun _ => by omega,
        ⟨s - t - 1, by omega⟩⟩
  let _ : MulAction h.toIsCompactFrame.torusGroup
      ((h.toIsCompactFrame.torusTwisting τ).PullbackFrames h.alcoveToTorus) :=
    (h.toIsCompactFrame.torusTwisting τ).pullbackFramesAction h.alcoveToTorus
  let τ' := (h.toIsCompactFrame.torusTwisting τ).pullback h.alcoveToTorus
  have hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ
      h.toIsCompactFrame.alcoveSlice
      (fun q : (h.toIsCompactFrame.torusTwisting τ).PullbackFrames h.alcoveToTorus => q.1.2.1) :=
    ⟨continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val),
      fun q => congrArg Subtype.val q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  refine Exists.elim (h.exists_isCellComplex_group hb hΛ hΛ₀ hℓ hk hC hk₀ hc hce) fun t h₁ => ?_
  refine h₁.2.elim fun sg h₂ => h₂.elim fun ε h₃ => h₃.elim fun e h₄ => h₄.elim fun proj h₅ => ?_
  refine h₅.elim fun hs h₆ => h₆.elim fun hcell h₇ => h₇.elim fun hε h₈ =>
    h₈.elim fun he₁ h₉ => h₉.elim fun he₂ h₁₀ => h₁₀.elim fun he₃ hproj => ?_
  have hT := isTriangular_invariants hC hk₀
  have hbot : ∀ Q : Finset (Σ j, Option (I j)), ∑ j, Fintype.card (I j) < Q.card →
      invariants C k Q = ⊥ := fun Q hQ => invariants_eq_bot hC hk₀ fun hQ' => by
    have := card_add_card_le hQ'
    simp [Fintype.card_sigma, Finset.sum_add_distrib] at this hQ
    omega
  refine Exists.elim (CompactOperatorBundle.exists_addEquiv_twistedKDegree τ
    (h.isClosed_skeleton_part h.toIsCompactFrame.classPoint_smul
      h.toIsCompactFrame.continuous_classPoint)
    (h.skeleton_part_mono h.toIsCompactFrame.classPoint_smul) hs hT hbot
    h.skeleton_card_eq_univ hcell hj heven) fun Θ hΘ => ?_
  refine ⟨(h.toIsCompactFrame.torusTwisting τ).PullbackFrames h.alcoveToTorus, inferInstance,
    inferInstance, τ', fun q => q.1.2.1, hb, sg, e,
    (Pi.evalAddMonoidHom (fun _ : Finset (Σ j, Option (I j)) => (∀ j, I j → ℤ) →₀ ℤ) ∅).comp
      (proj (∑ j, Fintype.card (I j)) j), Θ, ?_, ⟨fun f => ?_, hproj heven⟩, hΘ⟩
  · refine ⟨hs, he₁, he₃, ε (Finset.univ.map simpleWall), hε _, fun {a m} ha haN => ?_⟩
    have hN : (Finset.univ.map (simpleWall (I := I))).card = ∑ j, Fintype.card (I j) := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_sigma]
    have hcell₀ := isCell_map_simpleWall (I := I) Finset.univ
    have := h.subsingleton_alcoveCell hN
    have hz0 : (0 : (Σ j, I j) → ℝ) ∈ h.cellSet (Finset.univ.map simpleWall) :=
      Exists.elim (h.exists_wallSet_eq hcell₀) fun z hz => h.eq_zero_of_mem_origin (y := z) hz ▸ hz
    have hef : ∀ f, t (Finset.univ.map simpleWall) a f =
        e (Finset.univ.map simpleWall) a (ε (Finset.univ.map simpleWall) • f) := fun f =>
      (((he₂ _ a hcell₀ hN haN (ha ▸ even_two_mul m) _).trans (congrArg _ (map_zsmul _ _ _))).trans
        ((smul_smul _ _ _).trans ((congrArg (· • t _ a f) (hε _)).trans (one_zsmul _)))).symm
    exact hasPartWeights_of_eq hef
      (IsVertexWeights.hasPartWeights h hΛ hb hN (h₁.1 _ hcell₀ hN a m ha) hz0)
  · obtain ⟨y, hy⟩ := hcell.surjective (j := j) le_rfl heven (Pi.single ∅ f)
      (fun Q => by
        rcases eq_or_ne Q ∅ with rfl | hQ
        · rw [Pi.single_eq_same]
          exact hT.mem_empty f
        · rw [Pi.single_eq_of_ne hQ]
          exact zero_mem _)
      fun Q hQ => by
        rcases eq_or_ne Q ∅ with rfl | hne
        · simp
        · exact absurd (Pi.single_eq_of_ne hne _) hQ
    exact ⟨y, (congrFun hy ∅).trans (by simp)⟩

end LieStrata.IsFactorFrame

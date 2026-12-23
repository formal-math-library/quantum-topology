/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.AdditiveTheorem
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.RepAction
import Canon.Lemmas.FurtherProofs.PushForward.TorusCharacters

/-!
# The push-forward from the unit at the level points of the maximal torus

On the maximal torus the push-forward of the trivial representation from the unit is the class of
the antisymmetrisation of `e^ρ` on the open alcove, modulo the translations of a shifted level.
Characters of the torus translate such classes.  So a combination of characters that kills the
push-forward is zero at the points of the level, where the antisymmetrisation is not.

## Main results

* `Verlinde.AlcoveComplex.sum_eq_zero_of_mem_translationRelations`: combinations of translates.
* `KTheory.CompactOperatorBundle.IsZeroAlong.exists_sum_twistPart_eq_zero`: classes in a degree.
* `FurtherProofs.PushForward.character_eq_zero_of_isPushforwardOfSplitClass`: a class of
  representations of the torus that kills the push-forward at a level point is zero there.
-/

open Module Set LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex LieStrata
  KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Verlinde.AlcoveComplex

/-- If a combination of translates of a function is a relation of translations where a character is
one, then the combination is zero at the character, or the function is. -/
theorem sum_eq_zero_of_mem_translationRelations {Λ : Type*} [AddCommMonoid Λ] {T : Set Λ}
    {χ : Multiplicative Λ →* ℂ} (hT : ∀ t ∈ T, χ (Multiplicative.ofAdd t) = 1) {g : Λ →₀ ℤ}
    (hg : Finsupp.linearCombination ℤ (fun z => χ (Multiplicative.ofAdd z)) g ≠ 0)
    {A : Type*} {m : A →₀ ℤ} {u : A → Λ}
    (h : (m.sum fun a c => c • g.mapDomain (· + u a)) ∈ translationRelations T) :
    (m.sum fun a c => (c : ℂ) * χ (Multiplicative.ofAdd (u a))) = 0 := by
  let E := Finsupp.linearCombination ℤ fun z => χ (Multiplicative.ofAdd z)
  have hE : translationRelations T ≤ LinearMap.ker E := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, t, ht, rfl⟩
    simp [E, ofAdd_add, hT t ht]
  have hshift : ∀ a, E (g.mapDomain (· + u a)) = χ (Multiplicative.ofAdd (u a)) * E g := fun a => by
    simp only [E, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by rw [add_smul],
      Finsupp.mul_sum]
    exact Finsupp.sum_congr fun z _ => by rw [ofAdd_add, map_mul]; simp [mul_comm, mul_left_comm]
  have h₀ : E (m.sum fun a c => c • g.mapDomain (· + u a)) = 0 := hE h
  rw [map_finsuppSum] at h₀
  refine (mul_eq_zero.1 (Eq.trans ?_ h₀)).resolve_right hg
  rw [Finsupp.sum_mul]
  exact Finsupp.sum_congr fun a _ => by rw [map_zsmul, hshift, zsmul_eq_mul, mul_assoc]

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {k : J → ℕ}
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}

/-- The characters of a shifted level are one at its translations. -/
theorem productCharacter_eq_one (hC : ∀ j, (C j).IsSimple)
    (hsame : ∀ j i i', 2 * ((C j).d i' : ℤ) * ℓ ⟨j, i⟩ ⟨j, i'⟩ =
      shiftedLevelInt C k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot)
    (hother : ∀ j j' i i', j ≠ j' → ℓ ⟨j, i⟩ ⟨j', i'⟩ = 0) (x : Σ j, I j) (y : ∀ j, I j → ℤ) :
    productCharacter C k y (Multiplicative.ofAdd fun j i => ℓ x ⟨j, i⟩) = 1 := by
  obtain ⟨j, i⟩ := x
  rw [show (fun j' i' => ℓ ⟨j, i⟩ ⟨j', i'⟩) = Pi.single j fun i' => ℓ ⟨j, i⟩ ⟨j, i'⟩ from
    funext fun j' => by
      rcases eq_or_ne j' j with rfl | hne
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hne]
        exact funext fun i' => hother j j' i i' hne.symm]
  exact productCharacter_single_eq_one hC j i (fun i' => hsame j i i') y

/-- The antisymmetrisation of `e^ρ` is not zero at the points of the level. -/
theorem linearCombination_rhoShift_one_ne_zero (hC : ∀ j, (C j).IsSimple)
    (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :
    Finsupp.linearCombination ℤ (fun z => productCharacter C k (fun j => (σ j).1 + (C j).rho)
      (Multiplicative.ofAdd z)) (antisymmetrization C (rhoShift C 1)) ≠ 0 := by
  have h : rhoShift C 1 = Finsupp.single (productRho C) 1 := by
    rw [rhoShift, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
      zero_add]
  rw [h, linearCombination_antisymmetrization hC]
  exact productAlternant_rho_ne_zero hC σ

end Verlinde.AlcoveComplex

namespace KTheory.CompactOperatorBundle

attribute [local instance high] pullbackFramesAction

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [IsMulCommutative K] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {ψ : K →* G}
  {f : X' → X} {F : P' → P} {d : ℕ}

/-- If a class in degree `-d` is zero at `t`, then a combination of characters kills its pull-backs
to spaces that `t` fixes. -/
theorem IsZeroAlong.exists_sum_twistPart_eq_zero {t : K}
    {r : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {x : τ.TwistedKDegree d}
    {hψ : Continuous ψ} (hz : (τ.suspension d).IsZeroAlong ⟨ψ, hψ⟩ t r x.val)
    (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hfg : ∀ (k : K) x, f (k • x) = ψ k • f x) (ht : ∀ x : X', t • x = x)
    {S : SubMulAction G X} (huniv : (S : Set X) = Set.univ)
    {S' : SubMulAction K X'} (hS' : ∀ x, x ∈ S') (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) :
    ∃ e : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)), equivariantK0.character t e ≠ 0 ∧
      ∀ {A : Type*} (m : A →₀ ℤ) {ν : A → K →* ℂ} (hν : ∀ a, Continuous (ν a)),
        repAct e r = m.sum (fun a c => c • charClass (ν a) (hν a)) →
          (m.sum fun a c => c • twistPart (hν a) τ' S' d (hb.pullK hψ h hp d
            (τ.suspendedK0EquivRestrict huniv _ (τ.twistedKDegreeEquiv d x)))) = 0 := by
  let D := WithTrivialAction K (EuclideanSpace ℝ (Fin d))
  let Fd : P' × D → τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G X d) X) := fun z =>
    ⟨((f (τ'.proj z.1), WithTrivialAction.mk z.2.out), F z.1), (hb.proj_map z.1).symm⟩
  have hd : IsBundleMapAlong ψ (τ'.prodSpace D) (τ.suspension d)
      (fun z => (f z.1, WithTrivialAction.mk z.2.out)) Fd :=
    ⟨(((hf.continuous.comp (τ'.continuous_proj.comp continuous_fst)).prodMk
      continuous_snd).prodMk (hb.continuous_map.comp continuous_fst)).subtype_mk _,
      fun _ => rfl, fun z u => Subtype.ext (Prod.ext (Prod.ext (congrArg f (τ'.proj_act z.1 u))
        rfl) (hb.map_act z.1 u)),
      fun k z => Subtype.ext (Prod.ext (Prod.ext
        ((congrArg f (τ'.proj_smul k z.1)).trans (hfg k _)) rfl) (hb.map_smul k z.1))⟩
  have hfd : IsProperMap fun z : X' × D =>
      (f z.1, (WithTrivialAction.mk z.2.out : WithTrivialAction G (EuclideanSpace ℝ (Fin d)))) :=
    hf.prodMap (isProperMap_id (X := EuclideanSpace ℝ (Fin d)))
  refine (hz.exists_repAct_pullClass_eq_zero hd hfd fun z => Prod.ext (ht z.1) rfl).imp
    fun e he => ⟨he.1, fun m ν hν hm => ?_⟩
  exact AlgAction.sum_twistK0_eq_zero hν ((congrArg (fun g => repAct g _) hm.symm).trans
    ((congrArg (repAct (repAct e r)) (hb.pullK_twistedKDegreeEquiv hψ huniv hS' h hp hd
      (fun _ => rfl) hfd x)).trans ((map_repAct _ _ _ _).symm.trans
        ((congrArg _ ((repAct_repAct e r _).symm.trans he.2)).trans (map_zero _)))))

end KTheory.CompactOperatorBundle

namespace LieStrata.IsFactorFrame

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000
-- the linter of section variables does not terminate on the terms of these groups
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  [CompactSpace G] {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

include h

-- the parts of the group and of the torus are compared by unfolding
set_option maxHeartbeats 800000 in
/-- If a class is zero at an element of the torus, then its restriction to the torus is killed. -/
private theorem exists_sum_twistPart_restrictClass_eq_zero [LocallyCompactSpace (Conjugation G)]
    [IsMulCommutative h.toIsCompactFrame.torusGroup] {t : h.toIsCompactFrame.torusGroup}
    {f : equivariantK0 (1 : h.toIsCompactFrame.torusGroup →* (ℂ →ₐ[ℂ] ℂ))}
    {w : τ.TwistedKDegree d} (hz : (τ.suspension d).IsZeroAlong
      ⟨h.toIsCompactFrame.torusGroup.subtype, continuous_subtype_val⟩ t f w.val) :
    ∃ e : equivariantK0 (1 : h.toIsCompactFrame.torusGroup →* (ℂ →ₐ[ℂ] ℂ)),
      equivariantK0.character t e ≠ 0 ∧
      ∀ {A : Type*} (m : A →₀ ℤ) {ν : A → h.toIsCompactFrame.torusGroup →* ℂ}
        (hν : ∀ a, Continuous (ν a)),
        repAct e f = m.sum (fun a c => c • charClass (ν a) (hν a)) →
          (m.sum fun a c => c • twistPart (hν a) (h.toIsCompactFrame.torusTwisting τ) ⊤ d
            (h.restrictClass τ d w)) = 0 := by
  have hF := h.toIsCompactFrame
  have hm : Set.MapsTo Subtype.val ((⊤ : SubMulAction hF.torusGroup hF.torusPart) :
      Set hF.torusPart) ((⊤ : SubMulAction G (Conjugation G)) : Set (Conjugation G)) :=
    fun _ _ => trivial
  have hp : IsProperMap (hm.restrict Subtype.val _ _) :=
    (Homeomorph.Set.univ (Conjugation G)).symm.isProperMap.comp
      (hF.isClosed_torusPart.isClosedEmbedding_subtypeVal.isProperMap.comp
        (Homeomorph.Set.univ hF.torusPart).isProperMap)
  have key := IsZeroAlong.exists_sum_twistPart_eq_zero hz (hF.isBundleMapAlong_torus τ)
    hF.isClosed_torusPart.isClosedEmbedding_subtypeVal.isProperMap (fun _ _ => rfl)
    (hF.torusPart_smul t) (S := (⊤ : SubMulAction G (Conjugation G))) rfl
    (S' := (⊤ : SubMulAction hF.torusGroup hF.torusPart)) (fun _ => trivial) hm hp
  exact key.imp fun e he => ⟨he.1, fun m ν hν hm => he.2 m hν hm⟩

variable {P' : Type*} [TopologicalSpace P'] [MulAction h.toIsCompactFrame.torusGroup P']
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)
  {sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ}
  {e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a}

include hb

-- the parts of the alcove and of the torus are compared by unfolding long instance paths
set_option maxHeartbeats 800000 in
/-- **Characters of the torus translate the classes of the open alcove** on the whole torus. -/
private theorem twistPart_pushTop {Λ₀ : τ.SplittingClass h.toIsCompactFrame.torusElement}
    (hΛ₀ : Λ₀.point = Conjugation.mk (h.toIsCompactFrame.torusElement 0))
    (hnf : h.IsAlcoveNormalForm Fm Λ₀ sg e) {m' : ℕ} (hm : d + Fintype.card (Σ j, I j) = 2 * m')
    {μ : (Σ j, I j) → ℤ} {ν : h.toIsCompactFrame.torusGroup →* ℂ} (hν : Continuous ν)
    (hνμ : ∀ (g : h.toIsCompactFrame.torusGroup) z,
      (g : G) = h.toIsCompactFrame.torusElement z → ν g = weightExp μ z)
    (g : (∀ j, I j → ℤ) →₀ ℤ) :
    twistPart hν (h.toIsCompactFrame.torusTwisting τ) ⊤ d
        ((h.toIsCompactFrame.torusTwisting τ).pushTop
          (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
          (h.alcoveClass hb d (e ∅ d g))) =
      (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (h.alcoveClass hb d (e ∅ d (g.mapDomain fun y j i => y j i + μ ⟨j, i⟩))) := by
  have ho := h.isOpenEmbedding_alcoveTorus
  have hb₁ := h.isBundleMap_torusFrame hb
  have hcard : ∑ j, Fintype.card (I j) = Fintype.card (Σ j, I j) := Fintype.card_sigma.symm
  refine ((h.toIsCompactFrame.torusTwisting τ).isBundleMap_id.pushK_twistPart hν _ _ d _).symm.trans
    (congrArg _ ?_)
  refine (hb₁.pushK_twistPart hν h.mapsTo_alcoveTorus ho.1 d (e ∅ d g)).symm.trans
    (congrArg (h.alcoveClass hb d) ?_)
  have key := IsAlcoveNormalForm.twistPart_apply h hb hΛ₀ hnf hν hνμ (∅ : Finset (Σ j, I j))
    (a := d) (by rw [Finset.card_empty, Nat.sub_zero, hcard]; omega)
    (by rw [Finset.card_empty, Nat.sub_zero, hcard]; exact ⟨m', by omega⟩) g
  exact key

-- the parts of the alcove and of the torus are compared by unfolding long instance paths
set_option maxHeartbeats 800000 in
/-- A combination of characters that kills the class of a function on the torus takes the function
to a relation of the translations by the monodromies. -/
private theorem sum_mapDomain_mem_translationRelations
    {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
    (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
      Set.univ Λ)
    (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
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
    (hind : LinearIndependent ℤ ℓ) (hnf : h.IsAlcoveNormalForm Fm (Λ 0) sg e) {m' : ℕ}
    (hd : Fintype.card (Σ j, I j) ≤ d) (hm : d + Fintype.card (Σ j, I j) = 2 * m')
    {ν : ((Σ j, I j) → ℤ) → h.toIsCompactFrame.torusGroup →* ℂ} (hν : ∀ μ, Continuous (ν μ))
    (hνμ : ∀ μ (g : h.toIsCompactFrame.torusGroup) z,
      (g : G) = h.toIsCompactFrame.torusElement z → ν μ g = weightExp μ z)
    (m : ((Σ j, I j) → ℤ) →₀ ℤ) (g : (∀ j, I j → ℤ) →₀ ℤ)
    (hg : (m.sum fun μ c => c • twistPart (hν μ) (h.toIsCompactFrame.torusTwisting τ) ⊤ d
      ((h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (h.alcoveClass hb d (e ∅ d g)))) = 0) :
    (m.sum fun μ c => c • g.mapDomain fun y j i => y j i + μ ⟨j, i⟩) ∈
      translationRelations (Set.range fun x j i => ℓ x ⟨j, i⟩) := by
  refine IsAlcoveNormalForm.mem_translationRelations_of_pushTop h hb hΛ hΛ₀ hℓ hk hind hnf hd hm _
    (Eq.trans ?_ hg)
  let Q := ((h.toIsCompactFrame.torusTwisting τ).pushTop
    (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d).comp
      ((h.alcoveClass hb d).comp (e ∅ d))
  refine (map_finsuppSum Q m _).trans (Finsupp.sum_congr fun μ _ => ?_)
  refine (map_zsmul Q _ _).trans (congrArg _ ?_)
  exact (h.twistPart_pushTop hb (hΛ.point_eq 0 trivial) hnf hm (hν μ) (hνμ μ) g).symm

end LieStrata.IsFactorFrame

namespace FurtherProofs.PushForward

attribute [local instance high] KTheory.CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {J : Type} [Fintype J] [DecidableEq J] {I : J → Type}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {k : J → ℕ} {r : ℝ} {p : P} {π : G →* unitary (K →L[ℂ] K)}
  {s : lieSubmodule G → P} {S : SpinOrientation G (finrank ℂ L)}
  {w : τ.TwistedKDegree (finrank ℂ L)} {A : Subgroup G} [IsMulCommutative A] {t : A}
  {f : equivariantK0 (1 : A →* (ℂ →ₐ[ℂ] ℂ))}

set_option maxHeartbeats 800000 in
/-- The theorem for normalised symmetrizers. -/
private theorem character_eq_zero_of_isSimple (h : IsAdaptedDecomposition G φ H b C e)
    (hC : ∀ j, (C j).IsSimple) (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r))
    (hw : IsPushforwardOfSplitClass τ S (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) w)
    (hA : ∀ g, g ∈ A ↔ ∃ y : (Σ j, I j) → ℝ, toMatrix G g = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (hz : (τ.suspension (finrank ℂ L)).IsZeroAlong ⟨A.subtype, continuous_subtype_val⟩ t f w.val)
    {σ : ∀ j, {σ // σ ∈ Verlinde.levelWeights (C j) (k j)}}
    (ht : IsLevelPoint φ H C e k (fun j => (σ j).1) t.1) :
    equivariantK0.character t f = 0 := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : LocallyCompactSpace (Conjugation G) := inferInstanceAs (LocallyCompactSpace G)
  obtain ⟨B, θ, hF, hpt⟩ := h.exists_isFactorFrame hG
  have hlev : HasLevel φ H C e τ (shiftedLevelInt C k) := by
    have he : (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) = shiftedLevelInt C k :=
      funext fun j => by simp [shiftedLevelInt, shiftedLevel]
    rwa [← he]
  have hpos : ∀ j, 0 < shiftedLevelInt C k j := fun j => by
    simp only [shiftedLevelInt, shiftedLevel, CartanDatum.dualCoxeterNumber]
    omega
  -- the class of the push-forward on the torus, in the coordinates of the alcove
  obtain ⟨ℓ, hℓ, hk⟩ := hF.exists_monodromies hpt hlev
  obtain ⟨Λ, hΛ, hΛ₀⟩ := hF.toIsCompactFrame.exists_cartanField τ
  obtain ⟨m₀, hm₀, hm₀pos⟩ := exists_finrank_eq_card_support_add H b
  have hcard : ∑ j, Fintype.card (I j) = b.support.card := by
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_coe]
  have hd : ∑ j, Fintype.card (I j) ≤ finrank ℂ L := by omega
  have hde : Even (finrank ℂ L + ∑ j, Fintype.card (I j)) := ⟨b.support.card + m₀, by omega⟩
  have hlt : 0 < ∑ j, Fintype.card (I j) →
      ∑ j, Fintype.card (I j) < finrank ℂ L := fun hp => by
    have := hm₀pos (Finset.card_pos.1 (hcard ▸ hp))
    omega
  obtain ⟨P', _, _, τ', Fm, hb, sg, ec, -, -, hnf, -, -⟩ :=
    hF.exists_thetaData hΛ hΛ₀ hℓ hk hC hpos hd hde hlt
  have ha : ∀ y, toMatrix G (hF.toIsCompactFrame.torusElement y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) :=
    fun y => (hF.toIsCompactFrame.toMatrix_torusElement y).trans (hpt y)
  obtain ⟨hsame, hother⟩ := hlev.monodromy_eq ha hℓ
  have hind := linearIndependent_levelTranslations hC (fun j => (hpos j).ne') hsame hother
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨δ, hδ, hvalue⟩ := LowDimensionalTopology.FHT.exists_restrictClass_pushforwardFromOne hF hb hΛ hΛ₀
    hℓ hk hind hC hnf hd hde hs hr hπc hinj (fun _ hχ => monoidHom_circle_eq_one hχ) S
  obtain ⟨m', hm'⟩ := hde.two_dvd
  have hval := hvalue 1 1 1 continuous_const (fun _ => map_one _) (fun y => by simp) w hw
  -- a combination of characters that kills it is zero at the level point
  obtain rfl : A = hF.toIsCompactFrame.torusGroup := Subgroup.ext fun g => (hA g).trans
    (exists_congr fun y => ⟨fun hg => toMatrix_injective ((ha y).trans hg.symm),
      fun hg => hg ▸ ha y⟩)
  obtain ⟨y, hy, hyσ⟩ := ht
  have hty : t.1 = hF.toIsCompactFrame.torusElement y := toMatrix_injective (hy.trans (ha y).symm)
  obtain ⟨ν, hν, hνz, hsum⟩ := hF.toIsCompactFrame.exists_eq_sum_charClass
  refine (hF.exists_sum_twistPart_restrictClass_eq_zero hz).elim fun e₀ he => ?_
  obtain ⟨m, hm⟩ := hsum (repAct e₀ f)
  let χ := productCharacter C k fun j => (σ j).1 + (C j).rho
  have hrel := hF.sum_mapDomain_mem_translationRelations hb hΛ hΛ₀ hℓ hk hind hnf
    (by rwa [Fintype.card_sigma]) (by rw [Fintype.card_sigma, hm']) hν hνz m
    (δ • antisymmetrization C (rhoShift C 1))
    ((Finsupp.sum_congr fun μ _ => congrArg (m μ • twistPart (hν μ) _ ⊤ _ ·) hval.symm).trans
      (he.2 m hν hm))
  have hχ := sum_eq_zero_of_mem_translationRelations (χ := χ) (by
      rintro _ ⟨x, rfl⟩
      exact productCharacter_eq_one hC hsame hother x _) (by
      rw [map_zsmul]
      exact smul_ne_zero (left_ne_zero_of_mul_eq_one hδ)
        (linearCombination_rhoShift_one_ne_zero hC σ)) hrel
  refine (mul_eq_zero.1 ((character_repAct t e₀ f).symm.trans (Eq.trans ?_ hχ))).resolve_left he.1
  rw [hm, map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_zsmul, zsmul_eq_mul, character_charClass, hνz μ t y hty]
  exact congrArg _ ((hyσ fun j i => μ ⟨j, i⟩).trans
    (Finset.prod_congr rfl fun j _ => torusCharacter_eq_character _ _ _))

/-- **The push-forward from the unit is not zero at the level points**: a class of representations
of the maximal torus that kills it at such a point is zero there. -/
theorem character_eq_zero_of_isPushforwardOfSplitClass (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r))
    (hw : IsPushforwardOfSplitClass τ S (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) w)
    (hA : ∀ g, g ∈ A ↔ ∃ y : (Σ j, I j) → ℝ, toMatrix G g = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (hz : (τ.suspension (finrank ℂ L)).IsZeroAlong ⟨A.subtype, continuous_subtype_val⟩ t f w.val)
    {σ : ∀ j, {σ // σ ∈ Verlinde.levelWeights (C j) (k j)}}
    (ht : IsLevelPoint φ H C e k (fun j => (σ j).1) t.1) :
    equivariantK0.character t f = 0 := by
  obtain ⟨C', m, hm, hC, h'⟩ := h.exists_isMultiple
  have hτ' : HasLevel φ H C' e τ (fun j => (k j : ℤ) + (C' j).dualCoxeterNumber) := by
    rw [hasLevel_iff_of_isMultiple hm]
    simpa only [(hm _).dualCoxeterNumber_eq] using hτ
  obtain ⟨y, hy, hval⟩ := ht
  exact character_eq_zero_of_isSimple h' hC hG hτ' hs hr hπc hinj hw hA hz
    (σ := fun j => ⟨(σ j).1, by
      rw [(hm j).levelWeights_eq]
      exact (σ j).2⟩) ⟨y, hy, fun μ => (hval μ).trans <|
        Finset.prod_congr rfl fun j _ => ((hm j).torusCharacter_eq _ _ _).symm⟩

end FurtherProofs.PushForward

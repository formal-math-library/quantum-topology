/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.FHT.TorusValue
import Canon.Lemmas.KTheory.FHT.AlcoveKill
import Canon.Lemmas.KTheory.FHT.Dimension
import Canon.Lemmas.KTheory.FHT.Normalization
import Canon.Lemmas.KTheory.FHT.ThetaData
import Canon.Lemmas.KTheory.FHT.TorusInjective
import Canon.Lemmas.KTheory.FHT.WeylSigns
import Canon.Lemmas.FurtherProofs.PushForward.LevelPoint

/-!
# The additive theorem of Freed, Hopkins and Teleman with values

Let a twisting of a shifted level of a simply connected compact group have a section of frames near
the unit.  Then its group is the additive group of the Verlinde ring, and the push-forward of a
representation from the unit has, at the weight `σ`, the value of the character of the
representation at the point of the maximal torus which belongs to `σ`.

## Main results

* `LieStrata.IsFactorFrame.exists_isInvariant_trace_eq`: the character of a representation on the
  maximal torus is an invariant combination of weights.
* `FurtherProofs.PushForward.exists_addEquiv_of_isFrameSection`: the theorem.
-/

open Module Set LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex LieStrata
  KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata.IsFactorFrame

variable {J : Type*} {I : J → Type*} [Fintype J] [DecidableEq J] [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*}
  [Fintype n] [DecidableEq n] {B : LieAlgebra.Basis (Σ j, I j) H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  (hF : IsFactorFrame (matrixSubmonoid G) φ C B θ)

/-- **The character of a representation on the maximal torus** is an invariant combination of
weights. -/
theorem exists_isInvariant_trace_eq {m : ℕ} {V : G →* Matrix (Fin m) (Fin m) ℂ}
    (hV : Continuous V) : ∃ f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ), IsInvariant C f ∧
      ∀ y, (V (hF.toIsCompactFrame.torusElement y)).trace =
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f := by
  obtain ⟨g, hg⟩ := exists_trace_eq_weightSum (η := fun z => V (hF.toIsCompactFrame.torusElement z))
    (hV.comp hF.toIsCompactFrame.continuous_torusElement)
    (by
      rw [show (0 : (Σ j, I j) → ℝ) = fun i => ((0 : (Σ j, I j) → ℤ) i : ℝ) from
        funext fun i => by simp, hF.toIsCompactFrame.torusElement_intCast, map_one])
    (fun v v' => by rw [hF.toIsCompactFrame.torusElement_add, map_mul])
    fun m hm => by
      choose m' hm' using hm
      rw [funext hm', hF.toIsCompactFrame.torusElement_intCast, map_one]
  have hinv : ∀ A ∈ hF.toIsCompactFrame.alcoveSystem.weyl,
      ∀ z, weightSum g (A z) = weightSum g z := by
    rintro A ⟨a, ha, haA⟩ z
    obtain ⟨a, rfl⟩ := KTheory.ConjugationTwisting.exists_toMatrix_eq ha
    rw [← hg, ← hg]
    show (V (hF.toIsCompactFrame.torusElement (A z))).trace = _
    rw [hF.toIsCompactFrame.torusElement_apply_eq haA, map_mul, Matrix.trace_mul_comm, ← map_mul,
      ← mul_assoc, inv_mul_cancel, one_mul]
  have hcoeff : ∀ w : Σ j, I j, ∀ y : ∀ j, I j → ℤ,
      g (Sigma.uncurry (reflectionHom C w y)) = g (Sigma.uncurry y) := fun w y => by
    have hmem := hF.toIsCompactFrame.alcoveSystem.reflection_mem _
      (hF.toIsCompactFrame.alcoveSystem.simple_mem w)
    refine hF.toIsCompactFrame.apply_eq_of_weightSum_invariant hmem (hinv _ hmem)
      (LinearMap.ext fun x => ?_)
    have h : reflectionHom C w y =
        weylApply C (Pi.mulSingle w.1 ⟨_, (C w.1).simpleReflectionEquiv_mem w.2⟩) y := by
      funext j
      rcases eq_or_ne j w.1 with rfl | hne
      · simp [weylApply, reflectionHom]
      · simp [weylApply, reflectionHom, hne]
    rw [h]
    exact isWeylTranspose_reflection hF w.1 w.2 y x
  have hinvol : ∀ w : Σ j, I j, Function.Involutive (reflectionHom C w) := fun w y => by
    have h : (C w.1).simpleReflectionEquiv w.2 ((C w.1).simpleReflectionEquiv w.2 (y w.1)) =
        y w.1 :=
      LinearEquiv.congr_fun
        (mul_eq_one_iff_eq_inv.2 ((C w.1).simpleReflectionEquiv_inv w.2).symm) (y w.1)
    show Function.update (Function.update y w.1 _) w.1
      ((C w.1).simpleReflectionEquiv w.2 (Function.update y w.1 _ w.1)) = y
    rw [Function.update_idem, Function.update_self, h, Function.update_eq_self]
  refine ⟨AddMonoidAlgebra.ofCoeff (g.equivMapDomain (Equiv.piCurry _)), fun w => ?_, fun y => ?_⟩
  · rw [AddMonoidAlgebra.mapDomainRingHom_apply]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun y => ?_)
    rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
    conv_lhs => rw [← hinvol w y]
    rw [Finsupp.mapDomain_apply (hinvol w).injective]
    exact hcoeff w y
  · rw [hg, lift_torusWeight_eq_sum, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (fun (μ : ∀ j, I j → ℤ) (p : Σ j, I j) => μ p.1 p.2) ∘ Equiv.piCurry _ = id from rfl,
      Finsupp.mapDomain_id]
    exact Finsupp.sum_congr fun μ _ => by rw [coe_weightExp_eq_weightCharacter]

end LieStrata.IsFactorFrame

namespace Verlinde

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C C' : ∀ j, CartanDatum (I j)} {m : J → ℕ}

/-- An isomorphism of Verlinde rings of multiples which agrees with the classes keeps all values. -/
theorem ringEquiv_apply_of_isMultiple (h : ∀ j, (C j).IsMultiple (C' j) (m j)) {k : J → ℕ}
    {Ψ : productRing C k ≃+* productRing C' k}
    (hΨ : ∀ (x : ∀ j, {x // x ∈ levelWeights (C j) (k j)})
      (x' : ∀ j, {x // x ∈ levelWeights (C' j) (k j)}),
      (∀ j, (x' j).1 = (x j).1) → Ψ (levelClass C k x) = levelClass C' k x')
    (g : productRing C k) (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)})
    (σ' : ∀ j, {σ // σ ∈ levelWeights (C' j) (k j)}) (hσ : ∀ j, (σ' j).1 = (σ j).1) :
    (Ψ g).1 σ' = g.1 σ := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subring.closure_induction with
  | mem f hf =>
    obtain ⟨x, hx, rfl⟩ := hf
    have h' := congrArg (fun u => u.1 σ') (hΨ (fun j => ⟨x j, hx j⟩)
      (fun j => ⟨x j, (h j).levelWeights_eq _ ▸ hx j⟩) fun _ => rfl)
    refine h'.trans ?_
    exact Finset.prod_congr rfl fun j _ => (h j).simpleClass_eq (k j) (x j) (σ j) (σ' j) (hσ j)
  | zero => exact congrFun (congrArg Subtype.val (map_zero Ψ)) σ'
  | one => exact congrFun (congrArg Subtype.val (map_one Ψ)) σ'
  | add a b ha hb iha ihb =>
    refine (congrFun (congrArg Subtype.val (map_add Ψ ⟨a, ha⟩ ⟨b, hb⟩)) σ').trans ?_
    exact congrArg₂ (· + ·) iha ihb
  | neg a ha iha =>
    refine (congrFun (congrArg Subtype.val (map_neg Ψ ⟨a, ha⟩)) σ').trans ?_
    exact congrArg (- ·) iha
  | mul a b ha hb iha ihb =>
    refine (congrFun (congrArg Subtype.val (map_mul Ψ ⟨a, ha⟩ ⟨b, hb⟩)) σ').trans ?_
    exact congrArg₂ (· * ·) iha ihb

/-- The values of the Verlinde ring at a weight are those of the characters at a point of the
torus. -/
theorem productEval_eq_lift_torusWeight {k : J → ℕ} {y : (Σ j, I j) → ℝ} {σ : ∀ j, I j → ℤ}
    (hy : ∀ μ : ∀ j, I j → ℤ, (weightExp (fun p : Σ j, I j => μ p.1 p.2) y : ℂ) =
      ∏ j, torusCharacter (C j) (k j) (μ j) (σ j)) :
    productEval C k (fun j => σ j + (C j).rho) = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) :=
  congrArg (AddMonoidAlgebra.lift ℤ ℂ _) <| MonoidHom.ext fun μ => by
    refine Eq.trans ?_ (hy μ.toAdd).symm
    exact Finset.prod_congr rfl fun j _ => (torusCharacter_eq_character _ _ _).symm

end Verlinde

namespace FurtherProofs.PushForward

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {J : Type} [Fintype J] [DecidableEq J] {I : J → Type}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {k : J → ℕ}

/-- The additive theorem with values for normalised symmetrizers. -/
theorem exists_addEquiv_of_isSimple (h : IsAdaptedDecomposition G φ H b C e)
    (hC : ∀ j, (C j).IsSimple)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    {r : ℝ} {p : P} {π : G →* unitary (K →L[ℂ] K)} {s : lieSubmodule G → P}
    (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r))
    (S : SpinOrientation G (finrank ℂ L)) :
    ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree (finrank ℂ L),
      ∀ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ), Continuous V →
        ∀ w, IsPushforwardOfSplitClass τ S V w → ∀ σ t,
          IsLevelPoint φ H C e k (fun j => (σ j).1) t → (Φ.symm w).1 σ = (V t).trace := by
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
  obtain ⟨ℓ, hℓ, hk⟩ := hF.exists_monodromies hpt hlev
  obtain ⟨Λ, hΛ, hΛ₀⟩ := hF.toIsCompactFrame.exists_cartanField τ
  obtain ⟨m₀, hm₀, hm₀pos⟩ := exists_finrank_eq_card_support_add H b
  have hcard : ∑ j, Fintype.card (I j) = b.support.card := by
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_coe]
  have hd : ∑ j, Fintype.card (I j) ≤ finrank ℂ L := by omega
  have hde : Even (finrank ℂ L + ∑ j, Fintype.card (I j)) :=
    ⟨b.support.card + m₀, by omega⟩
  have hlt : 0 < ∑ j, Fintype.card (I j) →
      ∑ j, Fintype.card (I j) < finrank ℂ L := fun hp => by
    have := hm₀pos (Finset.card_pos.1 (hcard ▸ hp))
    omega
  obtain ⟨P', _, _, τ', Fm, hb, sg, ec, q, Θ, hnf, hcoord, hΘ⟩ :=
    hF.exists_thetaData hΛ hΛ₀ hℓ hk hC hpos hd hde hlt
  have ha : ∀ y, toMatrix G (hF.toIsCompactFrame.torusElement y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) :=
    fun y => (hF.toIsCompactFrame.toMatrix_torusElement y).trans (hpt y)
  have hne : ∀ j, shiftedLevelInt C k j ≠ 0 := fun j => (hpos j).ne'
  obtain ⟨hsame, hother⟩ := hlev.monodromy_eq ha hℓ
  have hind := linearIndependent_levelTranslations hC hne hsame hother
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨δ, hδ, hvalue⟩ := LowDimensionalTopology.FHT.exists_restrictClass_pushforwardFromOne hF hb hΛ hΛ₀
    hℓ hk hind hC hnf hd hde hs hr hπc hinj (fun _ hχ => monoidHom_circle_eq_one hχ) S
  have hsign := hF.actsWithSigns_alcoveClass hb hΛ hΛ₀ hnf hde
  obtain ⟨m', hm'⟩ := hde.two_dvd
  have hres : Function.Injective (hF.restrictClass τ (finrank ℂ L)) :=
    hF.injective_restrictClass hb hC hcoord Θ hΘ hsign hsame hother fun g hg =>
      IsFactorFrame.IsAlcoveNormalForm.mem_translationRelations_of_pushTop hF hb hΛ hΛ₀ hℓ hk
        hind hnf (d := finrank ℂ L) (m' := m') (by rwa [Fintype.card_sigma])
        (by rw [Fintype.card_sigma, hm']) g hg
  obtain ⟨Φ, -, hΦ⟩ := Verlinde.exists_addEquiv_of_quotient hC Θ hδ
  refine ⟨Φ, fun m V hV w hw σ t ht => ?_⟩
  obtain ⟨f, hf, htr⟩ := hF.exists_isInvariant_trace_eq hV
  have hw' : w = δ • Θ (Submodule.Quotient.mk (rhoShift C f)) := by
    refine hres ((hvalue m V f hV hf htr w hw).trans ?_)
    refine Eq.trans ?_ (((congrArg (δ • ·) (hF.restrictClass_eq_antisymmetrization hb
      (ec ∅ (finrank ℂ L)) hsign hcoord hΘ (rhoShift C f))).symm.trans
        (map_zsmul (hF.restrictClass τ (finrank ℂ L)) δ _).symm))
    exact (congrArg ((hF.toIsCompactFrame.torusTwisting τ).pushTop _ (finrank ℂ L))
      ((congrArg (hF.alcoveClass hb (finrank ℂ L)) (map_zsmul (ec ∅ (finrank ℂ L)) δ _)).trans
        (map_zsmul _ δ _))).trans (map_zsmul _ δ _)
  let g : Verlinde.productRing C k := ⟨fun σ => productEval C k (fun j => (σ j).1 + (C j).rho) f,
    (mem_range_valueMap_iff hC _).1 ⟨rhoShift C f, funext (valueMap_shift hC hf)⟩⟩
  have hg : Φ.symm w = g := by
    rw [AddEquiv.symm_apply_eq, hw', hΦ f hf g fun _ => rfl]
  rw [hg]
  obtain ⟨y, hy, hval⟩ := ht
  rw [toMatrix_injective (hy.trans (ha y).symm), htr,
    ← Verlinde.productEval_eq_lift_torusWeight hval]

/-- **The additive theorem of Freed, Hopkins and Teleman with values**, for a twisting with a
section of frames near the unit: the push-forward of a representation from the unit has the values
of its character. -/
theorem exists_addEquiv_of_isFrameSection (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    {r : ℝ} {p : P} {π : G →* unitary (K →L[ℂ] K)} {s : lieSubmodule G → P}
    (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r))
    (S : SpinOrientation G (finrank ℂ L)) :
    ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree (finrank ℂ L),
      ∀ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ), Continuous V →
        ∀ w, IsPushforwardOfSplitClass τ S V w → ∀ σ t,
          IsLevelPoint φ H C e k (fun j => (σ j).1) t → (Φ.symm w).1 σ = (V t).trace := by
  obtain ⟨C', m, hm, hC, h'⟩ := h.exists_isMultiple
  have hτ' : HasLevel φ H C' e τ (fun j => (k j : ℤ) + (C' j).dualCoxeterNumber) := by
    rw [hasLevel_iff_of_isMultiple hm]
    simpa only [(hm _).dualCoxeterNumber_eq] using hτ
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_of_isSimple h' hC hG hτ' hs hr hπc hinj S
  obtain ⟨Ψ, hΨ⟩ := Verlinde.exists_ringEquiv_of_isMultiple hm k
  refine ⟨Ψ.toAddEquiv.trans Φ, fun m' V hV w hw σ t ⟨y, hy, hval⟩ => ?_⟩
  have hσ' : ∀ j, (σ j).1 ∈ Verlinde.levelWeights (C' j) (k j) := fun j => by
    rw [(hm j).levelWeights_eq]
    exact (σ j).2
  rw [← hΦ m' V hV w hw (fun j => ⟨(σ j).1, hσ' j⟩) t ⟨y, hy, fun μ => (hval μ).trans <|
    Finset.prod_congr rfl fun j _ => ((hm j).torusCharacter_eq _ _ _).symm⟩,
    ← Verlinde.ringEquiv_apply_of_isMultiple hm hΨ _ σ (fun j => ⟨(σ j).1, hσ' j⟩) fun _ => rfl]
  exact congrFun (congrArg Subtype.val (Ψ.apply_symm_apply (Φ.symm w))) _

end FurtherProofs.PushForward

end

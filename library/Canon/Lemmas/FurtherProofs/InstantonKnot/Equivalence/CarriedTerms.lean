/-
Perturbations which are carried along equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff

/-!
# Perturbations which are carried along equivalences

Let two four-manifolds with bundles of quaternion algebras be equivalent, by a diffeomorphism which
is an isometry off a compact set.  A perturbation which lies in a closed set off this compact set is
carried to the other manifold.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.IsWithin P C`: the perturbation lies in the set `C`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carryTerm`: **the perturbation which
  is carried to the other manifold**.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carryTerm_carry`: its values are the
  given ones.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {C : Set M}

/-- **A cut-off on both manifolds** which is one on a closed set off the compact set `K`. -/
theorem MetricFrame.IsIdentification.exists_isSharedCutoff_of_isCompact [T2Space N]
    [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    (h : T'.IsIdentification T (j.restr Kᶜ)) (hj : j.source = univ) (hj' : j.target = univ)
    (hKc : IsCompact K) (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C) :
    ∃ δ χ χ', T'.IsSharedCutoff T (j.restr Kᶜ) δ χ χ' ∧ ∀ x ∈ C, χ' =ᶠ[𝓝 x] 1 := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I'
  let e : N ≃ₜ M := j.toHomeomorphOfSourceEqUnivTargetEqUniv hj hj'
  have he (y : M) : j (j.symm y) = y := e.apply_symm_apply y
  have hC' : IsClosed (j ⁻¹' C) := hC.preimage e.continuous
  obtain ⟨L, hL, hKL, hLC⟩ := exists_compact_between hKc hC'.isOpen_compl hK
  obtain ⟨θ, h1, h0, hθ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I' (n := ⊤)
    hKc.isClosed hKL
  have hθc : HasCompactSupport θ := HasCompactSupport.intro hL h0
  obtain ⟨D, hD⟩ :=
    (MetricBundle.isBoundedCutoff_of_hasCompactSupport T' θ.contMDiff hθc).exists_bound
  have hs : (j.restr Kᶜ).source = Kᶜ := by
    rw [j.restr_source, hj, univ_inter, hKc.isClosed.isOpen_compl.interior_eq]
  have hd (x : N) (i : Fin n) : frameDeriv T'.frame i (fun x => 1 - θ x) x =
      -frameDeriv T'.frame i θ x := by
    have h2 := (hasMFDerivAt_const (I := I') (I' := 𝓘(ℝ)) (1 : ℝ) x).sub
      (θ.contMDiff.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
    exact (congrArg (fun L : TangentSpace I' x →L[ℝ] ℝ => L (T'.frame i x)) h2.mfderiv).trans
      (zero_sub _)
  have ht : tsupport (fun x => 1 - θ x) ⊆ Kᶜ := fun x hx hxK => by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hxK)] with z hz
    rw [hz, sub_self, Pi.zero_apply]
  obtain ⟨χ', hχ'⟩ := h.exists_isSharedCutoff_of_isClosed
    (χ := fun x => 1 - θ x) (δ := √n * |D|) (contMDiff_const.sub θ.contMDiff) (ht.trans hs.ge)
    (e.isClosedMap _ (isClosed_tsupport _))
    (fun x => abs_le.2 ⟨by linarith [(hθ x).2], by linarith [(hθ x).1]⟩) (by positivity) fun x => by
      rw [mul_pow, Real.sq_sqrt n.cast_nonneg, sq_abs]
      refine (Finset.sum_le_card_nsmul _ _ (D ^ 2) fun i _ => ?_).trans_eq (by simp)
      rw [hd, neg_sq]
      exact sq_le_sq.2 (((hD x).2 i).trans (le_abs_self D))
  refine ⟨_, _, χ', hχ', fun y hy => ?_⟩
  have hy' : j.symm y ∉ L := fun hL => hLC hL ((congrArg (· ∈ C) (he y)).mpr hy)
  have h2 : ∀ᶠ z in 𝓝 y, j.symm z ∉ L :=
    e.symm.continuous.continuousAt.eventually (hL.isClosed.isOpen_compl.mem_nhds hy')
  filter_upwards [h2] with z hz
  have hz' : j.symm z ∈ (j.restr Kᶜ).source := hs.ge fun hK => hz (interior_subset (hKL hK))
  rw [← he z]
  refine (hχ'.apply_eq _ hz').trans ?_
  rw [h0 _ hz, sub_zero, Pi.one_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The perturbation vanishes off the set `C`, and in this set it only depends on the connection
there. -/
structure Perturbation.IsWithin (P : Perturbation F) (C : Set M) : Prop where
  support_subset : P.support ⊆ C
  eqOn {f g : M → ℝ≥0∞} : EqOn f g C → EqOn (P.majorant.toFun f) (P.majorant.toFun g) C

/-- Connections which agree on `C` have the same perturbation. -/
theorem Perturbation.IsWithin.toFun_eq {P : Perturbation F} (hP : P.IsWithin C)
    {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B) (hAB : EqOn A B C) :
    P.toFun A = P.toFun B := by
  funext x
  by_cases hx : x ∈ C
  · have h0 {a : M → FormSpace} (ha : ∀ y ∈ C, a y = 0) :
        P.majorant.toFun (fun y => ‖a y‖ₑ) x = 0 := by
      rw [hP.eqOn (g := fun _ => 0) (fun y hy => by rw [ha y hy, enorm_zero]) hx]
      simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
    have h1 := P.enorm_sub_le x hA (hB.sub hA)
    have h2 := P.enorm_deriv_le x hA (hB.sub hA)
    have h3 : ∀ y ∈ C, (B - A) y = 0 := fun y hy => by rw [Pi.sub_apply, hAB hy, sub_self]
    rw [h0 h3, nonpos_iff_eq_zero, enorm_eq_zero] at h2
    rw [h0 h3, zero_pow two_ne_zero, nonpos_iff_eq_zero, enorm_eq_zero, add_sub_cancel, h2,
      sub_zero, sub_eq_zero] at h1
    exact h1.symm
  · rw [P.eq_zero fun h => hx (hP.support_subset h), P.eq_zero fun h => hx (hP.support_subset h)]

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'} [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]

/-- **Perturbations are carried along equivalences.** -/
theorem QuaternionBundle.IsEquivalence.exists_perturbation (h : F'.IsEquivalence F j U K)
    (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C) {P : Perturbation F} (hP : P.IsWithin C) :
    ∃ P' : Perturbation F', P'.support = j ⁻¹' P.support ∧
      (∀ f, P'.majorant.toFun f =
        (j ⁻¹' C).indicator fun x => P.majorant.toFun (C.indicator (f ∘ j.symm)) (j x)) ∧
      ∀ A, F.IsConnection A → ∀ x, P'.toFun (h.carry A) x = P.toFun A (j x) := by
  obtain ⟨δ, χ, χ', hχ, h1⟩ :=
    h.isIdentification.toIsIdentification.exists_isSharedCutoff_of_isCompact h.source_eq h.target_eq
      h.isCompact hC hK
  obtain ⟨P', -, h3, h4⟩ := hχ.symm.exists_perturbation h1 h.isIdentification.symm
    (fun f g => hP.eqOn) hC hP.support_subset
  have hs : (j.restr Kᶜ).source = Kᶜ := by
    rw [j.restr_source, h.source_eq, univ_inter, h.isCompact.isClosed.isOpen_compl.interior_eq]
  have hi : (j.restr Kᶜ).symm '' C = j ⁻¹' C := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun x hx => ?_
    · exact (congrArg (· ∈ C) (h.apply_symm_apply y)).mpr hy
    · exact ⟨j x, hx, h.symm_apply_apply x⟩
  have h5 (A : N → FormSpace) (x : N) : P'.toFun A x =
      Kᶜ.indicator (fun x => P.toFun (fun y => χ' y • A (j.symm y)) (j x)) x := by
    rw [h4, show (j.restr Kᶜ).symm.target = Kᶜ from hs]
    rfl
  refine ⟨{ P' with
    support := j ⁻¹' P.support
    eq_zero := fun {A x} hx => ?_ }, rfl, fun f => ?_, fun A hA x => ?_⟩
  · rw [h5]
    exact indicator_apply_eq_zero.2 fun _ => P.eq_zero hx
  · refine (h3 f).trans ?_
    rw [hi]
    rfl
  · refine (h5 _ x).trans ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (not_not.2 hx), P.eq_zero fun h => hK x hx (hP.support_subset h)]
    · rw [indicator_of_mem hx]
      refine congrFun (hP.toFun_eq ?_ hA fun y hy => ?_) (j x)
      · refine ⟨hχ.symm.isSmooth_smul_comp h.isIdentification.symm.forms
          (h.isConnection_carry.2 hA).1, fun y i => ?_⟩
        show (χ' y • h.carry A (j.symm y) i).re = 0
        rw [Quaternion.re_smul, (h.isConnection_carry.2 hA).2, smul_zero]
      · have hy' : j.symm y ∉ K := fun hy' => hK _ hy'
          ((congrArg (· ∈ C) (h.apply_symm_apply y)).mpr hy)
        beta_reduce
        rw [(h1 y hy).eq_of_nhds, Pi.one_apply, one_smul, h.carry_eq hy', h.apply_symm_apply]


namespace QuaternionBundle.IsEquivalence

variable (h : F'.IsEquivalence F j U K) (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
  {P : Perturbation F} (hP : P.IsWithin C)

/-- The perturbation which is carried to the other manifold. -/
def carryTerm : Perturbation F' := (h.exists_perturbation hC hK hP).choose

/-- The support of the perturbation which is carried. -/
theorem support_carryTerm : (h.carryTerm hC hK hP).support = j ⁻¹' P.support :=
  (h.exists_perturbation hC hK hP).choose_spec.1

/-- The majorant of the perturbation which is carried. -/
theorem majorant_carryTerm (f : N → ℝ≥0∞) : (h.carryTerm hC hK hP).majorant.toFun f =
    (j ⁻¹' C).indicator fun x => P.majorant.toFun (C.indicator (f ∘ j.symm)) (j x) :=
  (h.exists_perturbation hC hK hP).choose_spec.2.1 f

/-- The values of the perturbation which is carried are the given ones. -/
theorem carryTerm_carry {A : M → FormSpace} (hA : F.IsConnection A) (x : N) :
    (h.carryTerm hC hK hP).toFun (h.carry A) x = P.toFun A (j x) :=
  (h.exists_perturbation hC hK hP).choose_spec.2.2 A hA x

/-- Perturbations which only depend on a compact set keep this property. -/
theorem hasCompactDomain_carryTerm (hd : P.HasCompactDomain) :
    (h.carryTerm hC hK hP).HasCompactDomain := by
  obtain ⟨L, hL, h1⟩ := hd
  refine ⟨j ⁻¹' L, (h.diffeomorph.toHomeomorph.isCompact_preimage).2 hL, fun f g hfg => ?_⟩
  rw [majorant_carryTerm, majorant_carryTerm, h1 _ (C.indicator (g ∘ j.symm)) fun y hy => ?_]
  refine indicator_eq_indicator Iff.rfl ?_
  exact hfg ((congrArg (· ∈ L) (h.apply_symm_apply y)).mpr hy)

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot

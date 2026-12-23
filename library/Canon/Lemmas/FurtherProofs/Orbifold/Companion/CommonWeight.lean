/-
One weight on the ends which makes countably many data regular on related bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegularFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Weight

/-!
# One weight for countably many data

Let countably many metrics and perturbations on a four-dimensional orbifold with ends be those of
the slices after a common time.  Then there is one weight on the ends whose small multiples make all
of them regular, also on all bundles which are the same near a closed set.

## Main results

* `FurtherProofs.Orbifold.PerturbationSpace.IsDetecting.exists_isWeight`: perturbations which
  detect the cokernels are weights.
* `FurtherProofs.Orbifold.Family.exists_isWeight_isRegularBelow`: one weight for countably many
  data.
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Series of one-forms on a slice as one-forms on the cylinder. -/
private theorem tsum_smul_liftForm (c : ℕ → ℝ) (f : ℕ → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ∑' i, c i • liftForm (f i) = liftForm (∑' i, c i • f i) := by
  let L : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗᵢ[ℝ] FormSpace :=
    { toFun := liftForm
      map_add' := fun _ _ => PiLp.ext fun i => Fin.cases (add_zero 0).symm (fun _ => rfl) i
      map_smul' := fun r _ => PiLp.ext fun i => Fin.cases (smul_zero r).symm (fun _ => rfl) i
      norm_map' := InstantonKnot.norm_liftForm }
  exact (tsum_congr fun i => (L.map_smul (c i) (f i)).symm).trans
    (L.isometry.isClosedEmbedding.map_tsum (g := L) _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends N ε} {R R' : ℝ}

/-- **Perturbations which detect the cokernels** are weights on the ends. -/
theorem PerturbationSpace.IsDetecting.exists_isWeight {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : PerturbationSpace F X} {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)}
    (hD : D.IsDetecting W 𝓣 R') (hR : 0 < R) (hR' : R ≤ R') (w : X) :
    ∃ τ, W.IsWeight τ (D.perturbation w) R (max R' 0 + 2) ∧
      ∀ k {u c} (h : (N k).bundle.IsTurn (N k).bundle u c), (∀ S ∈ 𝓣 k, h.Keeps S.toFun) →
        ∀ t, h.Keeps (τ k t) := by
  choose S φ B h1 h2 h3 h4 using hD.exists_isWeightedTerm
  have hRD {x : M} (hx : x ∈ D.domain) : R ≤ W.time x := hR'.trans (hD.lt_time hx).le
  refine ⟨fun k t a y => ∑' i, (D.coordinate i w * φ k i t) • (S k i).toFun a y,
    ⟨fun {A} hA k t ht y => ?_, hR, fun {x} hx => ⟨hRD hx, hD.time_le hx⟩,
      D.isWithin_perturbation (fun x hx => hRD hx) w,
        D.isLocalOver_perturbation hD.isLocalOver w, D.hasCompactDomain_perturbation⟩,
          fun k u c h hS t => h.keeps_tsum _ fun i =>
            (h3 k i).imp (fun h => by rw [h, Pi.zero_apply, mul_zero]) (hS _)⟩
  rw [D.perturbation_toFun, ← tsum_smul_liftForm]
  exact tsum_congr fun i => (congrArg _ (h4 k i A hA t ht y)).trans (smul_smul _ _ _)

/-- Families whose terms are those of the slices after the time `R` only change before the next unit
of time. -/
private theorem Family.exists_core_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} (hR : 0 ≤ R) (hm : ∀ l x, R < W.time x → (P.metric l).toFun x = 1)
    (hf : ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
    (hP : ∀ l k, (W.toEnd k).IsSliceTermAfter (P.term l) R) :
    ∃ P' : Family F Λ, P'.fixedTerm = P.fixedTerm ∧ (∀ x ∈ P'.core, W.time x ≤ R + 1) ∧
      (∀ l, P'.metric l = P.metric l ∧ ∀ A, F.IsConnection A → P'.term l A = P.term l A) ∧
        (P.IsCylindrical W → P'.IsCylindrical W) ∧ ∀ S, P.IsWithin S → P'.IsWithin S := by
  have hχ : IsSmoothFunction I fun x => stepCutoff R (W.time x) :=
    (contDiff_stepCutoff R).comp_contMDiff W.isEndSystem.contMDiff
  have hχ0 : tsupport (fun x => stepCutoff R (W.time x)) ⊆ {x | W.time x ≤ R + 1} :=
    closure_minimal (fun x hx => not_lt.1 fun h => hx (stepCutoff_eq_zero h.le))
      (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const)
  choose C hC _ hCs hCc hCl using fun m => (P.localTerm m).exists_cut hχ
    ((W.isEndSystem.isCompact_le (R + 1)).of_isClosed_subset (isClosed_tsupport _) hχ0)
  refine ⟨{ P with
    core := P.core ∩ {x | W.time x ≤ R + 1}
    isCompact_core := P.isCompact_core.inter_right
      (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const)
    metric_eq_one := fun l x hx => (not_and_or.1 hx).elim (P.metric_eq_one l) fun h =>
      hm l x ((lt_add_one R).trans (not_le.1 h))
    localTerm := C
    hasCompactDomain := hCc
    support_subset := fun m x hx =>
      ⟨P.support_subset m ((hCs m).subset hx).1, hχ0 ((hCs m).subset hx).2⟩ }, rfl,
    fun x hx => hx.2, fun l => ⟨rfl, fun A hA => funext fun x => ?_⟩, fun h =>
      ⟨h.isStraight, h.isAdapted, h.exists_isLocalOver.imp fun r h =>
        ⟨h.1, fun m f g x hfg => hCl m (h.2 m f g x hfg)⟩⟩,
    fun S h => ⟨h.fixedTerm, fun m => ⟨fun x hx =>
      (h.localTerm m).support_subset ((hCs m).subset hx).1, fun hfg x hx =>
        hCl m ((h.localTerm m).eqOn hfg hx)⟩⟩⟩
  have h1 : ∑ m, P.coefficient m l • (C m).toFun A x =
      stepCutoff R (W.time x) • ∑ m, P.coefficient m l • (P.localTerm m).toFun A x := by
    simp only [hC, Finset.smul_sum, smul_comm (stepCutoff R (W.time x))]
  refine congrArg (P.fixedTerm.toFun A x + ·) (h1.trans ?_)
  rcases le_or_gt (W.time x) R with hx | hx
  · rw [stepCutoff_eq_one hx, one_smul]
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hx)
    have h2 := hx.trans_eq (W.isEndSystem.apply_map k p hp)
    have h3 : _ = (0 : FormSpace) :=
      add_eq_left.1 ((hP l k A hA p.1 p.2 h2).trans (hf k A hA p.1 p.2 h2).symm)
    exact (congrArg _ h3).trans ((smul_zero _).trans h3.symm)

variable [T2Space M] [SigmaCompactSpace M] [Finite κ] [J.Boundaryless] {C : Set M}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **One weight makes countably many data regular** on all bundles which are the same near `C`, if
it is multiplied with `1`, `1 / 2`, `1 / 3` and so on.  After the time `R₁` the terms of the data
are those of the slices. -/
theorem Family.exists_isWeight_isRegularBelow (hG : ∀ k, (N k).IsUniformGroup (G k))
    (hN : ∀ k, (N k).IsMorse)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).IsSymmetryGroup (G k) ∧
      (N k).IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U) {Q : Perturbation F}
    (hR : 0 < R) {ι : Type*} [Countable ι] {P : ι → Family F Unit}
    (hP : ∀ i, (P i).IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G))) {R₁ : ℝ}
    (hP₁ : ∀ i k, (W.toEnd k).IsSliceTermAfter ((P i).term ()) R₁)
    (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C) (hPC : ∀ i, (P i).IsWithin C) :
    ∃ τ q R', W.IsWeight τ q R R' ∧ (∀ k, ∀ u ∈ G k, ∀ c,
      ∀ h : (N k).bundle.IsTurn (N k).bundle u c, ∀ t, h.Keeps (τ k t)) ∧ ∀ i (n : ℕ),
        ∃ P' : Family F Unit, P'.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)) ∧
          P'.metric () = (P i).metric () ∧ (∀ A, F.IsConnection A →
            P'.term () A = (P i).term () A + (n + 1 : ℝ)⁻¹ • q.toFun A) ∧
              P'.IsRegularBelow W C univ 0 := by
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, ∀ i k, (W.toEnd k).IsSliceTermAfter (P i).fixedTerm.toFun R₂ := by
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · exact ⟨0, isEmptyElim⟩
    · obtain ⟨R₂, h⟩ := (hP i).isAdapted
      exact ⟨R₂, fun j => (hP j).fixedTerm_eq.trans (hP i).fixedTerm_eq.symm ▸ h⟩
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r, R ≤ r ∧ R₁ ≤ r ∧ R₂ ≤ r :=
    ⟨max R (max R₁ R₂), by simp, by simp, by simp⟩
  have hr0 := hR.le.trans hr
  choose P₁ h1 h2 h3 h4 h5 using fun i => (P i).exists_core_le (W := W) hr0 (fun _ x hx => by
    obtain ⟨_, _, -, h1, h2, _, _, _, _, _, h3, -⟩ := ((hP i).mem ()).1
    exact h3.eq_one ((h1.trans_le (h2.trans hr)).trans hx))
      (fun k A hA t y ht => hR₂ i k A hA t y (hr2.trans_lt ht))
        fun _ k A hA t y ht => hP₁ i k A hA t y (hr1.trans_lt ht)
  have h6 (i) : (P₁ i).IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)) := by
    refine ⟨⟨h4 i (hP i).toIsCylindrical, (h1 i).trans (hP i).fixedTerm_eq, fun l x hx =>
      (h3 i l).1 ▸ (hP i).eventually_eq_one l hx⟩, fun l => ?_⟩
    rw [(h3 i l).1]
    refine ⟨QuaternionBundle.Ends.mem_slicedData_congr ((hP i).mem l).1 (h3 i l).2,
      fun U hU b h A hA x => ?_⟩
    show (P₁ i).term l _ x = InstantonKnot.formMap 1 _ ((P₁ i).term l A x)
    rw [(h3 i l).2 _ hA, (h3 i l).2 _ (h.isConnection_carry.2 hA)]
    exact ((hP i).mem l).2 U hU b h A hA x
  obtain ⟨𝓣, D, b, hb, w, -, hk𝓣, hD, -, -, -, h⟩ := Family.exists_withTerms_isRegularBelow hG
    hN hM h6 hC hWC (R' := r + 1) (by linarith) (by linarith) h2
      (fun i k A hA t y ht => (h1 i) ▸ hR₂ i k A hA t y (by linarith)) (O := univ) (V := ∅)
      isOpen_univ (by simp) isOpen_empty (by simp) (k := 0) zero_le_one
      fun i => ⟨hC, hWC, h5 i C (hPC i), fun _ _ z hz => hz.2.2.elim⟩
  obtain ⟨τ, hτ, hτ'⟩ := hD.exists_isWeight hR (by linarith) (b () () • w ())
  refine ⟨τ, _, _, hτ, fun k u hu c h t => hτ' k h (fun S hS => hk𝓣 k S (.inr hS) u hu c h) t,
    fun i n => ⟨_, (h i n).1, (h3 i ()).1, fun A hA => ?_, by simpa using (h i n).2⟩⟩
  refine ((P₁ i).addTerms_term _ _ _ _ () A).trans (congrArg₂ (· + ·) ((h3 i ()).2 A hA)
    ((Fintype.sum_unique _).trans ?_))
  rw [D.perturbation_smul]
  exact (congrArg _ (D.perturbation_smul _ _ A)).trans (smul_comm _ _ _)

end FurtherProofs.Orbifold

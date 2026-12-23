/-
Families of equations which are carried along equivalences of bundles over orbifolds, if they live
where the equivalence is an isometry.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Copies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.LivingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul

/-!
# Families of equations under equivalences over orbifolds

Let two four-orbifolds with bundles of quaternion algebras be equivalent, by a homeomorphism which
is an isometry off a compact set.  A family of metrics and perturbations on the one orbifold, whose
values do not depend on the connection in this set, is copied to the other orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_isCopyAt`: **the copy**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology Matrix
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {N : Type*} [TopologicalSpace N] [T2Space N] [OrbifoldSpace I' N]
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

section Metrics

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {T' : MetricFrame I' N n}
  {F' : QuaternionBundle T'}

/-- The matrices of a smooth family of metrics which are those of the frames near the set where an
equivalence is no isometry. -/
private theorem exists_isSmoothFamily_comp (h : F'.IsEquivalence F j U K) {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (h1 : ∀ x ∈ K, ∀ᶠ y in 𝓝 (j x), ∀ l, (G l).toFun y = 1) :
    ∃ G' : Λ → T'.Stretch, MetricFrame.IsSmoothFamily G' ∧
      ∀ l x, (G' l).toFun x = (G l).toFun (j x) := by
  have hs : (j.restr Kᶜ).source = Kᶜ := by
    rw [j.restr_source, h.source_eq, univ_inter, h.isCompact.isClosed.isOpen_compl.interior_eq]
  have key (k : T'.cover.Index) (i m : Fin n) : ContMDiffOn (𝓘(ℝ, Λ).prod I') 𝓘(ℝ, ℝ) ∞
      (fun z : Λ × Cover I' N => (T'.cover.turn k z.2 * (G z.1).toFun (j (proj z.2)) *
        (T'.cover.turn k z.2)ᵀ) i m) (univ ×ˢ T'.cover.source k) :=
    fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    by_cases hy : proj z.2 ∈ K
    · have h2 : Tendsto (fun w : Λ × Cover I' N => j (proj w.2)) (𝓝 z) (𝓝 (j (proj z.2))) :=
        (h.continuous.comp (continuous_proj.comp continuous_snd)).continuousAt
      refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i m)).congr_of_eventuallyEq ?_
      filter_upwards [h2.eventually (h1 _ hy)] with w hw
      rw [hw, mul_one, (Matrix.mem_orthogonalGroup_iff _ _).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.cover.turn_mem k w.2)).1]
    · exact MetricFrame.IsIdentification.contMDiffAt_turned
        (MetricFrame.IsIdentification.symm h.isIdentification.toIsIdentification) hG (l := z.1)
          (hs.ge hy) hz.2 i m
  exact ⟨fun l => ⟨fun x => (G l).toFun (j x), fun x => (G l).det_pos _, fun k i m =>
    (key k i m).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy =>
      ⟨mem_univ l, hy⟩⟩, key, fun _ _ => rfl⟩

end Metrics

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Combinations of the terms of a family. -/
private theorem Family.exists_combination (P : Family F Λ) (b : P.Index → ℝ) :
    ∃ R : Perturbation F, R.HasCompactDomain ∧ R.support ⊆ P.core ∧
      (∀ π : M → ℝ, (∀ m, (P.localTerm m).IsLocalOver π) → R.IsLocalOver π) ∧
        ∀ A x, R.toFun A x = ∑ m, b m • (P.localTerm m).toFun A x := by
  suffices h : ∀ s : Finset P.Index, ∃ R : Perturbation F, R.HasCompactDomain ∧
      R.support ⊆ P.core ∧ (∀ π : M → ℝ, (∀ m, (P.localTerm m).IsLocalOver π) → R.IsLocalOver π) ∧
        ∀ A x, R.toFun A x = ∑ m ∈ s, b m • (P.localTerm m).toFun A x from h _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, Perturbation.hasCompactDomain_zero, empty_subset _,
      fun _ _ => Perturbation.isLocalOver_zero, fun _ _ => rfl⟩
  | cons m s hm ih =>
    obtain ⟨R, h1, h2, h3, h4⟩ := ih
    refine ⟨b m • P.localTerm m + R, ((P.hasCompactDomain m).smul _).add h1,
      union_subset (P.support_subset m) h2, fun π hπ f g x hfg => congrArg₂ (· + ·)
        (congrArg (_ * ·) (hπ m f g x hfg)) (h3 π hπ f g x hfg), fun A x => ?_⟩
    rw [Finset.sum_cons, ← h4]
    rfl

/-- The terms of a family as combinations of terms which live on the set where their sums do. -/
private theorem Family.exists_livesOn {P : Family F Λ} {C : Set M}
    (hQ : F.LivesOn C P.fixedTerm.toFun) (hPC : ∀ l, F.LivesOn C (P.term l)) :
    ∃ (d : ℕ) (Q : Fin d → Perturbation F) (a : Fin d → Λ → ℝ), (∀ i, (Q i).HasCompactDomain ∧
      (Q i).support ⊆ P.core ∧ F.LivesOn C (Q i).toFun ∧ ContDiff ℝ ∞ (a i) ∧
        ∀ π : M → ℝ, (∀ m, (P.localTerm m).IsLocalOver π) → (Q i).IsLocalOver π) ∧
      ∀ l A x, P.term l A x = P.fixedTerm.toFun A x + ∑ i, a i l • (Q i).toFun A x := by
  let V : Submodule ℝ (P.Index → ℝ) :=
    { carrier := {b | F.LivesOn C fun A x => ∑ m, b m • (P.localTerm m).toFun A x}
      add_mem' := fun {b b'} hb hb' => (hb.smul_add_smul hb' 1 1).of_forall_eq fun A _ =>
        funext fun x => by simp [add_smul, Finset.sum_add_distrib]
      zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
      smul_mem' := fun r b hb => (hb.smul_add_smul hb r 0).of_forall_eq fun A _ =>
        funext fun x => by simp [mul_smul, Finset.smul_sum] }
  have hV (l : Λ) : (fun m => P.coefficient m l) ∈ V :=
    ((hPC l).smul_add_smul hQ 1 (-1)).of_forall_eq fun A _ => funext fun x => by simp [Family.term]
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let b := Module.finBasis ℝ V
  choose Q h1 h2 h3 h4 using fun i => P.exists_combination (b i : P.Index → ℝ)
  refine ⟨_, Q, fun i l => b.coord i (π fun m => P.coefficient m l), fun i => ⟨h1 i, h2 i,
    (b i).2.of_forall_eq fun A _ => funext fun x => h4 i A x, ?_, h3 i⟩, fun l A x => ?_⟩
  · exact (b.coord i ∘ₗ π).toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun m => P.contDiff_coefficient m)
  · have h5 : π (fun m => P.coefficient m l) = ⟨_, hV l⟩ := LinearMap.congr_fun hπ ⟨_, hV l⟩
    have h6 (m : P.Index) : P.coefficient m l =
        ∑ i, b.coord i (π fun m => P.coefficient m l) * (b i : P.Index → ℝ) m := by
      have h7 := congrFun (congrArg Subtype.val (b.sum_repr (π fun m => P.coefficient m l))) m
      rw [Submodule.coe_sum, Finset.sum_apply, h5] at h7
      exact h5 ▸ h7.symm
    refine congrArg (P.fixedTerm.toFun A x + ·) ((Finset.sum_congr rfl fun m _ =>
      (congrArg (· • (P.localTerm m).toFun A x) (h6 m)).trans (Finset.sum_smul ..)).trans ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h4, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => mul_smul _ _ _

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε}
  [T2Space M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'} {W' : F'.Ends S ε} {P : Family F Λ} {c : ℝ}
  {C : Set M}

/-- **Families of equations are copied along equivalences**, if their terms live on a closed set
where the equivalence is an isometry, and the metrics are the given ones near the rest.  There the
metric of the copy is given.  The term which does not change is copied as well. -/
theorem QuaternionBundle.IsEquivalence.exists_isCopyAt (h : F'.IsEquivalence F j U K)
    (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
    (hj : ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hKW : ∀ x ∈ K, W'.time x ≤ c) (hc : 0 ≤ c) {G : T'.Stretch} (hGK : ∀ x ∉ K, G.toFun x = 1)
    (hGs : ∀ x, IsStraight (G.toFun x)) (hP : P.IsCylindricalAfter W c)
    (hG : ∀ x ∈ K, ∀ᶠ y in 𝓝 (j x), ∀ l, (P.metric l).toFun y = 1)
    (hQ : F.LivesOn C P.fixedTerm.toFun) (hPC : ∀ l, F.LivesOn C (P.term l)) :
    ∃ P' : Family F' Λ, P'.IsCylindricalAfter W' c ∧ (∀ l, P'.IsCopyAt l P l j C G.toFun) ∧
      ∀ A, F.IsConnection A → ∀ x,
        P'.fixedTerm.toFun (h.carry A) x = P.fixedTerm.toFun A (j x) := by
  obtain ⟨G', hG's, hG'⟩ := exists_isSmoothFamily_comp h P.isSmoothFamily_metric hG
  obtain ⟨d, Q, a, hQ1, hQ2⟩ := Family.exists_livesOn hQ hPC
  obtain ⟨R, r, hR1, hR2, hR3⟩ := h.exists_perturbation_of_livesOn hC hK P.fixedTerm hQ
  choose Q' b hb1 hb2 hb3 using fun i =>
    h.exists_perturbation_of_livesOn hC hK (Q i) (hQ1 i).2.2.1
  have hm (l : Λ) (x : N) : (G' l * G).toFun x = (P.metric l).toFun (j x) * G.toFun x := by
    rw [MetricFrame.Stretch.mul_toFun, hG']
  have ht (x : N) : max c (W.time (j x)) = max c (W'.time x) := h.max_time_eq hj hc hc x
  -- the terms which are carried are local over the time
  have hl {Q : Perturbation F} {Q' : Perturbation F'} {b : ℝ≥0}
      (h1 : Q.IsLocalOver fun x => max c (W.time x)) (h2 : ∀ f x, Q'.majorant.toFun f x =
        b * Q.majorant.toFun (f ∘ j.symm) (j x)) : Q'.IsLocalOver fun x => max c (W'.time x) := by
    intro f g x hfg
    rw [h2, h2, h1 (f ∘ j.symm) (g ∘ j.symm) (j x) fun y hy => hfg _ ?_]
    beta_reduce
    rw [← ht, ← ht, h.apply_symm_apply]
    exact hy
  let P' : Family F' Λ :=
    { metric := fun l => G' l * G
      isSmoothFamily_metric := hG's.mul (MetricFrame.isSmoothFamily_const _)
      core := j ⁻¹' P.core ∪ K
      isCompact_core := (h.homeomorph.isCompact_preimage.2 P.isCompact_core).union h.isCompact
      metric_eq_one := fun l {x} hx => by
        rw [hm, P.metric_eq_one l fun hx' => hx (.inl hx'), hGK x fun hx' => hx (.inr hx'), one_mul]
      fixedTerm := R
      Index := Fin d
      localTerm := Q'
      hasCompactDomain := fun i => by
        obtain ⟨L, hL, h1⟩ := (hQ1 i).1
        refine ⟨j.symm '' L, hL.image h.homeomorph.symm.continuous, fun f g hfg =>
          funext fun x => ?_⟩
        rw [hb2, hb2, h1 (f ∘ j.symm) (g ∘ j.symm) fun y hy => hfg (mem_image_of_mem _ hy)]
      support_subset := fun i => by
        rw [hb1]
        exact (preimage_mono (hQ1 i).2.1).trans subset_union_left
      coefficient := a
      contDiff_coefficient := fun i => (hQ1 i).2.2.2.1 }
  refine ⟨P', ⟨fun l x => ?_, fun {x} hx => ?_, fun k A hA t y hty => ?_, hl hP.isLocalOver hR2,
    fun i => hl ((hQ1 i).2.2.2.2 _ hP.isLocalOver_localTerm) (hb2 i)⟩, fun l => ⟨hm l,
      fun hA hy => (hPC l).eq_zero hA hy, fun {A' A} x hA' hA hAA' => ?_⟩, hR3⟩
  · refine (congrArg IsStraight (hm l x)).mpr ?_
    by_cases hx : x ∈ K
    · rw [(hG x hx).self_of_nhds l, one_mul]
      exact hGs x
    · rw [hGK x hx, mul_one]
      exact hP.isStraight l (j x)
  · rcases hx with hx | hx
    · exact max_eq_left_iff.1 ((ht x).symm.trans (max_eq_left (hP.time_le hx)))
    · exact hKW x hx
  · obtain ⟨A, rfl⟩ := h.carry.surjective A
    have hA' := h.isConnection_carry.1 hA
    have h1 : 0 < ε k * t := hc.trans_lt hty
    have h2 (z : (S k).Slice) :
        h.carry A ((W'.endAt k).map (t, z)) = A ((W.endAt k).map (t, z)) := by
      have h3 := W'.isEndSystem.apply_map k (t, z) (((W'.endAt k).mem_source_map _).2 h1)
      exact (h.carry_eq fun hK => (hKW _ hK).not_gt (hty.trans_eq h3.symm)).trans
        (congrArg A (hj k t z h1))
    refine (hR3 A hA' _).trans ((congrArg (P.fixedTerm.toFun A) (hj k t y h1)).trans
      ((hP.isSliceTermAfter k A hA' t y hty).trans ?_))
    exact congrArg (fun a => liftForm ((S k).term.toFun a y)) (funext fun z =>
      congrArg (fun b : FormSpace => WithLp.toLp 2 fun i : Fin 3 => b i.succ) (h2 z).symm)
  · obtain ⟨B, rfl⟩ := h.carry.surjective A'
    have hB := h.isConnection_carry.1 hA'
    have h1 : EqOn B A C := fun y hy => by
      have h2 := h.apply_symm_apply y
      have h3 : j (j.symm y) ∈ C := h2.symm ▸ hy
      have h4 := (h.carry_eq (A := B) fun hx => hK _ hx h3).symm.trans (hAA' _ h3)
      rwa [h2] at h4
    exact (congrArg₂ (· + ·) (hR3 B hB x) (Finset.sum_congr rfl fun i _ =>
      congrArg _ (hb3 i B hB x))).trans ((hQ2 l B (j x)).symm.trans
        (congrFun ((hPC l).congr hB hA h1) (j x)))

end FurtherProofs.Orbifold

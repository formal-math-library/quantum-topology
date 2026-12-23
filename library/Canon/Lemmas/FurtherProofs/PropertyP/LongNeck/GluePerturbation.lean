/-
Perturbations on a manifold with a long neck, glued from perturbations on its halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfPerturbation

/-!
# Glued perturbations

Two perturbations on the halves of a manifold with a long neck, which on the neck only depend on the
slices and agree there, are parts of one perturbation.  Its bounds do not depend on the length of
the neck.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.exists_perturbation`: the glued perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {q : G → ℍ[ℝ]} {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}
  {Q : Perturbation (I := I) e' q}

section Half

variable (h : IsNeckHalf G e' e j s σ T)
include h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L] in
/-- Points of a half on both manifolds. -/
private theorem IsNeckHalf.apply_symm {y : M} (hy : σ y < T) :
    y ∈ j.target ∧ j (j.symm y) = y ∧ s (j.symm y) = σ y + T := by
  have h1 : y ∈ j.target := by rwa [h.target_eq]
  have h2 : s (j.symm y) < 2 * T := by simpa [h.source_eq] using j.map_target h1
  have h3 := h.apply_eq _ h2
  rw [j.right_inv h1] at h3
  exact ⟨h1, j.right_inv h1, by linarith⟩

variable (hs : IsNeckTimeFunction G e' s) (hT : 2 ≤ T) (hQ : Q.IsLocalOver fun x => max 0 (s x))
include hs hT hQ

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The averages on a compact set only depend on the values on a compact set. -/
theorem IsNeckHalf.exists_isCompact_eqOn {K : Set M} (hK : IsCompact K)
    (hKσ : ∀ y ∈ K, σ y ≤ 0) : ∃ C : Set M, IsCompact C ∧ ∀ f g : M → ℝ≥0∞, EqOn f g C → ∀ y ∈ K,
      Q.majorant.toFun ({x | s x < T + 1}.indicator (f ∘ j)) (j.symm y) =
        Q.majorant.toFun ({x | s x < T + 1}.indicator (g ∘ j)) (j.symm y) := by
  have hKj : K ⊆ j.target := fun y hy => (h.apply_symm (by linarith [hKσ y hy])).1
  obtain ⟨C, hC, hC'⟩ :=
    Q.exists_isCompact (hK.image_of_continuousOn (j.continuousOn_symm.mono hKj))
  have hCj : C ∩ {x | s x ≤ T} ⊆ j.source := fun x hx => by
    have h1 : s x ≤ T := hx.2
    rw [h.source_eq]
    show s x < 2 * T
    linarith
  refine ⟨j '' (C ∩ {x | s x ≤ T}), (hC.inter_right (isClosed_le hs.contMDiff.continuous
    continuous_const)).image_of_continuousOn (j.continuousOn.mono hCj), fun f g hfg y hy => ?_⟩
  have h1 : ∀ f : M → ℝ≥0∞, Q.majorant.toFun ({x | s x < T + 1}.indicator (f ∘ j)) (j.symm y) =
      Q.majorant.toFun ({x | s x ≤ T}.indicator (f ∘ j)) (j.symm y) := fun f =>
    hQ _ _ _ fun z hz => by
      have h2 : s z ≤ T := (le_max_right 0 _).trans
        ((show max 0 (s z) = max 0 (s (j.symm y)) from hz).trans_le (max_le (by linarith) (by
          rw [(h.apply_symm (by linarith [hKσ y hy])).2.2]
          linarith [hKσ y hy])))
      rw [indicator_of_mem (show z ∈ {x | s x < T + 1} by
        show s z < T + 1
        linarith), indicator_of_mem (by exact h2)]
  rw [h1, h1]
  refine hC' _ _ (fun z hz => ?_) (mem_image_of_mem _ hy)
  by_cases hz' : s z ≤ T
  · rw [indicator_of_mem (by exact hz'), indicator_of_mem (by exact hz')]
    exact hfg (mem_image_of_mem j ⟨hz, hz'⟩)
  · rw [indicator_of_notMem (by exact hz'), indicator_of_notMem (by exact hz')]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [BoundarylessManifold I L]
  [SigmaCompactSpace L]

/-- The averages of a form in `L⁶`. -/
theorem IsNeckHalf.eLpNorm_six_le (he : IsLocalFrameOn I E ∞ e univ) {D : ℝ≥0}
    (hD : ∀ t, |deriv halfCut t| ≤ D) {S : Set M} (hS : ∀ y ∈ S, σ y ≤ 0) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : IsConnection I q a) :
    eLpNorm (S.indicator (Q.majorant.toFun ({x | s x < T + 1}.indicator (formSize a ∘ j)) ∘ j.symm))
      6 (frameVolume e) ≤
      ((1 + 4 * D) * Q.bound : ℝ≥0) * eLpNorm (jetSize e a) 2 (frameVolume e) := by
  set r : Fin 4 → L → ℍ[ℝ] := fun i => toHalf j s T (a i)
  have hr : IsConnection I q r := h.isConnection_toHalf hs hT ha
  have hm : Measurable (formSize r) :=
    Finset.measurable_fun_sum _ fun i _ => (hr i).1.continuous.enorm.measurable
  have hm' : Measurable (jetSize e a) :=
    (Finset.measurable_fun_sum _ fun i _ => (ha i).1.continuous.enorm.measurable).add
      (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun i _ =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k)
          (ha i).1).continuous.enorm.measurable)
  have hS' : ∀ y ∈ S, y ∈ j.target ∧ s (j.symm y) < T + 1 := fun y hy => by
    obtain ⟨h1, -, h2⟩ := h.apply_symm (by linarith [hS y hy])
    exact ⟨h1, by linarith [hS y hy]⟩
  have h1 : S.indicator (Q.majorant.toFun ({x | s x < T + 1}.indicator (formSize a ∘ j)) ∘ j.symm) =
      S.indicator (Q.majorant.toFun (formSize r) ∘ j.symm) := indicator_congr fun y hy =>
    hQ.majorant_indicator (f := formSize a) (g := formSize r) (by linarith)
      (fun z hz => Finset.sum_congr rfl fun i _ => congrArg enorm (toHalf_eq hz.le)) (hS' y hy).2
  have h2 : eLpNorm (jetSize e' r) 2 (frameVolume e') ≤
      (1 + 4 * D : ℝ≥0) * eLpNorm (jetSize e a) 2 (frameVolume e) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (f := jetSize e' r)
      (g := j.source.indicator (jetSize e a ∘ j)) (ae_of_all _ fun x =>
        h.jetSize_toHalf_le hs hT hD (fun i => (ha i).1) x) 2).trans ?_
    rw [ENNReal.smul_def, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    exact mul_le_mul_right (eLpNorm_indicator_comp_le h.identification subset_rfl hm' 2) _
  rw [h1]
  refine (eLpNorm_indicator_comp_le h.identification.symm (fun y hy => (hS' y hy).1)
    (Q.majorant.measurable hm) 6).trans ((Q.eLpNorm_six_le hr).trans ?_)
  rw [mul_comm (1 + 4 * D), ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right h2 _

end Half

variable {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [MulAction G R] {e'' : Fin 4 → (x : R) → TangentSpace I x}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s' : R → ℝ}
  {P' : Perturbation (I := I) e' q} {P'' : Perturbation (I := I) e'' q}

section Agree

variable (h : IsLongNeck G e' e'' e i k s s' σ T)
include h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L]
  [IsManifold I ∞ R] [MeasurableSpace R] [BorelSpace R] in
/-- Points of the neck on both halves. -/
private theorem IsLongNeck.mem_trans {y : M} (hy : |σ y| < T) :
    i.symm y ∈ (i.trans k.symm).source ∧ (i.trans k.symm) (i.symm y) = k.symm y ∧
      ∀ z, max 0 (s z) = max 0 (s (i.symm y)) → s z = σ y + T := by
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  obtain ⟨h1, h2, h3⟩ := h.left.apply_symm hy2
  refine ⟨⟨i.map_target h1, ?_⟩, congrArg k.symm h2, fun z hz => ?_⟩
  · show i (i.symm y) ∈ k.target
    rw [h2, h.right.target_eq]
    show -σ y < T
    linarith
  · have h4 : max 0 (s z) = σ y + T := hz.trans
      ((congrArg (max 0) h3).trans (max_eq_right (by linarith)))
    rcases le_total (s z) 0 with h5 | h5
    · rw [max_eq_left h5] at h4
      linarith
    · rwa [max_eq_right h5] at h4

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L]
  [IsManifold I ∞ R] [MeasurableSpace R] [BorelSpace R] in
/-- A function carried to both halves. -/
private theorem IsLongNeck.toHalf_eq_toHalf (hT : 2 ≤ T) (f : M → ℍ[ℝ]) {z : L}
    (hz : |s z - T| ≤ 1) : toHalf k s' T f (k.symm (i z)) = toHalf i s T f z := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have h1 := h.left.apply_eq z (by linarith)
  obtain ⟨-, h2, h3⟩ := h.right.apply_symm (y := i z) (by linarith)
  rw [toHalf_eq (by linarith), toHalf_eq (by linarith), h2]

end Agree

/-- **Perturbations glue**, with bounds which do not depend on the length of the neck. -/
theorem IsLongNeck.exists_perturbation [BoundarylessManifold I M] [SigmaCompactSpace M]
    [BoundarylessManifold I L] [SigmaCompactSpace L] [BoundarylessManifold I R]
    [SigmaCompactSpace R] (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 2 ≤ T) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (he'' : IsLocalFrameOn I E ∞ e'' univ) (hP' : P'.IsLocalOver fun x => max 0 (s x))
    (hP'' : P''.IsLocalOver fun x => max 0 (s' x))
    (hPP : P'.IsCarriedBy P'' (fun x => max 0 (s x)) (i.trans k.symm)) {D : ℝ≥0}
    (hD : ∀ t, |deriv halfCut t| ≤ D) :
    ∃ P : Perturbation (I := I) e q, P'.IsCarriedBy P (fun x => max 0 (s x)) i ∧
      P''.IsCarriedBy P (fun x => max 0 (s' x)) k ∧
      P.IsLocalOver (fun y => max (-T) (min T (σ y))) ∧
      (P.majorant.bound = P'.majorant.bound + P''.majorant.bound ∧
        P.bound = (1 + 4 * D) * (P'.bound + P''.bound)) ∧
      P.support = {y | σ y ≤ 0 ∧ i.symm y ∈ P'.support ∨ 0 < σ y ∧ k.symm y ∈ P''.support} ∧
      ∀ K K', P'.HasDomain K → P''.HasDomain K' →
        P.HasDomain (i '' (K ∩ {x | s x < T + 1}) ∪ k '' (K' ∩ {x | s' x < T + 1})) := by
  have hσ := h.time.contMDiff.continuous
  have hs := h.time_left.contMDiff.continuous
  have hs' := h.time_right.contMDiff.continuous
  set r : (Fin 4 → M → ℍ[ℝ]) → Fin 4 → L → ℍ[ℝ] := fun A m => toHalf i s T (A m)
  set r' : (Fin 4 → M → ℍ[ℝ]) → Fin 4 → R → ℍ[ℝ] := fun A m => toHalf k s' T (A m)
  have hr : ∀ {A}, IsConnection I q A → IsConnection I q (r A) := fun hA =>
    h.left.isConnection_toHalf h.time_left hT hA
  have hr' : ∀ {A}, IsConnection I q A → IsConnection I q (r' A) := fun hA =>
    h.right.isConnection_toHalf h.time_right hT hA
  set F : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ] := fun A l =>
    neckGlue i k σ (P'.toFun (r A) l) (P''.toFun (r' A) l)
  set F' : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ] := fun A a l =>
    neckGlue i k σ (P'.deriv (r A) (r a) l) (P''.deriv (r' A) (r' a) l)
  have hF : ∀ {A}, IsConnection I q A → ∀ l,
      AgreeOnNeck i k σ (P'.toFun (r A) l) (P''.toFun (r' A) l) := fun {A} hA l y hy => by
    obtain ⟨h1, h2, h3⟩ := h.mem_trans (y := y) (by linarith)
    rw [← h2]
    exact (hPP.toFun_eq l (hr' hA) (hr hA) h1 fun z hz m => h.toHalf_eq_toHalf hT (A m) (by
      rw [h3 z hz, add_sub_cancel_right]
      exact hy.le)).symm
  have hF' : ∀ {A a}, IsConnection I q A → IsConnection I q a → ∀ l,
      AgreeOnNeck i k σ (P'.deriv (r A) (r a) l) (P''.deriv (r' A) (r' a) l) :=
    fun {A a} hA ha l y hy => by
      obtain ⟨h1, h2, h3⟩ := h.mem_trans (y := y) (by linarith)
      have h4 : ∀ (f : M → ℍ[ℝ]) z, max 0 (s z) = max 0 (s (i.symm y)) →
          toHalf k s' T f (k.symm (i z)) = toHalf i s T f z := fun f z hz =>
        h.toHalf_eq_toHalf hT f (by
          rw [h3 z hz, add_sub_cancel_right]
          exact hy.le)
      rw [← h2]
      exact (hPP.deriv_eq l (hr' hA) (hr' ha) (hr hA) (hr ha) h1 (fun z hz m => h4 (A m) z hz)
        fun z hz m => h4 (a m) z hz).symm
  -- the majorant
  have hU : {x | s x < T + 1} ⊆ i.source := fun x hx => by
    have h1 : s x < T + 1 := hx
    rw [h.left.source_eq]
    show s x < 2 * T
    linarith
  have hU' : {x | s' x < T + 1} ⊆ k.source := fun x hx => by
    have h1 : s' x < T + 1 := hx
    rw [h.right.source_eq]
    show s' x < 2 * T
    linarith
  have hS : {y | σ y ≤ 0} ⊆ i.target := fun y hy => by
    have h1 : σ y ≤ 0 := hy
    rw [h.left.target_eq]
    show σ y < T
    linarith
  have hS' : {y | 0 < σ y} ⊆ k.target := fun y hy => by
    have h1 : 0 < σ y := hy
    rw [h.right.target_eq]
    show -σ y < T
    linarith
  set J₁ : Majorant (frameVolume e) := P'.majorant.carry h.left.identification
    (isOpen_lt hs continuous_const).measurableSet hU
    (isClosed_le hσ continuous_const).measurableSet hS
  set J₂ : Majorant (frameVolume e) := P''.majorant.carry h.right.identification
    (isOpen_lt hs' continuous_const).measurableSet hU'
    (isOpen_lt continuous_const hσ).measurableSet hS'
  set J := J₁ + J₂
  have hJ : ∀ f y, σ y ≤ 0 → J.toFun f y =
      P'.majorant.toFun ({x | s x < T + 1}.indicator (f ∘ i)) (i.symm y) := fun f y hy =>
    (Majorant.add_toFun _ _ f y).trans ((congrArg₂ (· + ·) (indicator_of_mem (by exact hy) _)
      (indicator_of_notMem (by exact not_lt.2 hy) _)).trans (add_zero _))
  have hJ' : ∀ f y, 0 < σ y → J.toFun f y =
      P''.majorant.toFun ({x | s' x < T + 1}.indicator (f ∘ k)) (k.symm y) := fun f y hy =>
    (Majorant.add_toFun _ _ f y).trans ((congrArg₂ (· + ·) (indicator_of_notMem
      (by exact not_le.2 hy) _) (indicator_of_mem (by exact hy) _)).trans (zero_add _))
  -- the estimates
  choose c₁ hc₁ using fun m => P'.orderSize_le m he'
  choose c₂ hc₂ using fun m => P''.orderSize_le m he''
  choose c₃ hc₃ using fun m => P'.orderSize_deriv_le m he'
  choose c₄ hc₄ using fun m => P''.orderSize_deriv_le m he''
  set b : ℝ≥0 := (1 + 4 * D) * (P'.bound + P''.bound)
  have hb : P'.bound ≤ b := le_self_add.trans (le_mul_of_one_le_left' le_self_add)
  have hb' : P''.bound ≤ b := le_add_self.trans (le_mul_of_one_le_left' le_self_add)
  set c : ℕ → ℝ≥0 := fun m => c₁ m + c₂ m + c₃ m + c₄ m
  have hc : ∀ m, ((c₁ m : ℝ≥0∞) ≤ c m ∧ (c₂ m : ℝ≥0∞) ≤ c m) ∧
      (c₃ m : ℝ≥0∞) ≤ c m ∧ (c₄ m : ℝ≥0∞) ≤ c m := fun m => by
    simp only [ENNReal.coe_le_coe, c]
    exact ⟨⟨(le_self_add.trans le_self_add).trans le_self_add,
      (le_add_self.trans le_self_add).trans le_self_add⟩, le_add_self.trans le_self_add,
      le_add_self⟩
  have hat : ∀ y, IsPerturbationAt e q F F' J.toFun b c y := fun y => by
    rcases le_or_gt (σ y) 0 with hy | hy
    · exact h.left.isPerturbationAt h.time_left hσ hT he he' hP' (by linarith)
        (fun A hA l z hz => (hF hA l).neckGlue_eq_left hz)
        (fun A a hA ha l z hz => (hF' hA ha l).neckGlue_eq_left hz) (fun f => hJ f y hy) hb
        (fun m A x R hA hR hi => (hc₁ m A x R hA hR hi).trans (mul_le_mul_left (hc m).1.1 _))
        fun m A a x R B hA ha hR hi hi' => (hc₃ m A a x R B hA ha hR hi hi').trans
          (mul_le_mul_left (mul_le_mul_left (hc m).2.1 _) _)
    · exact h.right.isPerturbationAt h.time_right hσ.neg hT he he'' hP'' (by linarith)
        (fun A hA l z hz => (hF hA l).neckGlue_eq_right (by linarith))
        (fun A a hA ha l z hz => (hF' hA ha l).neckGlue_eq_right (by linarith))
        (fun f => hJ' f y hy) hb'
        (fun m A x R hA hR hi => (hc₂ m A x R hA hR hi).trans (mul_le_mul_left (hc m).1.2 _))
        fun m A a x R B hA ha hR hi hi' => (hc₄ m A a x R B hA ha hR hi hi').trans
          (mul_le_mul_left (mul_le_mul_left (hc m).2.2 _) _)
  have hFc : ∀ {A}, IsConnection I q A → ∀ l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (F A l) ∧
      (∀ y, (F A l y).re = 0) ∧ IsTwisted q (F A l) := fun hA l =>
    h.isConnection_neckGlue (by linarith) (fun _ => hF hA l)
      (fun _ => ⟨P'.contMDiff l (hr hA), fun x => P'.re_eq_zero l x (hr hA),
        P'.isTwisted l (hr hA)⟩)
      (fun _ => ⟨P''.contMDiff l (hr' hA), fun x => P''.re_eq_zero l x (hr' hA),
        P''.isTwisted l (hr' hA)⟩) (0 : Fin 4)
  have hadd : ∀ a b, r (a + b) = r a + r b := fun a b => funext fun m => funext fun x =>
    smul_add _ _ _
  have hadd' : ∀ a b, r' (a + b) = r' a + r' b := fun a b => funext fun m => funext fun x =>
    smul_add _ _ _
  have hsmul : ∀ (t : ℝ) a, r (t • a) = t • r a := fun t a => funext fun m => funext fun x =>
    smul_comm (halfCut (s x - T)) t (a m (i x))
  have hsmul' : ∀ (t : ℝ) a, r' (t • a) = t • r' a := fun t a => funext fun m => funext fun x =>
    smul_comm (halfCut (s' x - T)) t (a m (k x))
  refine ⟨{
    toFun := F
    deriv := F'
    majorant := J
    bound := b
    support := {y | σ y ≤ 0 ∧ i.symm y ∈ P'.support ∨ 0 < σ y ∧ k.symm y ∈ P''.support}
    contMDiff := fun l hA => (hFc hA l).1
    re_eq_zero := fun l y hA => (hFc hA l).2.1 y
    isTwisted := fun l hA => (hFc hA l).2.2
    eq_zero := fun {A} l y hy => ?_
    gaugeTransform := fun {A u} l y hA hu => ?_
    formSize_mul_sub_le := fun y hA hB hf hfG => (hat y).formSize_mul_sub_le hA hB hf hfG
    formSize_le := fun y hA => (hat y).formSize_le hA
    jetSize_le := fun y hA => (hat y).jetSize_le hA
    contMDiff_deriv := fun l hA ha => h.contMDiff_neckGlue (by linarith) (hF' hA ha l)
      (P'.contMDiff_deriv l (hr hA) (hr ha)) (P''.contMDiff_deriv l (hr' hA) (hr' ha))
    deriv_add := fun {A a b} hA ha hb => ?_
    deriv_smul := fun {A a} t hA ha => ?_
    formSize_deriv_le := fun y hA ha => (hat y).formSize_deriv_le hA ha
    formSize_sub_le := fun y hA ha => (hat y).formSize_sub_le hA ha
    formSize_deriv_sub_le := fun y hA ha hb => (hat y).formSize_deriv_sub_le hA ha hb
    jetSize_deriv_le := fun y hA ha => (hat y).jetSize_deriv_le hA ha
    formSize_secondDifference_le := fun y hA ha hb hc =>
      (hat y).formSize_secondDifference_le hA ha hb hc
    exists_isCompact := fun {K} hK => ?_
    eLpNorm_six_le := fun {a} ha => ?_
    orderSize_le := fun m _ => ⟨c m, fun A y R hA hR hi => (hat y).orderSize_le m hA hR hi⟩
    orderSize_deriv_le := fun m _ => ⟨c m, fun A a y R B hA ha hR hi hi' =>
      (hat y).orderSize_deriv_le m hA ha hR hi hi'⟩ }, ?_, ?_, ?_, ⟨rfl, rfl⟩, rfl, ?_⟩
  · -- the support
    rcases le_or_gt (σ y) 0 with h1 | h1
    · exact (if_pos h1).trans (P'.eq_zero l fun h2 => hy (Or.inl ⟨h1, h2⟩))
    · exact (if_neg (not_le.2 h1)).trans (P''.eq_zero l fun h2 => hy (Or.inr ⟨h1, h2⟩))
  · -- gauge transformations
    have hu0 : ∀ z, u z ≠ 0 := fun z => norm_ne_zero_iff.1 (by simp [hu.2.1 z])
    have h1 := (hat y).formSize_mul_sub_le hA (hA.gaugeTransform ht he hu) hu.1
      (isTwisted_of_mem_gaugeGroup ht hu)
    have h2 : (fun i z => frameDeriv e i u z + A i z * u z - u z * gaugeTransform e u A i z) = 0 :=
      funext fun i => funext fun z => by
        rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hu0 z),
          one_mul, one_mul, add_comm, sub_self]
        rfl
    have h3 : J.toFun (formSize (0 : Fin 4 → M → ℍ[ℝ])) = 0 := by
      rw [show formSize (0 : Fin 4 → M → ℍ[ℝ]) = 0 from funext fun z => by simp [formSize],
        J.toFun_zero]
    rw [h2, h3, Pi.zero_apply, nonpos_iff_eq_zero, formSize, Finset.sum_eq_zero_iff] at h1
    have h4 := h1 l (Finset.mem_univ l)
    rw [enorm_eq_zero, sub_eq_zero] at h4
    rw [mul_assoc, ← h4, ← mul_assoc, inv_mul_cancel₀ (hu0 y), one_mul]
  · -- linearity of the derivative
    funext l y
    show F' A (a + b) l y = F' A a l y + F' A b l y
    rcases le_or_gt (σ y) 0 with h1 | h1
    · have h2 : ∀ a, F' A a l y = P'.deriv (r A) (r a) l (i.symm y) := fun a => if_pos h1
      rw [h2, h2, h2, hadd, P'.deriv_add (hr hA) (hr ha) (hr hb)]
      rfl
    · have h2 : ∀ a, F' A a l y = P''.deriv (r' A) (r' a) l (k.symm y) := fun a =>
        if_neg (not_le.2 h1)
      rw [h2, h2, h2, hadd', P''.deriv_add (hr' hA) (hr' ha) (hr' hb)]
      rfl
  · funext l y
    show F' A (t • a) l y = t • F' A a l y
    rcases le_or_gt (σ y) 0 with h1 | h1
    · have h2 : ∀ a, F' A a l y = P'.deriv (r A) (r a) l (i.symm y) := fun a => if_pos h1
      rw [h2, h2, hsmul, P'.deriv_smul t (hr hA) (hr ha)]
      rfl
    · have h2 : ∀ a, F' A a l y = P''.deriv (r' A) (r' a) l (k.symm y) := fun a =>
        if_neg (not_le.2 h1)
      rw [h2, h2, hsmul', P''.deriv_smul t (hr' hA) (hr' ha)]
      rfl
  · -- compact sets
    obtain ⟨C, hC, h1⟩ := h.left.exists_isCompact_eqOn h.time_left hT hP'
      (hK.inter_right (isClosed_le hσ continuous_const)) fun y hy => hy.2
    obtain ⟨C', hC', h2⟩ := h.right.exists_isCompact_eqOn h.time_right hT hP''
      (hK.inter_right (isClosed_le hσ.neg continuous_const)) fun y hy => hy.2
    refine ⟨C ∪ C', hC.union hC', fun f g hfg y hy => ?_⟩
    rcases le_or_gt (σ y) 0 with h3 | h3
    · rw [hJ f y h3, hJ g y h3]
      exact h1 f g (hfg.mono subset_union_left) y ⟨hy, h3⟩
    · rw [hJ' f y h3, hJ' g y h3]
      exact h2 f g (hfg.mono subset_union_right) y ⟨hy, by
        show -σ y ≤ 0
        linarith⟩
  · -- sixth powers
    have hm : Measurable (formSize a) :=
      Finset.measurable_fun_sum _ fun l _ => (ha l).1.continuous.enorm.measurable
    refine (eLpNorm_add_le (J₁.measurable hm).aestronglyMeasurable
      (J₂.measurable hm).aestronglyMeasurable (by norm_num)).trans ((add_le_add
      (h.left.eLpNorm_six_le h.time_left hT hP' he hD (fun y hy => hy) ha)
      (h.right.eLpNorm_six_le h.time_right hT hP'' he hD (fun y hy => ?_) ha)).trans_eq ?_)
    · show -σ y ≤ 0
      linarith [show 0 < σ y from hy]
    · rw [← add_mul, ← ENNReal.coe_add, ← mul_add]
  · -- the left half
    have h0 : ∀ x ∈ i.source, s x < 2 * T := fun x hx => by rwa [h.left.source_eq] at hx
    have h1 : ∀ x ∈ i.source, (σ (i x) < 1 ∧ i.symm (i x) = x ∧ ∀ z,
        max 0 (s z) = max 0 (s x) → ∀ f : M → ℍ[ℝ], toHalf i s T f z = f (i z)) ∨
        -1 < σ (i x) ∧ x ∈ (i.trans k.symm).source ∧ ∀ z, max 0 (s z) = max 0 (s x) →
          ∀ f : M → ℍ[ℝ], toHalf k s' T f (k.symm (i z)) = f (i z) := fun x hx => by
      have h2 := h.left.apply_eq x (h0 x hx)
      rcases lt_or_ge (s x) (T + 1) with h3 | h3
      · refine Or.inl ⟨by linarith, i.left_inv hx, fun z hz f => toHalf_eq ?_⟩
        exact (le_max_right 0 _).trans (hz.trans_le (max_le (by linarith) h3.le))
      · obtain ⟨h4, -, h5⟩ := h.mem_trans (y := i x) (abs_lt.2 ⟨by linarith, by
          linarith [h0 x hx]⟩)
        rw [i.left_inv hx] at h4 h5
        refine Or.inr ⟨by linarith, h4, fun z hz f => ?_⟩
        have h6 := h.left.apply_eq z (by linarith [h5 z hz, h0 x hx])
        obtain ⟨-, h7, h8⟩ := h.right.apply_symm (y := i z) (by linarith [h5 z hz])
        rw [toHalf_eq (by linarith [h5 z hz]), h7]
    refine ⟨fun {A B x} l hA hB hx hAB => ?_, fun {A a B b x} l hA ha hB hb hx hAB hab => ?_⟩
    · rcases h1 x hx with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · refine ((hF hA l).neckGlue_eq_left h2).trans ?_
        rw [h3]
        exact hP'.toFun_eq (hr hA) hB (fun z hz m => (h4 z hz (A m)).trans (hAB z hz m)) l
      · exact ((hF hA l).neckGlue_eq_right h2).trans (hPP.toFun_eq l (hr' hA) hB h3 fun z hz m =>
          (h4 z hz (A m)).trans (hAB z hz m))
    · rcases h1 x hx with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · refine ((hF' hA ha l).neckGlue_eq_left h2).trans ?_
        rw [h3]
        exact hP'.deriv_eq (hr hA) hB (hr ha) hb (fun z hz m => (h4 z hz (A m)).trans (hAB z hz m))
          (fun z hz m => (h4 z hz (a m)).trans (hab z hz m)) l
      · exact ((hF' hA ha l).neckGlue_eq_right h2).trans (hPP.deriv_eq l (hr' hA) (hr' ha) hB hb h3
          (fun z hz m => (h4 z hz (A m)).trans (hAB z hz m))
          fun z hz m => (h4 z hz (a m)).trans (hab z hz m))
  · -- the right half
    have h0 : ∀ x ∈ k.source, s' x < 2 * T := fun x hx => by rwa [h.right.source_eq] at hx
    have h1 : ∀ x ∈ k.source, (-1 < σ (k x) ∧ k.symm (k x) = x ∧ ∀ z,
        max 0 (s' z) = max 0 (s' x) → ∀ f : M → ℍ[ℝ], toHalf k s' T f z = f (k z)) ∨
        σ (k x) < 1 ∧ i.symm (k x) ∈ (i.trans k.symm).source ∧
          (i.trans k.symm) (i.symm (k x)) = x ∧ ∀ z, max 0 (s z) = max 0 (s (i.symm (k x))) →
            max 0 (s' (k.symm (i z))) = max 0 (s' x) ∧
              ∀ f : M → ℍ[ℝ], f (k (k.symm (i z))) = toHalf i s T f z := fun x hx => by
      have h2 := h.right.apply_eq x (h0 x hx)
      rcases lt_or_ge (s' x) (T + 1) with h3 | h3
      · refine Or.inl ⟨by linarith, k.left_inv hx, fun z hz f => toHalf_eq ?_⟩
        exact (le_max_right 0 _).trans (hz.trans_le (max_le (by linarith) h3.le))
      · obtain ⟨h4, h5, h6⟩ := h.mem_trans (y := k x) (abs_lt.2 ⟨by linarith [h0 x hx], by
          linarith⟩)
        rw [k.left_inv hx] at h5
        refine Or.inr ⟨by linarith, h4, h5, fun z hz => ?_⟩
        have h7 := h.left.apply_eq z (by linarith [h6 z hz])
        obtain ⟨-, h8, h9⟩ := h.right.apply_symm (y := i z) (by linarith [h6 z hz, h0 x hx])
        refine ⟨congrArg (max 0) (by linarith [h6 z hz]), fun f => ?_⟩
        rw [toHalf_eq (by linarith [h6 z hz]), h8]
    refine ⟨fun {A B x} l hA hB hx hAB => ?_, fun {A a B b x} l hA ha hB hb hx hAB hab => ?_⟩
    · rcases h1 x hx with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5⟩
      · refine ((hF hA l).neckGlue_eq_right h2).trans ?_
        rw [h3]
        exact hP''.toFun_eq (hr' hA) hB (fun z hz m => (h4 z hz (A m)).trans (hAB z hz m)) l
      · refine ((hF hA l).neckGlue_eq_left h2).trans ((hPP.toFun_eq l hB (hr hA) h3 fun z hz m =>
          (hAB _ (h5 z hz).1 m).symm.trans ((h5 z hz).2 (A m))).symm.trans ?_)
        rw [h4]
    · rcases h1 x hx with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5⟩
      · refine ((hF' hA ha l).neckGlue_eq_right h2).trans ?_
        rw [h3]
        exact hP''.deriv_eq (hr' hA) hB (hr' ha) hb
          (fun z hz m => (h4 z hz (A m)).trans (hAB z hz m))
          (fun z hz m => (h4 z hz (a m)).trans (hab z hz m)) l
      · refine ((hF' hA ha l).neckGlue_eq_left h2).trans ((hPP.deriv_eq l hB hb (hr hA) (hr ha) h3
          (fun z hz m => (hAB _ (h5 z hz).1 m).symm.trans ((h5 z hz).2 (A m)))
          fun z hz m => (hab _ (h5 z hz).1 m).symm.trans ((h5 z hz).2 (a m))).symm.trans ?_)
        rw [h4]
  · -- locality
    intro f g y hfg
    have h1 : ∀ t, max (-T) (t - T) = max 0 t - T := fun t => by
      rw [← max_sub_sub_right, zero_sub]
    rcases le_or_gt (σ y) 0 with hy | hy
    · show J.toFun f y = J.toFun g y
      rw [hJ f y hy, hJ g y hy]
      refine hP' _ _ _ fun z hz => ?_
      by_cases h2 : s z < T + 1
      · rw [indicator_of_mem (by exact h2), indicator_of_mem (by exact h2)]
        refine hfg (i z) ?_
        have h3 : max 0 (s z) = max 0 (s (i.symm y)) := hz
        rw [(h.left.apply_symm (by linarith)).2.2] at h3
        show max (-T) (min T (σ (i z))) = max (-T) (min T (σ y))
        rw [h.left.apply_eq z (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
          h1, h3, ← h1, add_sub_cancel_right]
      · rw [indicator_of_notMem (by exact h2), indicator_of_notMem (by exact h2)]
    · show J.toFun f y = J.toFun g y
      rw [hJ' f y hy, hJ' g y hy]
      refine hP'' _ _ _ fun z hz => ?_
      by_cases h2 : s' z < T + 1
      · rw [indicator_of_mem (by exact h2), indicator_of_mem (by exact h2)]
        refine hfg (k z) (congrArg (max (-T)) ?_)
        have h3 : max 0 (s' z) = max 0 (s' (k.symm y)) := hz
        have h4 : ∀ t, min T (T - t) = T - max 0 t := fun t => by
          rw [← min_sub_sub_left, sub_zero]
        rw [(h.right.apply_symm (by linarith)).2.2] at h3
        rw [← neg_neg (σ (k z)), h.right.apply_eq z (by linarith), neg_sub, h4, h3, ← h4]
        congr 1
        ring
      · rw [indicator_of_notMem (by exact h2), indicator_of_notMem (by exact h2)]
  · -- the domain
    intro K K' hK hK' f g hfg
    funext y
    rcases le_or_gt (σ y) 0 with hy | hy
    · refine (hJ f y hy).trans ((congrFun (hK _ _ fun x hx => ?_) _).trans (hJ g y hy).symm)
      by_cases h2 : s x < T + 1
      · rw [indicator_of_mem (by exact h2), indicator_of_mem (by exact h2)]
        exact hfg (Or.inl ⟨x, ⟨hx, h2⟩, rfl⟩)
      · rw [indicator_of_notMem (by exact h2), indicator_of_notMem (by exact h2)]
    · refine (hJ' f y hy).trans ((congrFun (hK' _ _ fun x hx => ?_) _).trans (hJ' g y hy).symm)
      by_cases h2 : s' x < T + 1
      · rw [indicator_of_mem (by exact h2), indicator_of_mem (by exact h2)]
        exact hfg (Or.inr ⟨x, ⟨hx, h2⟩, rfl⟩)
      · rw [indicator_of_notMem (by exact h2), indicator_of_notMem (by exact h2)]

end FurtherProofs.PropertyP

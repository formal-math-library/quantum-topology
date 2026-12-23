/-
Perturbations which are localised at one time of a path of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination

/-!
# Localised perturbations

Along a path of connections some perturbations act near one time only: there they have given
products with finitely many one-forms, and they are small in the mean over the other times.  If
this holds for some slice terms, then also for the combinations of other terms which approximate
them, and for isomorphic bundles.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.AreLocalisable`: sets of slice terms with this property.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.AreLocalisable.of_tendsto`: approximations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.areLocalisable`: isomorphic bundles.
-/

open scoped Manifold NNReal Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply norm_formMap_one
  pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F F' : QuaternionBundle T}

/-- **The slice terms in `𝓢` can be localised** at almost all times of a path of connections.  At a
time `s` at which the connection is irreducible and the path leaves its gauge orbit, some of them
have given products with one-forms which are independent of each other and of the gauge orbit, and
they are small in the mean over a compact set of times. -/
def SliceTerm.AreLocalisable (𝓢 : Set (SliceTerm F)) : Prop :=
  ∀ ⦃a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]⦄, F.IsConnectionPath a → ∀ ⦃K : Set ℝ⦄, IsCompact K →
    ∀ᵐ s, (∀ ξ, F.IsTest ξ → F.covForm (a s) ξ = 0 → ξ = 0) →
      (∀ ξ, F.IsTest ξ → F.covForm (a s) ξ ≠ pathVelocity a s) →
        ∀ (m : ℕ) (b : Fin m → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), (∀ i, F.IsConnection (b i)) →
          (∀ (c : Fin m → ℝ) ξ, F.IsTest ξ → F.covForm (a s) ξ = ∑ i, c i • b i → c = 0) →
            ∀ δ > 0, ∃ S : Fin m → SliceTerm F, (∀ k, S k ∈ 𝓢) ∧
              (∀ j k, ∫ x, ⟪(S k).toFun (a s) x, b j x⟫ ∂T.volume = if j = k then 1 else 0) ∧
                ∀ k, ∫ t in K, ∫ x, ‖(S k).toFun (a t) x‖ ^ 2 ∂T.volume ≤ δ

variable [CompactSpace N]

/-- Matrices near one. -/
private theorem tendsto_inv {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hG : Tendsto G atTop (𝓝 1)) :
    (∀ᶠ n in atTop, IsUnit (G n).det) ∧ Tendsto (fun n => (G n)⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => (G n).det) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Continuous.matrix_det continuous_id).tendsto _).comp hG
  refine ⟨(h1.eventually_ne one_ne_zero).mono fun n hn => hn.isUnit, ?_⟩
  have h2 := (h1.inv₀ one_ne_zero).smul
    (((Continuous.matrix_adjugate continuous_id).tendsto _).comp hG)
  simpa [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def] using h2

namespace SliceTerm

/-- The mean of the square of the gradient along a path, for a sequence of slice terms. -/
private theorem tendsto_integral_norm_sq {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) {K : Set ℝ} (hK : IsCompact K) {w : ℕ → SliceTerm F}
    {S : SliceTerm F} {M : ℝ} (hM : ∀ᶠ n in atTop, ∀ t x, ‖(w n).toFun (a t) x‖ ≤ M)
    (hw : ∀ t x, Tendsto (fun n => (w n).toFun (a t) x) atTop (𝓝 (S.toFun (a t) x))) :
    Tendsto (fun n => ∫ t in K, ∫ x, ‖(w n).toFun (a t) x‖ ^ 2 ∂T.volume) atTop
      (𝓝 (∫ t in K, ∫ x, ‖S.toFun (a t) x‖ ^ 2 ∂T.volume)) := by
  have hc (n : ℕ) : Continuous fun p : ℝ × N => ‖(w n).toFun (a p.1) p.2‖ ^ 2 :=
    ((w n).isConnectionPath ha).isSmooth.continuous_norm.pow 2
  have h1 : ∀ᶠ n in atTop, ∀ t x, ‖‖(w n).toFun (a t) x‖ ^ 2‖ ≤ M ^ 2 := hM.mono fun n hn t x => by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hn t x) 2
  have h2 : IntegrableOn (fun _ => T.volume.real univ * M ^ 2) K :=
    integrableOn_const hK.measure_lt_top.ne
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n => ?_)
    (h1.mono fun n hn => .of_forall fun t => ?_) h2 (.of_forall fun t =>
      tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2) (.of_forall fun n =>
        ((hc n).comp (Continuous.prodMk_right t)).aestronglyMeasurable)
        (h1.mono fun n hn => .of_forall (hn t)) (integrable_const _)
        (.of_forall fun x => (hw t x).norm.pow 2))
  · simpa using (continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t x => ‖(w n).toFun (a t) x‖ ^ 2) (hc n) isCompact_univ).aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (.of_forall (hn t))).trans_eq (mul_comm _ _)

/-- **Approximations.** -/
theorem AreLocalisable.of_tendsto {𝓢 𝓣 : Set (SliceTerm F)} (h : AreLocalisable 𝓢)
    (h𝓣 : ∀ {m : ℕ} (S : Fin m → SliceTerm F) (c : Fin m → ℝ), (∀ k, S k ∈ 𝓣) →
      combination S c ∈ 𝓣)
    (hlim : ∀ S ∈ 𝓢, ∃ (u : ℕ → SliceTerm F) (M : ℝ≥0), (∀ n, u n ∈ 𝓣) ∧
      ∀ a x, F.IsConnection a → (∀ n, ‖(u n).toFun a x‖ ≤ M) ∧
        Tendsto (fun n => (u n).toFun a x) atTop (𝓝 (S.toFun a x))) : AreLocalisable 𝓣 := by
  intro a ha K hK
  filter_upwards [h ha hK] with s hs h1 h2 m b hb hb' δ hδ
  obtain ⟨S, hS, hSb, hSK⟩ := hs h1 h2 m b hb hb' (δ / 2) (half_pos hδ)
  choose u M hu hlim using fun k => hlim (S k) (hS k)
  have hA := ha.isConnection
  let G (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
    .of fun j k => ∫ x, ⟪(u k n).toFun (a s) x, b j x⟫ ∂T.volume
  have hG : Tendsto G atTop (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_
    rw [Matrix.one_apply, ← hSb j k]
    refine tendsto_integral_of_dominated_convergence (fun x => M k * ‖b j x‖) (fun n => ?_)
      ((continuous_const.mul (hb j).1.continuous_norm).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (fun n => .of_forall fun x => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hlim k _ x (hA s)).1 n) (norm_nonneg _)))
            (.of_forall fun x => (hlim k _ x (hA s)).2.inner tendsto_const_nhds)
    exact ((u k n).integrable_inner (hA s) (hb j)).aestronglyMeasurable
  obtain ⟨hdet, hinv⟩ := tendsto_inv hG
  -- the combinations with the right products
  let w (n : ℕ) (k : Fin m) : SliceTerm F := combination (fun l => u l n) fun l => (G n)⁻¹ l k
  have hw (n : ℕ) (k : Fin m) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N) :
      (w n k).toFun A x = ∑ l, (G n)⁻¹ l k • (u l n).toFun A x := by
    rw [combination_toFun, Finset.sum_apply]
    rfl
  have hinv' (l k : Fin m) : Tendsto (fun n => (G n)⁻¹ l k) atTop (𝓝 (if l = k then 1 else 0)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinv l) k
  have hwS (k : Fin m) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hA : F.IsConnection A) (x : N) :
      Tendsto (fun n => (w n k).toFun A x) atTop (𝓝 ((S k).toFun A x)) := by
    have h3 := tendsto_finsetSum Finset.univ fun l (_ : l ∈ Finset.univ) =>
      (hinv' l k).smul (hlim l A x hA).2
    simpa [hw] using h3
  have hwM (k : Fin m) : ∀ᶠ n in atTop, ∀ t x, ‖(w n k).toFun (a t) x‖ ≤ ∑ l, 2 * (M l : ℝ) := by
    have h3 : ∀ᶠ n in atTop, ∀ l, |(G n)⁻¹ l k| ≤ 2 := eventually_all.2 fun l =>
      (hinv' l k).abs.eventually_le_const (by split_ifs <;> norm_num)
    filter_upwards [h3] with n hn t x
    rw [hw]
    refine norm_sum_le_of_le _ fun l _ => ?_
    rw [norm_smul]
    exact mul_le_mul (hn l) ((hlim l _ x (hA t)).1 n) (norm_nonneg _) zero_le_two
  have h3 : ∀ᶠ n in atTop, ∀ k, ∫ t in K, ∫ x, ‖(w n k).toFun (a t) x‖ ^ 2 ∂T.volume ≤ δ :=
    eventually_all.2 fun k => (tendsto_integral_norm_sq ha hK (hwM k) fun t x =>
      hwS k _ (hA t) x).eventually_le_const ((hSK k).trans_lt (half_lt_self hδ))
  obtain ⟨n, hn, hn'⟩ := (hdet.and h3).exists
  refine ⟨w n, fun k => h𝓣 _ _ fun l => hu l n, fun j k => ?_, hn'⟩
  have h4 : ∫ x, ⟪(w n k).toFun (a s) x, b j x⟫ ∂T.volume = (G n * (G n)⁻¹) j k := by
    simp only [hw, sum_inner, real_inner_smul_left]
    rw [integral_finsetSum _ fun l _ => ((u l n).integrable_inner (hA s) (hb j)).const_mul _,
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).trans (mul_comm _ _)
  rw [h4, Matrix.mul_nonsing_inv _ hn, Matrix.one_apply]

end SliceTerm

omit [CompactSpace N] in
/-- **Isomorphic bundles.** -/
theorem QuaternionBundle.IsTurn.areLocalisable {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F'.IsTurn F U b) {𝓢 : Set (SliceTerm F)}
    {𝓢' : Set (SliceTerm F')} (h𝓢 : SliceTerm.AreLocalisable 𝓢)
    (h' : ∀ S ∈ 𝓢, ∃ S' ∈ 𝓢', ∀ A, F.IsConnection A → ∀ x, S'.toFun (h.carry A) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun A x)) : SliceTerm.AreLocalisable 𝓢' := by
  intro a ha K hK
  obtain ⟨a, ha', rfl⟩ := h.exists_carry_eq ha
  have hU (x : N) (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v) = v := by simp [formMap_formMap]
  filter_upwards [h𝓢 ha' hK] with s hs h1 h2 m b hb hb' δ hδ
  -- the conditions hold for the other bundle
  have h3 (ξ) (hξ : F.IsTest ξ) (h0 : F.covForm (a s) ξ = 0) : ξ = 0 := by
    have h4 := h1 _ (h.isTest_symm_apply hξ) (by
      rw [h.covForm_carry_eq hξ, h0]
      exact funext fun x => map_zero _)
    exact funext fun x => (map_eq_zero_iff _ (U x).symm.injective).1 (congrFun h4 x)
  have h4 (ξ) (hξ : F.IsTest ξ) (h0 : F.covForm (a s) ξ = pathVelocity a s) : False := by
    refine h2 _ (h.isTest_symm_apply hξ) ?_
    rw [h.covForm_carry_eq hξ, h0]
    exact funext fun x => (h.pathVelocity_carry ha' s x).symm
  obtain ⟨S, hS, hSb, hSK⟩ := hs h3 h4 m (fun j x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b j x))
    (fun j => h.symm.isConnection_formMap (hb j)) (fun c ξ hξ h0 => by
      refine hb' c _ (h.isTest_symm_apply hξ) ?_
      rw [h.covForm_carry_eq hξ, h0]
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, hU]) δ hδ
  choose S' hS' hS'S using fun k => h' (S k) (hS k)
  refine ⟨S', hS', fun j k => ?_, fun k => ?_⟩
  · rw [← hSb j k]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hS'S k _ (ha'.isConnection s), PiLp.inner_apply, formMap_one_apply]
    exact Finset.sum_congr rfl fun i _ => (U x).symm.inner_map_eq_flip _ _
  · simp only [hS'S k _ (ha'.isConnection _), norm_formMap_one]
    exact hSK k

end FurtherProofs.Orbifold

/-
Complete lists of solutions with insertions persist.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.Held.RelativeSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PersistentInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedList

/-!
# Complete lists of solutions with insertions persist

Let a perturbation and insertions depend on finitely many parameters, and let there be a complete
list of solutions with insertions for one parameter, which are regular.  If the solutions with
insertions are compact modulo gauge transformations, then there are complete lists with the same
signs for all parameters near the given one.

## Main results

* `FurtherProofs.PropertyP.relSign_border_congr`: relative signs only depend on the conditions on
  the kernels.
* `FurtherProofs.PropertyP.IsSignedList.eventually_exists`: complete lists persist.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Relative signs only depend on the conditions on the kernels.** -/
theorem relSign_border_congr {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {D D' : E →L[ℝ] F} {l l₁ l' l₁' : E →L[ℝ] V}
    {m m' : W →L[ℝ] V} (h : (border D l m).IsInvertible) (h' : (border D' l' m').IsInvertible)
    (hl : ∀ x, D x = 0 → l₁ x = l x) (hl' : ∀ x, D' x = 0 → l₁' x = l' x)
    (hD : D' - D ∈ approximable E F) :
    relSign (border D l₁ m) (border D' l₁' m') = relSign (border D l m) (border D' l' m') := by
  have := FiniteDimensional.complete ℝ V
  have h1 := relSign_eq_of_paths (T := fun t => border D (l + t • (l₁ - l)) m)
    (T' := fun t => border D' (l' + t • (l₁' - l')) m')
    (by simpa using continuous_border_segment D 0 l (l₁ - l) m 0)
    (by simpa using continuous_border_segment D' 0 l' (l₁' - l') m' 0)
    (fun t _ => isInvertible_border_congr h fun x hx => by simp [hl x hx])
    (fun t _ => isInvertible_border_congr h' fun x hx => by simp [hl' x hx])
    fun t => border_sub_mem_approximable hD _ _ _ _
  simpa using h1.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  {hP : IsPerturbationPath P Q c}
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] {hC₁ : IsEmbedded he q C₁}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ' Φ} {F : ι → κ' → Set M}
  {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ} {α : Type*} [Finite α]
  {B : α → Fin 4 → M → ℍ[ℝ]} {y : α → ι → M} {ε : α → ℤ} {t₀ : Λ}

omit [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Fintype G] in
/-- Solutions near two which are not equivalent are not equivalent. -/
private theorem eventually_not_isGaugeEquivalent {z z' : SolutionSpace he P A₀}
    (h : ¬IsGaugeEquivalent e q z.form z'.form) {α : Type*} {𝓕 : Filter α}
    {y y' : α → SolutionSpace he P A₀} (hy : Tendsto y 𝓕 (𝓝 z)) (hy' : Tendsto y' 𝓕 (𝓝 z')) :
    ∀ᶠ a in 𝓕, (y a).time = (y' a).time → ¬IsGaugeEquivalent e q (y a).form (y' a).form := by
  obtain ⟨K, ε, -, hε, hK⟩ := exists_le_eLpNorm_gaugeTransform_sub he ht.out
    (fun i => (z.isSolution.isConnection i).1) (fun i => (z'.isSolution.isConnection i).1) h
  have h1 : Tendsto (fun a => edist z (y a) + edist (y' a) z') 𝓕 (𝓝 0) := by
    simpa [edist_comm] using
      (tendsto_iff_edist_tendsto_0.1 hy).add (tendsto_iff_edist_tendsto_0.1 hy')
  filter_upwards [h1.eventually_lt_const (ENNReal.coe_pos.2 hε)] with a ha ht' hg
  obtain ⟨g, hg⟩ := SolutionSpace.exists_smul_eq_iff.2 ⟨ht', hg⟩
  have h2 : (ε : ℝ≥0∞) ≤ edist (g • z) z' := by
    rw [SolutionSpace.edist_def]
    refine ((hK _ fun x _ => ⟨((g⁻¹).2.1.1 x).of_le (by simp), (g⁻¹).2.1.2.1 x, fun g' _ =>
      (g⁻¹).2.1.2.2 g' x⟩).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans ?_
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine (h2.trans ((edist_triangle _ (g • y a) _).trans ?_)).not_gt ha
  rw [edist_smul_left, hg]

variable (hC : C.IsFamily 2 F W φ)
  (hs : IsSignedList he (P t₀) (C.vary (W t₀) (φ t₀)) A₀ B y ε)
  (hcpt : ∀ (t : ℕ → Λ) (z : ℕ → (Fin 4 → M → ℍ[ℝ]) × (ι → M)), Tendsto t atTop (𝓝 t₀) →
    (∀ n, z n ∈ insertionsNear he (P (t n)) (C.vary (W (t n)) (φ (t n))) A₀) →
    ∃ (ψ : ℕ → ℕ) (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M), StrictMono ψ ∧ IsSolution he (P t₀) A ∧
      (∀ i, x i ∈ C.domain i) ∧ (C.vary (W t₀) (φ t₀)).value q A x = 0 ∧
      Tendsto (fun n => (z (ψ n)).2) atTop (𝓝 x) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (z (ψ n)).1) A (2⁻¹ ^ n))
include hC hs hcpt

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℝ Λ] [FiniteDimensional ℂ Φ]
  [Finite α] in
/-- Solutions with insertions for nearby parameters are close to those on the list. -/
private theorem eventually_exists_isGaugeEquivalent {Y : α → Λ → Fin 4 → M → ℍ[ℝ]}
    {p : α → Λ → ι → M} (h : ∀ k, ∀ᶠ w : SolutionSpace he P A₀ × (ι → M) in
      𝓝 (⟨t₀, B k, (hs.mem k).1.1, (hs.mem k).1.2⟩, y k),
        (C.vary (W w.1.time) (φ w.1.time)).value q w.1.form w.2 = 0 →
          IsGaugeEquivalent e q w.1.form (Y k w.1.time) ∧ w.2 = p k w.1.time) :
    ∀ᶠ t in 𝓝 t₀, ∀ w ∈ insertionsNear he (P t) (C.vary (W t) (φ t)) A₀, ∃ k,
      IsGaugeEquivalent e q w.1 (Y k t) ∧ w.2 = p k t := by
  by_contra hcon
  obtain ⟨t, htt, hnot⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hnot
  choose w hw hwn using hnot
  obtain ⟨ψ, A, x, hψ, hA, hx, h0, hwx, g, hg⟩ := hcpt t w htt hw
  choose hg L hL using hg
  have h2 : ∀ n, (2⁻¹ ^ n : ℝ≥0∞) ≠ ⊤ := fun n => ENNReal.pow_ne_top (by simp)
  have hwg := fun n => (hw (ψ n)).1.1.gaugeTransform (hg n) ht.out
  -- the limit is on the list
  obtain ⟨v, hv, hvA⟩ := IsGaugeEquivalent.symm (e := e) ⟨g 0, hg 0, rfl⟩
    (A := (w (ψ 0)).1) (q := q)
  have h3 : IsNear e (gaugeTransform e v A) A₀ := by
    have h4 := ((hL 0).isNear (h2 0) (hwg 0).isConnection hA.isConnection).gaugeTransform hv
    rw [hvA] at h4
    exact h4.symm.trans (hw (ψ 0)).1.2
  obtain ⟨k, ⟨hk, hxk⟩, -⟩ := hs.existsUnique (z := (gaugeTransform e v A, x))
    ⟨⟨hA.gaugeTransform hv ht.out, h3⟩, hx,
      hC.value_gaugeTransform_eq_zero ht.out he hA.isConnection hv h0⟩
  obtain ⟨u, hu, huA⟩ := IsGaugeEquivalent.trans ⟨v, hv, rfl⟩ hk
  -- so the solutions are close to one on the list
  have h5 : ∀ n, IsClose e (L n) (gaugeTransform e u (gaugeTransform e (g n) (w (ψ n)).1)) (B k)
      (2⁻¹ ^ n) := fun n => huA ▸ (hL n).gaugeTransform hu.2.1
  have hwu := fun n => (hwg n).gaugeTransform hu ht.out
  let Z : ℕ → SolutionSpace he P A₀ := fun n =>
    ⟨t (ψ n), _, hwu n, ((h5 n).isNear (h2 n) (hwu n).isConnection
      (hs.mem k).1.1.isConnection).trans (hs.mem k).1.2⟩
  have hZ : Tendsto (fun n => (Z n, (w (ψ n)).2)) atTop
      (𝓝 (⟨t₀, B k, (hs.mem k).1.1, (hs.mem k).1.2⟩, y k)) := by
    refine Tendsto.prodMk_nhds ?_ (hxk ▸ hwx)
    refine tendsto_iff_edist_tendsto_0.2 ?_
    have h6 : Tendsto (fun n : ℕ => (2⁻¹ ^ n : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
    have h7 := (tendsto_iff_edist_tendsto_0.1 (htt.comp hψ.tendsto_atTop)).max h6
    rw [max_self] at h7
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le)
      fun n => ?_
    rw [SolutionSpace.edist_def]
    exact max_le_max le_rfl (max_le ((h5 n).eLpNorm_le 2 (by simp)) ((h5 n).eLpNorm_le 4 (by simp)))
  obtain ⟨n, hn⟩ := (hZ.eventually (h k)).exists
  obtain ⟨h8, h9⟩ := hn (hC.value_gaugeTransform_eq_zero ht.out he (hwg n).isConnection hu
    (hC.value_gaugeTransform_eq_zero ht.out he (hw (ψ n)).1.1.isConnection (hg n) (hw (ψ n)).2.2))
  exact hwn (ψ n) k (.trans ⟨g n, hg n, rfl⟩ (.trans ⟨u, hu, rfl⟩ h8)) h9

/-- **Complete lists persist** for nearby parameters if the solutions with insertions are compact
modulo gauge transformations. -/
theorem IsSignedList.eventually_exists {m : ℤ} (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd m)
    (hc : ∀ m, ContDiff ℝ 2 (c m)) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hdom : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i)
    (happ : ∀ᶠ t in 𝓝 t₀, ∀ A ∈ solutionsNear he (P t) A₀, ∀ A' ∈ solutionsNear he (P t) A₀,
      ∀ D D', IsLinearization he (P t) A D → IsLinearization he (P t) A' D' →
        D' - D ∈ approximable _ _) :
    ∀ᶠ t in 𝓝 t₀, ∃ B' y', IsSignedList he (P t) (C.vary (W t) (φ t)) A₀ B' y' ε := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  set z : α → SolutionSpace he P A₀ := fun k => ⟨t₀, B k, (hs.mem k).1.1, (hs.mem k).1.2⟩
  choose T₀ hT₀ hinv using hs.isRegularInsertion
  choose Y p D l hY hp hYp hT huniq using fun k => SolutionSpace.exists_tendsto_insertion h hc hC
    hCP (z := z k) (fun i => (hdom i).2 ((hs.mem k).2.1 i)) (hT₀ k) (hinv k) hχ hτ (hs.mem k).2.2
  have happ₀ := happ.self_of_nhds
  -- the relative signs
  have hsign : ∀ k j, ∀ᶠ t in 𝓝 t₀, D j t - D k t ∈ approximable _ _ →
      relSign (border (D k t) (l k t) ((C.vary (W t) (φ t)).derivPoints q (Y k t).form (p k t)))
        (border (D j t) (l j t) ((C.vary (W t) (φ t)).derivPoints q (Y j t).form (p j t))) =
          ε k * ε j := fun k j => by
    have h1 := eventually_relSign_eq (hinv k) (hinv j) (border_sub_mem_approximable
      (happ₀ _ (hs.mem k).1 _ (hs.mem j).1 _ _ (hT₀ k).1 (hT₀ j).1) _ _ _ _)
    rw [hs.relSign_eq k j (hT₀ k) (hT₀ j)] at h1
    filter_upwards [((hT k).prodMk_nhds (hT j)).eventually h1] with t h2 h3
    exact h2 (border_sub_mem_approximable h3 _ _ _ _)
  -- different members
  have hne : ∀ k j, k ≠ j → ∀ᶠ t in 𝓝 t₀, (Y k t).time = (Y j t).time →
      IsGaugeEquivalent e q (Y k t).form (Y j t).form → p k t ≠ p j t := fun k j hkj => by
    by_cases hy : y k = y j
    · have h1 : ¬IsGaugeEquivalent e q (B k) (B j) := fun h2 =>
        hkj ((hs.existsUnique (hs.mem k)).unique ⟨.refl _, rfl⟩ ⟨h2, hy⟩)
      filter_upwards [eventually_not_isGaugeEquivalent (z := z k) (z' := z j) h1 (hY k) (hY j)]
        with t h2 h3 h4 using absurd h4 (h2 h3)
    · filter_upwards [not_frequently.1 fun h2 => hy
        (tendsto_nhds_unique_of_frequently_eq (hp k) (hp j) h2)] with t h2 _ _ using h2
  filter_upwards [happ, eventually_all.2 hYp, eventually_all.2 fun k => eventually_all.2 (hsign k),
    eventually_all.2 fun k => eventually_all.2 fun j => eventually_imp_distrib_left.2 (hne k j),
    eventually_all.2 fun k => (hT k).eventually (hinv k).eventually_nhds,
    eventually_all.2 fun k => eventually_all.2 fun i => (tendsto_pi_nhds.1 (hp k) i).eventually
      ((hdom i).1.mem_nhds ((hs.mem k).2.1 i)),
    eventually_exists_isGaugeEquivalent hC hs hcpt (Y := fun k t => (Y k t).form) huniq]
    with t h1 h2 h3 h4 h5 h6 h7
  have hmem : ∀ k, (Y k t).form ∈ solutionsNear he (P t) A₀ := fun k => by
    have h8 := (Y k t).isSolution
    rw [(h2 k).1] at h8
    exact ⟨h8, (Y k t).isNear⟩
  refine ⟨fun k => (Y k t).form, fun k => p k t, fun k => ⟨hmem k, h6 k, (h2 k).2.1⟩, fun k =>
    ⟨(D k t, l k t), (h2 k).2.2, h5 k⟩, fun {w} hw => ?_, fun k j D₁ D₂ l₁ l₂ h8 h9 => ?_⟩
  · obtain ⟨k, hk, hwk⟩ := h7 w hw
    exact ⟨k, ⟨hk, hwk⟩, fun j hj => by_contra fun hjk => h4 j k hjk ((h2 j).1.trans (h2 k).1.symm)
      (hj.1.symm.trans hk) (hj.2.symm.trans hwk)⟩
  · have key : ∀ k {D' l'}, IsInsertionLinearization (P t) (C.vary (W t) (φ t)) (Y k t).form (p k t)
        D' l' → D k t = D' ∧ ∀ J, D k t J = 0 → l' J = l k t J := fun k D' l' h' => by
      have h10 := (h2 k).2.2.isLinearization.eq hd h'.isLinearization
      refine ⟨h10, fun J hJ => ?_⟩
      have h11 := SolutionSpace.isLinearization_linearisation hP hN hA₀ hC₁ hd ht.out (Y k t)
      rw [(h2 k).1] at h11
      obtain ⟨w, hw⟩ := (Y k t).exists_hasValueOn hP hN hA₀ hC₁ hd (v := (0, J)) hC.isOpen_region
        (fun i => .of_forall (hCP i)) ((DFunLike.congr_fun
          ((h2 k).2.2.isLinearization.eq hd h11) J).symm.trans hJ)
      rw [(h2 k).2.2.eq_derivForm hJ hw, h'.eq_derivForm (h10 ▸ hJ) hw]
    obtain ⟨rfl, h10⟩ := key k h8
    obtain ⟨rfl, h11⟩ := key j h9
    have h12 := h1 _ (hmem k) _ (hmem j) _ _ h8.isLinearization h9.isLinearization
    rw [relSign_border_congr (h5 k) (h5 j) h10 h11 h12, h3 k j h12]

end FurtherProofs.PropertyP

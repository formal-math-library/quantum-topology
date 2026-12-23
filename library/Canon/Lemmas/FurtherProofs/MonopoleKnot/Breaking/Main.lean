/-
Sequences of monopole trajectories with bounded energy have broken limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Next
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Pieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Windows

/-!
# Broken limits of trajectories

## Main results

* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToBroken`: a subsequence converges, in one
  gauge, to a broken path.
-/

open scoped Manifold ContDiff
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **Broken limits.** -/
theorem IsMorse.exists_tendsToBroken {I : ℕ → Set ℝ} (hI : ∀ n, (I n).OrdConnected)
    (hI' : ∀ n, IsClosed (I n)) (hne : ∀ n, (I n).Nonempty) {E : ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hE : ∀ n, ∀ a ∈ I n, ∀ b ∈ I n, a ≤ b →
      IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) (z n) ∧
        ∫ t in (a - 2)..(b + 3), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) {M : ℕ}
    {σ : Fin M → ℕ → ℝ} (hσ : ∀ i n, σ i n ∈ I n)
    (hσ' : ∀ i j, i ≠ j → Tendsto (fun n => |σ i n - σ j n|) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ) (w : Fin N → ℝ → MonopoleFloer.Field Y)
        (x : Fin (N + 1) → MonopoleFloer.Field Y),
        (∀ i, IsSmoothFamily (w i)) ∧ (∀ i, IsSmoothField (x i)) ∧
        (∀ i, ∃ j, ∀ᶠ n in atTop, τ j n = σ i (φ n)) ∧
        TendsToBroken e (fun n => I (φ n)) τ (fun n t => gaugeField he u (g n) (z (φ n) t))
          w x := by
  obtain ⟨η₁, hη₁, hgauge⟩ := hM.exists_common_gauge hu hu0 hq
  obtain ⟨η₂, hη₂, hnear⟩ := hM.exists_forall_near hu hu0 hq
  obtain ⟨η₃, hη₃, hnear'⟩ := hM.exists_forall_near' hu hu0 hq
  have hz (n : ℕ) : IsSmoothFamily (z n) := by
    obtain ⟨s, hs⟩ := hne n
    exact (hE n s hs s hs le_rfl).1.1.1
  -- times where energy concentrates
  obtain ⟨φ₁, hφ₁, N, τ, hτ, hτ', hτσ, R, hR⟩ := exists_marks_ends
    (lt_min hη₁ (lt_min hη₂ hη₃)) hI' hne (f := fun n t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2)
    (fun n => (continuous_fieldNorm_family he
      (MonopoleFloer.isSmoothFamily_timeDeriv (hz n) 1) 0).pow 2) (fun n t => sq_nonneg _)
    (fun n a ha b hb hab => (hE n a ha b hb hab).2) hσ hσ'
  -- the windows of time
  obtain ⟨φ₂, hφ₂, J, hJ⟩ := exists_windows (K := fun i n => (fun s => τ i n + s) ⁻¹' I (φ₁ n))
    (fun i n => (hI _).preimage_mono fun _ _ h => by simpa using h)
    fun i n => by simpa using hτ i n
  have hJ0 (i : Fin (N + 1)) (χ : ℕ → ℕ) (hχ : Tendsto χ atTop atTop) (s : ℝ)
      (hs : ∀ᶠ n in atTop, τ i (φ₂ (χ n)) + s ∈ I (φ₁ (φ₂ (χ n)))) : s ∈ J i :=
    (hJ i).2.2.1 χ hχ s hs
  have hgap := eventually_add_le hτ'
  have hflow {n : ℕ} {a b c d : ℝ} (ha : a ∈ I n) (hb : b ∈ I n) (hc : min a b - 2 ≤ c)
      (hcd : c ≤ d) (hd : d ≤ max a b + 3) : IsFlowBetween he u q Ω E c d (z n) := by
    have h1 : min a b ∈ I n := by rcases min_choice a b with h | h <;> rwa [h]
    have h2 : max a b ∈ I n := by rcases max_choice a b with h | h <;> rwa [h]
    exact IsFlowBetween.mono (hE n _ h1 _ h2 min_le_max) hc hcd hd
  have hflow' (i : Fin (N + 1)) {a b : ℝ} (ha : a ∈ J i) (hb : b ∈ J i) (hab : a ≤ b) :
      ∀ᶠ n in atTop, IsFlowBetween he u q Ω E (τ i (φ₂ n) + (a - 1)) (τ i (φ₂ n) + (b + 1))
        (z (φ₁ (φ₂ n))) := by
    filter_upwards [(hJ i).2.2.2 a ha, (hJ i).2.2.2 b hb] with n ⟨r, hr, hra⟩ ⟨r', hr', hrb⟩
    refine hflow hr hr' ?_ (by linarith) ?_
    · linarith [min_le_left (τ i (φ₂ n) + r) (τ i (φ₂ n) + r'), (abs_le.1 hra).2]
    · linarith [le_max_right (τ i (φ₂ n) + r) (τ i (φ₂ n) + r'), (abs_le.1 hrb).1]
  -- quiet times
  have hquiet {n : ℕ} {s : ℝ} (hs : s ∈ I (φ₁ n)) (h : ∀ i, s ≤ τ i n - R ∨ τ i n + R ≤ s) :
      localEnergy e (z (φ₁ n)) s ≤ min η₁ (min η₂ η₃) :=
    (hR n s hs).1 fun i => by
      rcases h i with h | h
      · exact (le_sub_comm.1 h).trans (neg_sub s _ ▸ neg_le_abs _)
      · exact (le_sub_iff_add_le'.2 h).trans (le_abs_self _)
  have hJ1 (i : Fin N) : Ici 0 ⊆ J i.castSucc ∧ Iic 0 ⊆ J i.succ := by
    have h1 := i.castSucc_lt_succ
    refine ⟨fun s hs => hJ0 _ (fun n => n) tendsto_id s ?_,
      fun s hs => hJ0 _ (fun n => n) tendsto_id s ?_⟩
    · filter_upwards [hφ₂.tendsto_atTop.eventually (hgap s)] with n hn
      exact (hI _).out (hτ i.castSucc _) (hτ i.succ _) ⟨by linarith [mem_Ici.1 hs], hn _ _ h1⟩
    · filter_upwards [hφ₂.tendsto_atTop.eventually (hgap (-s))] with n hn
      exact (hI _).out (hτ i.castSucc _) (hτ i.succ _)
        ⟨by linarith [hn _ _ h1], by linarith [mem_Iic.1 hs]⟩
  have hord : ∀ᶠ n in atTop, ∀ {i j : Fin (N + 1)}, i ≤ j → τ i n ≤ τ j n := by
    filter_upwards [hgap 0] with n hn i j hij
    exact hij.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => by linarith [hn i j h]
  obtain ⟨φ₃, hφ₃, g, hg, hw⟩ := hgauge (z := fun n => z (φ₁ (φ₂ n))) (τ := fun i n => τ i (φ₂ n))
    (J := J) (le_max_right R 3) (fun n => hz _) (fun i => ⟨(hJ i).1, (hJ i).2.1, 0, hJ0 i
      (fun n => n) tendsto_id 0 (.of_forall fun n => by simpa using hτ i (φ₂ n))⟩)
    (fun i a ha b hb hab => hflow' i ha hb hab) fun i => by
      have h1 := i.castSucc_lt_succ
      refine ⟨(hJ1 i).1, (hJ1 i).2, (hτ' _ _ h1).comp hφ₂.tendsto_atTop, ?_⟩
      filter_upwards [hφ₂.tendsto_atTop.eventually hord] with n h2
      have h3 := le_max_left R 3
      have h4 := le_max_right R 3
      refine ⟨hflow (hτ i.castSucc _) (hτ i.succ _)
        (by linarith [min_le_left (τ i.castSucc (φ₂ n)) (τ i.succ (φ₂ n))]) (h2 h1.le)
          (by linarith [le_max_right (τ i.castSucc (φ₂ n)) (τ i.succ (φ₂ n))]), fun t ht =>
            (hquiet ((hI _).out (hτ i.castSucc _) (hτ i.succ _)
              ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun j => ?_).trans (min_le_left _ _)⟩
      rcases le_or_gt j i.castSucc with hj | hj
      · exact .inr (by linarith [h2 hj, ht.1])
      · exact .inl (by linarith [h2 (Fin.castSucc_lt_iff_succ_le.1 hj), ht.2])
  choose w hw hlim using hw
  have hφ := (hφ₂.comp hφ₃).tendsto_atTop
  set φ := fun n => φ₁ (φ₂ (φ₃ n))
  set T := fun i n => τ i (φ₂ (φ₃ n))
  set Z := fun n t => gaugeField he u (g n) (z (φ n) t)
  have hZ (n : ℕ) : IsSmoothFamily (Z n) := isSmoothFamily_gaugeField he hu hu0 (hz _)
    (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  have hT : ∀ᶠ n in atTop, ∀ {i j : Fin (N + 1)}, i ≤ j → T i n ≤ T j n := hφ.eventually hord
  have hZE (i : Fin (N + 1)) (a : ℝ) (ha : a ∈ J i) (b : ℝ) (hb : b ∈ J i) (hab : a ≤ b) :
      ∀ᶠ n in atTop, IsFlowBetween he u q Ω E (T i n + a) (T i n + b) (Z n) := by
    filter_upwards [hφ₃.tendsto_atTop.eventually (hflow' i ha hb hab)] with n hn
    exact (hn.gaugeField hu hu0 hq hM.toIsRegion (hg n)).mono (by linarith) (by linarith)
      (by linarith)
  have hZq {n : ℕ} {s : ℝ} (hs : s ∈ I (φ n)) (h : ∀ i, s ≤ T i n - R ∨ T i n + R ≤ s) :
      localEnergy e (Z n) s ≤ min η₂ η₃ :=
    (localEnergy_gaugeField (hz _) hu0 (hg n) s).trans_le ((hquiet hs h).trans (min_le_right _ _))
  have hZI {n : ℕ} {a b c d : ℝ} (ha : a ∈ I (φ n)) (hb : b ∈ I (φ n)) (hab : a ≤ b)
      (hc : a - 2 ≤ c) (hd : d ≤ b + 3) : IsFlowIn he u q Ω (Icc c d) (Z n) :=
    (IsFlowBetween.gaugeField hu hu0 hq (hE _ a ha b hb hab) hM.toIsRegion (hg n)).1.mono
      (Icc_subset_Icc hc hd)
  have hR0 := le_max_left R 0
  have hR0' := le_max_right R 0
  have hb (i : Fin (N + 2)) : ∃ x, IsSmoothField x ∧ ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ S : ℝ,
      ∀ᶠ n in atTop, ∀ s ∈ I (φ n), (∀ j : Fin (N + 1), j.castSucc < i → T j n + S ≤ s) →
        (∀ j : Fin (N + 1), i ≤ j.castSucc → s ≤ T j n - S) → fieldNorm e k (Z n s - x) ≤ ε := by
    refine Fin.cases ?_ (fun j => ?_) i
    · by_cases hJj : Iic 0 ⊆ J 0
      · obtain ⟨x, hx, hwx⟩ := (hM.exists_tendsToField_of_tendsToPath hu hu0 hq (hJ 0).2.1 hZ (hw 0)
          (hlim 0) (hZE 0)).2 hJj
        refine ⟨x, hx, fun k ε hε => ?_⟩
        obtain ⟨S, hS⟩ :=
          hnear' Z (T 0) (w 0) x hZ (hw 0) hx ((hlim 0).mono hJj) hwx (max R 0) k ε hε
        refine ⟨|S| + max R 0, ?_⟩
        filter_upwards [hS, hT] with n h1 h2 s hs _ h3
        have hS0 := le_abs_self S
        have hs0 := h3 0 (Fin.zero_le _)
        obtain ⟨a, ha, has⟩ := not_bddBelow_iff.1
          ((hR _ s hs).2.1 fun i => by linarith [h3 i (Fin.zero_le _), abs_nonneg S]) (s - |S|)
        refine h1 a (hZI ha (hτ 0 _) (by linarith [abs_nonneg S]) le_rfl (by linarith))
          (fun t ht => (hZq ((hI _).out ha (hτ 0 _) ⟨ht.1, by linarith [ht.2]⟩) fun i =>
            .inl (by linarith [h2 (Fin.zero_le i), ht.2])).trans (min_le_right _ _)) s
              ⟨by linarith, by linarith⟩
      · have h1 : ∀ᶠ n in atTop, BddBelow (I (φ n)) := by
          by_contra h1
          obtain ⟨χ, hχ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
          refine hJj fun s hs => hJ0 0 (fun n => φ₃ (χ n)) (hφ₃.comp hχ).tendsto_atTop s
            (.of_forall fun n => ?_)
          obtain ⟨a, ha, has⟩ := not_bddBelow_iff.1 (h2 n) (T 0 (χ n) + s)
          exact (hI _).out ha (hτ 0 _) ⟨has.le, by linarith [mem_Iic.1 hs]⟩
        refine ⟨0, ⟨contMDiff_const, contMDiff_const⟩, fun k ε hε => ⟨R, ?_⟩⟩
        filter_upwards [h1] with n h1 s hs _ h2
        exact absurd h1 ((hR _ s hs).2.1 fun i => h2 i (Fin.zero_le _))
    · by_cases hJj : Ici 0 ⊆ J j
      · obtain ⟨x, hx, hwx⟩ := (hM.exists_tendsToField_of_tendsToPath hu hu0 hq (hJ j).2.1 hZ (hw j)
          (hlim j) (hZE j)).1 hJj
        refine ⟨x, hx, fun k ε hε => ?_⟩
        obtain ⟨S, hS⟩ :=
          hnear Z (T j) (w j) x hZ (hw j) hx ((hlim j).mono hJj) hwx (max R 0) k ε hε
        refine ⟨|S| + max R 0, ?_⟩
        filter_upwards [hS, hT] with n h1 h2 s hs h3 h4
        have hS0 := le_abs_self S
        have hsj := h3 j j.castSucc_lt_succ
        obtain ⟨b, hb, hbs, hbT⟩ : ∃ b ∈ I (φ n), s + |S| ≤ b ∧
            ∀ j', j < j' → b ≤ T j' n - max R 0 := by
          rcases j.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
          · have h5 := h4 i.succ i.succ_castSucc.le
            exact ⟨T i.succ n - max R 0, (hI _).out (hτ i.castSucc _) (hτ i.succ _)
              ⟨by linarith [abs_nonneg S], by linarith⟩, by linarith, fun j' hj' => by
                linarith [h2 (Fin.castSucc_lt_iff_succ_le.1 hj')]⟩
          · obtain ⟨b, hb, hsb⟩ := not_bddAbove_iff.1 ((hR _ s hs).2.2 fun i => by
              linarith [h3 i i.castSucc_lt_last, abs_nonneg S]) (s + |S|)
            exact ⟨b, hb, hsb.le, fun j' hj' => absurd hj' (Fin.le_last j').not_gt⟩
        refine h1 b (hZI (hτ j _) hb (by linarith [abs_nonneg S]) (by linarith) le_rfl)
          (fun t ht => (hZq ((hI _).out (hτ j _) hb ⟨by linarith [ht.1], ht.2⟩)
            fun i => ?_).trans (min_le_left _ _)) s ⟨by linarith, by linarith⟩
        rcases le_or_gt i j with hi | hi
        · exact .inr (by linarith [h2 hi, ht.1])
        · exact .inl (by linarith [hbT i hi, ht.2])
      · obtain rfl : j = Fin.last N := by
          rcases j.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | h
          · exact absurd (hJ1 i).1 hJj
          · exact h
        have h1 : ∀ᶠ n in atTop, BddAbove (I (φ n)) := by
          by_contra h1
          obtain ⟨χ, hχ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
          refine hJj fun s hs => hJ0 _ (fun n => φ₃ (χ n)) (hφ₃.comp hχ).tendsto_atTop s
            (.of_forall fun n => ?_)
          obtain ⟨b, hb, hsb⟩ := not_bddAbove_iff.1 (h2 n) (T (Fin.last N) (χ n) + s)
          exact (hI _).out (hτ (Fin.last N) _) hb ⟨by linarith [mem_Ici.1 hs], hsb.le⟩
        refine ⟨0, ⟨contMDiff_const, contMDiff_const⟩, fun k ε hε => ⟨R, ?_⟩⟩
        filter_upwards [h1] with n h1 s hs h2 _
        exact absurd h1 ((hR _ s hs).2.2 fun i => h2 i i.castSucc_lt_last)
  choose x hx hbetween using hb
  refine ⟨φ, (hφ₁.comp hφ₂).comp hφ₃, g, hg, N + 1, T, w, x, hw, hx, fun i => ?_,
    fun i n => hτ i _, fun i j hij => (hτ' i j hij).comp hφ,
    fun i => (hlim i).mono fun s hs => hJ0 i φ₃ hφ₃.tendsto_atTop s hs, fun k ε hε => ?_⟩
  · obtain ⟨j, hj⟩ := hτσ i
    exact ⟨j, hφ.eventually hj⟩
  · choose S hS using fun i => hbetween i k ε hε
    refine ⟨∑ i, |S i|, ?_⟩
    filter_upwards [eventually_all.2 hS] with n hn i s hs h1 h2
    have h3 : S i ≤ ∑ i, |S i| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact hn i s hs (fun j hj => by linarith [h1 j hj]) fun j hj => by linarith [h2 j hj]

end FurtherProofs.MonopoleKnot

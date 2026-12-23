/-
Chains of discs in growing bands where the translated structures have limits.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.BandChain
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Translates

/-!
# Chains in bands with asymptotic structures

Let solutions on bands `L n ≤ t ≤ U n` of the strip, whose lengths tend to infinity, solve the
equations of structures whose translates deep in the bands subconverge to members of a family, and
have bounded Dirichlet integral.  Then a subsequence has windows deep in the bands in which it
converges, off points of concentration, to solutions for such members; deep in the bands and away
from the windows little is carried and every slice is near one common point of the two boundary
sets.  For structures that equal a path in the bands this is
`FloerAnalysis.IsStripTarget.exists_band_chain`.

## Main results

* `FurtherProofs.FloerNaturality.exists_band_quiet`: the slices in quiet intervals.
* `FurtherProofs.FloerNaturality.exists_band_chain`: the chain.
-/

open Filter Set Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  {T₀ T₁ : Set X} {e : X → W} (T : IsStripTarget (E := E) T₀ T₁ e)
  {κ : Type*} {G : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (hG : IsStructureFamily T₀ T₁ G) {D : ℕ → Set (ℝ × ℝ)} {L U : ℕ → ℝ}
  (hwin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc (L n) (U n) →
    closedBall z 1 ⊆ D n)
  {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D n) (v n))
  (hJ : HasTranslateLimits (deepTimes L U) J G) {A : ℝ}
  (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) {q : ℝ} (hq : 0 < q)
  (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ n z, closedBall z r ⊆ D n →
    squareIntegral (e ∘ v n) z r < ENNReal.ofReal q →
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)

include T hG hwin hv hJ hA hq hbd in
/-- **Quiet intervals deep in the bands.**  Where solutions carry little in an interval of time
deep in the bands, the slice in its middle is near one common point of the boundary sets: else
translates would have a limit that is quiet there, without points of concentration on that
slice. -/
theorem exists_band_quiet {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ > 0, ∀ θ' ≤ θ, ∃ R' : ℝ, ∀ᶠ n in atTop, ∀ t, L n + R' ≤ t → t ≤ U n - R' →
      dirichletIntegral (e ∘ v n) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal θ' →
        ∃ o ∈ T₀ ∩ T₁, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v n (s, t))) (e o) < ρ := by
  obtain ⟨q', hq', hbdu⟩ := exists_quantum_deriv_bound T hG
  obtain ⟨θ₁, hθ₁, hquiet⟩ := exists_quiet_window T hq' hbdu (half_pos hρ)
  refine ⟨min θ₁ (q / 2), lt_min hθ₁ (half_pos hq), fun θ' hθ' => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨χ, hχ, hbad⟩ := extraction_forall_of_frequently fun k : ℕ => hno k
  choose t ht ht' hsmall hfar using hbad
  obtain ⟨ψ, i, B, w, hψ, -, hw, -, hl⟩ := exists_subseq_translate_limit T hG hwin hv hJ hA hq
    hbd (χ := χ) (τ := t) (tendsto_deepTimes_iff.2 ⟨hχ.tendsto_atTop,
      tendsto_atTop_mono (fun k => le_sub_iff_add_le'.2 (ht k)) tendsto_natCast_atTop_atTop,
      tendsto_atTop_mono (fun k => le_sub_comm.1 (ht' k)) tendsto_natCast_atTop_atTop⟩)
  have hshift : ∀ k, dirichletIntegral (fun z => e (v (χ (ψ k)) (z.1, z.2 + t (ψ k))))
      (Ioc (-2) 2) ≤ ENNReal.ofReal θ' := fun k =>
    (dirichletIntegral_translate (e ∘ v (χ (ψ k))) (t (ψ k)) (-2) 2).trans_le
      (by rw [← sub_eq_add_neg]; exact hsmall (ψ k))
  obtain ⟨o, ho, hd⟩ := hquiet i w hw
    (((hl.dirichletIntegral_le_liminf measurableSet_Ioc).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hshift))).trans
        (ENNReal.ofReal_le_ofReal (hθ'.trans (min_le_left _ _))))
  -- no concentration on the middle slice
  have hB : ∀ z ∈ B, z.2 ≠ 0 := fun z hz h0 => by
    obtain ⟨k, hk⟩ := (hl.concentrates z hz 1 one_pos).exists
    have hle : squareIntegral (fun z => e (v (χ (ψ k)) (z.1, z.2 + t (ψ k)))) z 1 ≤
        ENNReal.ofReal θ' :=
      ((squareIntegral_le_dirichletIntegral _ (a := -1) (b := 1)
          (le_sub_iff_add_le.2 (le_of_le_of_eq (by norm_num) h0.symm))
          (add_le_of_nonpos_of_le h0.le (by norm_num))).trans
        (lintegral_mono_set (prod_mono subset_rfl fun x (hx : x ∈ Icc (-1 : ℝ) 1) =>
          (⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans one_le_two⟩ : x ∈ Ioc (-2 : ℝ) 2)))).trans
              (hshift k)
    exact absurd (hk.trans hle) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hq).2 (
      hθ'.trans_lt ((min_le_right θ₁ (q / 2)).trans_lt (half_lt_self hq)))))
  have hK : IsCompact ((fun s : ℝ => (s, (0 : ℝ))) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  have hsub : (fun s : ℝ => (s, (0 : ℝ))) '' Icc 0 1 ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨hs, mem_univ _⟩, fun h => hB _ h rfl⟩
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hl.tendsto.mono hsub))
    (ρ / 2) (half_pos hρ)).exists
  obtain ⟨s, hs, hge⟩ := hfar (ψ k) o ho
  have h1 := hk _ (mem_image_of_mem _ hs)
  simp only [Function.comp_apply, zero_add] at h1
  linarith [dist_triangle_left (e (v (χ (ψ k)) (s, t (ψ k)))) (e o) (e (w (s, 0))), hd s hs]

include T hG hwin hv hJ hA hq hbd in
set_option maxHeartbeats 1000000 in
/-- **The chain in the bands.**  Where the lengths of the bands tend to infinity, a subsequence has
windows, in order, drifting apart and moving away from the ends of the bands, with solutions for
members of `G`, the limits of the structures there, as punctured limits.  At a distance at least
`R₁` from the ends of the bands and from all windows, intervals of length four carry at most `η` and
the slices are `ρ`-near one point in each gap; the limit in a window runs from the point of the gap
below it to that of the gap above it. -/
theorem exists_band_chain (hLU : Tendsto (fun n => U n - L n) atTop atTop) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (g : Fin m → κ) (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X) (R₁ : ℝ), StrictMono ψ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      (∀ i, Tendsto (fun n => c n i - L (ψ n)) atTop atTop) ∧
      (∀ i, Tendsto (fun n => U (ψ n) - c n i) atTop atTop) ∧
      (∀ i, IsTranslateLimit (fun n => J (ψ n)) (fun n => c n i) (G (g i)) ∧
        IsStripSolution T₀ T₁ (G (g i)) univ (w i) ∧
        dirichletIntegral (e ∘ w i) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n i))) q (B i) (e ∘ w i)) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧
      (∀ i, (∀ ε > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R'),
          dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
        ∀ ε > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R',
          dist (e (w i z)) (e (p i.succ)) < ε) ∧
      (∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), L (ψ n) + R₁ ≤ t → t ≤ U (ψ n) - R₁ →
        (∀ i, i.castSucc < j → c n i + R₁ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₁) →
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (ψ n) (s, t))) (e (p j)) < ρ) ∧
      ∀ᶠ n in atTop, ∀ t, L (ψ n) + R₁ ≤ t → t ≤ U (ψ n) - R₁ →
        (∀ i, R₁ ≤ |t - c n i|) →
        dirichletIntegral (e ∘ v (ψ n)) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal η := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_contra hgoal
  obtain ⟨ρ', hρ', hρρ, hsep⟩ := exists_separation (T.finite_inter.image e) hρ
  have heq : ∀ o ∈ T₀ ∩ T₁, ∀ o' ∈ T₀ ∩ T₁, ∀ y : W, dist y (e o) < ρ' → dist y (e o') < ρ' →
      o = o' := fun o ho o' ho' y h h' => T.isClosedEmbedding.injective
    (hsep _ (mem_image_of_mem e ho) _ (mem_image_of_mem e ho')
      (by linarith [dist_triangle_left (e o) (e o') y]))
  obtain ⟨θ₁, hθ₁, hquiet⟩ := exists_band_quiet T hG hwin hv hJ hA hq hbd
    (half_pos hρ')
  obtain ⟨R', hnearAll⟩ := hquiet _ (min_le_left θ₁ η)
  obtain ⟨φ, k, c₀, R₀, hφ, hgap₀, hfar₀⟩ :=
    exists_complete_windows (θ := min θ₁ η) (lt_min hθ₁ hη) (f := fun n => e ∘ v n) hA
  -- every centre moves deep into the bands or stays near an end, and has a limit if it moves
  let c' : ℕ → ℕ → ℝ := fun i n => if h : i < k then c₀ n ⟨i, h⟩ else 0
  obtain ⟨χ, hχ, hcases⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i,
      (∃ M : ℝ, ∀ᶠ n in atTop,
          c' i (χ n) - L (φ (χ n)) ≤ M ∨ U (φ (χ n)) - c' i (χ n) ≤ M) ∨
        Tendsto (fun n => c' i (χ n) - L (φ (χ n))) atTop atTop ∧
        Tendsto (fun n => U (φ (χ n)) - c' i (χ n)) atTop atTop ∧ ∃ g B w,
          IsTranslateLimit (fun n => J (φ (χ n))) (fun n => c' i (χ n)) (G g) ∧
          IsStripSolution T₀ T₁ (G g) univ w ∧
          dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A ∧
          IsPuncturedLimit (fun n z => e (v (φ (χ n)) (z.1, z.2 + c' i (χ n)))) q B (e ∘ w) := by
    refine exists_subseq_forall (fun i χ hχ => ?_) fun i χ χ' ν hQ hν hev => ?_
    · have hbd' : ∀ {f : ℕ → ℝ}, (Tendsto f atTop atBot ∨ ∃ s, Tendsto f atTop (𝓝 s)) →
          ∃ M : ℝ, ∀ᶠ n in atTop, f n ≤ M := fun h => h.elim
        (fun h => ⟨0, h.eventually_le_atBot 0⟩) fun ⟨s, h⟩ =>
          ⟨s + 1, (h.eventually_lt_const (lt_add_one s)).mono fun _ h => h.le⟩
      obtain ⟨θ, hθ, h | h⟩ :=
        exists_subseq_tendsto_trichotomy fun n => c' i (χ n) - L (φ (χ n))
      swap
      · obtain ⟨M, hM⟩ := hbd' h
        exact ⟨θ, hθ, Or.inl ⟨M, hM.mono fun n hn => Or.inl hn⟩⟩
      obtain ⟨θ', hθ', h' | h'⟩ := exists_subseq_tendsto_trichotomy
        fun n => U (φ (χ (θ n))) - c' i (χ (θ n))
      swap
      · obtain ⟨M, hM⟩ := hbd' h'
        exact ⟨θ ∘ θ', hθ.comp hθ', Or.inl ⟨M, hM.mono fun n hn => Or.inr hn⟩⟩
      obtain ⟨ψ, g, B, w, hψ, hg, hw, hwA, hl⟩ := exists_subseq_translate_limit T hG hwin hv hJ
        hA hq hbd (χ := fun n => φ (χ (θ (θ' n)))) (τ := fun n => c' i (χ (θ (θ' n))))
        (tendsto_deepTimes_iff.2 ⟨(hφ.comp (hχ.comp (hθ.comp hθ'))).tendsto_atTop,
          h.comp hθ'.tendsto_atTop, h'⟩)
      exact ⟨θ ∘ θ' ∘ ψ, hθ.comp (hθ'.comp hψ), Or.inr ⟨h.comp (hθ'.comp hψ).tendsto_atTop,
        h'.comp hψ.tendsto_atTop, g, B, w, hg, hw, hwA, hl⟩⟩
    · rcases hQ with ⟨M, hM⟩ | ⟨ht, ht', g, B, w, hg, hw, hwA, hl⟩
      · exact Or.inl ⟨M, ((hν.eventually hM).and hev).mono fun n hn => by rw [hn.2]; exact hn.1⟩
      · exact Or.inr ⟨(ht.comp hν).congr' (hev.mono fun n hn => by simp [hn]),
          (ht'.comp hν).congr' (hev.mono fun n hn => by simp [hn]), g, B, w,
          hg.of_eventually_eq hν (hev.mono fun n hn => by simp only [hn, and_self]), hw, hwA,
          hl.of_eventually_eq hν (hev.mono fun n hn => by simp only [hn])⟩
  set moving : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ¬ ∃ M : ℝ,
    ∀ᶠ n in atTop, c' i (χ n) - L (φ (χ n)) ≤ M ∨ U (φ (χ n)) - c' i (χ n) ≤ M
  set m := moving.card
  set ι : Fin m ↪o Fin k := moving.orderEmbOfFin rfl
  set ψ₀ : ℕ → ℕ := φ ∘ χ
  set c : ℕ → Fin m → ℝ := fun n i => c₀ (χ n) (ι i)
  have hc' : ∀ i n, c' (ι i : Fin k) (χ n) = c n i := fun i n => by simp [c', c]
  have hmov : ∀ i, Tendsto (fun n => c' (ι i : Fin k) (χ n) - L (ψ₀ n)) atTop atTop ∧
      Tendsto (fun n => U (ψ₀ n) - c' (ι i : Fin k) (χ n)) atTop atTop ∧ ∃ g B w,
      IsTranslateLimit (fun n => J (φ (χ n))) (fun n => c' (ι i : Fin k) (χ n)) (G g) ∧
      IsStripSolution T₀ T₁ (G g) univ w ∧
      dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A ∧
      IsPuncturedLimit (fun n z => e (v (φ (χ n)) (z.1, z.2 + c' (ι i : Fin k) (χ n)))) q B
        (e ∘ w) := fun i =>
    (hcases _).resolve_left (Finset.mem_filter.1 (moving.orderEmbOfFin_mem rfl i)).2
  simp only [hc'] at hmov
  choose hmoves hmoves' g B w hg hw hwA hl using hmov
  have hgap : ∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop := fun i j hij =>
    (hgap₀ _ _ (ι.strictMono hij)).comp hχ.tendsto_atTop
  -- windows that stay near an end
  obtain ⟨M₀, hbehind⟩ : ∃ M₀ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin k, i ∉ moving →
      c₀ (χ n) i - L (ψ₀ n) ≤ M₀ ∨ U (ψ₀ n) - c₀ (χ n) i ≤ M₀ := by
    have hM : ∀ i : Fin k, ∃ M : ℝ, i ∉ moving → ∀ᶠ n in atTop,
        c₀ (χ n) i - L (ψ₀ n) ≤ M ∨ U (ψ₀ n) - c₀ (χ n) i ≤ M := fun i => by
      by_cases hi : i ∈ moving
      · exact ⟨0, fun h => absurd hi h⟩
      · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ n in atTop,
            c' i (χ n) - L (φ (χ n)) ≤ M ∨ U (φ (χ n)) - c' i (χ n) ≤ M := by
          by_contra hno
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩)
        exact ⟨M, fun _ => hM.mono fun n hn => by simpa [c', ψ₀] using hn⟩
    choose M hM using hM
    obtain ⟨M₀, hM₀⟩ := Finite.exists_le M
    refine ⟨M₀, eventually_all.2 fun i => ?_⟩
    by_cases hi : i ∈ moving
    · exact Eventually.of_forall fun n h => absurd hi h
    · exact (hM i hi).mono fun n hn _ =>
        hn.imp (fun h => h.trans (hM₀ i)) fun h => h.trans (hM₀ i)
  -- the ends of the limits
  obtain ⟨q', hq', hbdu⟩ := exists_quantum_deriv_bound T hG
  choose la hla lb hlb hga hgb using fun i => exists_ends_of_finite_energy T hq' hbdu (hw i)
    ((hwA i).trans_lt ENNReal.ofReal_lt_top).ne
  -- how deep, and how far from the centres
  obtain ⟨R₁, ⟨hR₁R', hR₁₀, hR₁M, hR₁0⟩, hB₁, hga₁, hgb₁⟩ : ∃ R₁,
      (R' ≤ R₁ ∧ R₀ < R₁ ∧ M₀ + R₀ < R₁ ∧ 0 ≤ R₁) ∧
      (∀ i, ∀ z ∈ B i, |z.2| < R₁) ∧
      (∀ i, dist (e (w i (0, -R₁))) (e (la i)) < ρ' / 4) ∧
      ∀ i, dist (e (w i (0, R₁))) (e (lb i)) < ρ' / 4 := by
    have h1 : ∀ᶠ R₁ in atTop, R' ≤ R₁ ∧ R₀ < R₁ ∧ M₀ + R₀ < R₁ ∧ 0 ≤ R₁ :=
      (eventually_ge_atTop R').and ((eventually_gt_atTop R₀).and
        ((eventually_gt_atTop (M₀ + R₀)).and (eventually_ge_atTop 0)))
    have h2 : ∀ᶠ R₁ in atTop, ∀ i, ∀ z ∈ B i, |z.2| < R₁ := eventually_all.2 fun i =>
      (hl i).finite.eventually_all.2 fun z _ => eventually_gt_atTop _
    have h3 : ∀ᶠ R₁ : ℝ in atTop, ∀ i, dist (e (w i (0, -R₁))) (e (la i)) < ρ' / 4 :=
      eventually_all.2 fun i => by
        obtain ⟨r, hr⟩ := hga i (ρ' / 4) (by positivity)
        filter_upwards [eventually_ge_atTop r] with R₁ h
        exact hr (0, -R₁) ⟨h0, neg_le_neg h⟩
    have h4 : ∀ᶠ R₁ : ℝ in atTop, ∀ i, dist (e (w i (0, R₁))) (e (lb i)) < ρ' / 4 :=
      eventually_all.2 fun i => by
        obtain ⟨r, hr⟩ := hgb i (ρ' / 4) (by positivity)
        filter_upwards [eventually_ge_atTop r] with R₁ h
        exact hr (0, R₁) ⟨h0, h⟩
    exact (h1.and (h2.and (h3.and h4))).exists
  -- deep and away from the windows little is carried
  have hsmall : ∀ᶠ n in atTop, ∀ t, L (ψ₀ n) + R₁ ≤ t → t ≤ U (ψ₀ n) - R₁ →
      (∀ i, R₁ ≤ |t - c n i|) →
      dirichletIntegral (e ∘ v (ψ₀ n)) (Ioc (t - 2) (t + 2)) ≤ ENNReal.ofReal (min θ₁ η) := by
    filter_upwards [hχ.tendsto_atTop.eventually hfar₀, hbehind] with n hn hb t ht ht' hd
    refine hn t fun i => ?_
    by_cases hi : i ∈ moving
    · obtain ⟨i', rfl⟩ : ∃ i', ι i' = i := by
        have : i ∈ Set.range ι := by simpa [ι, Finset.range_orderEmbOfFin] using hi
        exact this
      exact hR₁₀.trans_le (hd i')
    · rcases hb i hi with h | h
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith))
  let InGap : ℕ → Fin (m + 1) → ℝ → Prop := fun n j t =>
    (L (ψ₀ n) + R₁ ≤ t ∧ t ≤ U (ψ₀ n) - R₁) ∧
    (∀ i, i.castSucc < j → c n i + R₁ ≤ t) ∧ ∀ i, j ≤ i.castSucc → t ≤ c n i - R₁
  have hnear : ∀ᶠ n in atTop, ∀ j t, InGap n j t →
      ∃ o ∈ T₀ ∩ T₁, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (ψ₀ n) (s, t))) (e o) < ρ' / 2 := by
    filter_upwards [hsmall, (hφ.comp hχ).tendsto_atTop.eventually hnearAll] with n hs hn j t ht
    refine hn t (show L (ψ₀ n) + R' ≤ t from (add_le_add le_rfl hR₁R').trans ht.1.1)
      (show t ≤ U (ψ₀ n) - R' from ht.1.2.trans (sub_le_sub le_rfl hR₁R'))
          (hs t ht.1.1 ht.1.2 fun i => ?_)
    rcases lt_or_ge i.castSucc j with h | h
    · exact le_abs.2 (Or.inl (le_sub_iff_add_le'.2 (ht.2.1 i h)))
    · exact le_abs.2 (Or.inr (le_neg.2 (sub_le_iff_le_add'.2 (ht.2.2 i h))))
  -- one point serves a whole gap
  have hline : ∀ n, ContinuousOn (fun τ => e (v (ψ₀ n) (0, τ)))
      (Icc (L (ψ₀ n)) (U (ψ₀ n))) := fun n => by
    have hc : ContinuousOn (e ∘ v (ψ₀ n)) (S ∩ D (ψ₀ n)) :=
      ((hv (ψ₀ n)).contDiffOn_embedding T.contMDiff).continuousOn.mono fun z hz => hz
    exact hc.comp (f := fun τ : ℝ => ((0 : ℝ), τ))
      (continuous_const.prodMk continuous_id).continuousOn fun τ hτ =>
        ⟨⟨h0, mem_univ τ⟩, hwin _ (0, τ) ⟨h0, mem_univ τ⟩ hτ (mem_closedBall_self zero_le_one)⟩
  have hconst : ∀ᶠ n in atTop, ∀ j t t', InGap n j t → InGap n j t' → ∀ o ∈ T₀ ∩ T₁,
      (∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (ψ₀ n) (s, t))) (e o) < ρ' / 2) →
        ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (ψ₀ n) (s, t'))) (e o) < ρ' / 2 := by
    filter_upwards [hnear] with n hn j t t' ht ht' o ho hto
    obtain ⟨o', ho', ht'o⟩ := hn j t' ht'
    suffices h : o' = o by rwa [← h]
    by_contra hne
    have hfarO : ∀ (y : W) (o₁ : X), o₁ ∈ T₀ ∩ T₁ → o₁ ≠ o → dist y (e o₁) < ρ' / 2 →
        ρ' < dist y (e o) := fun y o₁ ho₁ hne₁ hy => by
      by_contra hle
      refine hne₁ (T.isClosedEmbedding.injective (hsep _ (mem_image_of_mem e ho₁) _
        (mem_image_of_mem e ho) ?_))
      linarith [dist_triangle_left (e o₁) (e o) y, not_lt.1 hle]
    have hgapI : uIcc t t' ⊆ {τ | InGap n j τ} := by
      intro τ hτ
      rcases le_total t t' with h | h
      · rw [uIcc_of_le h] at hτ
        exact ⟨⟨ht.1.1.trans hτ.1, hτ.2.trans ht'.1.2⟩, fun i hi => (ht.2.1 i hi).trans hτ.1,
          fun i hi => hτ.2.trans (ht'.2.2 i hi)⟩
      · rw [uIcc_of_ge h] at hτ
        exact ⟨⟨ht'.1.1.trans hτ.1, hτ.2.trans ht.1.2⟩, fun i hi => (ht'.2.1 i hi).trans hτ.1,
          fun i hi => hτ.2.trans (ht.2.2 i hi)⟩
    have hc : ContinuousOn (fun τ => dist (e (v (ψ₀ n) (0, τ))) (e o)) (uIcc t t') :=
      (continuous_id.dist continuous_const).comp_continuousOn
        ((hline n).mono fun τ hτ =>
            ⟨(le_add_of_nonneg_right hR₁0).trans (hgapI hτ).1.1, (hgapI hτ).1.2.trans
            (sub_le_self _ hR₁0)⟩)
    obtain ⟨τ, hτ, hτρ⟩ := intermediate_value_uIcc hc (mem_uIcc_of_le
      ((hto 0 h0).le.trans (half_le_self hρ'.le)) (hfarO _ o' ho' hne (ht'o 0 h0)).le : ρ' ∈ _)
    obtain ⟨o'', ho'', hτo⟩ := hn j τ (hgapI hτ)
    have hd := hτo 0 h0
    by_cases he : o'' = o
    · rw [he] at hd
      exact hd.not_ge ((half_le_self hρ'.le).trans_eq hτρ.symm)
    · exact (hfarO _ o'' ho'' he hd).not_ge hτρ.le
  have hfarout : ∀ᶠ n in atTop, ∀ i, 3 * R₁ ≤ c n i - L (ψ₀ n) ∧ 3 * R₁ ≤ U (ψ₀ n) - c n i :=
    eventually_all.2 fun i =>
      ((hmoves i).eventually_ge_atTop _).and ((hmoves' i).eventually_ge_atTop _)
  -- along a subsequence the point of the lowest gap is constant
  obtain ⟨a, haT, hfreq⟩ : ∃ a ∈ T₀ ∩ T₁, ∃ᶠ n in atTop, InGap n 0 (L (ψ₀ n) + R₁) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (ψ₀ n) (s, L (ψ₀ n) + R₁))) (e a) < ρ' / 2 := by
    by_contra! hno
    obtain ⟨n, hn, hlen, hfar, hall⟩ := (hnear.and
      (((hLU.comp (hφ.comp hχ).tendsto_atTop).eventually_ge_atTop (2 * R₁)).and (hfarout.and
        ((eventually_all_finite T.finite_inter).2 fun a ha => hno a ha)))).exists
    have hin : InGap n 0 (L (ψ₀ n) + R₁) := ⟨⟨le_rfl, by
      have : 2 * R₁ ≤ U (ψ₀ n) - L (ψ₀ n) := hlen
      linarith⟩, fun i hi => absurd hi (Fin.not_lt_zero _), fun i _ => by linarith [(hfar i).1]⟩
    obtain ⟨o, ho, ho'⟩ := hn 0 _ hin
    obtain ⟨s, hs, hle⟩ := hall o ho hin
    exact (ho' s hs).not_ge hle
  obtain ⟨ν, hν, hbase⟩ := extraction_of_frequently_atTop hfreq
  have hsepc : ∀ᶠ n in atTop, ∀ i j : Fin m, i < j → c n i + 3 * R₁ ≤ c n j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i < j
    · exact ((hgap i j h).eventually_ge_atTop (3 * R₁)).mono fun n hn _ => le_sub_iff_add_le'.1 hn
    · exact Eventually.of_forall fun n h' => absurd h' h
  have hatWindow : ∀ (i : Fin m) (τ : ℝ), |τ| = R₁ → ∀ᶠ n in atTop,
      dist (e (v (ψ₀ n) (0, c n i + τ))) (e (w i (0, τ))) < ρ' / 4 := by
    intro i τ hτ
    have hmem : ((0 : ℝ), τ) ∈ S \ B i := ⟨⟨h0, mem_univ _⟩, fun h => (hB₁ i _ h).ne hτ⟩
    filter_upwards [((hl i).tendsto.tendsto_at hmem).eventually
      (ball_mem_nhds _ (show 0 < ρ' / 4 by positivity))] with n hn
    rw [add_comm]
    exact mem_ball.1 hn
  let p : Fin (m + 1) → X := Fin.cases a lb
  have hpmem : ∀ j, p j ∈ T₀ ∩ T₁ := fun j => Fin.cases haT hlb j
  have hin : ∀ᶠ n in atTop, ∀ i, InGap n i.castSucc (c n i + -R₁) ∧
      InGap n i.succ (c n i + R₁) := by
    filter_upwards [hfarout, hsepc] with n hf hsc i
    obtain ⟨hf₁, hf₂⟩ := hf i
    refine ⟨⟨⟨by linarith, by linarith⟩, fun l hl => ?_, fun l hl => ?_⟩,
      ⟨by linarith, by linarith⟩, fun l hl => ?_, fun l hl => ?_⟩
    · linarith [hsc l i (Fin.castSucc_lt_castSucc_iff.1 hl)]
    · rcases (Fin.castSucc_le_castSucc_iff.1 hl).eq_or_lt with rfl | h
      · exact le_rfl
      · linarith [hsc i l h]
    · rcases (Fin.castSucc_lt_succ_iff.1 hl).eq_or_lt with rfl | h
      · exact le_rfl
      · linarith [hsc l i h]
    · linarith [hsc i l (Fin.succ_le_castSucc_iff.1 hl)]
  -- in every gap the point is the prescribed one
  have hν' := hν.tendsto_atTop
  have hgood : ∀ j, ∀ᶠ n in atTop, ∀ t, InGap (ν n) j t → ∀ s ∈ Icc (0 : ℝ) 1,
      dist (e (v (ψ₀ (ν n)) (s, t))) (e (p j)) < ρ' / 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · filter_upwards [hν'.eventually hconst] with n hc t ht
      exact hc 0 _ t (hbase n).1 ht a haT (hbase n).2
    · filter_upwards [hν'.eventually hnear, hν'.eventually hconst, hν'.eventually hin,
        hν'.eventually (hatWindow i R₁ (abs_of_nonneg hR₁0))] with n hn hc hi hwn t ht
      obtain ⟨o, ho, ho'⟩ := hn _ _ (hi i).2
      obtain rfl : o = lb i := heq o ho _ (hlb i) (e (v (ψ₀ (ν n)) (0, c (ν n) i + R₁)))
        ((ho' 0 h0).trans (half_lt_self hρ'))
        ((dist_triangle _ _ _).trans_lt (by linarith [hgb₁ i]))
      exact hc _ _ t (hi i).2 ht _ ho ho'
  have hgood' := eventually_all.2 hgood
  have hlow : ∀ i, la i = p i.castSucc := fun i => by
    obtain ⟨n, hg, hi, hwn⟩ := (hgood'.and ((hν'.eventually hin).and (hν'.eventually
      (hatWindow i (-R₁) (by rw [abs_neg]; exact abs_of_nonneg hR₁0))))).exists
    exact heq _ (hla i) _ (hpmem _) (e (v (ψ₀ (ν n)) (0, c (ν n) i + -R₁)))
      ((dist_triangle _ _ _).trans_lt (by linarith [hga₁ i]))
      ((hg _ _ (hi i).1 0 h0).trans (half_lt_self hρ'))
  refine hgoal ⟨fun n => ψ₀ (ν n), m, fun n => c (ν n), B, g, w, p, R₁, (hφ.comp hχ).comp hν,
    fun i j hij => (hgap i j hij).comp hν', fun i => (hmoves i).comp hν',
    fun i => (hmoves' i).comp hν',
    fun i => ⟨(hg i).of_eventually_eq hν' (Eventually.of_forall fun _ => ⟨rfl, rfl⟩), hw i, hwA i,
      (hl i).of_eventually_eq hν' (Eventually.of_forall fun _ => rfl)⟩,
    hpmem, fun i => ⟨hlow i ▸ hga i, by simpa [p] using hgb i⟩, ?_, ?_⟩
  · filter_upwards [hgood'] with n hn j t h1 h2 h3 h4 s hs
    exact (hn j t ⟨⟨h1, h2⟩, h3, h4⟩ s hs).trans_le (by linarith)
  · filter_upwards [hν'.eventually hsmall] with n hn t ht ht' hd
    exact (hn t ht ht' hd).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))

end FurtherProofs.FloerNaturality

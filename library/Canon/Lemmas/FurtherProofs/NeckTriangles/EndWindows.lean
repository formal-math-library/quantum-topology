/-
Windows at an end of the strip for solutions outside shrinking squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.CompleteWindows
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.GapPoints
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndChain
import Canon.Lemmas.FurtherProofs.NeckTriangles.OffSquares

/-!
# Windows at an end, outside squares

Solutions on an end of the strip, outside boundedly many squares whose sides tend to zero, follow
one path there, have bounded Dirichlet integral and a common limit at infinity, and converge on the
fixed part of the end.  Then a subsequence has windows moving to infinity in which it converges, off
finitely many points that the squares avoid, to solutions of the path.  Far out and away from the
windows there are no squares and every slice is near one common point of the two boundary sets, the
same in each gap; these points are the ends of the limits and lead from the limit of the fixed part
to the common limit at infinity.

## Main results

* `FurtherProofs.NeckTriangles.exists_centres_mem`: centres for a property.
* `FurtherProofs.NeckTriangles.exists_subseq_translate_limit`: limits of translates.
* `FurtherProofs.NeckTriangles.exists_end_windows_off_squares`: the windows.
-/

open Filter Set Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- **Centres for a property.**  When families of centres drifting apart at which `P` holds have at
most `M` members, a subsequence has ordered centres, drifting apart, at which it holds and outside
of whose neighbourhoods of some radius it fails. -/
theorem exists_centres_mem {P : ℕ → ℝ → Prop} {M : ℕ}
    (hbound : ∀ (k : ℕ) (σ : ℕ → ℕ) (c : ℕ → Fin k → ℝ), StrictMono σ →
      (∀ i j, i ≠ j → Tendsto (fun n => |c n j - c n i|) atTop atTop) →
      (∀ n j, P (σ n) (c n j)) → k ≤ M) :
    ∃ (σ : ℕ → ℕ) (k : ℕ) (c : ℕ → Fin k → ℝ) (R : ℝ), StrictMono σ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧ (∀ n j, P (σ n) (c n j)) ∧
      ∀ᶠ n in atTop, ∀ t, (∀ j, R < |t - c n j|) → ¬ P (σ n) t := by
  classical
  let State : ℕ → Prop := fun k => ∃ (σ : ℕ → ℕ) (c : ℕ → Fin k → ℝ), StrictMono σ ∧
    (∀ i j, i ≠ j → Tendsto (fun n => |c n j - c n i|) atTop atTop) ∧ ∀ n j, P (σ n) (c n j)
  obtain ⟨k, ⟨σ, c, hσ, hgap, hc⟩, hmax⟩ : ∃ k, State k ∧ ¬ State (k + 1) := by
    have h0 : State 0 :=
      ⟨id, fun _ j => j.elim0, strictMono_id, fun i => i.elim0, fun _ j => j.elim0⟩
    refine ⟨_, Nat.findGreatest_spec (P := State) (Nat.zero_le M) h0, fun hs => ?_⟩
    have hle : _ ≤ M := hs.elim fun σ h => h.elim fun c h => hbound _ σ c h.1 h.2.1 h.2.2
    have := Nat.le_findGreatest hle hs
    omega
  -- the order of the centres is constant on a subsequence
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin k), ∃ᶠ n in atTop, Monotone (c n ∘ π) := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := (eventually_all.2 fun π => not_frequently.1 (not_frequently.2 (h π))).exists
    exact hn (Tuple.sort (c n)) (Tuple.monotone_sort (c n))
  obtain ⟨χ, hχ, hmono⟩ := extraction_of_frequently_atTop hπ
  have hdrift : ∀ i j : Fin k, i ≠ j →
      Tendsto (fun n => |c (χ n) (π j) - c (χ n) (π i)|) atTop atTop := fun i j hij =>
    (hgap (π i) (π j) fun h => hij (π.injective h)).comp hχ.tendsto_atTop
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ᶠ n in atTop, ∀ t, (∀ j, (R : ℝ) < |t - c (χ n) (π j)|) →
      ¬ P (σ (χ n)) t := by
    by_contra hno
    push Not at hno
    obtain ⟨η, hη, hη'⟩ := extraction_forall_of_frequently hno
    choose t ht hPt using hη'
    refine hmax ⟨σ ∘ χ ∘ η, fun n => Fin.snoc (fun j => c (χ (η n)) (π j)) (t n),
      hσ.comp (hχ.comp hη), fun i j hij => ?_, fun n j => ?_⟩
    · have hfar : ∀ i : Fin k, Tendsto (fun n => |t n - c (χ (η n)) (π i)|) atTop atTop := fun i =>
        tendsto_atTop_mono (fun n => (ht n i).le) tendsto_natCast_atTop_atTop
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simpa [Function.comp_def] using
          (hdrift i j fun h => hij (h ▸ rfl)).comp hη.tendsto_atTop
      · simpa using hfar i
      · simpa [abs_sub_comm] using hfar j
      · exact absurd rfl hij
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simpa using hc (χ (η n)) (π j)
      · simpa using hPt n
  exact ⟨σ ∘ χ, k, fun n j => c (χ n) (π j), R, hσ.comp hχ, fun i j hij =>
    (hdrift i j hij.ne).congr fun n => abs_of_nonneg (sub_nonneg.2 (hmono n hij.le)),
    fun n j => hc _ _, hR⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  {T₀ T₁ : Set X} {e : X → W} (T : IsStripTarget (E := E) T₀ T₁ e)
  {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (hP : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1) {σ : ℝ}
  (hσ : σ = 1 ∨ σ = -1) {R : ℝ} {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ}
  (hδ : Tendsto δ atTop (𝓝 0))

include T hP hσ hδ in
/-- **Limits of translates.**  Translates that move to the end of solutions of a path there, outside
squares whose sides tend to zero, have a subsequence that converges, off a finite set that the
squares avoid, to a solution on the strip. -/
theorem exists_subseq_translate_limit {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun z => P z.1)
      ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)) (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {τ : ℕ → ℝ} (hτ : Tendsto (fun n => σ * τ n) atTop atTop) :
    ∃ (χ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono χ ∧ B.Finite ∧
      IsStripSolution T₀ T₁ (fun z => P z.1) univ w ∧
      dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A ∧
      TendstoLocallyUniformlyOn (fun n z => e (v (φ (χ n)) (z.1, z.2 + τ (χ n)))) (e ∘ w) atTop
        (Icc (0 : ℝ) 1 ×ˢ univ \ B) ∧
      ∀ z ∉ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall z r,
        (p.1, p.2 + τ (χ n)) ∈ farFrom (Z (φ (χ n))) (δ (φ (χ n))) := by
  set Z' : ℕ → ι → ℝ × ℝ := fun k a => ((Z (φ k) a).1, (Z (φ k) a).2 - τ k) with hZ'
  obtain ⟨θ, B₀, hθ, hB₀, hav⟩ := exists_subseq_avoids Z' (hδ.comp hφ)
  have hdist : ∀ k a (p : ℝ × ℝ), dist p (Z' k a) = dist (p.1, p.2 + τ k) (Z (φ k) a) :=
    fun k a p => by
      simp only [hZ', Prod.dist_eq, Real.dist_eq]
      ring_nf
  have hfar : ∀ z ∉ B₀, ∃ r > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall z r,
      (p.1, p.2 + τ (θ n)) ∈ farFrom (Z (φ (θ n))) (δ (φ (θ n))) := fun z hz =>
    (hav z hz).imp fun r h => ⟨h.1, h.2.mono fun n hn p hp a => by
      rw [← hdist]
      exact not_le.1 fun hle => disjoint_left.1 (hn a) hp (mem_closedBall.2 hle)⟩
  have hadd : ∀ (z : ℝ × ℝ) (a : ℝ), z + ((0 : ℝ), a) = (z.1, z.2 + a) := fun z a =>
    Prod.ext (add_zero _) rfl
  obtain ⟨ψ, B, w, hψ, hB, hw, hlim, hwA⟩ := exists_subseq_limit_off_points T isOpen_univ
    (by rw [univ_inter]; exact Infinite.prod_right infinite_univ ⟨0, by simp⟩) hP (i := ())
    (v := fun k z => v (φ (θ k)) (z.1, z.2 + τ (θ k)))
    (D' := fun k => (fun z : ℝ × ℝ => z + ((0 : ℝ), τ (θ k))) ⁻¹'
      ({z | R < σ * z.2} ∩ farFrom (Z (φ (θ k))) (δ (φ (θ k)))))
    (fun k => by simpa only [hadd] using (hv (φ (θ k))).translate_preimage (τ (θ k)))
    hB₀ (fun z _ hz => by
      obtain ⟨r, hr, hev⟩ := hfar z hz
      refine ⟨r, hr, (hev.and (eventually_forall_le_mul_add hσ (hτ.comp hθ.tendsto_atTop) z r
        (R + 1))).mono fun k hk p hp => ?_⟩
      have h1 : R + 1 ≤ σ * (p.2 + τ (θ k)) := hk.2 p hp
      rw [mem_preimage, hadd]
      exact ⟨show R < σ * (p.2 + τ (θ k)) from (lt_add_of_pos_right _ zero_lt_one).trans_le h1, hk.1
          p hp⟩)
    fun k => (dirichletIntegral_shift (e ∘ v (φ (θ k))) (τ (θ k)) univ).trans_le
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA _))
  rw [inter_univ] at hwA
  rw [univ_inter] at hlim
  refine ⟨θ ∘ ψ, B ∪ B₀, w, hθ.comp hψ, hB.union hB₀, hw, hwA, hlim, fun z hz => ?_⟩
  exact (hfar z fun h => hz (Or.inr h)).imp fun r h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩

/-- Sets that eventually contain a ball about each point of a compact set eventually contain it. -/
theorem eventually_subset_of_isCompact {Y : Type*} [PseudoMetricSpace Y] {K : Set Y}
    (hK : IsCompact K) {F : ℕ → Set Y}
    (h : ∀ z ∈ K, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ F n) : ∀ᶠ n in atTop, K ⊆ F n :=
  hK.induction_on (p := fun s => ∀ᶠ n in atTop, s ⊆ F n)
    (Eventually.of_forall fun _ => empty_subset _)
    (fun _ _ hst h => h.mono fun _ hn => hst.trans hn)
    (fun _ _ h h' => (h.and h').mono fun _ hn => union_subset hn.1 hn.2) fun z hz => by
      obtain ⟨r, hr, hev⟩ := h z hz
      exact ⟨closedBall z r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr), hev⟩

set_option maxHeartbeats 1600000 in
include T hP hσ hδ in
/-- **Windows at an end.**  Solutions of the path `P` on an end, outside squares whose sides tend to
zero, with Dirichlet integral at most `A` and the common limit `x` at infinity, converge beyond `R`,
off a finite set that the squares avoid, to `g`, whose limit at infinity is `x'`.  A subsequence has
ordered windows moving to infinity in which it converges to solutions of `P` that join `x'` and `x`
in the order of time; far out, at distance `R₁` from the centres, there are no squares and the
slices are `ρ`-near the common end of the limits next to them. -/
theorem exists_end_windows_off_squares {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun z => P z.1)
      ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)) (v n))
    {A : ℝ} (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {g : ℝ × ℝ → X} {B₀ : Set (ℝ × ℝ)} (hB₀ : B₀.Finite)
    (hval : TendstoLocallyUniformlyOn (fun n => e ∘ v n) (e ∘ g) atTop
      (({z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₀))
    (hav : ∀ z ∉ B₀, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ farFrom (Z n) (δ n))
    {x x' : X} (hx : x ∈ T₀ ∩ T₁) (hx' : x' ∈ T₀ ∩ T₁)
    (hend : ∀ n, ∀ η > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (v n z)) (e x) < η)
    (hgend : ∀ η > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R', dist (e (g z)) (e x') < η)
    {a b : X} (hab : σ = 1 ∧ a = x' ∧ b = x ∨ σ = -1 ∧ a = x ∧ b = x') {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X) (R₁ : ℝ), StrictMono ψ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      (∀ i, Tendsto (fun n => σ * c n i) atTop atTop) ∧
      (∀ i, (B i).Finite ∧ IsStripSolution T₀ T₁ (fun z => P z.1) univ (w i) ∧
        dirichletIntegral (e ∘ w i) univ ≤ ENNReal.ofReal A ∧
        TendstoLocallyUniformlyOn (fun n z => e (v (ψ n) (z.1, z.2 + c n i))) (e ∘ w i) atTop
          (Icc (0 : ℝ) 1 ×ˢ univ \ B i) ∧
        ∀ z ∉ B i, ∃ r > 0, ∀ᶠ n in atTop, ∀ q ∈ closedBall z r,
          (q.1, q.2 + c n i) ∈ farFrom (Z (ψ n)) (δ (ψ n))) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ p 0 = a ∧ p (Fin.last m) = b ∧
      (∀ i, (∀ η > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R'),
          dist (e (w i z)) (e (p i.castSucc)) < η) ∧
        ∀ η > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R',
          dist (e (w i z)) (e (p i.succ)) < η) ∧
      ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), R₁ ≤ σ * t →
        (∀ i, i.castSucc < j → c n i + R₁ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₁) →
          ∀ s ∈ Icc (0 : ℝ) 1, (s, t) ∈ farFrom (Z (ψ n)) (δ (ψ n)) ∧
            dist (e (v (ψ n) (s, t))) (e (p j)) < ρ := by
  classical
  have := Fintype.ofFinite ι
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> exact by norm_num
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set O : ℕ → Set (ℝ × ℝ) := fun n => {z | R < σ * z.2} ∩ farFrom (Z n) (δ n) with hO
  have hOo : ∀ n, IsOpen (O n) := fun n =>
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_farFrom _ _)
  have hfr : ∀ n, volume (frontier (O n)) = 0 := fun n => by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    exact measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null
        (Convex.addHaar_frontier _ (convex_halfSpace_gt (σ • LinearMap.snd ℝ ℝ ℝ).isLinear R))
        (volume_frontier_farFrom _ _))
  -- the maps made constant outside
  set v' : ℕ → ℝ × ℝ → X := fun n => (O n).piecewise (v n) fun _ => x with hv'def
  have hv'eq : ∀ n, EqOn (v' n) (v n) (O n) := fun n => piecewise_eqOn _ _ _
  have hv'out : ∀ n, ∀ z ∉ O n, v' n z = x := fun n z hz => piecewise_eq_of_notMem _ _ _ hz
  have hv' : ∀ n, IsStripSolution T₀ T₁ (fun z => P z.1) (O n) (v' n) := fun n =>
    (hv n).congr_inter (hOo n) inter_subset_left fun z hz => hv'eq n hz.1
  have hA' : ∀ n, dirichletIntegral (e ∘ v' n) univ ≤ ENNReal.ofReal A := fun n =>
    (dirichletIntegral_piecewise_le e (v n) (hOo n) (hfr n) x).trans (hA n)
  by_contra hG
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on T hP
  obtain ⟨ρ', hρ', hρρ, hsep⟩ := exists_separation (T.finite_inter.image e) hρ
  obtain ⟨θ, hθ, hquiet⟩ := exists_quiet_window_on T hq (dom := fun _ => True)
    (J := fun (_ : Unit) (z : ℝ × ℝ) => P z.1)
    (fun k s hs => (hbd k s hs).imp fun C hC i D v _ => hC i D v) (half_pos hρ')
  -- the fixed part of the end
  obtain ⟨R₂, hR₂, hB₀R, hgR⟩ : ∃ R₂, R < R₂ ∧ (∀ z ∈ B₀, σ * z.2 < R₂) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R₂, dist (e (g z)) (e x') < ρ' / 4 := by
    obtain ⟨R', hR'⟩ := hgend (ρ' / 4) (div_pos hρ' zero_lt_four)
    obtain ⟨M, hM⟩ := (hB₀.image fun z => σ * z.2).bddAbove
    refine ⟨max (max R M + 1) R', lt_max_of_lt_left
        (lt_add_of_le_of_pos (le_max_left R M) zero_lt_one), fun z hz =>
      lt_max_of_lt_left (by linarith [hM (mem_image_of_mem _ hz), le_max_right R M]), fun z hz =>
        hR' z ⟨hz.1, (le_max_right (max R M + 1) R').trans hz.2⟩⟩
  have hfix : ∀ N : ℕ, ∀ᶠ n in atTop, ∀ t, R₂ ≤ σ * t → σ * t ≤ N → ∀ s ∈ Icc (0 : ℝ) 1,
      (s, t) ∈ farFrom (Z n) (δ n) ∧ dist (e (v n (s, t))) (e x') < ρ' / 2 := fun N => by
    set K : Set (ℝ × ℝ) := (fun u : ℝ × ℝ => (u.1, σ * u.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc R₂ (N : ℝ))
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hKR : ∀ z ∈ K, R₂ ≤ σ * z.2 ∧ z ∈ S := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨by simpa only [← mul_assoc, hσσ, one_mul] using hu.2.1, hu.1, mem_univ _⟩
    have hKB : ∀ z ∈ K, z ∉ B₀ := fun z hz h => (hB₀R z h).not_ge (hKR z hz).1
    filter_upwards [eventually_subset_of_isCompact hK fun z hz => hav z (hKB z hz),
      Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hval.mono fun z hz =>
          ⟨⟨hR₂.trans_le (hKR z hz).1, (hKR z hz).2⟩, hKB z hz⟩)) (ρ' / 4)
              (div_pos hρ' zero_lt_four)]
      with n hn hn' t ht htN s hs
    have hmem : (s, t) ∈ K := ⟨(s, σ * t), ⟨hs, ht, htN⟩, by
      simp only [← mul_assoc, hσσ, one_mul]⟩
    have h1 := hn' _ hmem
    have h2 := hgR (s, t) ⟨hs, ht⟩
    simp only [Function.comp_apply] at h1
    exact ⟨hn hmem, by linarith [dist_triangle_left (e (v n (s, t))) (e x') (e (g (s, t)))]⟩
  obtain ⟨φ₀, hφ₀, hgood⟩ := extraction_forall_of_eventually hfix
  -- the centres of energy and of squares that move to infinity
  obtain ⟨φ₁, m, c₀, R₀, hφ₁, hgap₀, hcP, hfar⟩ := exists_centres_mem
    (P := fun n t => (n : ℝ) ≤ σ * t ∧
      (ENNReal.ofReal θ ≤ dirichletIntegral (e ∘ v' (φ₀ n)) (Ioc (t - 2) (t + 2)) ∨
        ∃ i, |(Z (φ₀ n) i).2 - t| ≤ δ (φ₀ n) + 3))
    (M := ⌈max A 0 / θ⌉₊ + Fintype.card ι) fun k η c hη hgap hc => by
      obtain ⟨n, hn, hδn⟩ := ((eventually_le_abs_sub hgap 9).and
        ((hφ₀.comp hη).tendsto_atTop.eventually (hδ.eventually_lt_const one_pos))).exists
      let Q := fun j => ENNReal.ofReal θ ≤
        dirichletIntegral (e ∘ v' (φ₀ (η n))) (Ioc (c n j - 2) (c n j + 2))
      have h1 : Fintype.card {j // Q j} ≤ ⌈max A 0 / θ⌉₊ :=
        card_centres_le hθ (hA' (φ₀ (η n))) (c := fun j : {j // Q j} => c n j.1)
          (fun i j hij => le_trans (by norm_num) (hn i.1 j.1 fun h => hij (Subtype.ext h)))
          fun j => j.2
      choose o ho using fun j : {j // ¬ Q j} => (hc n j.1).2.resolve_left j.2
      have h2 : Fintype.card {j // ¬ Q j} ≤ Fintype.card ι :=
        Fintype.card_le_of_injective o fun i j hij => by
          by_contra hne
          have h' := hn i.1 j.1 fun h => hne (Subtype.ext h)
          have hi := ho i
          rw [hij] at hi
          simp only [Function.comp_apply] at hδn
          linarith [abs_sub_le (c n j.1) (Z (φ₀ (η n)) (o j)).2 (c n i.1),
            abs_sub_comm (c n j.1) (Z (φ₀ (η n)) (o j)).2, ho j]
      rw [Fintype.card_subtype_compl, Fintype.card_fin] at h2
      omega
  have hmoves₀ : ∀ j, Tendsto (fun n => σ * c₀ n j) atTop atTop := fun j =>
    tendsto_atTop_mono (fun n => (hcP n j).1)
      (tendsto_natCast_atTop_atTop.comp hφ₁.tendsto_atTop)
  -- limits in all windows
  let c' : ℕ → ℕ → ℝ := fun j n => if h : j < m then c₀ n ⟨j, h⟩ else σ * n
  have hc' : ∀ j, Tendsto (fun n => σ * c' j n) atTop atTop := fun j => by
    by_cases h : j < m
    · simpa only [c', dif_pos h] using hmoves₀ ⟨j, h⟩
    · simpa only [c', dif_neg h, ← mul_assoc, hσσ, one_mul] using tendsto_natCast_atTop_atTop
  obtain ⟨χ, hχ, hwin⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ j : ℕ, ∃ (B : Set (ℝ × ℝ))
      (w : ℝ × ℝ → X), B.Finite ∧ IsStripSolution T₀ T₁ (fun z => P z.1) univ w ∧
      dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A ∧
      TendstoLocallyUniformlyOn (fun n z => e (v' (φ₀ (φ₁ (χ n))) (z.1, z.2 + c' j (χ n))))
        (e ∘ w) atTop (S \ B) ∧
      ∀ z ∉ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ q ∈ closedBall z r,
        (q.1, q.2 + c' j (χ n)) ∈ farFrom (Z (φ₀ (φ₁ (χ n)))) (δ (φ₀ (φ₁ (χ n)))) := by
    refine exists_subseq_forall (fun j χ hχ => ?_) fun j χ χ' τ hQ hτ hev => ?_
    · obtain ⟨η, B, w, hη, hB, hw, hwE, hl, hfree⟩ := exists_subseq_translate_limit T hP hσ hδ hv'
        hA' (φ := fun n => φ₀ (φ₁ (χ n))) (hφ₀.comp (hφ₁.comp hχ)).tendsto_atTop
        (τ := fun n => c' j (χ n)) ((hc' j).comp hχ.tendsto_atTop)
      exact ⟨η, hη, B, w, hB, hw, hwE, hl, hfree⟩
    · obtain ⟨B, w, hB, hw, hwE, hl, hfree⟩ := hQ
      refine ⟨B, w, hB, hw, hwE, fun V hV z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨t, ht, h⟩ := hl V hV z hz
        exact ⟨t, ht, ((hτ.eventually h).and hev).mono fun n hn y hy => by
          beta_reduce
          rw [hn.2]
          exact hn.1 y hy⟩
      · obtain ⟨r, hr, h⟩ := hfree z hz
        exact ⟨r, hr, ((hτ.eventually h).and hev).mono fun n hn y hy => by
          rw [hn.2]
          exact hn.1 y hy⟩
  choose B' w' hB' hw' hwE' hl' hfree' using hwin
  set ψ : ℕ → ℕ := fun n => φ₀ (φ₁ (χ n)) with hψdef
  have hψ : StrictMono ψ := hφ₀.comp (hφ₁.comp hχ)
  set c : ℕ → Fin m → ℝ := fun n j => c₀ (χ n) j with hcdef
  have hcc : ∀ (j : Fin m) n, c' j (χ n) = c n j := fun j n => by simp [c', c]
  have hmoves : ∀ j, Tendsto (fun n => σ * c n j) atTop atTop := fun j =>
    (hmoves₀ j).comp hχ.tendsto_atTop
  have hgap : ∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop := fun i j hij =>
    (hgap₀ i j hij).comp hχ.tendsto_atTop
  have hfree : ∀ j : Fin m, ∀ z ∉ B' j, ∃ r > 0, ∀ᶠ n in atTop, ∀ q ∈ closedBall z r,
      (q.1, q.2 + c n j) ∈ farFrom (Z (ψ n)) (δ (ψ n)) := fun j z hz => by
    simpa only [hcc] using hfree' j z hz
  have hl : ∀ j : Fin m, TendstoLocallyUniformlyOn (fun n z => e (v' (ψ n) (z.1, z.2 + c n j)))
      (e ∘ w' j) atTop (S \ B' j) := fun j => by simpa only [hcc] using hl' j
  have hmemO : ∀ j : Fin m, ∀ z ∉ B' j, ∃ r > 0, ∀ᶠ n in atTop, ∀ q ∈ closedBall z r,
      (q.1, q.2 + c n j) ∈ O (ψ n) := fun j z hz => by
    obtain ⟨r, hr, hev⟩ := hfree j z hz
    refine ⟨r, hr, (hev.and (eventually_forall_le_mul_add hσ (hmoves j) z r (R + 1))).mono
      fun n hn q hq => ⟨?_, hn.1 q hq⟩⟩
    have := hn.2 q hq
    show R < σ * (q.2 + c n j)
    exact (lt_add_of_pos_right _ zero_lt_one).trans_le this
  have hlim : ∀ j : Fin m, TendstoLocallyUniformlyOn (fun n z => e (v (ψ n) (z.1, z.2 + c n j)))
      (e ∘ w' j) atTop (S \ B' j) := fun j V hV z hz => by
    obtain ⟨t, ht, hev⟩ := hl j V hV z hz
    obtain ⟨r, hr, hev'⟩ := hmemO j z hz.2
    refine ⟨t ∩ closedBall z r,
      inter_mem ht (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)),
      (hev.and hev').mono fun n hn q hq => ?_⟩
    beta_reduce
    rw [← hv'eq _ (hn.2 q hq.2)]
    exact hn.1 q hq.1
  choose a' ha b' hb hga hgb using fun j : Fin m => exists_ends_of_finite_energy T hq
    (J := fun (_ : Unit) (z : ℝ × ℝ) => P z.1)
    (fun k s hs => (hbd k s hs).imp fun C hC i u hu z => hC i univ u hu z (subset_univ _))
    (i := ()) (hw' j) ((hwE' j).trans_lt ENNReal.ofReal_lt_top).ne
  -- in the gaps the slices are near one of the points
  set R₃ := max R₀ 0 + 1 with hR₃
  have hnear : ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), R₂ ≤ σ * t →
      (∀ i, i.castSucc < j → c n i + R₃ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₃) →
        (∀ s ∈ Icc (0 : ℝ) 1, (s, t) ∈ O (ψ n)) ∧ ∃ o ∈ e '' (T₀ ∩ T₁),
          (σ * t ≤ R₂ + 1 → o = e x') ∧
          ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v' (ψ n) (s, t))) o < ρ' / 2 := by
    have hN : Tendsto (fun n => (φ₁ (χ n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hφ₁.comp hχ).tendsto_atTop
    filter_upwards [hχ.tendsto_atTop.eventually hfar, hN.eventually_ge_atTop (R₂ + 1),
      hN.eventually_ge_atTop (R + 3), hψ.tendsto_atTop.eventually (hδ.eventually_const_lt
        (by norm_num : (-1 : ℝ) < 0))] with n hn hN₂ hNR hδn j t ht h1 h2
    have hnP := hn t fun i => by
      rcases lt_or_ge i.castSucc j with h | h
      · exact lt_abs.2 (Or.inl (by linarith [h1 i h, le_max_left R₀ 0]))
      · exact lt_abs.2 (Or.inr (by linarith [h2 i h, le_max_left R₀ 0]))
    rcases le_total (σ * t) (φ₁ (χ n)) with hle | hge
    · have hg := hgood (φ₁ (χ n)) t ht hle
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s, t) ∈ O (ψ n) := fun s hs =>
        ⟨hR₂.trans_le ht, (hg s hs).1⟩
      refine ⟨hmem, e x', mem_image_of_mem e hx', fun _ => rfl, fun s hs => ?_⟩
      rw [hv'eq _ (hmem s hs)]
      exact (hg s hs).2
    · have hnP' : ¬ (_ ∨ _) := fun h => hnP ⟨hge, h⟩
      rw [not_or, not_exists] at hnP'
      have hsq : ∀ i, δ (ψ n) + 3 < |(Z (ψ n) i).2 - t| := fun i => not_le.1 (hnP'.2 i)
      have hmem : ∀ z : ℝ × ℝ, |z.2 - t| ≤ 2 → z ∈ O (ψ n) := fun z hz => by
        refine ⟨?_, fun i => ?_⟩
        · have h := abs_le.1 hz
          show R < σ * z.2
          rcases hσ with rfl | rfl <;> linarith
        · refine lt_of_lt_of_le ?_ (le_max_right (dist z.1 (Z (ψ n) i).1) _)
          rw [Real.dist_eq]
          linarith [hsq i, abs_sub_le (Z (ψ n) i).2 z.2 t, abs_sub_comm (Z (ψ n) i).2 z.2]
      have hu := (hv' (ψ n)).translate_preimage t
      simp only [Prod.fst_add, add_zero] at hu
      obtain ⟨o, ho, hd⟩ := hquiet () _ _ trivial hu
        (fun z hz => hmem _ (by
          simp only [Prod.snd_add]
          exact abs_le.2 ⟨by linarith [hz.2.1], sub_le_iff_le_add.2 (add_le_add hz.2.2 le_rfl)⟩))
        (by
          have hfun : (fun z => v' (ψ n) (z + ((0 : ℝ), t))) = fun z => v' (ψ n) (z.1, z.2 + t) :=
            funext fun z => congrArg _ (Prod.ext (by simp) rfl)
          rw [hfun]
          refine (dirichletIntegral_translate (e ∘ v' (ψ n)) t (-2) 2).trans_le ?_
          rw [← sub_eq_add_neg]
          exact (not_le.1 hnP'.1).le)
      refine ⟨fun s hs => hmem (s, t) (by simp), e o, mem_image_of_mem e ho, fun h => ?_,
        fun s hs => by simpa using hd s hs⟩
      have hg := hgood (φ₁ (χ n)) t ht (h.trans hN₂)
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      refine hsep _ (mem_image_of_mem e ho) _ (mem_image_of_mem e hx') ?_
      have h3 := hd 0 h0
      rw [show ((0 : ℝ), (0 : ℝ)) + (0, t) = (0, t) by simp,
        hv'eq _ (hmem (0, t) (by simp))] at h3
      linarith [dist_triangle_left (e o) (e x') (e (v (ψ n) (0, t))), (hg 0 h0).2]
  -- the maps interpolated to the end of the limit
  let lam : ℝ → ℝ := fun u => min 1 (max 0 (u - R₂))
  have hlam0 : ∀ u ≤ R₂, lam u = 0 := fun u hu => by
    simp only [lam, max_eq_left (sub_nonpos.2 hu), min_eq_right zero_le_one]
  have hlam1 : ∀ u, R₂ + 1 ≤ u → lam u = 1 := fun u hu => by
    simp only [lam]
    rw [max_eq_right (sub_nonneg.2 ((le_add_of_nonneg_right zero_le_one).trans hu)), min_eq_left
        (le_sub_iff_add_le'.2 hu)]
  have hlam : ∀ u, 0 ≤ lam u ∧ lam u ≤ 1 := fun u =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let F : ℕ → ℝ × ℝ → W := fun n z => e x' + lam (σ * z.2) • (e (v' (ψ n) z) - e x')
  have hF0 : ∀ n z, σ * z.2 ≤ R₂ → F n z = e x' := fun n z hz => by
    simp only [F, hlam0 _ hz, zero_smul, add_zero]
  have hF1 : ∀ n z, R₂ + 1 ≤ σ * z.2 → F n z = e (v' (ψ n) z) := fun n z hz => by
    simp only [F, hlam1 _ hz, one_smul, add_sub_cancel]
  have hFd : ∀ n z, dist (F n z) (e x') ≤ dist (e (v' (ψ n) z)) (e x') := fun n z => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hlam _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hlam _).2
  have hnearF : ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ),
      (∀ i, i.castSucc < j → c n i + R₃ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₃) →
        ContinuousAt (fun τ => F n (0, τ)) t ∧ ∃ o ∈ e '' (T₀ ∩ T₁),
          ∀ s ∈ Icc (0 : ℝ) 1, dist (F n (s, t)) o < ρ' / 2 := by
    filter_upwards [hnear] with n hn j t h1 h2
    rcases lt_or_ge (σ * t) R₂ with hlt | hge
    · refine ⟨(continuousAt_const (y := e x')).congr ?_, e x', mem_image_of_mem e hx',
        fun s hs => ?_⟩
      · filter_upwards [(by fun_prop : Continuous fun τ : ℝ => σ * τ).continuousAt.eventually
          (Iio_mem_nhds hlt)] with τ hτ
        exact (hF0 n (0, τ) (le_of_lt hτ)).symm
      · rw [hF0 n (s, t) hlt.le, dist_self]
        exact half_pos hρ'
    obtain ⟨hmem, o, ho, hox, hd⟩ := hn j t hge h1 h2
    have hpre : (fun τ : ℝ => ((0 : ℝ), τ)) ⁻¹' (O (ψ n) ∩ S) ∈ 𝓝 t := by
      filter_upwards [((hOo (ψ n)).preimage (by fun_prop : Continuous fun τ : ℝ => ((0 : ℝ), τ))
        ).mem_nhds (hmem 0 (left_mem_Icc.2 zero_le_one))] with τ hτ
      exact ⟨hτ, left_mem_Icc.2 zero_le_one, mem_univ _⟩
    have hcont : ContinuousAt (fun τ => e (v' (ψ n) (0, τ))) t :=
      ((T.isClosedEmbedding.continuous.comp_continuousOn
        (hv' (ψ n)).contMDiffOn.continuousOn).comp
        (continuous_const.prodMk continuous_id).continuousOn
          (mapsTo_preimage _ _)).continuousAt hpre
    refine ⟨continuousAt_const.add (ContinuousAt.smul (f := fun τ => lam (σ * τ))
      (by fun_prop) (hcont.sub continuousAt_const)), ?_⟩
    rcases le_total (σ * t) (R₂ + 1) with hle | hge'
    · refine ⟨e x', mem_image_of_mem e hx', fun s hs => (hFd n (s, t)).trans_lt ?_⟩
      rw [← hox hle]
      exact hd s hs
    · exact ⟨o, ho, fun s hs => by rw [hF1 n (s, t) hge']; exact hd s hs⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hFx' : ∀ n, ∀ η > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), σ * z.2 ≤ -R' →
      dist (F n z) (e x') < η := fun n η hη =>
    ⟨-R₂, fun z _ hz => by rw [hF0 n z (hz.trans (neg_le.2 le_rfl)), dist_self]; exact hη⟩
  have hFx : ∀ n, ∀ η > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R' ≤ σ * z.2 →
      dist (F n z) (e x) < η := fun n η hη => by
    obtain ⟨R', hR'⟩ := hend (ψ n) η hη
    refine ⟨max R' (R₂ + 1), fun z hz hzR => ?_⟩
    rw [hF1 n z ((le_max_right _ _).trans hzR)]
    by_cases hzO : z ∈ O (ψ n)
    · rw [hv'eq _ hzO]
      exact hR' z ⟨hz.1, (le_max_left R' (R₂ + 1)).trans hzR⟩
    · rw [hv'out _ z hzO, dist_self]
      exact hη
  have hends : (a ∈ T₀ ∩ T₁ ∧ b ∈ T₀ ∩ T₁) ∧
      (∀ n, ∀ η > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R'), dist (F n z) (e a) < η) ∧
      ∀ n, ∀ η > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R', dist (F n z) (e b) < η := by
    rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨⟨hx', hx⟩, fun n η hη => (hFx' n η hη).imp fun R' h z hz =>
          h z ⟨hz.1, mem_univ _⟩ (by rw [one_mul]; exact hz.2),
        fun n η hη => (hFx n η hη).imp fun R' h z hz =>
          h z ⟨hz.1, mem_univ _⟩ (by rw [one_mul]; exact hz.2)⟩
    · exact ⟨⟨hx, hx'⟩, fun n η hη => (hFx n η hη).imp fun R' h z hz =>
          h z ⟨hz.1, mem_univ _⟩ (by have : z.2 ≤ -R' := hz.2; linarith),
        fun n η hη => (hFx' n η hη).imp fun R' h z hz =>
          h z ⟨hz.1, mem_univ _⟩ (by have : R' ≤ z.2 := hz.2; linarith)⟩
  obtain ⟨p₀, hP₀, hP0, hP1, hPab, hgood'⟩ := exists_gap_points hρ' hsep hgap hnearF (x := e a)
    (y := e b) (mem_image_of_mem e hends.1.1) (mem_image_of_mem e hends.1.2) hends.2.1 hends.2.2
    (g := fun (j : Fin m) τ => e (w' j (0, τ))) (a := fun j => e (a' j)) (b := fun j => e (b' j))
    (fun j => mem_image_of_mem e (ha j)) (fun j => mem_image_of_mem e (hb j))
    (fun j => Metric.tendsto_nhds.2 fun η hη => by
      obtain ⟨R', hR'⟩ := hga j η hη
      exact mem_of_superset (Iic_mem_atBot (-R')) fun τ hτ => hR' (0, τ) ⟨h00, hτ⟩)
    (fun j => Metric.tendsto_nhds.2 fun η hη => by
      obtain ⟨R', hR'⟩ := hgb j η hη
      exact mem_of_superset (Ici_mem_atTop R') fun τ hτ => hR' (0, τ) ⟨h00, hτ⟩)
    (fun j => by
      have hev : ∀ᶠ τ : ℝ in cofinite, ((0 : ℝ), τ) ∉ B' j :=
        ((hB' j).preimage (Prod.mk_right_injective _).injOn).eventually_cofinite_notMem
      refine (hev.filter_mono (by rw [sup_le_iff]; exact ⟨atBot_le_cofinite, atTop_le_cofinite⟩)
        ).mono fun τ hτ => ?_
      refine ((hl j).tendsto_at (⟨⟨h00, mem_univ _⟩, hτ⟩ : ((0 : ℝ), τ) ∈ S \ B' j)).congr' ?_
      filter_upwards [eventually_forall_le_mul_add hσ (hmoves j) (0, τ) 0 (R₂ + 1)] with n hn
      exact (hF1 n (0, τ + c n j) (hn (0, τ) (mem_closedBall_self le_rfl))).symm)
  choose p hpmem hpP using hP₀
  have hinj := T.isClosedEmbedding.injective
  refine hG ⟨ψ, m, c, fun j => B' j, fun j => w' j, p, max (R₂ + 1) R₃, hψ, hgap, hmoves,
    fun j => ⟨hB' j, hw' j, hwE' j, hlim j, hfree j⟩, hpmem, hinj ((hpP 0).trans hP0),
    hinj ((hpP _).trans hP1), fun j => ?_, ?_⟩
  · rw [hpP, hpP, ← (hPab j).1, ← (hPab j).2]
    exact ⟨hga j, hgb j⟩
  · filter_upwards [hgood', hnear] with n hn hn' j t ht h1 h2 s hs
    have h1' : ∀ i, i.castSucc < j → c n i + R₃ ≤ t := fun i hi =>
      (add_le_add le_rfl (le_max_right (R₂ + 1) R₃)).trans (h1 i hi)
    have h2' : ∀ i, j ≤ i.castSucc → t ≤ c n i - R₃ := fun i hi =>
      (h2 i hi).trans (sub_le_sub le_rfl (le_max_right (R₂ + 1) R₃))
    have hmem := (hn' j t (by linarith [le_max_left (R₂ + 1) R₃]) h1' h2').1 s hs
    refine ⟨hmem.2, ?_⟩
    have h := hn j t h1' h2' s hs
    rw [hF1 n (s, t) ((le_max_left _ _).trans ht), hv'eq _ hmem, ← hpP] at h
    linarith

end FurtherProofs.NeckTriangles

end

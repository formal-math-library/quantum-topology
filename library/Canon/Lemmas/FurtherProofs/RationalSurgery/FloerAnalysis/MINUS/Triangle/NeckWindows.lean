/-
The windows with discs in a growing neck of a sequence of maps of the disc.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndWindows
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.NeckTurns

/-!
# Windows in a neck

Maps of the disc with a neck of growing length, at both ends of which they converge to maps with
limits there, have windows in the neck in which a subsequence converges, off points of
concentration, to discs of the path of the neck, some of which join the two limits and carry the
increases of the angles of given maps to the circle.  If centres of concentration move deep into
the neck, one of the windows has a point of concentration.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_neckWindows`: the windows.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- **The windows in a neck.**  Maps `f n` that solve the equation of the path `P` on bands of
lengths `H n → ∞`, in which they are also the maps `g n` in the chart turned by `r` and moved by
`H n`, have bounded Dirichlet integral and converge at the two ends to maps with limits `x₀` and
`x₁` have a subsequence with windows in the bands.  The non-constant limit discs join `x₀` to
`x₁`, and angles of given maps to the circle increase along the bands as along them. -/
theorem exists_neckWindows {a b : Fin N} (hne : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ : Type*} [Finite κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) {R : ℝ} {O : ℕ → Set (ℝ × ℝ)}
    (hwin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc R (H n - R) →
      closedBall z 1 ⊆ O n)
    {f g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {r : ℂ}
    (hshift : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc R (H n - R) →
      cornerForm 1 (diskExtension (f n)) z = cornerForm r (diskExtension (g n)) (z.1, z.2 - H n))
    {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
      (cornerForm 1 (diskExtension (f n))))
    (hF : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc R (H n - R) → F n z = P z.1)
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm 1 (diskExtension (f n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm 1 (diskExtension (f n))) τ w)).Nodup)
    {A : ℝ} (hA : ∀ n,
      dirichletIntegral (e ∘ cornerForm 1 (diskExtension (f n))) univ ≤ ENNReal.ofReal A)
    {g₀ g₁ : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hval₀ : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (diskExtension (f n))) (e ∘ g₀)
      atTop ({z | R < z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hval₁ : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm r (diskExtension (g n))) (e ∘ g₁)
      atTop ({z | z.2 < -R} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    {x₀ x₁ : D.Generator a b}
    (hg₀ : ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine 1 R', dist (e (g₀ z)) (e x₀.1) < ε)
    (hg₁ : ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R', dist (e (g₁ z)) (e x₁.1) < ε)
    (zc : ℕ → ℝ × ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (xs ys : Fin m → SymmetricProductSpace D.Surface D.d)
      (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (l : ℕ) (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b), StrictMono φ ∧
      Δ.IsEndWindows (range D.w) e a b 1 1 (fun k => f (φ k)) c B xs ys w ∧
      (∀ i, Tendsto (fun k => H (φ k) - c k i) atTop atTop) ∧
      D.IsDiscChain P x₀ x₁ xs ys w ι p ∧
      Bubble.HasNeckTurns h (fun k => H (φ k)) (fun k => f (φ k)) x₀.1 (w ∘ ι) ∧
      ((Tendsto (fun n => (zc n).2) atTop atTop ∧ Tendsto (fun n => H n - (zc n).2) atTop atTop ∧
          ∀ n, zc n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm 1 (diskExtension (f n))) (zc n) (ρ n)) →
        ∃ i, (B i).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T₀ := torus (range ∘ D.curve b)
  set T₁ := torus (range ∘ D.curve a)
  set v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d :=
    fun n => cornerForm 1 (diskExtension (f n)) with hvdef
  have hPf : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1 :=
    (Δ.pairData a b hne).toNearlySymmetricData.isStructureFamily_const hP Unit
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on Tg hPf
  obtain ⟨εt, hεt, hturns⟩ := Bubble.exists_radius_neck_turns Tg.isClosedEmbedding.isEmbedding h
  obtain ⟨σ₀, hσ₀, hσ₀t, hsep⟩ := exists_separation (Tg.finite_inter.image e) hεt
  obtain ⟨ψ, m, c, B, g', pX, R₁, hψ, hdrift, hlow, hhigh, hsol, hpQ, hpends, hgaps, hquiet⟩ :=
    Tg.exists_band_chain hPf hwin hv hF hA hq hbd (L := fun _ => R) (U := fun n => H n - R)
      (tendsto_atTop_add_const_right _ (-R) (tendsto_atTop_add_const_right _ (-R) hH)|>.congr
        fun n => by ring)
      (half_pos hσ₀) hη
  have hmoves : ∀ i, Tendsto (fun n => c n i) atTop atTop := fun i =>
    (tendsto_atTop_add_const_right _ R (hlow i)).congr fun n => by ring
  have hmoves' : ∀ i, Tendsto (fun n => H (ψ n) - c n i) atTop atTop := fun i =>
    (tendsto_atTop_add_const_right _ R (hhigh i)).congr fun n => by ring
  -- the ends of the chain are those of the two limits
  have heq : ∀ o ∈ T₀ ∩ T₁, ∀ o' ∈ T₀ ∩ T₁,
      dist (e o) (e o') < σ₀ / 2 + σ₀ / 2 + σ₀ / 2 → o = o' :=
    fun o ho o' ho' hd => Tg.isClosedEmbedding.injective
      (hsep _ (mem_image_of_mem e ho) _ (mem_image_of_mem e ho') (by linarith))
  have hfirst : pX 0 = x₀.1 := by
    obtain ⟨R', hR'⟩ := hg₀ (σ₀ / 2) (half_pos hσ₀)
    set t := max R' (max (R + 1) (R + R₁)) with ht
    have ht' : R' ≤ t ∧ R + 1 ≤ t ∧ R + R₁ ≤ t := ⟨le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have hpt : Tendsto (fun n => e (v (ψ n) (0, t))) atTop (𝓝 (e (g₀ (0, t)))) :=
      (hval₀.tendsto_at ⟨show R < t by linarith, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩).comp
        hψ.tendsto_atTop
    obtain ⟨n, hn, hn₁, hn₂, hn₃⟩ := (hgaps.and ((Metric.tendsto_nhds.1 hpt (σ₀ / 2)
      (half_pos hσ₀)).and (((hH.comp hψ.tendsto_atTop).eventually_ge_atTop (t + R + R₁)).and
        (eventually_all.2 fun i => (hmoves i).eventually_ge_atTop (t + R₁))))).exists
    simp only [Function.comp_apply] at hn₂
    have h1 := hn 0 t ht'.2.2 (by linarith) (fun i hi => absurd hi (Fin.not_lt_zero _))
      (fun i _ => by linarith [hn₃ i]) 0 (left_mem_Icc.2 zero_le_one)
    have h2 := hR' (0, t) ⟨left_mem_Icc.2 zero_le_one, show R' ≤ 1 * t by linarith⟩
    refine heq _ (hpQ 0) _ ⟨x₀.2.2, x₀.2.1⟩ ?_
    linarith [dist_triangle4 (e (pX 0)) (e (v (ψ n) (0, t))) (e (g₀ (0, t))) (e x₀.1),
      dist_comm (e (pX 0)) (e (v (ψ n) (0, t)))]
  have hlast : pX (Fin.last m) = x₁.1 := by
    obtain ⟨R', hR'⟩ := hg₁ (σ₀ / 2) (half_pos hσ₀)
    set t := max R' (max (R + 1) (R + R₁)) with ht
    have ht' : R' ≤ t ∧ R + 1 ≤ t ∧ R + R₁ ≤ t := ⟨le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have hpt : Tendsto (fun n => e (cornerForm r (diskExtension (g (ψ n))) (0, -t))) atTop
        (𝓝 (e (g₁ (0, -t)))) :=
      (hval₁.tendsto_at ⟨show -t < -R by linarith, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩).comp
        hψ.tendsto_atTop
    obtain ⟨n, hn, hn₁, hn₂, hn₃⟩ := (hgaps.and ((Metric.tendsto_nhds.1 hpt (σ₀ / 2)
      (half_pos hσ₀)).and (((hH.comp hψ.tendsto_atTop).eventually_ge_atTop (t + R + |R₁| + |R|)).and
        (eventually_all.2 fun i => (hmoves' i).eventually_ge_atTop (t + R₁))))).exists
    simp only [Function.comp_apply] at hn₂
    have h1 := hn (Fin.last m) (H (ψ n) - t)
      (by linarith [abs_nonneg R, le_abs_self R, le_abs_self R₁])
      (by linarith) (fun i _ => by linarith [hn₃ i])
      (fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))) 0 (left_mem_Icc.2 zero_le_one)
    rw [hshift _ (0, H (ψ n) - t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
      ⟨by linarith [abs_nonneg R, abs_nonneg R₁], by linarith⟩] at h1
    simp only [sub_sub_cancel_left] at h1
    have h2 := hR' (0, -t) ⟨left_mem_Icc.2 zero_le_one, show R' ≤ -1 * -t by linarith⟩
    refine heq _ (hpQ _) _ ⟨x₁.2.2, x₁.2.1⟩ ?_
    linarith [dist_triangle4 (e (pX (Fin.last m)))
      (e (cornerForm r (diskExtension (g (ψ n))) (0, -t))) (e (g₁ (0, -t))) (e x₁.1),
      dist_comm (e (pX (Fin.last m))) (e (cornerForm r (diskExtension (g (ψ n))) (0, -t)))]
  -- windows with discs
  have hball : ∀ i, ∀ z ∈ B i, ∀ᶠ n in atTop,
      closedBall z 1 ⊆ (fun w : ℝ × ℝ => w + ((0 : ℝ), c n i)) ⁻¹' O (ψ n) := by
    intro i z hz
    filter_upwards [(hmoves i).eventually_ge_atTop (R - z.2),
      (hmoves' i).eventually_ge_atTop (R + z.2)] with k hk hk' y hy
    refine hwin (ψ k) (z.1, z.2 + c k i) ⟨((hsol i).2.2.subset hz).1, mem_univ _⟩
      ⟨by simp only; linarith, by simp only; linarith⟩ ?_
    rw [mem_closedBall] at hy ⊢
    simpa [Prod.dist_eq] using hy
  obtain ⟨χ, d, l, ι, p, fT, hχ, hd, hmeets, hchain, hf, hsum⟩ :=
    Δ.exists_windows_of_limits hne hP Tg h (u := fun n => f (ψ n)) (O := fun n => O (ψ n))
      (fun n => hv (ψ n)) hC (fun n => hgood (ψ n)) hq (fun i => ⟨(hsol i).1, (hsol i).2.2⟩)
      hpQ hpends hball
  -- the turns along the neck
  have hturn : Bubble.HasNeckTurns h (fun n => H (ψ n)) (fun n => f (ψ n)) x₀.1 d :=
    hfirst ▸ hturns (p := pX) (R₁ := |R| + R₁) hdrift hmoves hmoves' (hH.comp hψ.tendsto_atTop)
      (fun i => (hsol i).2.2.finite) (fun i => (hd i).2.2)
      (fun i => ⟨(hd i).1.1 _ rfl, (hd i).1.2.1 _ rfl⟩)
      (hgaps.mono fun n hn j t h₁ h₂ h₃ h₄ s hs =>
        (hn j t (by linarith [le_abs_self R]) (by linarith [le_abs_self R])
          (fun i hi => by linarith [h₃ i hi, abs_nonneg R])
          (fun i hi => by linarith [h₄ i hi, abs_nonneg R]) s hs).trans_le (by linarith))
  -- where centres deep in the neck sit
  have hnonempty : (Tendsto (fun n => (zc n).2) atTop atTop ∧
      Tendsto (fun n => H n - (zc n).2) atTop atTop ∧ ∀ n, zc n ∈ S ∧
        ENNReal.ofReal η < squareIntegral (e ∘ v n) (zc n) (ρ n)) → ∃ i, (B i).Nonempty := by
    rintro ⟨hfar, hfar', hbig⟩
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, |(zc (ψ n)).2 - c n i| ≤ R₁ := by
      by_contra hno
      push Not at hno
      obtain ⟨n, hall, hq', hRn, hRn', hρn⟩ := ((eventually_all.2 hno).and (hquiet.and
        (((hfar.comp hψ.tendsto_atTop).eventually_ge_atTop (R + R₁)).and
          (((hfar'.comp hψ.tendsto_atTop).eventually_ge_atTop (R + R₁)).and
            ((hρ.comp hψ.tendsto_atTop).eventually_lt_const zero_lt_one))))).exists
      simp only [Function.comp_apply] at hρn hRn hRn'
      refine absurd (hbig (ψ n)).2 (not_lt.2 (le_trans ?_
        (hq' _ hRn (by linarith) fun i => (hall i).le)))
      exact (squareIntegral_le_dirichletIntegral _ (a := (zc (ψ n)).2 - 1)
        (b := (zc (ψ n)).2 + 1) (by linarith) (by linarith)).trans (lintegral_mono_set
          (prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    obtain ⟨θ₁, hθ₁, hbound⟩ := extraction_of_frequently_atTop hi
    obtain ⟨z', hz', θ, hθ, hz⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₁) R₁)).tendsto_subseq
      (x := fun k => ((zc (ψ (θ₁ k))).1, (zc (ψ (θ₁ k))).2 - c (θ₁ k) i))
      fun k => ⟨(hbig _).1.1, abs_le.1 (hbound k)⟩
    refine ⟨i, z', IsPuncturedLimit.mem_of_eventually ((hsol i).2.2.of_eventually_eq
        (f' := fun k z => e (v (ψ (θ₁ (θ k))) (z.1, z.2 + c (θ₁ (θ k)) i)))
        (hθ₁.comp hθ).tendsto_atTop (Eventually.of_forall fun k => rfl))
      (((hsol i).1.contDiffOn_embedding Tg.contMDiff).mono (fun z hz => ⟨hz, mem_univ _⟩) |>.of_le
        (WithTop.coe_le_coe.2 le_top)) ⟨hz'.1, mem_univ _⟩ hη fun s hs =>
      eventually_lt_squareIntegral_of_tendsto (hρ.comp (hψ.comp (hθ₁.comp hθ)).tendsto_atTop) hz
        (fun k => ?_) hs⟩
    rw [show (fun z : ℝ × ℝ => e (v (ψ (θ₁ (θ k))) (z.1, z.2 + c (θ₁ (θ k)) i))) =
      fun z => (e ∘ v (ψ (θ₁ (θ k)))) (z.1, z.2 + c (θ₁ (θ k)) i) from rfl, squareIntegral_shift]
    simpa using (hbig (ψ (θ₁ (θ k)))).2
  refine ⟨fun n => ψ (χ n), m, fun n => c (χ n), B, fun i => pX i.castSucc, fun i => pX i.succ, d,
    l, ι, p, hψ.comp hχ,
    ⟨fun i j hij => ?_, fun i => ?_, fun i => (hd i).1, fun i => (hd i).2.1,
      fun i => (hsol i).2.2.finite, fun i => (hsol i).2.2.subset,
      fun i U hU z hz => ((hd i).2.2 U hU z hz).imp fun _ ht =>
        ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩, hmeets⟩,
    fun i => (hmoves' i).comp hχ.tendsto_atTop,
    { hchain with
      first := hchain.first.trans (Subtype.ext hfirst)
      last := hchain.last.trans (Subtype.ext hlast) },
    (hturn.comp_tendsto hχ.tendsto_atTop).of_subfamily ι hf hsum, hnonempty⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact ((tendsto_abs_atTop_atTop.comp (hdrift i j h)).comp hχ.tendsto_atTop).congr
        fun n => abs_sub_comm _ _
    · exact (tendsto_abs_atTop_atTop.comp (hdrift j i h)).comp hχ.tendsto_atTop
  · simpa only [one_mul, Function.comp_def] using (hmoves i).comp hχ.tendsto_atTop

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiAnalyticData

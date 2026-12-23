import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Curves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.DualCurveComplement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainsSlide
import Canon.Surface.Wajnryb.Proofs.ChainsNeighbourhood
import Canon.Surface.Wajnryb.Proofs.ChainsSmoothing

/-!
# Curves crossing a chain in one gap

On a closed oriented surface of genus `g` the complement of a chain of `2 g` curves is a plane, so
a curve which misses all of them but the fourth and crosses that one once is freely homotopic to
any other such curve crossing it in the same gap between the neighbours, and hence isotopic to
it.

## Main results

* `FurtherProofs.DInvariant.Surface.ChainPlumbing.isotopicWithCompactSupport_of_gap`.
-/

noncomputable section

open Set Filter Topology Function Manifold

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

namespace ChainPlumbing

open _root_.Surface.ChainPlumbing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {c : ℕ → Set S} {n : ℕ}

variable (P : ChainPlumbing o c n)

/-- The strips run backwards, turned by a half turn. -/
def flip (P : ChainPlumbing o c n) : ChainPlumbing o c n where
  strip i z := P.strip i (-z)
  width := P.width
  width_pos := P.width_pos
  width_le := P.width_le
  continuous i := (P.continuous i).comp continuous_neg
  periodic i z k := by
    simp only [neg_add]
    simpa using P.periodic i (-z) (-k)
  injective_mod i z w hz hw h := by
    obtain ⟨k, hk⟩ := P.injective_mod i (-z) (-w) (by simpa using hz) (by simpa using hw) h
    exact ⟨-k, by push_cast; linear_combination -hk⟩
  range_core i h1 h2 := by
    rw [← P.range_core i h1 h2]
    exact Subset.antisymm (range_subset_iff.2 fun x => ⟨-x, by simp⟩)
      (range_subset_iff.2 fun x => ⟨-x, by simp⟩)
  cross i h1 h2 z hr hi := by
    rw [P.cross i h1 h2 (-z) (by simpa using hr) (by simpa using hi),
      ← P.periodic i (-(1 / 2 + Complex.I * z)) 1]
    congr 1
    push_cast
    ring
  overlap i j h1 h2 h3 p q hp hq h := by
    obtain ⟨e, z, a, b, hr, hi, hp', hq'⟩ :=
      P.overlap i j h1 h2 h3 (-p) (-q) (by simpa using hp) (by simpa using hq) h
    exact ⟨e, -z, -a - 1, -b, by simpa using hr, by simpa using hi,
      by push_cast; linear_combination -hp', by push_cast; linear_combination -hq'⟩
  planeSign_eq_one i h1 h2 z hz := by
    obtain ⟨U, hU, hzU, hUi⟩ := P.exists_injOn i (z := -z) (by simpa using hz)
    have h := planeSign_comp (o := o) (G := P.strip i) (A := fun w => -w) (z := z) isOpen_univ
      continuous_neg.continuousOn neg_injective.injOn (mem_univ z) hU (P.continuous i).continuousOn
      hUi hzU
    have hdet : (-(ContinuousLinearMap.id ℝ ℂ)).det = 1 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    have hl := localSign_affine (-(ContinuousLinearMap.id ℝ ℂ)) 0 (by simp [hdet]) z
    rw [hdet, if_pos one_pos] at hl
    rw [P.planeSign_eq_one i h1 h2 (-z) (by simpa using hz),
      show Complex.localSign (fun w : ℂ => -w) z = 1 by simpa using hl, one_mul] at h
    exact h

/-- The strips turned by a half turn at a point. -/
theorem flip_strip (i : ℕ) (z : ℂ) : P.flip.strip i z = P.strip i (-z) := rfl

/-- A point of the fourth strip on another curve of the chain is at a crossing with the third or
fifth curve. -/
theorem re_eq_of_strip_four_mem (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hi4 : i ≠ 4)
    {z : ℂ} (hz : |z.im| < P.width) (h : P.strip 4 z ∈ c i) :
    (∃ k : ℤ, z.re = k) ∨ 5 ≤ n ∧ ∃ k : ℤ, z.re = 1 / 2 + k := by
  rw [← P.range_core i hi hin] at h
  obtain ⟨s, hs⟩ := h
  rcases lt_or_gt_of_ne hi4 with hlt | hgt
  · obtain ⟨-, w, a, b, -, -, hp, hq⟩ :=
      P.overlap i 4 hi hlt hn s z (by simpa using P.width_pos) hz hs
    obtain ⟨-, hp2⟩ := Complex.ext_iff.1 hp
    obtain ⟨hq1, -⟩ := Complex.ext_iff.1 hq
    simp at hp2 hq1
    exact .inl ⟨b, by rw [hq1, ← hp2, zero_add]⟩
  · obtain ⟨-, w, a, b, -, -, hp, hq⟩ :=
      P.overlap 4 i (by norm_num) hgt hin z s hz (by simpa using P.width_pos) hs.symm
    obtain ⟨hp1, -⟩ := Complex.ext_iff.1 hp
    obtain ⟨-, hq2⟩ := Complex.ext_iff.1 hq
    simp at hp1 hq2
    exact .inr ⟨by omega, a, by rw [hp1, ← hq2]; norm_num⟩

/-- A point of the fourth strip is on the fourth curve exactly on the axis. -/
theorem strip_four_mem_four (hn : 4 ≤ n) {z : ℂ} (hz : |z.im| ≤ 1) :
    P.strip 4 z ∈ c 4 ↔ z.im = 0 := by
  rw [← P.range_core 4 (by norm_num) hn]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := P.injective_mod 4 s z (by simp) hz hs
    simp [hk]
  · exact fun h => ⟨z.re, congrArg (P.strip 4) (Complex.ext (by simp) (by simp [h]))⟩

/-- An open interval free of crossings of the fourth curve with its neighbours. -/
def IsGap (_ : ChainPlumbing o c n) (lo hi : ℝ) : Prop :=
  ∀ t ∈ Ioo lo hi, ∀ k : ℤ, t ≠ k ∧ (5 ≤ n → t ≠ 1 / 2 + k)

/-- Off the axis the strip over a gap misses the chain. -/
theorem strip_four_mem_compl (hn : 4 ≤ n) {lo hi : ℝ} (hgap : P.IsGap lo hi) {z : ℂ}
    (hre : z.re ∈ Ioo lo hi) (hz : |z.im| < P.width) (him : z.im ≠ 0) :
    P.strip 4 z ∈ (⋃ i ∈ Finset.Icc 1 n, c i)ᶜ := by
  intro h
  obtain ⟨i, hi', hzi⟩ := mem_iUnion₂.1 h
  rw [Finset.mem_Icc] at hi'
  by_cases hi4 : i = 4
  · subst hi4
    exact him ((P.strip_four_mem_four hn (by linarith [P.width_le])).1 hzi)
  · rcases P.re_eq_of_strip_four_mem hn hi'.1 hi'.2 hi4 hz hzi with ⟨k, hk⟩ | ⟨h5, k, hk⟩
    · exact (hgap _ hre k).1 hk
    · exact (hgap _ hre k).2 h5 hk

/-- A curve off the chain crossing the fourth curve once in a gap, suitably parametrised, is
freely homotopic to the standard loops of the gap. -/
theorem exists_loopHomotopic_gapLoop (hn : 4 ≤ n) {lo hi : ℝ} (hgap : P.IsGap lo hi) {j : ℂ → S}
    (hj : IsOpenEmbedding j) (hjr : range j = (⋃ i ∈ Finset.Icc 1 n, c i)ᶜ) {C : Set S}
    (hC : IsSimpleClosedCurve C)
    (hCd : ∀ i, 1 ≤ i → i ≤ n → i ≠ 4 → Disjoint C (c i)) (h4 : CrossOnce C (c 4)) {x : ℝ}
    (hx : x ∈ Ioo lo hi) (hxC : P.strip 4 x ∈ C) :
    ∃ γ : ℝ → S, Continuous γ ∧ Periodic γ 1 ∧ (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧
      range γ = C ∧ ∃ η₀, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ → ∀ x' ∈ Ioo lo hi,
        LoopHomotopic γ (gapLoop (P.strip 4) j hj x' (P.width / 2) η) := by
  set q₀ := P.strip 4 (x : ℂ)
  set e := P.width / 2 with he
  have he0 : 0 < e := half_pos P.width_pos
  have hq4 : q₀ ∈ c 4 := (P.strip_four_mem_four hn (by simp)).2 (by simp)
  -- a square of the strip about the crossing
  set r := min e (min (x - lo) (hi - x))
  have hr : 0 < r := lt_min he0 (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hre : r ≤ e := min_le_left _ _
  set ψ : ℝ × ℝ → S := fun p => P.strip 4 ⟨x + (planeShrink r p).1, (planeShrink r p).2⟩
  have hψ : IsOpenEmbedding ψ :=
    P.isOpenEmbedding_square x hr (by linarith [P.width_le, min_le_left e (min (x - lo) (hi - x))])
  let Ψ := hψ.toOpenPartialHomeomorph ψ
  let A : ℝ × ℝ → ℂ := fun p => ⟨x + (planeShrink r p).1, (planeShrink r p).2⟩
  have hA : IsOpenEmbedding A := by
    have h := ((Homeomorph.addLeft ((x, 0) : ℝ × ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph).isOpenEmbedding.comp
      (isOpenEmbedding_planeShrink hr)
    convert h using 1
    funext p
    exact Complex.ext (by simp [A]) (by simp [A])
  let ℓ : S → ℂ := fun y => A (Ψ.symm y)
  have hℓ : ContinuousOn ℓ (range ψ) :=
    hA.continuous.comp_continuousOn (by simpa [Ψ] using Ψ.symm.continuousOn)
  have hℓinv : ∀ y ∈ range ψ, P.strip 4 (ℓ y) = y := fun y hy =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv ψ hψ hy
  have hℓb : ∀ y, (ℓ y).re ∈ Ioo lo hi ∧ |(ℓ y).im| ≤ e := fun y => by
    have h := planeShrink_mem_ball hr (Ψ.symm y)
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    obtain ⟨h1, h2⟩ := abs_lt.1 h.1
    have h3 : r ≤ x - lo := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : r ≤ hi - x := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨⟨show lo < x + _ by linarith, show x + _ < hi by linarith⟩, (h.2.le).trans hre⟩
  have hψ0 : ψ (0, 0) = q₀ := by
    simp only [ψ, q₀, show ((0, 0) : ℝ × ℝ) = 0 from rfl, planeShrink_zero]
    congr 1
    exact Complex.ext (by simp) (by simp)
  -- the crossing chart
  have hCc : C ∩ c 4 = {q₀} := by
    obtain ⟨φ, -, hφx, -⟩ := h4
    rw [hφx, eq_comm, singleton_eq_singleton_iff]
    exact mem_singleton_iff.1 (hφx ▸ (⟨hxC, hq4⟩ : q₀ ∈ C ∩ c 4))
  obtain ⟨φ, hφ, hφx, hφC, hφ4, hφr⟩ := h4.exists_chart_subset hψ.isOpen_range (by
    rw [hCc, singleton_subset_iff]
    exact ⟨_, hψ0⟩)
  have hφ0 : φ (0, 0) = q₀ := (singleton_eq_singleton_iff.1 (hCc.symm.trans hφx)).symm
  obtain ⟨ρ, hρ, σ, hσ, hside⟩ := exists_sign_along φ hφ (T := fun y => (ℓ y).im) hψ.isOpen_range
    (hφr (mem_range_self _)) (Complex.continuous_im.comp_continuousOn hℓ) (fun p hp => by
      rw [← P.strip_four_mem_four hn ((hℓb (φ p)).2.trans (by linarith [P.width_le])),
        hℓinv _ hp, ← mem_preimage, hφ4]
      rfl) (fun O hO h0 => by
      have hAo : range A ∈ 𝓝 (x : ℂ) := hA.isOpen_range.mem_nhds
        ⟨0, Complex.ext (by simp [A, planeShrink_zero]) (by simp [A, planeShrink_zero])⟩
      have hGO : P.strip 4 ⁻¹' O ∈ 𝓝 (x : ℂ) :=
        (P.continuous 4).continuousAt.preimage_mem_nhds (hO.mem_nhds (by rwa [hφ0] at h0))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hAo hGO)
      have key : ∀ b : ℝ, |b| < δ → ∃ y ∈ O ∩ range ψ, (ℓ y).im = b := fun b hb => by
        obtain ⟨⟨p, hp⟩, hpO⟩ := hball (show (⟨x, b⟩ : ℂ) ∈ Metric.ball (x : ℂ) δ by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖(⟨x, b⟩ : ℂ) - x‖ = ‖(b : ℂ) * Complex.I‖ := by
                congr 1; exact Complex.ext (by simp) (by simp)
            _ < δ := by simpa using hb)
        refine ⟨ψ p, ⟨?_, mem_range_self p⟩, ?_⟩
        · show P.strip 4 (A p) ∈ O
          rw [hp]
          exact hpO
        · simp only [ℓ, Ψ, hψ.toOpenPartialHomeomorph_left_inv, hp]
      obtain ⟨y, hy, hy'⟩ := key (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
      obtain ⟨y', hy'', hy'''⟩ := key (-(δ / 2))
        (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)
      exact ⟨⟨y, hy, by rw [hy']; linarith⟩, y', hy'', by rw [hy''']; linarith⟩)
  -- the parametrisation
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ C, q₀ ≠ q := by
    obtain ⟨v, hv, rfl⟩ := hC
    by_cases h : q₀ = v 1
    · refine ⟨v (-1), mem_range_self _, fun h' => ?_⟩
      exact Circle.ext_iff.not.2 (by norm_num) (hv.injective (h.symm.trans h'))
    · exact ⟨_, mem_range_self _, h⟩
  obtain ⟨γ, hγ, hγp, hγi, hγr, hγ0, -⟩ := hC.exists_param hxC hq hqne
  let Φ := hφ.toOpenPartialHomeomorph φ
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η₁ > 0, ∀ t : ℝ, |t| ≤ η₁ →
      γ t ∈ range φ ∧ Φ.symm (γ t) ∈ Metric.ball (0 : ℝ × ℝ) ρ := by
    have hnear : γ ⁻¹' (φ '' Metric.ball 0 ρ) ∈ 𝓝 (0 : ℝ) := hγ.continuousAt.preimage_mem_nhds
      ((hφ.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self hρ, hφ0.trans hγ0.symm⟩)
    obtain ⟨η₁, hη₁, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
    refine ⟨η₁, hη₁, fun t ht => ?_⟩
    obtain ⟨p, hp, hpt⟩ := hsub (show t ∈ Metric.closedBall (0 : ℝ) η₁ by simpa using ht)
    refine ⟨⟨p, hpt⟩, ?_⟩
    rwa [← hpt, show Φ.symm (φ p) = p from hφ.toOpenPartialHomeomorph_left_inv]
  set η₂ := min η₁ (1 / 4)
  have hη₂ : 0 < η₂ := lt_min hη₁ (by norm_num)
  have hsmall : ∀ t ∈ Icc (-η₂) η₂, |t| ≤ η₁ := fun t ht => (abs_le.2 ht).trans (min_le_left _ _)
  set f : ℝ → ℝ := fun t => (Φ.symm (γ t)).1
  have hφinv : ∀ t ∈ Icc (-η₂) η₂, φ (Φ.symm (γ t)) = γ t := fun t ht =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv φ hφ (hη₁' t (hsmall t ht)).1
  have hsnd : ∀ t ∈ Icc (-η₂) η₂, (Φ.symm (γ t)).2 = 0 := fun t ht => by
    have hmem : Φ.symm (γ t) ∈ φ ⁻¹' C := by
      rw [mem_preimage, hφinv t ht, ← hγr]
      exact mem_range_self t
    rwa [hφC] at hmem
  have hfc : ContinuousOn f (Icc (-η₂) η₂) :=
    continuous_fst.comp_continuousOn ((by simpa [Φ] using Φ.symm.continuousOn :
      ContinuousOn Φ.symm (range φ)).comp hγ.continuousOn fun t ht => (hη₁' t (hsmall t ht)).1)
  have hfi : InjOn f (Icc (-η₂) η₂) := fun s hs t ht h => by
    have heq : Φ.symm (γ s) = Φ.symm (γ t) :=
      Prod.ext h (by rw [hsnd s hs, hsnd t ht])
    obtain ⟨k, rfl⟩ := hγi s t (by rw [← hφinv s hs, ← hφinv t ht, heq])
    have hk : |(k : ℝ)| < 1 := abs_lt.2
      ⟨by linarith [hs.2, ht.1, min_le_right η₁ (1 / 4)],
        by linarith [hs.1, ht.2, min_le_right η₁ (1 / 4)]⟩
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
    simp
  have hf0 : f 0 = 0 := by
    simp only [f, hγ0, ← hφ0, Φ, hφ.toOpenPartialHomeomorph_left_inv]
  have h0mem : (0 : ℝ) ∈ Icc (-η₂) η₂ := ⟨by linarith, hη₂.le⟩
  -- the direction in which the curve goes up
  obtain ⟨κ, hκ, hup⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ t ∈ Ioc 0 η₂,
      0 < σ * f (κ * t) ∧ σ * f (κ * -t) < 0 := by
    have hIcc : ∀ {t}, t ∈ Ioc 0 η₂ → t ∈ Icc (-η₂) η₂ ∧ -t ∈ Icc (-η₂) η₂ := fun ht =>
      ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with hm | hm
    · rcases hσ with rfl | rfl
      · refine ⟨1, .inl rfl, fun t ht => ?_⟩
        have h1 := hm h0mem (hIcc ht).1 ht.1
        have h2 := hm (hIcc ht).2 h0mem (neg_lt_zero.2 ht.1)
        simp only [one_mul, hf0] at h1 h2 ⊢
        exact ⟨h1, h2⟩
      · refine ⟨-1, .inr rfl, fun t ht => ?_⟩
        have h1 := hm h0mem (hIcc ht).1 ht.1
        have h2 := hm (hIcc ht).2 h0mem (neg_lt_zero.2 ht.1)
        simp only [neg_one_mul, neg_neg, hf0] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
    · rcases hσ with rfl | rfl
      · refine ⟨-1, .inr rfl, fun t ht => ?_⟩
        have h1 := hm h0mem (hIcc ht).1 ht.1
        have h2 := hm (hIcc ht).2 h0mem (neg_lt_zero.2 ht.1)
        simp only [one_mul, neg_one_mul, neg_neg, hf0] at h1 h2 ⊢
        exact ⟨h2, h1⟩
      · refine ⟨1, .inl rfl, fun t ht => ?_⟩
        have h1 := hm h0mem (hIcc ht).1 ht.1
        have h2 := hm (hIcc ht).2 h0mem (neg_lt_zero.2 ht.1)
        simp only [one_mul, neg_one_mul, hf0] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
  let δ : ℝ → S := fun t => γ (κ * t)
  have hκint : ∀ k : ℤ, ∃ l : ℤ, κ * k = l := fun k => by
    rcases hκ with rfl | rfl
    · exact ⟨k, one_mul _⟩
    · exact ⟨-k, by push_cast; ring⟩
  have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hδp : Periodic δ 1 := fun t => by
    obtain ⟨l, hl⟩ := hκint 1
    show γ (κ * (t + 1)) = γ (κ * t)
    rw [mul_add, mul_one, show κ = (l : ℝ) * 1 by simpa using hl]
    exact hγp.int_mul l _
  have hδr : range δ = C := by
    rw [← hγr]
    exact Subset.antisymm (range_subset_iff.2 fun t => mem_range_self _)
      (range_subset_iff.2 fun t => ⟨κ * t, by simp [δ, ← mul_assoc, hκκ]⟩)
  have hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, t = s + k := fun s t h => by
    obtain ⟨k, hk⟩ := hγi _ _ h
    obtain ⟨l, hl⟩ := hκint k
    refine ⟨l, ?_⟩
    rw [← hl, ← one_mul t, ← hκκ, mul_assoc, hk, mul_add, ← mul_assoc, hκκ, one_mul]
  have hδc : Continuous δ := hγ.comp (by fun_prop)
  have hκabs : ∀ t, |κ * t| = |t| := fun t => by rcases hκ with rfl | rfl <;> simp
  refine ⟨δ, hδc, hδp, hδi, hδr, η₂, hη₂, fun η hη hηle x' hx' => ?_⟩
  have hη1 : 2 * η < 1 := by linarith [min_le_right η₁ (1 / 4)]
  have hin : ∀ t ∈ Icc (-η) η, κ * t ∈ Icc (-η₂) η₂ := fun t ht => abs_le.1 <| by
    rw [hκabs]
    exact (abs_le.2 ⟨by linarith [ht.1], ht.2⟩).trans hηle
  have hδψ : ∀ t ∈ Icc (-η) η, δ t ∈ range ψ := fun t ht => by
    rw [show δ t = φ (Φ.symm (γ (κ * t))) from (hφinv _ (hin t ht)).symm]
    exact hφr (mem_range_self _)
  refine loopHomotopic_gapLoop hj (P.continuous 4) he0 hη hη1 hx'
    (fun z hz1 hz2 hz3 => hjr ▸ P.strip_four_mem_compl hn hgap hz1
      (hz2.trans_lt (by linarith [P.width_pos])) hz3)
    hδc hδp ?_ (z := fun t => ℓ (δ t)) (hℓ.comp hδc.continuousOn hδψ)
    (fun t ht => hℓinv _ (hδψ t ht)) (fun t _ => (hℓb _).1) (fun t _ => (hℓb _).2) ?_ ?_
  · intro t ht
    rw [hjr]
    intro hbad
    obtain ⟨i, hi', hti⟩ := mem_iUnion₂.1 hbad
    rw [Finset.mem_Icc] at hi'
    have htC : δ t ∈ C := hδr ▸ mem_range_self t
    by_cases hi4 : i = 4
    · subst hi4
      have hq0 : δ t = q₀ := mem_singleton_iff.1 (hCc ▸ (⟨htC, hti⟩ : δ t ∈ C ∩ c 4))
      obtain ⟨k, hk⟩ := hδi 0 t (by rw [hq0, ← hγ0]; simp [δ])
      rw [zero_add] at hk
      subst hk
      have h1 : (0 : ℝ) < k := by linarith [ht.1]
      have h2 : (k : ℝ) < 1 := by linarith [ht.2]
      norm_cast at h1 h2
      omega
    · exact disjoint_left.1 (hCd i hi'.1 hi'.2 hi4) htC hti
  · have hmem := hin η (right_mem_Icc.2 (by linarith))
    obtain ⟨-, hp, hn'⟩ := hside _ (hη₁' _ (hsmall _ hmem)).2
    rw [hφinv _ hmem] at hp hn'
    have hfs := (hup η ⟨hη, hηle⟩).1
    show 0 < (ℓ (γ (κ * η))).im
    rcases hσ with rfl | rfl
    · simpa using hp (by simpa [f] using hfs)
    · simpa using hn' (by simpa [f] using hfs)
  · have hmem := hin (-η) (left_mem_Icc.2 (by linarith))
    obtain ⟨-, hp, hn'⟩ := hside _ (hη₁' _ (hsmall _ hmem)).2
    rw [hφinv _ hmem] at hp hn'
    have hfs := (hup η ⟨hη, hηle⟩).2
    show (ℓ (γ (κ * -η))).im < 0
    rcases hσ with rfl | rfl
    · simpa using hn' (by simpa [f] using hfs)
    · simpa using hp (by simpa [f] using hfs)

end ChainPlumbing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **Freely homotopic nonseparating curves are isotopic**, the curves being continuous and one
of them crossing some simple closed curve once. -/
theorem isotopicWithCompactSupport_of_loopHomotopic_of_crossOnce [ConnectedSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {γ γ' : ℝ → S} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hγ' : Continuous γ') (hγ'p : Periodic γ' 1)
    (hγ'i : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k) {C C' d : Set S}
    (hC : IsSimpleClosedCurve C) (hC' : IsSimpleClosedCurve C') (hr : range γ = C)
    (hr' : range γ' = C') (hd : IsSimpleClosedCurve d) (hCd : CrossOnce C d)
    (h : LoopHomotopic γ γ') : IsotopicWithCompactSupport C C' := by
  obtain ⟨x, F, hF, hF0, -, hF1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty hC (disjoint_empty C)
  obtain ⟨y, F', hF', hF'0, -, hF'1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty hC' (disjoint_empty C')
  have hiso : ∀ (G : unitInterval → S ≃ₜ S), Continuous (fun q : unitInterval × S => G q.1 q.2) →
      G 0 = Homeomorph.refl S → ∀ K, IsotopicWithCompactSupport K (G 1 '' K) := fun G hG hG0 K =>
    IsotopicWithCompactSupport.of_family G hG hG0 isCompact_univ (fun _ z hz => absurd trivial hz) K
  have hmove : ∀ {δ : ℝ → S}, Continuous δ → Periodic δ 1 →
      (∀ s t, δ s = δ t → ∃ k : ℤ, t = s + k) → ∀ (G : unitInterval → S ≃ₜ S),
      Continuous (fun q : unitInterval × S => G q.1 q.2) → G 0 = Homeomorph.refl S →
      ∀ z : Canon.SimpleClosedCurve (𝓡 2) S, G 1 '' range δ = z.range →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic δ fun s => z.toFun (ε * s) := by
    intro δ hδ hδp hδi G hG hG0 z hz
    obtain ⟨ε, hε, hεh⟩ := LoopHomotopic.of_range_subset_range (α := fun t => G 1 (δ t))
      (β := z.toFun) ((G 1).continuous.comp hδ) (fun t => congrArg (G 1) (hδp t))
      (fun s t hst => hδi s t ((G 1).injective hst)) z.contMDiff_toFun.continuous z.periodic
      z.injective_mod (by
        have : range (fun t => G 1 (δ t)) = G 1 '' range δ := range_comp (G 1) δ
        rw [this, hz]
        exact subset_rfl)
    exact ⟨ε, hε, (LoopHomotopic.of_family hG hG0 hδ hδp).trans hεh⟩
  obtain ⟨ε, hε, h1⟩ := hmove hγ hγp hγi F hF hF0 x (hr ▸ hF1)
  obtain ⟨ε', hε', h2⟩ := hmove hγ' hγ'p hγ'i F' hF' hF'0 y (hr' ▸ hF'1)
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h3 : LoopHomotopic x.toFun fun s => y.toFun (ε' * ε * s) := by
    have h4 := ((h1.symm.trans h).trans h2).comp_mul hε
    simp only [← mul_assoc, hεε, one_mul] at h4
    exact h4
  -- the smooth curve does not separate
  have hd' : IsSimpleClosedCurve (F 1 '' d) := hd.image (F 1).isEmbedding
  have hx : CrossOnce x.range (F 1 '' d) := hF1 ▸ (crossOnce_image_homeomorph (F 1)).2 hCd
  have hcut : Canon.IsCutSystem fun _ : Fin 1 => x := by
    refine ⟨Subsingleton.pairwise, ?_, ?_⟩ <;> rw [iUnion_const]
    · by_contra hne
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      obtain ⟨p, -, hpx, -⟩ := hx
      obtain ⟨v, hv, hvr⟩ := hd'
      have hone : ∀ w, v w = p (0, 0) := fun w =>
        mem_singleton_iff.1 (hpx ▸ (⟨hne ▸ mem_univ _, hvr ▸ mem_range_self w⟩ :
          v w ∈ x.range ∩ F 1 '' d))
      exact Circle.ext_iff.not.2 (by norm_num) (hv.injective ((hone 1).trans (hone (-1)).symm))
    · exact isPreconnected_compl_of_crossOnce hasPlaneCharts_surface
        (hF1 ▸ hC.image (F 1).isEmbedding) hd' hx
  have hε'' : ε' * ε = 1 ∨ ε' * ε = -1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  refine (hiso F hF hF0 C).trans ?_
  rw [hF1]
  refine (CutSystem.isotopicWithCompactSupport_of_loopHomotopic o hcut 0 hε'' h3).trans ?_
  rw [← hF'1]
  exact (hiso F' hF' hF'0 C').symm

namespace ChainPlumbing

variable {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} {c : ℕ → Set S}

/-- **One gap, one curve.**  Two curves which miss every curve of a full chain but the fourth,
and cross that once in the same gap, are isotopic. -/
theorem isotopicWithCompactSupport_of_gap (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) (P : ChainPlumbing o c (2 * g))
    {lo hi : ℝ} (hgap : P.IsGap lo hi) {C C' : Set S} (hC : IsSimpleClosedCurve C)
    (hC' : IsSimpleClosedCurve C')
    (hCd : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint C (c i))
    (hC'd : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint C' (c i))
    (h4 : CrossOnce C (c 4)) (h4' : CrossOnce C' (c 4)) {x x' : ℝ} (hx : x ∈ Ioo lo hi)
    (hx' : x' ∈ Ioo lo hi) (hxC : P.strip 4 x ∈ C) (hxC' : P.strip 4 x' ∈ C') :
    IsotopicWithCompactSupport C C' := by
  have := Sg.isOfType.connectedSpace
  have hn : 4 ≤ 2 * g := by omega
  obtain ⟨E⟩ := hc.nonempty_homeomorph_compl Sg (by omega)
  set Γ := ⋃ i ∈ Finset.Icc 1 (2 * g), c i
  have hΓ : IsClosed Γ := (Finset.finite_toSet _).isClosed_biUnion fun i hi => by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have hs : IsSimpleClosedCurve (c (i - 1 + 1)) := hc.isSimpleClosedCurve ⟨i - 1, by omega⟩
    rw [Nat.sub_add_cancel hi1] at hs
    obtain ⟨v, hv, hvr⟩ := hs
    exact hvr ▸ (isCompact_range hv.continuous).isClosed
  let j : ℂ → S := fun z => (E z : S)
  have hj : IsOpenEmbedding j :=
    hΓ.isOpen_compl.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  have hjr : range j = Γᶜ := by
    rw [show j = Subtype.val ∘ E from rfl, range_comp, E.surjective.range_eq, image_univ,
      Subtype.range_coe]
  obtain ⟨γ, hγ, hγp, hγi, hγr, η₁, hη₁, h1⟩ :=
    P.exists_loopHomotopic_gapLoop hn hgap hj hjr hC hCd h4 hx hxC
  obtain ⟨γ', hγ', hγ'p, hγ'i, hγ'r, η₂, hη₂, h2⟩ :=
    P.exists_loopHomotopic_gapLoop hn hgap hj hjr hC' hC'd h4' hx' hxC'
  have hη : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have h4s : IsSimpleClosedCurve (c 4) := hc.isSimpleClosedCurve ⟨3, by omega⟩
  exact isotopicWithCompactSupport_of_loopHomotopic_of_crossOnce o hγ hγp hγi hγ' hγ'p hγ'i hC hC'
    hγr hγ'r h4s h4 ((h1 _ hη (min_le_left _ _) x hx).trans
      (h2 _ hη (min_le_right _ _) x hx).symm)

end ChainPlumbing

end FurtherProofs.DInvariant.Surface

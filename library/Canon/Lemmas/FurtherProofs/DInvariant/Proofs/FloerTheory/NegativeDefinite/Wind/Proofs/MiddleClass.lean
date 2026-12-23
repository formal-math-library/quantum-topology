import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection

/-!
# The classes of the upper families of a frame

A graph in a band is homotopic to the core.  The last middle circle is the squeezed line
`u + v = 3/10` of the torus, and pushing `v` to zero sweeps in the cross a square between it, the
longitude and the meridian, so in homology it is the longitude less the meridian.  Hence the
intersection numbers of the lower circles with the middle family are those with the meridian
system at the bands, and the difference of those with the longitude and the meridian at the last
circle.  The last meridian circle meets the last middle circle once, negatively.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.degree_band_graph`: graphs in a band.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.degree_middle_last_add`: the squeezed line.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.algebraicIntersection_middle_castSucc`,
  `algebraicIntersection_longitude_castSucc`, `algebraicIntersection_middle_last_add`: the
  intersection numbers with a circle transverse to the families.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.algebraicIntersection_last`: the one
  crossing. -/

open scoped Manifold ContDiff Real

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.GenusDetection
  FurtherProofs.DInvariant.FloerAnalysis.GenusDetection FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {ε : ℝ}

/-- **A graph in a band has the degrees of the core.** -/
theorem degree_band_graph (F : TriangleFrame S t) (j : Fin t) {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Periodic h (2 * π)) (u : C(S, Circle))
    (hγ : Continuous (graphCircle (F.band j) h)) (hβ : Continuous (graphCircle (F.band j) 0)) :
    Circle.degree (u.comp ⟨_, hγ⟩) = Circle.degree (u.comp ⟨_, hβ⟩) := by
  have hp : ∀ r : ℝ, Periodic (fun s => F.band j (s, r * h s)) (2 * π) :=
    fun r => (F.isBand j).periodic_graph fun s => by simp only [hper s]
  set H : C(unitInterval × Circle, S) :=
    ⟨fun p => circleDescent (fun s => F.band j (s, (p.1 : ℝ) * h s)) p.2, by
      refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective,
        Circle.exp.continuous, Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap
        |>.continuous_iff.2 ?_
      have : Continuous fun p : unitInterval × ℝ => F.band j (p.2, (p.1 : ℝ) * h p.2) :=
        (F.isBand j).contMDiff.continuous.comp (by fun_prop)
      exact this.congr fun p => (circleDescent_exp (hp p.1) p.2).symm⟩ with hH
  refine (Circle.degree_eq_of_homotopic ⟨{
    toContinuousMap := u.comp H
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩).symm
  · simp [hH, graphCircle, circleDescent]
  · simp [hH, graphCircle, circleDescent]

/-- **The squeezed line**: its degrees are those of the longitude less those of the meridian. -/
theorem degree_middle_last_add (F : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : ε ≤ F.radius) (u : C(S, Circle))
    (hγ : Continuous (F.middleSystem hε hε' (Fin.last t)))
    (hβ : Continuous (F.meridianSystem (Fin.last t)))
    (hδ : Continuous (F.longitudeSystem ε (Fin.last t))) :
    Circle.degree (u.comp ⟨_, hγ⟩) + Circle.degree (u.comp ⟨_, hβ⟩) =
      Circle.degree (u.comp ⟨_, hδ⟩) := by
  set η : ℝ := 1 / 8
  have hη : (0 : ℝ) < η := by norm_num [η]
  have hη' : η < 1 / 2 := by norm_num [η]
  set q : ℝ → ℝ := squeeze η ε with hq
  have hqc : Continuous q := (contDiff_squeeze hη hη').continuous
  have hq0 : q 0 = 0 := by rw [hq, squeeze_of_abs_le hη hη' (m := 0) (by simp; linarith)]; simp
  have hq1 : q 1 = 1 := by
    rw [hq, squeeze_of_abs_le hη hη' (m := 1) (by norm_num [η])]; simp
  have hcross : ∀ σ s : unitInterval,
      (q s, q ((σ : ℝ) * (3 / 10 - s))) ∈ cross F.radius := fun σ s => by
    obtain ⟨hs₀, hs₁⟩ := s.2
    obtain ⟨hσ₀, hσ₁⟩ := σ.2
    have hR := F.radius_pos
    refine mem_cross.2 ?_
    rcases lt_or_ge (s : ℝ) (3 / 8) with h | h
    · refine Or.inl ⟨0, ?_⟩
      rw [hq, squeeze_of_abs_le hη hη' (m := 0) (by simp [η, abs_of_nonneg hs₀]; linarith)]
      simp [abs_of_nonneg hs₀, abs_of_pos hε]
      nlinarith
    rcases lt_or_ge (5 / 8) (s : ℝ) with h' | h'
    · refine Or.inl ⟨1, ?_⟩
      rw [hq, squeeze_of_abs_le hη hη' (m := 1) (by
        simp [η, abs_of_nonpos (sub_nonpos.2 hs₁)]; linarith)]
      simp [abs_mul, abs_of_nonpos (sub_nonpos.2 hs₁), abs_of_pos hε]
      nlinarith
    · have hz : |(σ : ℝ) * (3 / 10 - s)| ≤ 13 / 40 := by
        rw [abs_le]; constructor <;> nlinarith
      refine Or.inr ⟨0, ?_⟩
      rw [hq, squeeze_of_abs_le hη hη' (s := (σ : ℝ) * (3 / 10 - s)) (m := 0)
        (by simp [η, -abs_mul]; linarith)]
      simp only [Int.cast_zero, zero_add, sub_zero, abs_mul ε, abs_of_pos hε]
      nlinarith
  have hcont : Continuous fun p : unitInterval × unitInterval =>
      u (F.torus (q p.2, q ((p.1 : ℝ) * (3 / 10 - p.2)))) :=
    u.continuous.comp <| ContinuousOn.comp_continuous (fun x hx =>
      (F.torus_isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt)
      (by fun_prop) fun p => hcross p.1 p.2
  -- the lifts along the three circles
  obtain ⟨Mi, hMi⟩ := Circle.exists_lift (u.comp ⟨_, hγ⟩)
  obtain ⟨Me, hMe⟩ := Circle.exists_lift (u.comp ⟨_, hβ⟩)
  obtain ⟨Lo, hLo⟩ := Circle.exists_lift (u.comp ⟨_, hδ⟩)
  have eMi : ∀ v, u (F.torus (v, middleHeight hε hε' v)) = Circle.exp (Mi (2 * π * v)) := fun v => by
    rw [hMi]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, middleSystem, Fin.snoc_last,
      graphCircle]
    rw [circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
        (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩)]
    simp [longitudeChart, middleHeight, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have eMe : ∀ v, u (F.torus (0, v)) = Circle.exp (Me (2 * π * v)) := fun v => by
    rw [hMe]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, meridianSystem, Fin.snoc_last,
      graphCircle]
    rw [circleDescent_exp F.periodic_meridianChart]
    simp [meridianChart, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have eLo : ∀ v, u (F.torus (v, 0)) = Circle.exp (Lo (2 * π * v)) := fun v => by
    rw [hLo]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, longitudeSystem, Fin.snoc_last,
      graphCircle]
    rw [circleDescent_exp F.periodic_longitude]
    simp [longitudeChart, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  -- the lift on the square
  set K : C(unitInterval × unitInterval, Circle) := ⟨_, hcont⟩ with hK
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : C(unitInterval, ℝ), ∀ s, F₀ s = Lo (2 * π * q s) :=
    ⟨Lo.comp ⟨fun s => 2 * π * q s, by fun_prop⟩, fun _ => rfl⟩
  have hK₀ : ∀ s, K (0, s) = Circle.exp (F₀ s) := fun s => by
    simp [hK, hF₀, hq0, eLo]
  set L := Circle.isCoveringMap_exp.liftHomotopy K F₀ hK₀
  have hL : ∀ p, Circle.exp (L p) = K p :=
    fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K F₀ hK₀) p
  have hL₀ : ∀ s, L (0, s) = F₀ s := Circle.isCoveringMap_exp.liftHomotopy_zero K F₀ hK₀
  obtain ⟨m₁, h₁⟩ := Circle.exists_int_of_exp_eq (F := fun s => L (1, s))
    (G := fun s : unitInterval => Mi (2 * π * q s)) (by fun_prop) (by fun_prop) fun s => by
      rw [hL, ← eMi, hq, middleHeight, diagonalHeight_squeeze]
      simp [hK, hq, η]
  obtain ⟨m₂, h₂⟩ := Circle.exists_int_of_exp_eq (F := fun σ => L (σ, 0))
    (G := fun σ : unitInterval => Me (2 * π * q ((σ : ℝ) * (3 / 10)))) (by fun_prop) (by fun_prop)
    fun σ => by
      rw [hL, ← eMe]
      simp [hK, hq0]
  obtain ⟨m₃, h₃⟩ := Circle.exists_int_of_exp_eq (F := fun σ => L (σ, 1))
    (G := fun σ : unitInterval => Me (2 * π * q ((σ : ℝ) * (3 / 10 - 1)))) (by fun_prop)
    (by fun_prop) fun σ => by
      rw [hL, ← eMe]
      simp only [hK, ContinuousMap.coe_mk, Set.Icc.coe_one, hq1]
      exact congrArg u (F.torus_eq_of_sub ⟨1, by simp⟩ ⟨0, by simp⟩)
  have hqc' : q (3 / 10 - 1) = q (3 / 10) - 1 := by
    have := squeeze_add_intCast (η := η) (ε := ε) (3 / 10) (-1)
    rw [hq]
    push_cast at this ⊢
    linarith
  have a := h₁ 1; have b := h₁ 0; have c := h₂ 1; have d := h₂ 0
  have e := h₃ 1; have f := h₃ 0; have g := hL₀ 0; have g' := hL₀ 1
  have p₁ := Circle.lift_add_two_pi Mi.continuous hMi 0
  have p₂ := Circle.lift_add_two_pi Me.continuous hMe (2 * π * (q (3 / 10) - 1))
  have p₃ := Circle.lift_add_two_pi Lo.continuous hLo 0
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, mul_one, mul_zero, hq0, hq1,
    hqc', hF₀, zero_add] at a b c d e f g g' p₁ p₃
  rw [show 2 * π * (q (3 / 10) - 1) + 2 * π = 2 * π * q (3 / 10) by ring] at p₂
  have : ((Circle.degree (u.comp ⟨_, hγ⟩) + Circle.degree (u.comp ⟨_, hβ⟩) : ℤ) : ℝ) * (2 * π) =
      (Circle.degree (u.comp ⟨_, hδ⟩) : ℝ) * (2 * π) := by
    push_cast
    linarith
  exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this

variable [RiemannSurface S] [CompactSpace S]

/-- **A circle has the same intersection numbers with a graph in a band as with the core.** -/
theorem algebraicIntersection_band_graph (F : TriangleFrame S t) (j : Fin t) {h : ℝ → ℝ}
    (hh : Continuous h) (hper : Periodic h (2 * π)) {γ : Circle → S}
    (he : γ = graphCircle (F.band j) h) (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hx : ∀ s r, c s = γ r → crossingSign c γ s r ≠ 0)
    (hx' : ∀ s r, c s = F.meridianSystem (Fin.castSucc j) r →
      crossingSign c (F.meridianSystem (Fin.castSucc j)) s r ≠ 0) :
    algebraicIntersection c γ = algebraicIntersection c (F.meridianSystem (Fin.castSucc j)) := by
  subst he
  obtain ⟨u, hu⟩ := exists_isDualMap hc
  have hβ := F.isSmoothEmbedding_meridianSystem (Fin.castSucc j)
  rw [← degree_eq_algebraicIntersection hc hγ hx hu,
    ← degree_eq_algebraicIntersection hc hβ hx' hu,
    degree_band_graph F j hh hper u _ (by
      simpa [TriangleFrame.meridianSystem] using hβ.isEmbedding.continuous)]
  simp only [TriangleFrame.meridianSystem, Fin.snoc_castSucc]

/-- **At the bands the middle family meets a transverse family as the cores do.** -/
theorem algebraicIntersection_middle_castSucc (F : TriangleFrame S t) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) {a : Fin (t + 1) → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hab : IsTransversePair a F.meridianSystem)
    (hac : IsTransversePair a (F.middleSystem hε (by linarith))) (i : Fin (t + 1)) (j : Fin t) :
    algebraicIntersection (a i) (F.middleSystem hε (by linarith) (Fin.castSucc j)) =
      algebraicIntersection (a i) (F.meridianSystem (Fin.castSucc j)) :=
  algebraicIntersection_band_graph F j (h := fun s => ε * Real.sin s) (by fun_prop)
    (fun s => by simp) (by simp [TriangleFrame.middleSystem])
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr _) (ha i) (hac i _) (hab i _)

/-- **At the bands the longitude family meets a transverse family as the cores do.** -/
theorem algebraicIntersection_longitude_castSucc (F : TriangleFrame S t) (hε : 0 < ε)
    (hε' : ε < 1 / 2) {a : Fin (t + 1) → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hab : IsTransversePair a F.meridianSystem)
    (had : IsTransversePair a (F.longitudeSystem ε)) (i : Fin (t + 1)) (j : Fin t) :
    algebraicIntersection (a i) (F.longitudeSystem ε (Fin.castSucc j)) =
      algebraicIntersection (a i) (F.meridianSystem (Fin.castSucc j)) :=
  algebraicIntersection_band_graph F j (h := fun s => 2 * ε * Real.sin (s - π / 3)) (by fun_prop)
    (fun s => by
      simp only
      rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi])
    (by simp [TriangleFrame.longitudeSystem]) (F.isSmoothEmbedding_longitudeSystem hε hε' _)
    (ha i) (had i _) (hab i _)

/-- **The last middle circle meets a transverse family as the longitude less the meridian.** -/
theorem algebraicIntersection_middle_last_add (F : TriangleFrame S t) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) {a : Fin (t + 1) → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hab : IsTransversePair a F.meridianSystem)
    (hac : IsTransversePair a (F.middleSystem hε (by linarith)))
    (had : IsTransversePair a (F.longitudeSystem ε)) (i : Fin (t + 1)) :
    algebraicIntersection (a i) (F.middleSystem hε (by linarith) (Fin.last t)) +
        algebraicIntersection (a i) (F.meridianSystem (Fin.last t)) =
      algebraicIntersection (a i) (F.longitudeSystem ε (Fin.last t)) := by
  obtain ⟨u, hu⟩ := exists_isDualMap (ha i)
  rw [← degree_eq_algebraicIntersection (ha i)
      (F.isSmoothEmbedding_middleSystem hε (by linarith) hr _) (hac i _) hu,
    ← degree_eq_algebraicIntersection (ha i) (F.isSmoothEmbedding_meridianSystem _) (hab i _) hu,
    ← degree_eq_algebraicIntersection (ha i) (F.isSmoothEmbedding_longitudeSystem hε hε' _)
      (had i _) hu]
  exact degree_middle_last_add F hε (by linarith) hr u _ _ _

omit [CompactSpace S] in
/-- **The last meridian and middle circles cross once, negatively.** -/
theorem algebraicIntersection_last (F : TriangleFrame S t) (hε : 0 < ε) (hlt : ε < 1 / 2)
    (hr : ε ≤ F.radius) :
    algebraicIntersection (F.meridianSystem (Fin.last t))
      (F.middleSystem hε (by linarith) (Fin.last t)) = -1 := by
  have hε1 : ε ≤ 1 := by linarith
  set γ := F.middleSystem hε hε1
  set p := F.torus (0, 3 / 10 * ε)
  set θ₀ : ℝ := 3 / 10 * ε * (2 * π)
  have hγ : IsCurveFamily γ := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  have hβ₂ : ∀ φ, F.meridianSystem (Fin.last t) (Circle.exp φ) = F.torus (0, φ / (2 * π)) :=
    fun φ => by
      simp only [meridianSystem, Fin.snoc_last, graphCircle]
      exact circleDescent_exp F.periodic_meridianChart φ
  have hγ₂ : ∀ φ, γ (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * π), middleHeight hε hε1 (φ / (2 * π))) := fun φ => by
    simp only [γ, middleSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε1
        (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩) φ
  have hs₀ : F.meridianSystem (Fin.last t) (Circle.exp θ₀) = p := by
    rw [hβ₂, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have hr₀ : γ (Fin.last t) (Circle.exp 0) = p := by
    rw [hγ₂, zero_div, middleHeight_zero hε hε1]
  have hset : {x : Circle × Circle | F.meridianSystem (Fin.last t) x.1 = γ (Fin.last t) x.2} =
      {(Circle.exp θ₀, Circle.exp 0)} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (hs₀.trans hr₀.symm))
    obtain ⟨i, θ, -, e⟩ | e := F.mem_meridian_middle hε hlt hr
      (p := F.meridianSystem (Fin.last t) x.1)
      ⟨mem_iUnion.2 ⟨_, mem_range_self _⟩, mem_iUnion.2 ⟨Fin.last t, x.2, hx.symm⟩⟩
    · simp only [meridianSystem, Fin.snoc_last, graphCircle, Manifold.circleDescent,
        meridianChart] at e
      exact absurd e.symm (F.band_ne_torus i _ (by simp) _ (F.meridian_mem_cross _))
    · exact Prod.ext (F.isCurveFamily_meridianSystem.injective _ (e.trans hs₀.symm))
        (hγ.injective _ ((hx.symm.trans e).trans hr₀.symm))
  set k : ℝ := (2 * π)⁻¹
  have hlin : ∀ φ : ℝ, HasDerivAt (fun φ => φ / (2 * π)) k φ := fun φ => by
    simpa [k, one_div] using (hasDerivAt_id' φ).div_const (2 * π)
  have hmem := F.meridian_mem_cross (3 / 10 * ε)
  have hm := (F.torus_isLocalDiffeomorphAt _ hmem).mdifferentiableAt (by simp)
  have v₁ := velocity_eq_bandDeriv (G := F.torus) (θ := θ₀)
    (F.isCurveFamily_meridianSystem.contMDiff (Fin.last t))
    (by simpa [θ₀, Real.two_pi_pos.ne'] using hm)
    ((hasDerivAt_const θ₀ (0 : ℝ)).prodMk (hlin θ₀)) hβ₂
  have hd₂ : HasDerivAt (fun φ : ℝ => (φ / (2 * π), middleHeight hε hε1 (φ / (2 * π))))
      (k, deriv (middleHeight hε hε1) (0 / (2 * π)) * k) 0 :=
    (hlin 0).prodMk ((((contDiff_diagonalHeight _ _ hε hε1 _).differentiable (by simp)
      _).hasDerivAt).comp 0 (hlin 0))
  have v₂ := velocity_eq_bandDeriv (G := F.torus) (θ := 0) (hγ.contMDiff (Fin.last t))
    (by simpa [middleHeight_zero hε hε1] using hm) hd₂ hγ₂
  have e₁ : ((0 : ℝ), θ₀ / (2 * π)) = (0, 3 / 10 * ε) := by
    simp [θ₀, Real.two_pi_pos.ne']
  have e₂ : ((0 : ℝ) / (2 * π), middleHeight hε hε1 (0 / (2 * π))) = (0, 3 / 10 * ε) := by
    rw [zero_div, middleHeight_zero hε hε1]
  rw [e₁] at v₁
  rw [e₂] at v₂
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, v₁, v₂,
    im_conj_mul_eq_signedArea, Isotopy.signedArea_map, sign_neg]
  · rfl
  refine mul_neg_of_neg_of_pos ?_ (F.torus_pos _ hmem)
  simp only [zero_mul, zero_sub]
  exact neg_neg_of_pos (mul_pos (by positivity) (by positivity))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end

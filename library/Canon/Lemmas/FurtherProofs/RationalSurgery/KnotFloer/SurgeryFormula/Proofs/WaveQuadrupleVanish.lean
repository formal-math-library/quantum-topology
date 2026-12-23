/-
Domains of quadruples of waves without jumps along the curves vanish.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepAdmissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveQuadruple

/-!
# Vanishing on quadruples of waves

Let a multi-periodic domain of a quadruple of waves without negative values have no jump along
the three curves and be zero at a point of the radius of the longitude, where the quadrant above
that radius is the one of the basepoint of a far picture whose compact sets the three families
miss.  Then it is zero at the far points, so it does not jump across the lower circles and is
zero out of the tunnels.  Over a fibre of a tunnel its values are the sums of the jumps from
below, and two opposite fibres meet the waves in opposite orders: it vanishes.

## Main results

* `KnotFloer.SurgeryFormula.IsWaveQuadruple.apply_eq_zero`: the vanishing.
* `KnotFloer.SurgeryFormula.IsWaveQuadruple.isAdmissible_of_hasJump_zero`: admissibility, if the
  jumps along the curves of such a domain are zero.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (CutFamily crossing otherCuts exists_cutFamily_of_circles
  CrossesSeparately exists_multiLift mem_otherCuts isClosed_otherCuts wave periodic_wave abs_wave_le
  contDiff_wave wave_sub)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsWaveQuadruple

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t e : ℕ}
  {F : WindingFrame S (t + 1)} {v : Fin 3 → ℝ × ℝ} {γ : Fin 3 → Circle → S}
  {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

variable (W : IsWaveQuadruple F v γ)

include W

omit [RiemannSurface S] in
/-- In the middle half of a tunnel a family is the graph of its wave. -/
theorem band_mem_succ_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (i : Fin 3) (s : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 2) :
    F.band j (s, θ) ∈ circleSet (waveFamilies F v γ i.succ) ↔ θ = wave (v i) s :=
  band_mem_circleSet_iff (periodic_wave (v i))
    (fun r => (abs_wave_le _ r).trans (W.small_half i))
    (fun k hk r => waveFamily_exp (v i) (γ i) hk r) hj
    (fun x hx u => by rw [waveFamily_self]; exact W.misses i j hj x hx u) s hθ

omit [RiemannSurface S] in
/-- The four families in the middle half of a tunnel. -/
theorem band_mem_families_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 2) :
    F.band j (s, θ) ∈ (⋃ i, circleSet (waveFamilies F v γ i)) ↔
      (∃ k, s ∈ F.level j k) ∨ ∃ i, θ = wave (v i) s := by
  have hθ1 : |((s, θ) : ℝ × ℝ).2| < 1 := hθ.trans_lt (by norm_num)
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hi
      exact Or.inl ⟨k, ((F.isRadial j).mem_iff k (s, θ) hθ1).1 hk⟩
    · exact Or.inr ⟨i, (W.band_mem_succ_iff hj i s hθ).1 hi⟩
  · rintro (⟨k, hk⟩ | ⟨i, hi⟩)
    · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨k, ((F.isRadial j).mem_iff k (s, θ) hθ1).2 hk⟩⟩
    · exact mem_iUnion.2 ⟨i.succ, (W.band_mem_succ_iff hj i s hθ).2 hi⟩

omit [RiemannSurface S] in
/-- **Almost every fibre is generic**: off the lower circles together with the opposite one, with
three different heights. -/
theorem dense_generic (j : Fin (t + 1)) :
    Dense {s : ℝ | (∀ i, s ∉ F.level j i ∧ s + π ∉ F.level j i) ∧
      Injective fun i => wave (v i) s} := by
  have hlev : (⋃ i, F.level j i ∪ (fun s => s + π) ⁻¹' F.level j i).Countable :=
    countable_iUnion fun i => (countable_level F j i).union
      ((countable_level F j i).preimage (add_left_injective π))
  have hzero : (⋃ (i : Fin 3) (i' : Fin 3) (_ : i ≠ i'),
      {s | wave (v i - v i') s = 0}).Countable :=
    countable_iUnion fun i => countable_iUnion fun i' => countable_iUnion fun h =>
      countable_wave_eq_zero (sub_ne_zero.2 (W.injective.ne h))
  refine ((hlev.union hzero).dense_compl ℝ).mono fun s hs => ?_
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, mem_preimage,
    mem_ofPred_eq, wave_sub, sub_eq_zero] at hs
  exact ⟨hs.1, fun i i' h => by_contra fun hne => hs.2 i i' hne h⟩

variable [Nonempty S] {x : S} {hx : ∀ i, x ∉ circleSet (waveFamilies F v γ i)} {f : S → ℤ}
  (hf : (W.diagram x hx).IsMultiPeriodicDomain f)

include hf

/-- **One value without jumps** on an open preconnected set. -/
theorem eq_of_hasJump_zero {O : Set S} (hO : IsOpen O) (hO' : IsPreconnected O)
    (h : ∀ i k y, waveFamilies F v γ i k (Circle.exp y) ∈ O →
      waveFamilies F v γ i k (Circle.exp y) ∉
        (⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (waveFamilies F v γ j)) →
      HasJump f (waveFamilies F v γ i k) y 0)
    {y y' : S} (hy : y ∈ O) (hyU : y ∉ ⋃ i, circleSet (waveFamilies F v γ i)) (hy' : y' ∈ O)
    (hy'U : y' ∉ ⋃ i, circleSet (waveFamilies F v γ i)) : f y = f y' := by
  set U := ⋃ i, circleSet (waveFamilies F v γ i) with hU
  set X : Set S := ⋃ i : Fin 4, ⋃ i' : Fin 4, ⋃ (_ : i ≠ i'),
    circleSet (waveFamilies F v γ i) ∩ circleSet (waveFamilies F v γ i') with hX
  have hXfin : X.Finite := finite_iUnion fun i => finite_iUnion fun i' =>
    finite_iUnion fun h => (W.diagram x hx).finite_inter h
  have hXsub : ∀ {w}, w ∈ X → w ∈ U := fun {w} hw => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hi
    obtain ⟨-, hm⟩ := mem_iUnion.1 hi'
    exact mem_iUnion.2 ⟨i, hm.1⟩
  refine HS.eq_of_hasJump_zero_on (C := waveFamilies F v γ) W.isCurveFamily hXfin
    (fun i i' hne w hw => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨i', mem_iUnion.2 ⟨hne, hw⟩⟩⟩)
    (W.apply_eq_of_mem_component hf) hO hO' (fun i k θ hK hnX => h i k θ hK fun hm => ?_)
    hy (fun h => h.elim hyU fun h => hyU (hXsub h)) hy'
    (fun h => h.elim hy'U fun h => hy'U (hXsub h))
  obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
  exact hnX (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨Ne.symm hj,
    mem_iUnion.2 ⟨k, mem_range_self _⟩, hm⟩⟩⟩)

variable (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
  (hdis : ∀ i, Disjoint (circleSet (waveFamily F (v i) (γ i))) (K ∪ C))

include P hdis

omit W hf [RiemannSurface S] [Nonempty S] in
/-- The far points are off the families. -/
theorem far_notMem {u : S} (hu : u ∈ Q) (i : Fin 4) :
    u ∉ circleSet (waveFamilies F v γ i) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact fun h => (P.far.off hu).2 (Or.inl h)
  · exact fun h => disjoint_left.1 (hdis i) h (Or.inl (P.far.subset hu))

omit W hf P [RiemannSurface S] [Nonempty S] in
/-- The upper families miss the compact sets. -/
theorem disjoint_of_ne_zero {i : Fin 4} (hi : i ≠ 0) :
    Disjoint (circleSet (waveFamilies F v γ i)) (K ∪ C) := by
  obtain ⟨i, rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
  exact hdis i

variable (hpos : ∀ u ∉ ⋃ i, circleSet (waveFamilies F v γ i), 0 ≤ f u)
  (hz : ∀ i y, γ i (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j) → HasJump f (γ i) y 0)
  (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
    connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
  {θ₀ : ℝ} (hθ₀ : |θ₀| < 1)
  (hmid : F.band F.μ (F.s₀, θ₀) ∉ ⋃ i, circleSet (waveFamilies F v γ i))
  (hmid0 : f (F.band F.μ (F.s₀, θ₀)) = 0)

include hpos

/-- **Zero at all far points.** -/
theorem apply_far_eq_zero (hb₀ : ∃ b₀ ∈ Q,
    b₀ ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p ∧ f b₀ = 0)
    {u : S} (hu : u ∈ Q) : f u = 0 := by
  obtain ⟨b₀, hb, hcomp, hfb⟩ := hb₀
  set M := W.diagram b₀ (far_notMem P hdis hb)
  have hf₀ : M.IsMultiPeriodicDomain f := fun i =>
    ⟨(hf i).1, by rintro y ⟨_, rfl⟩; exact hfb, (hf i).2.2⟩
  obtain ⟨ψ, hψ, he⟩ := exists_periodicDomain_eqOn (M := M) (φ := f) 0 P.far
    (fun i hi => (disjoint_of_ne_zero hdis hi).mono_right subset_union_left)
    (singleton_subset_iff.2 hb) (singleton_subset_iff.2 ⟨(0 : Fin 1), rfl⟩) hf₀
  have hp0 : ψ p = 0 := by
    rw [← hψ.1 p (P.far.off P.base_mem) b₀ hcomp]
    exact hψ.2.1 b₀ rfl
  have hsum : ∑ y ∈ z, f y = 0 := by
    rw [← P.sum_eq_zero ψ ⟨hψ.1, by rintro y rfl; exact hp0, hψ.2.2⟩]
    exact Finset.sum_congr rfl fun y hy => (he (P.subset hy)).symm
  refine FloerAnalysis.Surgery.eq_zero_on_far P.far P.subset P.meets
    (D := ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (waveFamilies F v γ i))
    (by simp only [disjoint_iUnion_left]
        exact fun i hi => (disjoint_of_ne_zero hdis hi).mono_right subset_union_left) ?_
    (fun y hy => hpos y fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact far_notMem P hdis (P.subset hy) i hi) hsum hu
  intro y₁ hy₁ y₂ hy₂
  have hsub : (univ \ (circleSet F.lower ∪ circleSet cs)) \
      (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (waveFamilies F v γ i)) ⊆
        (⋃ i, circleSet (waveFamilies F v γ i))ᶜ := by
    intro y hy hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hne
    exacts [hy.1.2 (Or.inl hi), hy.2 (mem_biUnion hne hi)]
  exact W.apply_eq_of_mem_component hf y₁ (hsub hy₁) y₂ (connectedComponentIn_mono y₁ hsub hy₂)

/-- **No jump across the lower circles.** -/
theorem hasJump_zero_lower (hb₀ : ∃ b₀ ∈ Q,
    b₀ ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p ∧ f b₀ = 0)
    {k : Fin (t + 1)} {y : ℝ}
    (hy : F.lower k (Circle.exp y) ∉
      ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (waveFamilies F v γ i)) :
    HasJump f (F.lower k) y 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have := F.isOfType.compactSpace
  set M := W.diagram x hx
  obtain ⟨Gc, hGc, hpaths⟩ := P.paths
  have hfam : ∀ i, ∃ B : CutFamily S (Fin (t + 1)), ∀ k,
      B.curve k = range (waveFamilies F v γ i k) := fun i =>
    exists_cutFamily_of_circles (c := waveFamilies F v γ i) (M.curve_isSmoothEmbedding i)
      (M.curve_disjoint i)
  choose B hB using hfam
  set C' : Fin 4 → CutFamily S (Fin (t + 1)) := Function.update B 0 Gc with hC'
  have hcurve : ∀ i k, (C' i).curve k = range (waveFamilies F v γ i k) := fun i k => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hC', update_self]; exact hGc k
    · rw [hC', update_of_ne hi]; exact hB i k
  have hu : ∀ i, (C' i).union = circleSet (waveFamilies F v γ i) := fun i =>
    iUnion_congr (hcurve i)
  have hother : ∀ i, otherCuts C' i =
      ⋃ j ∈ {j | j ≠ i}, circleSet (waveFamilies F v γ j) :=
    fun i => by simp only [otherCuts, hu]
  have hX : CrossesSeparately C' := by
    intro i i' hne u hu'
    rw [hu, hu] at hu'
    refine ⟨?_, fun j hj hj' huj => ?_⟩
    · rw [hu, hother]
      exact M.exists_isCrossingChart i ⟨hu'.1, mem_iUnion₂.2 ⟨i', hne.symm, hu'.2⟩⟩
    · rw [hu] at huj
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hu'.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hu'.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 huj
      exact (M.no_triple_point i i' j hne hj'.symm hj.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N', Ll, hL⟩ := exists_multiLift hX (b := range M.w) (φ := f) fun i => by
    rw [hu, hother]
    exact hf i
  have hG0 : C' 0 = Gc := update_self ..
  have hN0 : ∀ k, N' 0 k = 0 := fun k =>
    coeff_eq_zero_of_shortPaths hL 0 (Z := circleSet cs) (C := C) (fun u hu' => by
        rw [hu, hother] at hu' ⊢
        exact (hf 0).1 u hu')
      (fun u hu' => W.apply_far_eq_zero hf P hdis hpos hb₀ hu') (by
        rw [hother]
        simp only [disjoint_iUnion_left]
        exact fun i hi => (disjoint_of_ne_zero hdis hi).mono_right subset_union_right)
      (by rw [hu, hG0]; exact hpaths k)
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_lift hL (C := otherCuts C' 0) fun i k hN => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact absurd (hN0 k) hN
    · exact fun y hy => mem_otherCuts.2 ⟨i, hi, mem_iUnion.2 ⟨k, hy⟩⟩
  have hxo : F.lower k (Circle.exp y) ∈ (otherCuts C' 0)ᶜ := by rwa [mem_compl_iff, hother]
  have hV := eventually_eq_of_continuousOn (isClosed_otherCuts (F := C') 0).isOpen_compl hg hxo
  have hside := tendsto_sidePoint (F.lower k) y
  have hoffs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Fin 4, i ≠ 0 →
      sidePoint (F.lower k) y ε ∈
          offCurves (range ∘ F.lower) (range ∘ waveFamilies F v γ i) ∧
        sidePoint (F.lower k) y (-ε) ∈
          offCurves (range ∘ F.lower) (range ∘ waveFamilies F v γ i) :=
    eventually_all.2 fun i => by
      by_cases hi : i = 0
      · exact Eventually.of_forall fun _ h => absurd hi h
      · exact (Stab.eventually_sidePoint_mem_offCurves (W.isCurveFamily 0) (W.isCurveFamily i)
          fun j hm => hy (mem_iUnion₂.2 ⟨i, hi, mem_iUnion.2 ⟨j, hm⟩⟩)).mono fun _ h _ => h
  filter_upwards [hoffs, (hside.eventually hV).filter_mono nhdsWithin_le_nhds,
    ((hside.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)).eventually hV).filter_mono
      nhdsWithin_le_nhds] with ε hε h₁ h₂
  have hmiss : ∀ u, (∀ i : Fin 4, i ≠ 0 →
      u ∈ offCurves (range ∘ F.lower) (range ∘ waveFamilies F v γ i)) →
      u ∉ ⋃ a, (C' a).union := fun u h hm => by
    simp only [hu] at hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hne
    · exact h 1 (by decide) (Or.inl hi)
    · exact h i hne (Or.inr hi)
  simp only [comp_apply] at h₂
  rw [← hge _ (hmiss _ fun i hi => (hε i hi).1), ← hge _ (hmiss _ fun i hi => (hε i hi).2),
    h₁, h₂, sub_self]

omit hpos

include hz hquad hθ₀ hmid hmid0

/-- **Zero at a far point in the quadrant**: along the band of the meridian beside the radius of
the longitude nothing jumps. -/
theorem exists_far_eq_zero : ∃ b₀ ∈ Q,
    b₀ ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p ∧ f b₀ = 0 := by
  have hπ := Real.pi_pos
  have := F.isOfType.compactSpace
  set O : Set ℝ := (fun y => F.band F.μ (y, 0)) ⁻¹' (circleSet F.lower)ᶜ with hOdef
  have hOo : IsOpen O :=
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (F.isCurveFamily_lower.continuous k)).isClosed).isOpen_compl.preimage
        ((F.isBand F.μ).contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have hlev : ∀ y, y ∈ O ↔ ∀ i, y ∉ F.level F.μ i := fun y => by
    rw [hOdef, mem_preimage, mem_compl_iff, show circleSet F.lower = ⋃ i, range (F.lower i)
      from rfl, mem_iUnion, not_exists]
    exact forall_congr' fun i => not_congr ((F.isRadial F.μ).mem_iff i (y, 0) (by simp))
  have h0 : F.s₀ ∈ O := (hlev _).2 fun i hi =>
    F.notMem_lower (by simp : |(0 : ℝ)| < 1) (mem_iUnion.2
      ⟨i, ((F.isRadial F.μ).mem_iff i (F.s₀, 0) (by simp)).2 hi⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo _ h0
  set ζ := min ε π / 2
  have hζ : 0 < ζ ∧ ζ < ε ∧ ζ < π := ⟨by positivity,
    by simp only [ζ]; linarith [min_le_left ε π, min_le_right ε π],
    by simp only [ζ]; linarith [min_le_left ε π, min_le_right ε π]⟩
  have hnear : ∀ y, |y - F.s₀| < ε → y ∈ O := fun y hy =>
    hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have hlat : ∀ y, F.s₀ < y → y < F.s₀ + 2 * π → ∀ l : ℤ, y ≠ F.s₀ + l * (2 * π) := by
    intro y h1 h2 l e
    rcases le_or_gt l 0 with h | h
    · have : (l : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      nlinarith
  obtain ⟨r, hr, k, hk⟩ := P.reach (F.s₀ + ζ)
    ((hlev _).1 (hnear _ (by rw [add_sub_cancel_left, abs_of_pos hζ.1]; exact hζ.2.1)))
    (hlat _ (by linarith [hζ.1]) (by linarith [hζ.2.2]))
  set r' := r + k * (2 * π) with hr'
  have hlo : F.s₀ < r' := not_le.1 fun h =>
    (hk F.s₀ (mem_uIcc.2 (Or.inr ⟨h, by linarith [hζ.1]⟩))).2 0 (by simp)
  have hup : r' < F.s₀ + 2 * π := not_le.1 fun h =>
    (hk (F.s₀ + 2 * π) (mem_uIcc.2 (Or.inl ⟨by linarith [hζ.2.2], h⟩))).2 1 (by simp)
  have hfree : ∀ y ∈ Icc F.s₀ r', y ∈ O := fun y hy => by
    rcases le_or_gt y (F.s₀ + ζ) with h | h
    · exact hnear y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hζ.2.1]⟩)
    · exact (hlev y).2 (hk y (mem_uIcc.2 (Or.inl ⟨h.le, hy.2⟩))).1
  have hoff : ∀ y ∈ Ioc F.s₀ r', (∀ i, y ∉ F.level F.μ i) ∧ ∀ l : ℤ, y ≠ F.s₀ + l * (2 * π) :=
    fun y hy => ⟨(hlev y).1 (hfree y ⟨hy.1.le, hy.2⟩),
      hlat y hy.1 (lt_of_le_of_lt hy.2 hup)⟩
  obtain ⟨η, hη, hball'⟩ := Metric.isOpen_iff.1 hOo _ (hfree r' (right_mem_Icc.2 hlo.le))
  have hper : F.band F.μ (r', -(15 / 16)) = F.band F.μ (r, -(15 / 16)) :=
    by rw [hr', (F.isBand F.μ).periodic_int]
  have hQ : F.band F.μ (r', -(15 / 16)) ∈ Q := hper ▸ (P.radii_far r hr).1
  refine ⟨_, hQ, P.far_mem_component hquad hlo hoff, ?_⟩
  rw [← hmid0]
  have hbox : ∀ q ∈ Ioo (F.s₀ - ζ) (r' + η) ×ˢ Ioo (-1 : ℝ) 1, q.1 ∈ O ∧ |q.2| < 1 := by
    rintro q ⟨h1, h2⟩
    refine ⟨?_, abs_lt.2 h2⟩
    rcases lt_or_ge q.1 F.s₀ with h | h
    · exact hnear _ (abs_lt.2 ⟨by linarith [h1.1, hζ.2.1], by linarith [hε]⟩)
    rcases le_or_gt q.1 r' with h' | h'
    · exact hfree _ ⟨h, h'⟩
    · exact hball' (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [h1.2])
  refine W.eq_of_hasJump_zero hf
    ((F.isBand F.μ).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq => (hbox q hq).2)
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (F.isBand F.μ).contMDiff.continuous.continuousOn) (fun i k' y hy honly => ?_)
    ⟨(r', -(15 / 16)), ⟨⟨by linarith [hζ.1], by linarith⟩, by norm_num, by norm_num⟩, rfl⟩
    (fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact far_notMem P hdis hQ i hi)
    ⟨(F.s₀, θ₀), ⟨⟨by linarith [hζ.1], by linarith⟩, abs_lt.1 hθ₀⟩, rfl⟩ hmid
  obtain ⟨q, hq, hqe⟩ := hy
  obtain ⟨hqO, hq1⟩ := hbox q hq
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact absurd (((F.isRadial F.μ).mem_iff k' q hq1).1 ⟨_, hqe.symm⟩) ((hlev _).1 hqO k')
  rcases eq_or_ne k' F.μ with rfl | hk'
  · rw [waveFamilies_succ, waveFamily_self] at honly ⊢
    exact hz i y honly
  · rw [waveFamilies_succ, waveFamily_exp _ _ hk'] at hqe
    exact absurd (F.band_disjoint k' F.μ _ q
      ((abs_wave_le _ _).trans_lt ((W.small i).trans_lt (by norm_num))) hq1 hqe.symm) hk'

include hpos

/-- **Zero out of the tunnels.** -/
theorem apply_eq_zero_outside {y : S} (hy : y ∉ ⋃ i, circleSet (waveFamilies F v γ i))
    (hy' : y ∉ innerTunnels F) : f y = 0 := by
  have := F.isOfType.compactSpace
  have hb₀ := W.exists_far_eq_zero hf P hdis hz hquad hθ₀ hmid hmid0
  have hfar := fun u (hu : u ∈ Q) => W.apply_far_eq_zero hf P hdis hpos hb₀ hu
  obtain ⟨b₀, hb, -, -⟩ := id hb₀
  have hb' : b₀ ∉ ⋃ i, circleSet (waveFamilies F v γ i) := fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact far_notMem P hdis hb i hi
  have hstrip : ∀ j (q : ℝ × ℝ), |q.2| ≤ 7 / 8 → F.band j q ≠ b₀ := fun j q hq he =>
    P.strip j q hq (he ▸ Or.inl (P.far.subset hb))
  have hu' : ∀ j, j ≠ F.μ → ∀ w : ℝ × ℝ, |w.2| < 1 → tunnelBand F j w ≠ b₀ := fun j _ w hw =>
    hstrip j (w.1, w.2 / 2) (by
      simp only
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith)
  have hcore : b₀ ∉ range (F.core F.μ) := fun ⟨u, hu⟩ => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.core_exp] at hu
    exact hstrip F.μ (s, 0) (by norm_num) hu
  obtain ⟨ho, hc⟩ := isPreconnected_outside (γ := F.core F.μ)
    (F.isCurveFamily_core.continuous F.μ) (missesTunnels_core F)
    (by rw [waveFamily_core]; exact F.core_isPreconnected) hcore hu'
  -- off the core of the meridian
  have main : ∀ y : S, y ∉ (⋃ i, circleSet (waveFamilies F v γ i)) →
      y ∉ innerTunnels F ∪ range (F.core F.μ) → f y = 0 := fun y hy hy' => by
    rw [← hfar b₀ hb]
    refine W.eq_of_hasJump_zero hf ho hc (fun i k s hK honly => ?_) hy' hy
      (fun h => h.elim (notMem_inner hu') hcore) hb'
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact W.hasJump_zero_lower hf P hdis hpos hb₀ honly
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [waveFamilies_succ, waveFamily_self] at honly ⊢
      exact hz i s honly
    · exact absurd (Or.inl (waveFamily_mem_inner (W.small i) (γ i) hk _)) hK
  by_cases hyc : y ∈ range (F.core F.μ)
  swap
  · exact main y hy fun h => h.elim hy' hyc
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨u, rfl⟩ := hyc
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [F.core_exp] at hy hy' ⊢
  have hcont : Continuous fun θ : ℝ => F.band F.μ (s, θ) :=
    (F.isBand F.μ).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hband : ∀ j, Isotopy.IsBand (tunnelBand F j) := isBandFamily_tunnelBand.isBand
  have hin : IsClosed (innerTunnels F) :=
    isClosed_iUnion_of_finite fun j : Tunnel F => (hband j).isClosed_image_middle
  obtain ⟨θ, ⟨⟨hθU, hθI⟩, hθv⟩, hθ⟩ :=
    (((((hcont.tendsto 0).eventually (W.isClosed_families.isOpen_compl.mem_nhds hy)).and
      ((hcont.tendsto 0).eventually (hin.isOpen_compl.mem_nhds hy'))).and
      ((hcont.tendsto 0).eventually (HS.eventually_eq_of_components W.isClosed_families
        (W.apply_eq_of_mem_component hf) hy))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  rw [← hθv]
  refine main _ hθU fun h => h.elim hθI fun hm => ?_
  exact F.band_notMem_core (j := F.μ) (p := (s, θ))
    (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hθ.1.ne' (mem_iUnion.2 ⟨F.μ, hm⟩)

/-- **The values along a generic fibre**: the sums of the jumps from below. -/
theorem apply_fibre {j : Fin (t + 1)} (hj : j ≠ F.μ) {M : Fin 3 → ℤ}
    (hM : ∀ i y, waveFamilies F v γ i.succ j (Circle.exp y) ∉
        ⋃ i' ∈ {i' : Fin 4 | i' ≠ i.succ}, circleSet (waveFamilies F v γ i') →
      HasJump f (waveFamilies F v γ i.succ j) y (M i))
    {s : ℝ} (hlev : ∀ k, s ∉ F.level j k) (hinj : Injective fun i => wave (v i) s) {θ : ℝ}
    (hθ : θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hθ' : ∀ i, θ ≠ wave (v i) s) :
    f (F.band j (s, θ)) = ∑ i with wave (v i) s < θ, M i := by
  classical
  set h := fun i => wave (v i) s with hh
  have hconst := W.apply_eq_of_mem_component hf
  have hoff : ∀ {u : ℝ}, |u| ≤ 1 / 2 → (∀ i, u ≠ h i) →
      F.band j (s, u) ∉ ⋃ i, circleSet (waveFamilies F v γ i) := fun hu hne hm => by
    rcases (W.band_mem_families_iff hj s hu).1 hm with ⟨k, hk⟩ | ⟨i, hi⟩
    exacts [hlev k hk, hne i hi]
  have hh4 : ∀ i, -(1 / 4) ≤ h i ∧ h i ≤ 1 / 4 := fun i =>
    abs_le.1 ((abs_wave_le _ s).trans (W.small i))
  have hA : f (F.band j (s, -(1 / 2))) = 0 :=
    W.apply_eq_zero_outside hf P hdis hpos hz hquad hθ₀ hmid hmid0
      (hoff (by norm_num) fun i hi => by linarith [(hh4 i).1])
      (IsStepSystem.notMem_inner_of_lt (by norm_num) (by norm_num))
  have key := sub_eq_sum_jumps (f := fun u => f (F.band j (s, u)))
    (J := fun u => ∑ i, if h i = u then M i else 0) (({i | h i < θ} : Finset (Fin 3)).image h)
    (A := -(1 / 2)) (B := θ) hθ.1 ?_ ?_ ?_
  · rw [hA, sub_zero, Finset.sum_image hinj.injOn] at key
    rw [key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hinj.eq_iff]
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨by linarith [(hh4 i).1], (Finset.mem_filter.1 hi).2⟩
  · intro u w hu huw hw hne
    refine (Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := u) (b := w)).image
      (fun y => F.band j (s, y)) (((F.isBand j).contMDiff.continuous.comp
        (by fun_prop)).continuousOn)) ?_ ⟨u, left_mem_Icc.2 huw, rfl⟩
      ⟨w, right_mem_Icc.2 huw, rfl⟩).symm
    rintro _ ⟨y, hy, rfl⟩
    refine hoff (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩) fun i hi => ?_
    have hle : h i ≤ θ := hi ▸ hy.2.trans hw
    exact hne (h i) (Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ i, hle.lt_of_ne fun he => hθ' i he.symm⟩)) (hi ▸ hy)
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [show (∑ l, if h l = h i then M l else 0) = M i by simp [hinj.eq_iff]]
  have hsep : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 / 4 ∧ ∀ l, l ≠ i → τ < |h l - h i| := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))) (eventually_all.2 fun l => ?_)
    by_cases hl : l = i
    · exact Eventually.of_forall fun τ h => absurd hl h
    · filter_upwards [nhdsWithin_le_nhds
        (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hinj.ne hl))))] with τ hτ _
      exact hτ
  filter_upwards [hsep, eventually_mem_nhdsWithin] with τ ⟨hτ1, hτ2⟩ hτ0
  have hfam := W.isCurveFamily i.succ
  have hexp : ∀ r, waveFamilies F v γ i.succ j (Circle.exp r) =
      F.band j (r, wave (v i) r) := fun r => waveFamily_exp (v i) (γ i) hj r
  have hih : |h i| ≤ 1 / 2 := (abs_wave_le _ s).trans (W.small_half i)
  have honly : ∀ i', i' ≠ i.succ →
      F.band j (s, h i) ∉ circleSet (waveFamilies F v γ i') := fun i' hne hi' => by
    rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨l, rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
      exact hlev k (((F.isRadial j).mem_iff k (s, h i) (hih.trans_lt (by norm_num))).1 hk)
    · exact hne (congrArg Fin.succ (hinj ((W.band_mem_succ_iff hj l s hih).1 hi').symm))
  have hn : HasJump f (waveFamilies F v γ i.succ j) s (M i) := hM i s fun hm => by
    obtain ⟨i', hne, hi'⟩ := mem_iUnion₂.1 hm
    rw [hexp] at hi'
    exact honly i' hne hi'
  have hloc : ∀ᶠ w in 𝓝 (F.band j (s, h i)),
      w ∈ (⋃ i', circleSet (waveFamilies F v γ i')) →
        w ∈ range (waveFamilies F v γ i.succ j) := by
    have hev : ∀ᶠ w in 𝓝 (F.band j (s, h i)), ∀ i' k, ¬(i' = i.succ ∧ k = j) →
        w ∉ range (waveFamilies F v γ i' k) := by
      refine eventually_all.2 fun i' => eventually_all.2 fun k => ?_
      by_cases hik : i' = i.succ ∧ k = j
      · exact Eventually.of_forall fun w hne => absurd hik hne
      have hw : F.band j (s, h i) ∉ range (waveFamilies F v γ i' k) := fun hm => by
        rcases eq_or_ne i' i.succ with rfl | hne
        · exact disjoint_left.1 (hfam.disjoint fun e => hik ⟨rfl, e⟩) hm ⟨_, hexp s⟩
        · exact honly i' hne (mem_iUnion.2 ⟨k, hm⟩)
      have := F.isOfType.compactSpace
      filter_upwards [(isCompact_range ((W.isCurveFamily i').continuous k)).isClosed.isOpen_compl
        |>.mem_nhds hw] with w hw' _
      exact hw'
    filter_upwards [hev] with w hw hmem
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
    by_cases hik : i' = i.succ ∧ k = j
    · rwa [hik.1, hik.2] at hk
    · exact absurd hk (hw i' k hik)
  have hdiff : Differentiable ℝ (wave (v i)) := (contDiff_wave (v i)).differentiable (by simp)
  have := Plus.sub_eq_of_hasJump_coords (P := F.band j) W.isClosed_families hconst
    (c := waveFamilies F v γ i.succ j) (hfam.injective j) (hfam.contMDiff j)
    (hfam.velocity_ne_zero j) hn (by rw [hexp]; exact hloc)
    (γ := fun r => (r, wave (v i) r)) (v := (1, deriv (wave (v i)) s))
    ((hasDerivAt_id _).prodMk (hdiff s).hasDerivAt)
    hexp ((F.isBand j).contMDiff.mdifferentiableAt (by simp))
    (F.band_pos j _ (((abs_wave_le _ s).trans (W.small i)).trans_lt (by norm_num)))
    (e := ((0 : ℝ), (1 : ℝ))) (by norm_num) (show (0 : ℝ) < τ from hτ0)
    ((F.isBand j).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun r hr hr0 => by
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero]
      refine hoff (abs_le.2 ⟨by linarith [hr.1, (hh4 i).1], by linarith [hr.2, (hh4 i).2]⟩)
        fun l hl => ?_
      rcases eq_or_ne l i with rfl | hne
      · exact hr0 (by simpa [hh] using hl)
      · have := hτ2 l hne
        rw [← hl] at this
        simp only [hh, add_sub_cancel_left] at this
        linarith [abs_le.2 ⟨hr.1, hr.2⟩])
  simpa [hh, sub_eq_add_neg] using this

/-- **The domain vanishes.** -/
theorem apply_eq_zero {y : S} (hy : y ∉ ⋃ i, circleSet (waveFamilies F v γ i)) : f y = 0 := by
  classical
  by_cases hy' : y ∈ innerTunnels F
  swap
  · exact W.apply_eq_zero_outside hf P hdis hpos hz hquad hθ₀ hmid hmid0 hy hy'
  obtain ⟨⟨j, hj⟩, ⟨s, θ₂⟩, ⟨-, hθ₂⟩, rfl⟩ := mem_iUnion.1 hy'
  change F.band j (s, θ₂ / 2) ∉ _ at hy
  change f (F.band j (s, θ₂ / 2)) = 0
  set θ := θ₂ / 2 with hθdef
  have hθI : θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  choose M hM using fun i : Fin 3 => W.exists_hasJump hf i.succ j
  obtain ⟨s₁, -, hlev, hinj⟩ := (W.dense_generic j).inter_open_nonempty _ isOpen_univ univ_nonempty
  have hrev : ∀ i r, wave (v i) (r + π) = -wave (v i) r := fun i r => by
    simp [wave, Real.sin_add_pi, Real.cos_add_pi, add_comm]
  have hinj' : Injective fun i => wave (v i) (s₁ + π) := fun i i' h =>
    hinj (by simpa [hrev] using h)
  have htot : ∑ i, M i = 0 := by
    have h4 : ∀ i, wave (v i) s₁ < 1 / 2 := fun i =>
      ((le_abs_self _).trans ((abs_wave_le _ s₁).trans (W.small i))).trans_lt (by norm_num)
    have h := W.apply_fibre hf P hdis hpos hz hquad hθ₀ hmid hmid0 hj hM (fun k => (hlev k).1)
      hinj (θ := 1 / 2) ⟨by norm_num, le_rfl⟩ fun i => (h4 i).ne'
    rw [Finset.filter_true_of_mem fun i _ => h4 i] at h
    rw [← h]
    refine W.apply_eq_zero_outside hf P hdis hpos hz hquad hθ₀ hmid hmid0 (fun hm => ?_)
      (IsStepSystem.notMem_inner_of_lt (by norm_num) (by norm_num))
    rcases (W.band_mem_families_iff hj s₁ (by norm_num)).1 hm with ⟨k, hk⟩ | ⟨i, hi⟩
    exacts [(hlev k).1 hk, (h4 i).ne' hi]
  have hsample : ∀ r, (∀ k, r ∉ F.level j k) → Injective (fun i => wave (v i) r) →
      ∀ u, u ∉ range (fun i => wave (v i) r) → 0 ≤ ∑ i with wave (v i) r < u, M i := by
    intro r hl hi u hu
    have hu' : ∀ i, u ≠ wave (v i) r := fun i h => hu ⟨i, h.symm⟩
    rcases lt_or_ge u (-(1 / 2)) with h1 | h1
    · rw [Finset.filter_false_of_mem fun i _ => by
        linarith [(abs_le.1 ((abs_wave_le _ r).trans (W.small i))).1], Finset.sum_empty]
    rcases lt_or_ge (1 / 2) u with h2 | h2
    · rw [Finset.filter_true_of_mem fun i _ => by
        linarith [(abs_le.1 ((abs_wave_le _ r).trans (W.small i))).2], htot]
    rw [← W.apply_fibre hf P hdis hpos hz hquad hθ₀ hmid hmid0 hj hM hl hi ⟨h1, h2⟩ hu']
    refine hpos _ fun hm => ?_
    rcases (W.band_mem_families_iff hj r (abs_le.2 ⟨h1, h2⟩)).1 hm with ⟨k, hk⟩ | ⟨i, hi'⟩
    exacts [hl k hk, hu' i hi']
  have hzero : ∀ i, M i = 0 := HS.eq_zero_of_reversed_samples M
    (u := fun i => wave (v i) s₁) (v := fun i => wave (v i) (s₁ + π)) hinj
    (fun i i' h => by simp only [hrev]; linarith) htot
    (hsample s₁ (fun k => (hlev k).1) hinj) (hsample (s₁ + π) (fun k => (hlev k).2) hinj')
  -- perturbing the point
  have hnear : ∀ᶠ r in 𝓝 s, F.band j (r, θ) ∉ (⋃ i, circleSet (waveFamilies F v γ i)) ∧
      f (F.band j (r, θ)) = f (F.band j (s, θ)) := by
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hc : Continuous fun r : ℝ => F.band j (r, θ) :=
      (F.isBand j).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    exact Filter.Eventually.and
      (hc.continuousAt.preimage_mem_nhds (W.isClosed_families.isOpen_compl.mem_nhds hy))
      ((hc.tendsto s).eventually (HS.eventually_eq_of_components W.isClosed_families
        (W.apply_eq_of_mem_component hf) hy))
  obtain ⟨O', hO', hO'open, hsO'⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨r, hrO, hlev', hinj''⟩ :=
    (W.dense_generic j).inter_open_nonempty O' hO'open ⟨s, hsO'⟩
  obtain ⟨hrU, hre⟩ := hO' r hrO
  have habs : |θ| ≤ 1 / 2 := abs_le.2 hθI
  rw [← hre, W.apply_fibre hf P hdis hpos hz hquad hθ₀ hmid hmid0 hj hM (fun k => (hlev' k).1)
    hinj'' hθI fun i hi => hrU ((W.band_mem_families_iff hj r habs).2 (Or.inr ⟨i, hi⟩))]
  simp [hzero]

omit hf hpos hz hmid0 hθ₀ hmid

/-- **Admissibility**: if a domain without negative values has no jump along the curves and is
zero at a point of the radius of the longitude, the quadruple is admissible. -/
theorem isAdmissible_of_hasJump_zero {θ : ℝ} (hθ : |θ| < 1)
    (hm : F.band F.μ (F.s₀, θ) ∉ ⋃ i, circleSet (waveFamilies F v γ i))
    (h : ∀ f, (W.diagram x hx).IsMultiPeriodicDomain f →
      (∀ u ∉ ⋃ i, circleSet (waveFamilies F v γ i), 0 ≤ f u) →
      (∀ i y, γ i (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i.succ}, circleSet (waveFamilies F v γ j) →
          HasJump f (γ i) y 0) ∧ f (F.band F.μ (F.s₀, θ)) = 0) :
    (W.diagram x hx).IsAdmissible := by
  intro f hf hne
  obtain ⟨u, hu, hfu⟩ := hne
  have hvan : ∀ g, (W.diagram x hx).IsMultiPeriodicDomain g →
      (∀ w ∉ ⋃ i, circleSet (waveFamilies F v γ i), 0 ≤ g w) → g u = 0 := fun g hg hpos =>
    W.apply_eq_zero hg P hdis hpos (h g hg hpos).1 hquad hθ hm (h g hg hpos).2 hu
  constructor
  · by_contra! hle
    exact hfu (neg_eq_zero.1 (hvan (-f) hf.neg fun w hw => neg_nonneg.2 (hle w hw)))
  · by_contra! hge
    exact hfu (hvan f hf fun w hw => hge w hw)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsWaveQuadruple

end

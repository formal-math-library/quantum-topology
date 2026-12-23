/-
Strips about the chords of threaded sets.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GermTubes
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ArcStrip
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Axis
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedExistence
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ChordEnd
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.StraightEnd

/-!
# Strips about chords

A chord of a threaded set is the middle of a strip of its page.  For suitable tubes about the
binding the set runs straight through the ends of the chord, so that near the chord it is the arc
that is continued straight into the opposite page.

## Main results

* `FurtherProofs.ContactClass.IsChord.exists_strip`: the strip.
-/

open Set Function Filter Topology FarFloer.Contact Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- The angle of an open book is the angle of a book function. -/
theorem exists_isBookFunction (hB : IsSupportingOpenBook.IsOpenBook o L π) :
    ∃ s, HalfTwist.IsBookFunction L π s := by
  obtain ⟨hsm, -, T, -, hT⟩ := hB
  have h1 := fun x hx => ContactClass.bookFunction_eq_norm_mul (T := T) (x := x)
    (fun x hx => (hsm x hx).2.1) hT hx
  have h2 : ∀ x, ContactClass.bookFunction π T x = 0 ↔ x ∈ ⋃ i, range (L i) := fun x => by
    refine ⟨fun h0 => by_contra fun hx => (h1 x hx).2 h0, fun hx => ?_⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    rw [← T.core j t, ContactClass.bookFunction_apply, ContactClass.radialMap, smul_zero]
  refine ⟨ContactClass.bookFunction π T,
    ContactClass.contMDiff_bookFunction (fun x hx => (hsm x hx).1) hT, h2, fun x hx w => ?_,
    fun x hx => (h1 x hx).1⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 ((h2 x).1 hx)
  rw [← T.core i t]
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((0 : ℝ), w),
    (ContactClass.mfderiv_bookFunction_apply (fun x hx => (hsm x hx).1) hT i (t, 0)
      ((0 : ℝ), w)).trans ?_⟩
  rw [ContactClass.fderiv_radialMap_zero]
  rfl

omit [T2Space M] in
/-- A link with the same points and suitable tubes is the binding of the same open book. -/
theorem isOpenBook_of_carrier_eq (hB : IsSupportingOpenBook.IsOpenBook o L π) {n' : ℕ}
    {L' : Knot.Link (𝓡 3) M n'} (hL : L'.carrier = L.carrier) {T : Knot.Tube L'}
    (hT : T.PreservesOrientation o) (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    IsSupportingOpenBook.IsOpenBook o L' π := by
  have h : (⋃ i, range (L' i)) = ⋃ i, range (L i) := hL
  obtain ⟨h1, h2, -⟩ := hB
  rw [← h] at h1 h2
  exact ⟨h1, h2, T, hT, hπ⟩

variable [CompactSpace M]

/-- **A strip about a chord.**  A chord of phase zero is the middle of a thin strip, for suitable
tubes about the binding in which the set runs straight through the ends of the chord. -/
theorem IsChord.exists_strip (hB : IsSupportingOpenBook.IsOpenBook o L π) {φ : M → ℝ} {Γ : Set M}
    {c : ℝ → M} (h : IsChord L.carrier π φ Γ c 0) {W : Set M} (hW : IsOpen W)
    (hcW : c '' Icc 0 1 ⊆ W) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T : Knot.Tube L') (δ : ℝ) (F : ℝ × ℝ → M),
      L'.carrier = L.carrier ∧ IsSupportingOpenBook.IsOpenBook o L' π ∧ T.PreservesOrientation o ∧
      (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
      IsStripSystem π T δ (fun _ : Unit => F) ∧ F '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧
      (fun u => F (u, 0)) '' Icc 0 1 = c '' Icc 0 1 ∧
      ∀ j₁ j₀ t₁ t₀, F (1, 0) = L' j₁ t₁ → F (0, 0) = L' j₀ t₀ →
        HalfTwist.longArc T (fun u => F (u, 0)) j₁ j₀ t₁ t₀ ⊆ Γ ∧
        ∀ᶠ x in 𝓝ˢ (c '' Icc 0 1), x ∈ Γ →
          x ∈ HalfTwist.longArc T (fun u => F (u, 0)) j₁ j₀ t₁ t₀ := by
  by_contra hgoal
  obtain ⟨s, hs⟩ := exists_isBookFunction hB
  obtain ⟨η, hη, hc, hpos, hnear⟩ := h.exists_nhds
  -- the two ends
  let a : Bool → ℝ := fun k => cond k 1 0
  let σ : Bool → ℝ := fun k => cond k 1 (-1)
  have haσ : ∀ k, a k = 0 ∧ σ k = -1 ∨ a k = 1 ∧ σ k = 1 := fun k => by
    cases k
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have hca : ∀ k, c (a k) ∈ L.carrier := fun k => by
    cases k
    exacts [h.apply_zero_mem, h.apply_one_mem]
  choose G hG hG0 hGs using fun k => h.exists_growth hs (haσ k)
  have hcs : ∀ k, ∀ᶠ v in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun v => c (a k + σ k * v)) v :=
    fun k => by
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hη) hη] with v hv
      refine (hc.contMDiffAt (isOpen_Ioo.mem_nhds ?_)).comp v
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt
      cases k <;> constructor <;> simp only [a, σ, cond_true, cond_false] <;> linarith [hv.1, hv.2]
  have he := fun k => exists_straightGerm o (γ := fun v => c (a k + σ k * v)) hs.contMDiff
    (hs.surjective _ ((hs.eq_zero_iff _).2 (by rw [mul_zero, add_zero]; exact hca k))) (hcs k)
    (hG k) (hG0 k) (hGs k)
  choose e he ho hes hec using he
  have hκ0 : ∀ k, invFun (G k) 0 = 0 := fun k => by
    have h1 := (hG k).invFun_apply 0
    rwa [hG0] at h1
  have he0 : ∀ k, e k (0, 0) = c (a k) := fun k => by
    have h1 := (hec k).self_of_nhds
    rwa [hκ0, mul_zero, add_zero, Complex.ofReal_zero] at h1
  obtain ⟨_, -, htube⟩ := exists_tube_of_germs o hs.contMDiff hs.surjective (e := e)
    (a := fun _ => 0) (b := fun _ => 0) (fun _ => le_rfl) (fun k u hu => by
      obtain rfl := le_antisymm hu.2 hu.1
      exact he k) (fun k => ⟨0, ⟨le_rfl, le_rfl⟩, ho k⟩) (fun k l u hu v hv huv => by
      obtain rfl := le_antisymm hu.2 hu.1
      obtain rfl := le_antisymm hv.2 hv.1
      refine ⟨?_, rfl⟩
      rw [he0, he0] at huv
      have h1 := h.injOn (x₁ := a k) (x₂ := a l) (by cases k <;> simp [a]) (by cases l <;> simp [a])
        huv
      cases k <;> cases l <;> simp [a] at h1 ⊢) (fun k u hu => by
      obtain rfl := le_antisymm hu.2 hu.1
      exact (hes k).mono fun p hp => ⟨1, one_pos, by rw [hp, one_smul]⟩)
  -- thin tubes
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 fun k =>
    (hec k).and (((hG k).invFun.contDiff.continuous.tendsto' 0 0 (hκ0 k)).eventually
      (Ioo_mem_nhds (neg_neg_of_pos hη) hη)))
  obtain ⟨n', L', T, δ, hδ, hδ', hcar, hT, hTs, hTe, -⟩ := htube δ₀ hδ₀
  have hL : L'.carrier = L.carrier := hcar.trans (Set.ext hs.eq_zero_iff)
  have hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    obtain ⟨⟨r, hr, h1⟩, -⟩ := hTs i t w
    have h2 : s (T i (t, w)) ≠ 0 := h1 ▸ smul_ne_zero hr.ne' hw
    have h3 := hs.eq_mul (T i (t, w)) fun hx => h2 ((hs.eq_zero_iff _).2 hx)
    have h4 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have h5 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    rw [h1, norm_smul, Real.norm_of_nonneg hr.le, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
      at h3
    rw [eq_div_iff h5, mul_comm]
    exact (mul_left_cancel₀ h4 h3).symm
  have hB' := isOpenBook_of_carrier_eq hB hL hT hπ
  choose i t b hb hTe using hTe
  let ψ : Bool → ℝ → ℝ := fun k y => invFun (G k) (HalfTwist.endRate δ y)
  have hray : ∀ k (y : ℝ), T (i k) (t k, (y : ℂ)) = c (a k + σ k * ψ k y) := fun k y => by
    have h1 := hTe k 0 ⟨le_rfl, le_rfl⟩ y
    rw [mul_zero, add_zero, HalfTwist.univBall_ofReal hδ] at h1
    rw [h1]
    exact (hball (by
      rw [Real.dist_0_eq_abs]
      exact (HalfTwist.abs_endRate_lt hδ y).trans hδ') k).1
  have hψη : ∀ k y, ψ k y ∈ Ioo (-η) η := fun k y => (hball (by
      rw [Real.dist_0_eq_abs]
      exact (HalfTwist.abs_endRate_lt hδ y).trans hδ') k).2
  have hψ : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k =>
    (hG k).invFun.contDiff.comp HalfTwist.contDiff_endRate
  have hψd : ∀ k y, 0 < deriv (ψ k) y := fun k y => by
    obtain ⟨d, hd, h1⟩ := HalfTwist.exists_hasDerivAt_endRate hδ y
    have h2 := ((hG k).invFun.hasDerivAt (HalfTwist.endRate δ y)).comp y h1
    exact h2.deriv.symm.subst (motive := fun x => 0 < x) (mul_pos ((hG k).invFun.deriv_pos _) hd)
  have hψ0 : ∀ k, ψ k 0 = 0 := fun k => by
    show invFun (G k) (HalfTwist.endRate δ 0) = 0
    rw [HalfTwist.endRate_zero, hκ0]
  have hψpos : ∀ k {y : ℝ}, 0 < y → 0 < ψ k y := fun k y hy =>
    hψ0 k ▸ strictMono_of_deriv_pos (hψd k) hy
  -- the chord with straight ends
  let Ψ : Bool → ℝ → ℝ := fun k u => a k + σ k * ψ k (σ k * (u - a k))
  have hΨ : ∀ k, ContDiff ℝ ∞ (Ψ k) := fun k => contDiff_const.add (contDiff_const.mul
    ((hψ k).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hΨa : ∀ k, Ψ k (a k) = a k := fun k => by
    show a k + σ k * ψ k (σ k * (a k - a k)) = a k
    rw [sub_self, mul_zero, hψ0, mul_zero, add_zero]
  have hΨd : ∀ k u, 0 < deriv (Ψ k) u := fun k u => by
    have h1 := (((hψ k).differentiable (by simp) (σ k * (u - a k))).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const (a k)).const_mul (σ k))).const_mul (σ k)
    have h2 : deriv (Ψ k) u = σ k * (deriv (ψ k) (σ k * (u - a k)) * (σ k * 1)) :=
      (h1.const_add (a k)).deriv
    have h3 : σ k * σ k = 1 := by cases k <;> norm_num [σ]
    rw [h2, mul_one, mul_comm, mul_assoc, h3, mul_one]
    exact hψd k _
  obtain ⟨θ, hθ, hθd, hθ0, hθ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (zero_lt_one (α := ℝ)) (ψ₀ := Ψ false) (ψ₁ := Ψ true)
    (Eventually.of_forall fun u => (hΨ _).contDiffAt)
    (Eventually.of_forall fun u => (hΨ _).contDiffAt)
    (by rw [show Ψ false 0 = 0 from hΨa false, show Ψ true 1 = 1 from hΨa true]; exact one_pos)
    (hΨd _ _) (hΨd _ _)
  have hθ0' : θ 0 = 0 := hθ0.self_of_nhds.trans (hΨa false)
  have hθ1' : θ 1 = 1 := hθ1.self_of_nhds.trans (hΨa true)
  have hθm : StrictMono θ := strictMono_of_deriv_pos hθd
  have hθI : θ '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hθ0' ▸ hθm.monotone hu.1, hθ1' ▸ hθm.monotone hu.2⟩
    · have h1 := intermediate_value_Icc (zero_le_one (α := ℝ)) hθ.continuous.continuousOn
      rwa [hθ0', hθ1'] at h1
  obtain ⟨ε, hε, hε4, hεΨ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ (∀ u ∈ Icc 0 ε, θ u = Ψ false u) ∧
      ∀ u ∈ Icc (1 - ε) 1, θ u = Ψ true u := by
    obtain ⟨r₀, hr₀, h0⟩ := Metric.eventually_nhds_iff.1 hθ0
    obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff.1 hθ1
    obtain ⟨ε, hε, hε'⟩ := exists_between
      (lt_min (lt_min hr₀ hr₁) (show (0 : ℝ) < 1 / 4 by norm_num))
    obtain ⟨h2, h3⟩ := lt_min_iff.1 hε'
    obtain ⟨h4, h5⟩ := lt_min_iff.1 h2
    refine ⟨ε, hε, h3.le, fun u hu => h0 ?_, fun u hu => h1 ?_⟩ <;>
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
  have hone : ∀ u ∈ Icc (1 - ε) 1, c (θ u) = T (i true) (t true, ((-(1 * (1 - u)) : ℝ) : ℂ)) :=
    fun u hu => by
      rw [hεΨ.2 u hu, hray, show -(1 * (1 - u)) = σ true * (u - a true) by simp [σ, a]]
  have hzero : ∀ u ∈ Icc 0 ε, c (θ u) = T (i false) (t false, ((-(1 * u) : ℝ) : ℂ)) :=
    fun u hu => by
      rw [hεΨ.1 u hu, hray, show -(1 * u) = σ false * (u - a false) by simp [σ, a]]
  have hmem : ∀ u ∈ Ioo (0 : ℝ) 1, θ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨hθ0' ▸ hθm hu.1, hθ1' ▸ hθm hu.2⟩
  have hcθ : ∀ u ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (θ u) := fun u hu =>
    hc.contMDiffAt (isOpen_Ioo.mem_nhds
      ⟨neg_lt_iff_pos_add.2 (add_pos (hmem u hu).1 hη), lt_add_of_lt_of_nonneg (hmem u hu).2 hη.le⟩)
  obtain ⟨F, hF, hF0, hFW⟩ := exists_isStripSystem_of_arc (W := W) (c := fun u => c (θ u)) hT hB'.1
    hπ hε hε4 (fun u hu => ((hcθ u hu).comp u hθ.contMDiff.contMDiffAt).contMDiffWithinAt)
    (fun u hu => by
      let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (θ u)
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => c (θ u)) u
          (C ∘L (1 : ℝ →L[ℝ] ℝ).smulRight (deriv θ u)) :=
        ((hcθ u hu).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
          (hθ.differentiable (by simp) u).hasDerivAt.hasFDerivAt.hasMFDerivAt
      rw [h1.mfderiv]
      refine (injective_iff_map_eq_zero (C ∘L (1 : ℝ →L[ℝ] ℝ).smulRight (deriv θ u))).2
        fun x hx => ?_
      have h2 : C 1 ≠ 0 := fun h0 => h.mfderiv_ne_zero _ (Ioo_subset_Icc_self (hmem u hu))
        (ContinuousLinearMap.ext_ring h0)
      have h3 : (x * deriv θ u) • C 1 = 0 := by
        rw [← map_smul]
        simpa using hx
      exact (mul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h2)).resolve_right (hθd u).ne')
    (fun u hu v hv huv => hθm.injective (h.injOn (hθI ▸ mem_image_of_mem θ hu)
      (hθI ▸ mem_image_of_mem θ hv) huv))
    (fun u hu => by
      obtain ⟨h1, h2⟩ := h.page _ (hmem u hu)
      exact ⟨by simpa using h2, fun hx => h1 (hL.le hx)⟩)
    ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ hone hzero hW (by
      rw [← image_image c θ, hθI]
      exact hcW)
  have hFc : (fun u => F (u, 0)) '' Icc 0 1 = c '' Icc 0 1 := by
    rw [image_congr hF0, ← image_image c θ, hθI]
  refine hgoal ⟨n', L', T, ε, F, hL, hB', hT, hπ, hF, hFW, hFc, fun j₁ j₀ t₁ t₀ h₁ h₀ => ?_⟩
  -- the rays through the ends
  have hsame : ∀ k j τ, c (a k) = L' j τ → ∀ r : ℝ, T j (τ, (r : ℂ)) = c (a k + σ k * ψ k r) := by
    intro k j τ hk r
    have h1 := hray k 0
    rw [hψ0, mul_zero, add_zero, hk, ← T.core] at h1
    obtain ⟨rfl, -, m, hm⟩ := T.injective h1
    have h2 : Function.Periodic (fun v => T (i k) (v, (r : ℂ))) (2 * Real.pi) := fun v =>
      T.periodic _ v _
    rw [← hray, sub_eq_iff_eq_add'.1 hm]
    exact (h2.int_mul m τ).symm
  have hT₁ := hsame true j₁ t₁ ((congrArg c hθ1').symm.trans ((hF0 1 (by simp)).symm.trans h₁))
  have hT₀ := hsame false j₀ t₀ ((congrArg c hθ0').symm.trans ((hF0 0 (by simp)).symm.trans h₀))
  constructor
  · rintro x (hx | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact h.subset (hFc ▸ hx)
    · have h1 := hψpos true hr
      have h2 := (hψη true r).2
      dsimp only
      rw [hT₁]
      refine (hpos _ (Or.inr ?_)).1
      simp only [a, σ, cond_true]
      constructor <;> linarith
    · have h1 := hψpos false hr
      have h2 := (hψη false r).2
      dsimp only
      rw [hT₀]
      refine (hpos _ (Or.inl ?_)).1
      simp only [a, σ, cond_false]
      constructor <;> linarith
  · have h1 : ∀ k, Ioo 0 (ψ k 1) ⊆ ψ k '' Ioo 0 1 := fun k => by
      have h2 := intermediate_value_Ioo (zero_le_one (α := ℝ)) (hψ k).continuous.continuousOn
      rwa [hψ0] at h2
    filter_upwards [hnear _ (lt_min (hψpos true one_pos) (hψpos false one_pos))] with x hx hxΓ
    obtain ⟨v, hv, rfl⟩ := hx hxΓ
    rcases lt_or_ge v 0 with hv0 | hv0
    · obtain ⟨r, hr, hrv⟩ := h1 false (show -v ∈ _ from
        ⟨neg_pos.2 hv0, (neg_lt.2 hv.1).trans_le (min_le_right (ψ true 1) (ψ false 1))⟩)
      refine Or.inr (Or.inr ⟨r, hr.1, (hT₀ r).trans (congrArg c ?_)⟩)
      rw [hrv]
      simp [a, σ]
    rcases le_or_gt v 1 with hv1 | hv1
    · exact Or.inl (hFc.ge ⟨v, ⟨hv0, hv1⟩, rfl⟩)
    · obtain ⟨r, hr, hrv⟩ := h1 true (show v - 1 ∈ _ from
        ⟨sub_pos.2 hv1, (sub_lt_iff_lt_add'.2 hv.2).trans_le (min_le_left (ψ true 1) (ψ false 1))⟩)
      refine Or.inr (Or.inl ⟨r, hr.1, (hT₁ r).trans (congrArg c ?_)⟩)
      rw [hrv]
      simp [a, σ]

end FurtherProofs.ContactClass

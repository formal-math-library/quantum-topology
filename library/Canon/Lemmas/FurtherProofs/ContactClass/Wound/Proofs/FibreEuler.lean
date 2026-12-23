/-
The Euler measure of the fibre function of a shifted longitude.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreFunction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.EulerTurns

/-!
# The Euler measure of the fibre function

Let a function split along one circle of each of two families.  Its Euler measure comes from the
turns of these two circles against a section of the fourth power of the tangent lines with zeros
where the function is zero.  A surface has such sections with zeros in any open set, and a shift of
the longitude that stays off this set keeps the turns.  So the Euler measure of the fibre function
does not depend on the shift.  Without a shift the function has one value on each side of the two
fibres, and a reflection that exchanges the sides gives its Euler measure.

## Main results

* `FurtherProofs.ContactClass.exists_four_mul_eulerMeasure`: functions that split along two
  circles.
* `FurtherProofs.ContactClass.IsFibreFunction.eulerMeasure_eq`: independence of the shift.
* `FurtherProofs.ContactClass.IsBandAngle.two_mul_eulerMeasure`: the value for a reflection.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerTheory.AbsoluteGrading
  FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S]

/-- A function that splits along two circles of two families is constant on the regions. -/
theorem eq_regionValue_of_isSplit {n : ℕ} {a b : Fin n → Circle → S} {i j : Fin n} {f : S → ℤ}
    (hf : IsSplit (range (a i)) (range (b j)) f) {R : Set S}
    (hR : R ∈ regions (range ∘ a) (range ∘ b)) {s : S} (hs : s ∈ R) : f s = regionValue f R := by
  obtain ⟨y, hy, rfl⟩ := hR
  rw [regionValue, dif_pos ⟨s, hs⟩]
  have hoff : offCurves (range ∘ a) (range ∘ b) ⊆ (range (a i) ∪ range (b j))ᶜ := fun x hx h =>
    hx (h.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)
  exact eq_of_continuousOn_of_isPreconnected hf.continuousOn isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hoff) hs (Set.Nonempty.some_mem ⟨s, hs⟩)

/-- The Euler measure of the opposite function is the opposite one. -/
theorem eulerMeasure_neg {n : ℕ} (a b : Fin n → Set S) (f : S → ℤ) :
    eulerMeasure a b (-f) = -eulerMeasure a b f := by
  have h : ∀ R : Set S, regionValue (-f) R = -regionValue f R := fun R => by
    unfold regionValue
    split_ifs <;> simp
  simp only [eulerMeasure, h, Int.cast_neg, neg_mul, finsum_neg_distrib]

variable [ChartedSpace ℂ S]

/-- A jump depends only on the function near the point. -/
theorem hasJump_congr {f g : S → ℤ} {c : Circle → S} {θ : ℝ} {n : ℤ}
    (h : f =ᶠ[𝓝 (c (Circle.exp θ))] g) (hf : HasJump f c θ n) : HasJump g c θ n := by
  have h1 := (tendsto_sidePoint c θ).eventually h
  filter_upwards [hf, h1.filter_mono nhdsWithin_le_nhds,
    ((tendsto_sidePoint c θ).comp ((continuous_neg.tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds)).eventually h] with ε h₀ h₁ h₂
  simp only [comp_apply] at h₂
  rwa [← h₁, ← h₂]

variable [RiemannSurface S]

/-- One smoothly embedded circle is a family. -/
theorem isCurveFamily_single {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    IsCurveFamily fun _ : Fin 1 => c :=
  TorusChart.isCurveFamily (fun _ => hc) fun i j h => (h (Subsingleton.elim i j)).elim

variable [CompactSpace S] {n : ℕ} {a b : Fin n → Circle → S}

/-- **The Euler measure of a function that splits along two circles** of two families, from their
turns against a section. -/
theorem exists_four_mul_eulerMeasure (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {i j : Fin n}
    {f : S → ℤ} (hf : IsSplit (range (a i)) (range (b j)) f) {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source)
    {Z : Finset S} (hσ0 : ∀ p ∉ Z, σ p ≠ 0) (hZ : ↑Z ⊆ offCurves (range ∘ a) (range ∘ b))
    (hfZ : ∀ q ∈ Z, f q = 0) :
    ∃ A B : ℤ, 4 * eulerMeasure (range ∘ a) (range ∘ b) f =
        ((A * circleTurning σ (a i) + B * circleTurning σ (b j) : ℤ) : ℚ) ∧
      (∀ θ, a i (Circle.exp θ) ∉ range (b j) → HasJump f (a i) θ A) ∧
      ∀ θ, b j (Circle.exp θ) ∉ range (a i) → HasJump f (b j) θ B := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hfin : (range (a i) ∩ range (b j)).Finite := (finite_curves_inter ha hb hab).subset
    (inter_subset_inter (subset_iUnion (fun k => range (a k)) i)
      (subset_iUnion (fun k => range (b k)) j))
  have one : ∀ {c : Circle → S}, Manifold3.circleSet (fun _ : Fin 1 => c) = range c := fun {c} =>
    iUnion_const _
  have hfam : ∀ {c : Fin n → Circle → S}, IsCurveFamily c → ∀ k,
      IsCurveFamily fun _ : Fin 1 => c k := fun hc k =>
    ⟨fun _ => hc.injective k, fun k l h => (h (Subsingleton.elim k l)).elim,
      fun _ => hc.contMDiff k, fun _ => hc.velocity_ne_zero k⟩
  -- the two jumps
  obtain ⟨A, hA⟩ := exists_hasJump_of_isSplit (hfam ha i) (hb.isClosed_range j) (by rwa [one])
    (by rwa [one]) 0
  obtain ⟨B, hB⟩ := exists_hasJump_of_isSplit (hfam hb j) (ha.isClosed_range i)
    (by rwa [one, inter_comm]) (φ := f) (by
      rw [one]
      intro p
      obtain ⟨U, hU, hp, u, v, hu, hv, he⟩ := hf p
      exact ⟨U, hU, hp, v, u, hv, hu, fun x hx => by
        rw [he x (by rwa [union_comm]), add_comm]⟩) 0
  -- off the two circles the function is locally constant
  have hcl : IsClosed (range (a i) ∪ range (b j)) :=
    (ha.isClosed_range i).union (hb.isClosed_range j)
  have hloc : ∀ {p}, p ∉ range (a i) → p ∉ range (b j) → ∀ᶠ x in 𝓝 p, f x = f p := fun h1 h2 =>
    eventually_eq_of_continuousOn hcl.isOpen_compl hf.continuousOn fun h => h.elim h1 h2
  have hzero : ∀ {c : Circle → S} {θ : ℝ}, c (Circle.exp θ) ∉ range (a i) →
      c (Circle.exp θ) ∉ range (b j) → HasJump f c θ 0 := fun h1 h2 =>
    hasJump_congr ((hloc h1 h2).mono fun x hx => hx.symm) (hasJump_const _)
  refine ⟨A, B, ?_, hA, hB⟩
  rw [four_mul_eulerMeasure_eq ha hb hab hsa hsb (fun R hR s hs => ?_) hσ hσ0 hZ hfZ
    (A := Pi.single i A) (B := Pi.single j B) (fun k θ hk => ?_) fun k θ hk => ?_]
  · simp [Pi.single_apply]
  · exact eq_regionValue_of_isSplit hf hR hs
  · rcases eq_or_ne k i with rfl | hki
    · rw [Pi.single_eq_same]
      exact hA θ (hk j)
    · rw [Pi.single_eq_of_ne hki]
      exact hzero (disjoint_left.1 (ha.disjoint hki) (mem_range_self _)) (hk j)
  · rcases eq_or_ne k j with rfl | hkj
    · rw [Pi.single_eq_same]
      exact hB θ (hk i)
    · rw [Pi.single_eq_of_ne hkj]
      exact hzero (hk i) (disjoint_left.1 (hb.disjoint hkj) (mem_range_self _))

variable [ConnectedSpace S] {d : ℕ} {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {δ : ℝ}
  {g : ℝ → ℝ} {b b₀ : S → ℝ} {f f₀ : S → ℤ} {ς : ℝ × ℝ → ℝ}

omit [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] in
/-- Off the shift the fibre function is that without a shift. -/
theorem IsFibreFunction.eq_of_notMem (h : IsFibreFunction F i₀ A g b f)
    (h₀ : IsFibreFunction F i₀ A 0 b₀ f₀) (hg0 : ∀ t, δ ≤ |t| → g t = 0) {p : S}
    (hp : p ∉ F.band F.μ '' (univ ×ˢ Icc (-δ) δ)) : f p = f₀ p := by
  by_cases hb : ∀ q : ℝ × ℝ, |q.2| < 1 → F.band F.μ q ≠ p
  · rw [h.of_notMem p hb, h₀.of_notMem p hb]
  · push Not at hb
    obtain ⟨⟨s, t⟩, ht, rfl⟩ := hb
    have hδ : δ ≤ |t| := le_of_not_ge fun h' => hp ⟨(s, t), ⟨mem_univ _, abs_le.1 h'⟩, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s (F.s₀ - 2 * π)
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s 0
    simp only [zsmul_eq_mul, sub_add_cancel, zero_add] at hk hm
    rw [h.apply_band s t k m ht (by rwa [hg0 t hδ, sub_zero]) hm,
      h₀.apply_band s t k m ht (by rwa [Pi.zero_apply, sub_zero]) hm]

/-- **The Euler measure of the fibre function** is that for the longitude without a shift. -/
theorem IsFibreFunction.eulerMeasure_eq (h : IsFibreFunction F i₀ A g b f)
    (h₀ : IsFibreFunction F i₀ A 0 b₀ f₀) (hA : IsFrameAngle F i₀ A)
    (hg : F.IsWoundProfile δ g) (hδ : 0 ≤ δ) (hg0 : ∀ t, δ ≤ |t| → g t = 0) :
    eulerMeasure (range ∘ F.lower) (range ∘ F.wound g) f =
      eulerMeasure (fun _ : Fin 1 => range (F.lower i₀)) (fun _ : Fin 1 => range F.long) f₀ := by
  have hG := F.isBand F.μ
  have hδ1 := hg.isShift.lt_one
  obtain ⟨hs0, hs1⟩ := hA.s₀_mem
  have hπ := Real.two_pi_pos
  -- the shifts
  have hsh : ∀ r : ℝ, IsShift δ (r • g) := fun r =>
    ⟨hδ1, contDiff_const.mul hg.isShift.contDiff, fun t ht => ⟨0, by simp [hg0 t ht]⟩⟩
  have hw : F.wound 0 F.μ = F.long := by
    rw [F.wound_self]
    exact funext fun u => bandShift_zero hG _
  -- the free region
  set V : Set (ℝ × ℝ) := Ioo (F.s₀ - 2 * π) 0 ×ˢ Ioo δ 1 with hV
  set U : Set S := F.band F.μ '' V with hU
  have hVt : ∀ p ∈ V, |p.2| < 1 := fun p hp => abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩
  have hUo : IsOpen U := by
    have h1 := hG.isLocalHomeomorph_strip.isOpenMap _
      ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_subtype_val : IsOpen (Subtype.val ⁻¹' V))
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, mem_bandStrip.2 (hVt p hp)⟩, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hUne : U.Nonempty := ⟨_, (F.s₀ / 2 - π, (δ + 1) / 2), ⟨⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩, rfl⟩
  obtain ⟨σ, Z, hσ, hσ0, hZ⟩ := exists_section_zeros_subset hUo hUne
  have hUl : ∀ p ∈ U, p ∉ Manifold3.circleSet F.lower := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hA.notMem_level i _ hp.1 (((F.isRadial F.μ).mem_iff i p (hVt p hp)).1 hi)
  have hUw : ∀ r : ℝ, ∀ p ∈ U, p ∉ Manifold3.circleSet (F.wound (r • g)) := by
    rintro r _ ⟨p, hp, rfl⟩ h
    obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (hsh r) (hVt p hp)).1 h
    rw [Pi.smul_apply, hg0 _ (hp.2.1.le.trans (le_abs_self _)), smul_zero, add_zero] at hk
    have h1 := hp.1.1
    have h2 := hp.1.2
    rw [hk] at h1 h2
    have h3 : (k : ℝ) < 0 := by nlinarith
    have h4 : (-1 : ℝ) < k := by nlinarith
    have h3' : k < 0 := by exact_mod_cast h3
    have h4' : -1 < k := by exact_mod_cast h4
    omega
  have hfU : ∀ {g' : ℝ → ℝ} {b' : S → ℝ} {f' : S → ℤ}, IsFibreFunction F i₀ A g' b' f' →
      (∀ t, δ ≤ |t| → g' t = 0) → ∀ q ∈ Z, f' q - 1 = 0 := by
    intro g' b' f' h' hg' q hq
    obtain ⟨⟨s, t⟩, hp, rfl⟩ := hZ hq
    have h1 : F.s₀ - 2 * π < s := hp.1.1
    have h2 : s < 0 := hp.1.2
    rw [h'.apply_band s t 0 (-1) (hVt _ hp) (by
      rw [hg' t (hp.2.1.le.trans (le_abs_self _))]
      constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)]
    norm_num
  -- the two families
  have hla := F.isCurveFamily_lower
  have hwg := F.isCurveFamily_wound hg.isShift
  have hl1 := isCurveFamily_single (F.lower_isSmoothEmbedding i₀)
  have hl2 := isCurveFamily_single F.isRadius.isSmoothEmbedding
  have hsm : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    (TorusChart.circle_facts hc).2.1
  have hcross : Crosses (fun _ : Fin 1 => F.lower i₀) fun _ : Fin 1 => F.long :=
    fun _ _ s t e => (hA.long_notMem t ⟨s, e⟩).elim
  have hspl := h₀.isSplit hA 1
  rw [hw] at hspl
  have h1g : (1 : ℝ) • g = g := one_smul _ _
  have h0g : (0 : ℝ) • g = 0 := zero_smul _ _
  obtain ⟨α, β, hE, hα, hβ⟩ := exists_four_mul_eulerMeasure hla hwg hg.crosses_lower
    (fun i => hsm (F.lower_isSmoothEmbedding i))
    (fun i => hsm (F.isSmoothEmbedding_wound hg.isShift i))
    (h.isSplit hA 1) hσ hσ0 (fun q hq h' => h'.elim (hUl q (hZ hq)) fun h' =>
      hUw 1 q (hZ hq) (by rwa [h1g])) (hfU h hg0)
  obtain ⟨α₀, β₀, hE₀, hα₀, hβ₀⟩ := exists_four_mul_eulerMeasure (i := 0) (j := 0) hl1 hl2
    hcross (fun _ => hsm (F.lower_isSmoothEmbedding i₀)) (fun _ => hsm F.isRadius.isSmoothEmbedding)
    hspl hσ hσ0
    (fun q hq h' => by
      rcases h' with h' | h'
      · exact hUl q (hZ hq) (iUnion_subset (fun _ => subset_iUnion_of_subset i₀ subset_rfl) h')
      · refine hUw 0 q (hZ hq) ?_
        rw [h0g]
        exact iUnion_subset (fun _ => hw ▸ subset_iUnion_of_subset F.μ subset_rfl) h')
    (hfU h₀ fun _ _ => rfl)
  -- the jumps
  have hfar : ∀ {p}, p ∉ F.band F.μ '' (univ ×ˢ Icc (-δ) δ) →
      (fun x => f x - 1) =ᶠ[𝓝 p] fun x => f₀ x - 1 := fun hp => by
    filter_upwards [(hG.isClosed_image_middle (δ := δ)).isOpen_compl.mem_nhds hp] with x hx
    rw [h.eq_of_notMem h₀ hg0 hx]
  have hαα : α = α₀ := by
    set t := (δ + 1) / 2 with ht
    have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h1 : F.band F.μ (0, t) ∈ range (F.lower i₀) := (hA.eq_one_iff _).1
      (((hA.eq_one_iff_band 0 t ht1).2 (by simp)).trans Circle.exp_two_pi)
    obtain ⟨u, hu⟩ := h1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hnot : ∀ r : ℝ, F.lower i₀ (Circle.exp θ) ∉ range (F.wound (r • g) F.μ) := fun r hr => by
      rw [hu] at hr
      obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (hsh r) ht1).1 (mem_iUnion.2 ⟨F.μ, hr⟩)
      rw [Pi.smul_apply, hg0 _ (by rw [abs_of_pos (by linarith)]; linarith), smul_zero,
        add_zero] at hk
      have h3 : (k : ℝ) < 0 := by nlinarith
      have h4 : (-1 : ℝ) < k := by nlinarith
      have h3' : k < 0 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      omega
    refine (hα θ (by simpa [h1g] using hnot 1)).unique (hasJump_congr (hfar ?_).symm
      (hα₀ θ (by simpa [h0g, hw] using hnot 0)))
    rw [hu]
    rintro ⟨q, ⟨-, hq⟩, e⟩
    have h2 := (hG.injective q (0, t) ((abs_le.2 hq).trans_lt hδ1) ht1 e).1
    have h3 := hq.2
    rw [h2] at h3
    simp only [ht] at h3
    linarith
  have hexpπ : ∀ θ : ℝ, |θ| < 1 → Circle.exp π ≠ Circle.exp θ := fun θ hθ e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    have := abs_lt.1 hθ
    have h3 : (k : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
    have h4 : (0 : ℝ) < k := by nlinarith [Real.pi_gt_three]
    have h3' : k < 1 := by exact_mod_cast h3
    have h4' : 0 < k := by exact_mod_cast h4
    omega
  have hββ : β = β₀ := by
    have hv : F.wound g F.μ (Circle.exp π) = F.long (Circle.exp π) :=
      F.wound_self_eq_long hg.isShift fun θ hθ => hexpπ θ (hθ.trans hδ1)
    have h1 := hβ π (by rw [hv]; exact hA.long_notMem _)
    have h2 := hβ₀ π (hA.long_notMem _)
    have hside : ∀ ε, sidePoint (F.wound g F.μ) π ε = sidePoint F.long π ε := fun ε => by
      simp only [sidePoint, hv, F.velocity_wound_eq_long hg.isShift hexpπ]
    simp only [HasJump, hside] at h1
    refine HasJump.unique (f := fun x => f x - 1) (c := F.long) (θ := π) h1
      (hasJump_congr (hfar ?_).symm h2)
    rintro ⟨q, ⟨-, hq⟩, e⟩
    have hq1 := (abs_le.2 hq).trans_lt hδ1
    exact hexpπ q.2 hq1 (F.eq_of_long_eq hq1 e.symm).1
  -- the turns
  have hT : circleTurning σ F.long = circleTurning σ (F.wound g F.μ) := by
    have h1 := circleTurning_eq_of_regular hσ
      (G := fun p : ℝ × Circle => bandShift (F.band F.μ) (p.1 • g) (F.long p.2))
      (((hG.contMDiff_bandShift_prod (σ := fun r => r • g)
        (contDiff_fst.smul (hg.isShift.contDiff.comp contDiff_snd)) hsh).comp
        (contMDiff_fst.prodMk (F.isRadius.isSmoothEmbedding.contMDiff.comp
          contMDiff_snd))).of_le (by simp))
      (fun r _ t => by
        have := (F.isCurveFamily_wound (hsh r)).velocity_ne_zero F.μ t
        rwa [F.wound_self] at this)
      fun r _ t => hσ0 _ fun hq => hUw r _ (hZ hq)
        (mem_iUnion.2 ⟨F.μ, t, by rw [F.wound_self]; rfl⟩)
    rw [← hw]
    simpa only [h0g, h1g, F.wound_self, comp_def] using h1
  rw [← hαα, ← hββ, hT, ← hE] at hE₀
  have e1 := eulerMeasure_add_const hla hwg hg.crosses_lower
    (fun i => hsm (F.lower_isSmoothEmbedding i))
    (fun i => hsm (F.isSmoothEmbedding_wound hg.isShift i))
    (fun R hR s hs => eq_regionValue_of_isSplit (h.isSplit hA 1) hR hs) 1
  have e2 := eulerMeasure_add_const hl1 hl2 hcross
    (fun _ => hsm (F.lower_isSmoothEmbedding i₀)) (fun _ => hsm F.isRadius.isSmoothEmbedding)
    (fun R hR s hs => eq_regionValue_of_isSplit (i := 0) (j := 0) hspl hR hs) 1
  simp only [sub_add_cancel] at e1 e2
  rw [e1]
  exact (e2.trans (congrArg (· + _) (mul_left_cancel₀ (by norm_num) hE₀))).symm

/-- **A reflection of the surface that exchanges the two sides** gives each of them half of the
Euler characteristic. -/
theorem IsBandAngle.two_mul_eulerMeasure (h : IsBandAngle F A ς) (hA : IsFrameAngle F i₀ A)
    (r : S ≃ₜ S) (h1 : ∀ p, A p = 1 → r p = p) (h2 : ∀ p, A p = Circle.exp F.s₀ → r p = p)
    (hr : ∀ p, A p ≠ 1 → A p ≠ Circle.exp F.s₀ →
      (coreLevel (2 * π) (A (r p)) < F.s₀ ↔ F.s₀ < coreLevel (2 * π) (A p))) :
    2 * eulerMeasure (fun _ : Fin 1 => range (F.lower i₀)) (fun _ : Fin 1 => range F.long)
      (fun p => if coreLevel (2 * π) (A p) < F.s₀ then 2 else 1) =
      3 * AlgebraicTopology.eulerCharacteristic S := by
  set f : S → ℤ := fun p => if coreLevel (2 * π) (A p) < F.s₀ then 2 else 1 with hf
  have hlow : range (F.lower i₀) = {p | A p = 1} := ext fun p => (hA.eq_one_iff p).symm
  have hlong : range F.long = {p | A p = Circle.exp F.s₀} := ext fun p => (h.eq_long_iff p).symm
  have himg : ∀ {B : Set S}, (∀ p ∈ B, r p = p) → r '' B = B := fun hB =>
    (image_congr hB).trans (image_id' _)
  have hsplit : ∀ n : ℤ, IsSplit (range (F.lower i₀)) (range F.long) fun p => f p - n := fun n => by
    have := (h.isFibreFunction_zero hA).isSplit hA n
    rwa [show F.wound 0 F.μ = F.long by
      rw [F.wound_self]; exact funext fun u => bandShift_zero (F.isBand F.μ) _] at this
  have hconst : ∀ R ∈ regions (fun _ : Fin 1 => range (F.lower i₀)) (fun _ : Fin 1 => range F.long),
      ∀ s ∈ R, f s = regionValue f R := fun R hR s hs =>
    eq_regionValue_of_isSplit (a := fun _ : Fin 1 => F.lower i₀) (b := fun _ => F.long) (i := 0)
      (j := 0) (by simpa using hsplit 0) hR hs
  -- the reflection carries the function
  have e1 := eulerMeasure_image (h := r) (a := fun _ : Fin 1 => range (F.lower i₀))
    (b := fun _ : Fin 1 => range F.long) (f := f) (by
      rw [himg (hlow ▸ h1), himg (hlong ▸ h2)]
      exact hconst)
  rw [himg (hlow ▸ h1), himg (hlong ▸ h2)] at e1
  have e2 : eulerMeasure (fun _ : Fin 1 => range (F.lower i₀)) (fun _ : Fin 1 => range F.long)
      (f ∘ r) = eulerMeasure (fun _ : Fin 1 => range (F.lower i₀)) (fun _ : Fin 1 => range F.long)
        fun p => (-f) p + 3 := by
    refine finsum_mem_congr rfl fun R hR => ?_
    congr 2
    obtain ⟨y, hy, rfl⟩ := hR
    have hne : (connectedComponentIn (offCurves (fun _ : Fin 1 => range (F.lower i₀))
      (fun _ : Fin 1 => range F.long)) y).Nonempty := ⟨y, mem_connectedComponentIn hy⟩
    have hp := connectedComponentIn_subset _ _ hne.some_mem
    rw [regionValue, regionValue, dif_pos hne, dif_pos hne]
    generalize hne.some = p at hp
    have hp1 : A p ≠ 1 := fun e => hp (Or.inl (mem_iUnion.2 ⟨0, (hA.eq_one_iff p).1 e⟩))
    have hp2 : A p ≠ Circle.exp F.s₀ := fun e =>
      hp (Or.inr (mem_iUnion.2 ⟨0, (h.eq_long_iff p).1 e⟩))
    have hne' : coreLevel (2 * π) (A p) ≠ F.s₀ := fun e => hp2 (by rw [← e, exp_coreLevel])
    simp only [comp_apply, hf, Pi.neg_apply, hr p hp1 hp2]
    rcases hne'.lt_or_gt with hlt | hlt
    · rw [if_neg hlt.not_gt, if_pos hlt]
      norm_num
    · rw [if_pos hlt, if_neg hlt.not_gt]
      norm_num
  have hl := F.isRadius.isSmoothEmbedding
  have e3 := eulerMeasure_add_const (isCurveFamily_single (F.lower_isSmoothEmbedding i₀))
    (isCurveFamily_single hl) (fun _ _ s t e => (hA.long_notMem t ⟨s, e⟩).elim)
    (fun _ => (TorusChart.circle_facts (F.lower_isSmoothEmbedding i₀)).2.1)
    (fun _ => (TorusChart.circle_facts hl).2.1) (f := -f) (fun R hR s hs => by
      have := hconst R hR s hs
      rw [regionValue, dif_pos ⟨s, hs⟩] at this ⊢
      rw [Pi.neg_apply, Pi.neg_apply, this]) 3
  have e4 := (e1.trans e2).trans e3
  rw [show (range ∘ fun _ : Fin 1 => F.lower i₀) = fun _ => range (F.lower i₀) from rfl,
    show (range ∘ fun _ : Fin 1 => F.long) = fun _ => range F.long from rfl, eulerMeasure_neg] at e4
  push_cast at e4
  linarith

end FurtherProofs.ContactClass

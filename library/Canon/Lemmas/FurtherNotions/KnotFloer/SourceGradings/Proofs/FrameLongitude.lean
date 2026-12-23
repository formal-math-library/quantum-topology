/-
The longitude of a marked Heegaard diagram.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.IsotopicCircles
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CoreParam
import Canon.Lemmas.FloerAnalysis.SURG.WindingLift
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.CrossedComplement
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CirclePosition

/-!
# The longitude of a marked diagram

One of the upper circles of a marked Heegaard diagram of a knot is a meridian, and a longitude takes
its place in a diagram of a surgery.  It crosses the meridian at the marked point and nowhere else,
and it misses the other upper circles.  Wound about the meridian often enough it is null-homologous
off the knot: a map to the circle that makes one turn along the meridian has degree zero on it.

The circle is a fibre of a band about the meridian, closed up in the complement of the other upper
circles.  It is wound on one side of the meridian and then moved into general position off a thin
band about it.

See more: Ozsváth and Szabó, *Holomorphic disks and knot invariants*, Section 2.3.

## Main results

* `FurtherNotions.KnotFloer.isPreconnected_compl_update`: a circle across one of a family.
* `FurtherNotions.KnotFloer.exists_wound_degree_zero`: a radius wound until a map has degree zero.
* `FurtherNotions.KnotFloer.exists_markedLongitude`: the longitude.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv AmbientIsotopy)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A circle that meets the middle of a band in a fibre crosses the core once, transversally. -/
theorem crosses_core_of_fibre {G : ℝ × ℝ → S} (hG : IsBand G) {b c : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hbG : range b = range fun s : ℝ => G (s, 0)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h : range c ∩ G '' {p | |p.2| ≤ ε} = G '' ({0} ×ˢ Icc (-ε) ε)) :
    range c ∩ range b = {G 0} ∧
      ∀ u v, c u = b v → (conj (velocity c u) * velocity b v).im ≠ 0 := by
  have hmem : ∀ p : ℝ × ℝ, |p.2| ≤ ε → G p ∈ range c → ∃ k : ℤ, p.1 = k * (2 * π) := by
    intro p hp hpc
    obtain ⟨q, ⟨hq, hq'⟩, e⟩ := h.subset ⟨hpc, p, hp, rfl⟩
    obtain ⟨-, k, hk⟩ := hG.injective p q (hp.trans_lt hε1) ((abs_le.2 hq').trans_lt hε1) e.symm
    exact ⟨k, by rw [← hk, show q.1 = 0 from hq, sub_zero]⟩
  have hbmem : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ range b → p.2 = 0 := by
    intro p hp hpb
    obtain ⟨s, hs⟩ := hbG.subset hpb
    exact ((hG.injective (s, 0) p (by simp) hp hs).1).symm
  have h0 : ∀ y, y ∈ range c → y ∈ range b → y = G 0 := by
    intro y hy hyb
    obtain ⟨s, rfl⟩ := hbG.subset hyb
    obtain ⟨k, hk⟩ := hmem (s, 0) (by simpa using hε.le) hy
    show G (s, 0) = G 0
    rw [show s = 0 + k * (2 * π) by rw [zero_add]; exact hk, hG.periodic_int]
    rfl
  refine ⟨Subset.antisymm (fun y hy => h0 y hy.1 hy.2) (singleton_subset_iff.2 ⟨?_, ?_⟩),
    fun u v huv => ?_⟩
  · exact (h.symm.subset ⟨0, ⟨rfl, by simpa using hε.le⟩, rfl⟩).1
  · exact hbG.symm.subset ⟨0, rfl⟩
  have e : c u = G 0 := h0 _ (mem_range_self u) (huv ▸ mem_range_self v)
  have hev : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → g 0 = 0 → ∀ {r : ℝ}, 0 < r →
      ∀ᶠ p in 𝓝 0, |g p| < r := fun hg h0 _ hr =>
    (hg.abs.tendsto' 0 0 (by simp [h0])).eventually (gt_mem_nhds hr)
  refine FurtherProofs.ContactClass.im_conj_velocity_ne_zero_of_lines hG hc hb (p := 0) (by simp)
    ?_ ((hev continuous_snd rfl one_pos).mono hbmem) e (huv.symm.trans e)
  filter_upwards [hev continuous_snd rfl hε, hev continuous_fst rfl one_pos] with p hp hp1 hpc
  obtain ⟨k, hk⟩ := hmem p hp.le hpc
  have hπ := Real.pi_gt_three
  rw [hk, abs_lt] at hp1
  have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith
  have h2 : (k : ℝ) < (1 : ℤ) := by push_cast; nlinarith
  have h3 := Int.cast_lt.1 h1
  have h4 := Int.cast_lt.1 h2
  rw [hk, show k = 0 by omega]
  simp

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The circles of a family with another one in the place of one of them. -/
theorem circleSet_update {d : ℕ} (b : Fin d → Circle → S) (μ : Fin d) (c : Circle → S) :
    circleSet (update b μ c) = (⋃ j ∈ {j | j ≠ μ}, range (b j)) ∪ range c := by
  refine Subset.antisymm (iUnion_subset fun j => ?_)
    (union_subset (iUnion₂_subset fun j hj => ?_) ?_)
  · rcases eq_or_ne j μ with rfl | hj
    · rw [update_self]
      exact subset_union_right
    · rw [update_of_ne hj]
      exact (subset_biUnion_of_mem (u := fun j => range (b j)) hj).trans subset_union_left
  · exact (update_of_ne (f := b) (v := c) hj ▸ subset_iUnion (fun i => range (update b μ c i)) j :)
  · exact (update_self μ c b ▸ subset_iUnion (fun i => range (update b μ c i)) μ :)

/-- **A circle across one of a family can take its place**: if the family does not separate the
surface, then neither does the new one. -/
theorem isPreconnected_compl_update [CompactSpace S] {d : ℕ} {b : Fin d → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hbc : IsPreconnected (circleSet b)ᶜ) {μ : Fin d} {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcb : ∀ j ≠ μ, Disjoint (range c) (range (b j))) {x : S} (hx : range c ∩ range (b μ) = {x})
    (htr : ∀ u v, c u = b μ v → (conj (velocity c u) * velocity (b μ) v).im ≠ 0) :
    IsPreconnected (circleSet (update b μ c))ᶜ := by
  have hcl : ∀ {f : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f →
      IsClosed (range f) := fun hf => (isCompact_range hf.isEmbedding.continuous).isClosed
  set A : Set S := ⋃ j ∈ {j | j ≠ μ}, range (b j)
  have hset : circleSet b = A ∪ range (b μ) := by
    conv_lhs => rw [← update_eq_self μ b]
    exact circleSet_update b μ (b μ)
  have h := FurtherProofs.ContactClass.isPreconnected_compl_union_crossing (hb μ) hc
    (by rw [inter_comm, hx, ncard_singleton]) (fun u v e h0 => htr v u e.symm (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith)) ((toFinite {j | j ≠ μ}).isClosed_biUnion fun j _ => hcl (hb j))
    (disjoint_iUnion₂_right.2 fun j hj => hbd (Ne.symm hj)) (disjoint_iUnion₂_right.2 hcb)
    (hset ▸ hbc)
  rw [circleSet_update]
  refine h.subset_closure (compl_subset_compl.2 (union_subset_union_right A subset_union_right)) ?_
  have hd : Dense (A ∪ (range (b μ) ∪ range c))ᶜ := by
    rw [← union_assoc, ← hset, compl_union]
    refine (dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding hb hbd)
      ).inter_of_isOpen_right ?_ (hcl hc).isOpen_compl
    exact iUnion_const (ι := Fin 1) (range c) ▸ dense_compl_iUnion_range
      (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
        fun i j h => absurd (Subsingleton.elim i j) h)
  rw [hd.closure_eq]
  exact subset_univ _

/-- **A circle along a fibre.**  Through each point of a circle of a family that does not separate
the surface passes a circle off the others which in a band about the first is one fibre. -/
theorem exists_fibre_circle [CompactSpace S] {d : ℕ} {b : Fin d → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hbc : IsPreconnected (circleSet b)ᶜ) (μ : Fin d) (s₁ : ℝ) :
    ∃ (G : ℝ × ℝ → S) (c : Circle → S), IsBand G ∧
      (∀ s, G (s, 0) = b μ (Circle.exp (s + s₁))) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → ∀ j ≠ μ, G p ∉ range (b j)) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ (∀ j ≠ μ, Disjoint (range c) (range (b j))) ∧
      range c ∩ G '' {p | |p.2| ≤ 1 / 2} = G '' ({0} ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
  have hcl : ∀ j, IsClosed (range (b j)) := fun j =>
    (isCompact_range (hb j).isEmbedding.continuous).isClosed
  set A : Set S := ⋃ j ∈ {j | j ≠ μ}, range (b j)
  have hA : IsClosed A := (toFinite {j | j ≠ μ}).isClosed_biUnion fun j _ => hcl j
  obtain ⟨hγ, hγper, hγd, hγi⟩ := (hb μ).comp_circleExp (by simp)
  obtain ⟨G₀, hG₀, hG₀0, hG₀A, -⟩ := Isotopy.exists_isBand (n := Unit)
    (γ := fun _ => b μ ∘ Circle.exp) (fun _ => hγ) (fun _ => hγper)
    (fun _ s h => hγd s (ContinuousLinearMap.ext_ring h)) (fun _ => hγi)
    (fun i j h => absurd (Subsingleton.elim i j) h) hA
    (fun _ => by
      rw [Circle.exp_surjective.range_comp]
      exact disjoint_iUnion₂_right.2 fun j hj => hbd (Ne.symm hj))
  have hG := INV.isBand_shift (hG₀ ()) s₁
  have hG' := INV.isBand_shift (hG₀ ()) (s₁ - π / 2)
  have hcore : (range fun s : ℝ => G₀ () (s + (s₁ - π / 2), 0)) = range (b μ) := by
    rw [← Circle.exp_surjective.range_comp (b μ),
      ← (Equiv.addRight (s₁ - π / 2)).surjective.range_comp (b μ ∘ Circle.exp)]
    exact congrArg range (funext fun s => hG₀0 () _)
  obtain ⟨c, hc, hcA, hcG⟩ := FloerTheory.AbsoluteGrading.exists_circle_through_band hG'
    hA.isOpen_compl (fun p hp => hG₀A () _ hp) (by
      rw [hcore]
      convert hbc using 1
      have := circleSet_update b μ (b μ)
      rw [update_eq_self] at this
      rw [this, compl_union]
      rfl)
  refine ⟨_, c, hG, fun s => hG₀0 () _, fun p hp j hj h =>
      hG₀A () (p.1 + s₁, p.2) hp (mem_biUnion hj h), hc,
    fun j hj => disjoint_left.2 fun y hy h => hcA hy (mem_biUnion hj h), ?_⟩
  have e : ∀ {r : Set (ℝ × ℝ)}, (fun p : ℝ × ℝ => G₀ () (p.1 + s₁, p.2)) '' r =
      (fun p : ℝ × ℝ => G₀ () (p.1 + (s₁ - π / 2), p.2)) '' ((fun p => (p.1 + π / 2, p.2)) '' r) :=
    fun {r} => by
      rw [image_image]
      exact image_congr fun p _ => by simp only; congr 2; ring
  rw [e, e]
  convert hcG using 3
  · ext p
    simp only [mem_image, Prod.exists]
    exact ⟨fun ⟨x, y, h, h'⟩ => h' ▸ h, fun h => ⟨p.1 - π / 2, p.2, h, by simp⟩⟩
  · ext p
    simp only [mem_image, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨by simpa using hx, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨p.1 - π / 2, p.2, ⟨by simpa [sub_eq_zero] using hx, hy⟩, by simp⟩

/-- **A parameter along a fibre.**  A circle of an attaching family which in a band is one fibre has
a parameter in which it is a radius of the half band. -/
theorem exists_isBandRadius [CompactSpace S] {d : ℕ} {g : Fin d → Circle → S} {z : S}
    (hg : IsAttachingFamily g z) {j : Fin d} {H : ℝ × ℝ → S} (hH : IsBand H)
    (h : ∀ p : ℝ × ℝ, |p.2| < 1 → (H p ∈ range (g j) ↔ ∃ m : ℤ, p.1 = m * (2 * π))) :
    ∃ c : Circle → S, range c = range (g j) ∧ IsBandRadius (fun p => H (p.1, 1 / 2 * p.2)) c 0 := by
  obtain ⟨γ, hγ, hγp, hγi, hγr, hγ1, hγv⟩ := FloerTheory.TorsionNonvanishing.exists_coreParam hg
    (j := j) hH (fun t ht => (h (0, t) ht).2 ⟨0, by simp⟩) (T := fun t => 1 / 2 * t)
    (by fun_prop) (fun t => by simp) fun t ht => by
      rw [abs_mul]
      norm_num
      linarith
  have hexp := Manifold.circleDescent_exp hγp
  have hr : range (Manifold.circleDescent γ) = range (g j) := by
    rw [← hγr, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext hexp)
  refine ⟨Manifold.circleDescent γ, hr, Manifold.isSmoothEmbedding_circleDescent (by simp) hγ hγp
    (fun s h0 => ?_) hγi, fun θ hθ => (hexp θ).trans (hγ1 θ hθ.le), fun u p hp e => ?_⟩
  · obtain ⟨u, r, hr, -, e⟩ := hγv s
    refine smul_ne_zero hr (FloerTheory.AbsoluteGrading.velocity_ne_zero_of_isSmoothEmbedding
      (hg.1 j) u) (e.symm.trans ?_)
    rw [curveVelocity, h0]
    rfl
  · obtain ⟨m, hm⟩ := (h (p.1, 1 / 2 * p.2) (abs_mul_lt (by norm_num) (by norm_num) hp)).1
      (e ▸ hr ▸ mem_range_self u)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    refine ⟨p.2, hp, ?_⟩
    have e' : γ s = γ p.2 := by
      rw [hγ1 _ hp.le, ← hexp, e]
      simp only at hm ⊢
      rw [hm, ← hH.periodic_int m 0, zero_add]
    obtain ⟨l, hl⟩ := hγi _ _ e'
    exact Circle.exp_eq_exp.2 ⟨l, by linarith⟩

/-- **A radius wound until a map has degree zero.**  A map to the circle that makes one turn along
the core of a band has degree zero on a circle that differs from a given radius only in the band. -/
theorem exists_wound_degree_zero {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S}
    {s₀ : ℝ} (hc : IsBandRadius G c s₀) (f : C(S, Circle)) {M : ℝ × ℝ → ℝ} (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = f (G p)) (hM2 : ∀ s t, M (s + 2 * π, t) = M (s, t) + 2 * π) :
    ∃ c' : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' ∧
      (∀ y, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ y) → (y ∈ range c' ↔ y ∈ range c)) ∧
      ∃ H, IsCircleLift f c' H ∧ Periodic H (2 * π) := by
  have hcc := hc.isSmoothEmbedding.isEmbedding.continuous
  -- a positive degree is wound off
  have key : ∀ {G : ℝ × ℝ → S} {s₀ : ℝ} (_ : IsBand G) (_ : IsBandRadius G c s₀) (f : C(S, Circle))
      {M : ℝ × ℝ → ℝ} (_ : Continuous M) (_ : ∀ p, Circle.exp (M p) = f (G p))
      (_ : ∀ s t, M (s + 2 * π, t) = M (s, t) + 2 * π) {H₀ : ℝ → ℝ} (_ : IsCircleLift f c H₀)
      (n : ℕ) (_ : ∀ θ, H₀ (θ + 2 * π) = H₀ θ + ((n : ℤ) + 1 : ℤ) * (2 * π)),
      ∃ c' : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' ∧
        (∀ y, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ y) → (y ∈ range c' ↔ y ∈ range c)) ∧
        ∃ H, IsCircleLift f c' H ∧ Periodic H (2 * π) := by
    intro G s₀ hG hc f M hM hMG hM2 H₀ hH₀ n hn
    have h : IsMiddle (1 / 2 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
    have hemb := hc.isSmoothEmbedding_windingCurve hG n 0 h (by norm_num)
    have hfix : ∀ y, (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ y) →
        bandShift G (windingShift (1 / 2) (1 / 4) n 0) y = y := fun y hy =>
      bandShift_of_notMem _ hy
    obtain ⟨H, hH⟩ := exists_isCircleLift f hemb.isEmbedding.continuous
    -- the lift that agrees with the old one before the band
    have h0 : windingCurve G c (1 / 2) (1 / 4) n 0 (Circle.exp (-(1 / 2))) =
        c (Circle.exp (-(1 / 2))) := by
      refine hc.windingCurve_eq hG n 0 h (by norm_num) fun θ hθ e => ?_
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have hπ := Real.pi_gt_three
      rw [abs_lt] at hθ
      have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; nlinarith
      have h2 : (m : ℝ) < (0 : ℤ) := by push_cast; nlinarith
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (((hH.2 _).trans (congrArg f h0)).trans (hH₀.2 _).symm)
    have hH' : IsCircleLift f (windingCurve G c (1 / 2) (1 / 4) n 0)
        fun θ => H θ - m * (2 * π) :=
      ⟨hH.1.sub continuous_const, fun θ => by
        rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hH.2]⟩
    obtain ⟨-, -, hd⟩ := hc.exists_windingLift hG n 0 h (by norm_num) hM hMG hM2 hH₀ hH'
      (by rw [hm]; ring)
    refine ⟨_, hemb, fun y hy => ?_, _, hH', fun θ => ?_⟩
    · have hinj := (hG.shiftDiffeomorph (h.isShift (by norm_num : (1 / 2 : ℝ) < 1) n 0)).injective
      refine exists_congr fun u => ⟨fun e => hinj (e.trans (hfix y hy).symm), fun e => ?_⟩
      rw [windingCurve, comp_apply, e, hfix y hy]
    · rw [hd _ hn θ]
      push_cast
      ring
  obtain ⟨H₀, hH₀⟩ := exists_isCircleLift f hcc
  obtain ⟨n, hn⟩ := hH₀.exists_degree
  rcases lt_trichotomy n 0 with h | rfl | h
  · -- the inverse map on the band run backwards
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have hc' : IsBandRadius (fun p => G (-p.1, p.2)) c (-s₀) :=
      ⟨hc.isSmoothEmbedding, fun θ hθ => by simpa using hc.apply_exp θ hθ,
        fun u p hp e => hc.eq_exp u (-p.1, p.2) hp e⟩
    obtain ⟨c', h1, h2, H, hH, hper⟩ := key (isBand_flip hG).1 hc' f⁻¹
      (M := fun p => -M (-p.1, p.2)) (hM.comp (by fun_prop)).neg
      (fun p => by rw [Circle.exp_neg, hMG, ContinuousMap.inv_apply])
      (fun s t => by
        have := hM2 (-(s + 2 * π)) t
        rw [show -(s + 2 * π) + 2 * π = -s by ring] at this
        simp only
        linarith)
      (H₀ := fun θ => -H₀ θ) ⟨hH₀.1.neg, fun θ => by
        rw [Circle.exp_neg, hH₀.2, ContinuousMap.inv_apply]⟩ k
      (fun θ => by
        rw [hn]
        push_cast
        ring)
    exact ⟨c', h1, fun y hy => h2 y fun p hp => hy (-p.1, p.2) hp, fun θ => -H θ,
      ⟨hH.1.neg, fun θ => by rw [Circle.exp_neg, hH.2, ContinuousMap.inv_apply, inv_inv]⟩,
      fun θ => congrArg Neg.neg (hper θ)⟩
  · exact ⟨c, hc.isSmoothEmbedding, fun _ _ => Iff.rfl, H₀, hH₀, fun θ => by simpa using hn θ⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    exact key hG hc f hM hMG hM2 hH₀ k hn

/-- **The longitude of a marked diagram.**  Let the circles `b` not separate the surface, and let a
map to the circle make one turn along `b μ`.  Then through each point of `b μ` off the circles `a`
passes a circle, transverse to `b μ` and to the circles `a`, that meets `b μ` nowhere else and
misses the other circles `b`.  With them it does not separate the surface, and the map has degree
zero on it. -/
theorem exists_markedLongitude [CompactSpace S] {d e : ℕ} {a : Fin e → Circle → S}
    {b : Fin d → Circle → S} (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hbc : IsPreconnected (circleSet b)ᶜ) {μ : Fin d} {m : Circle} (hm : b μ m ∉ circleSet a)
    {f : C(S, Circle)} {L : ℝ → ℝ} (hL : IsCircleLift f (b μ) L)
    (hL2 : ∀ s, L (s + 2 * π) = L s + 2 * π) :
    ∃ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      (∀ j ≠ μ, Disjoint (range c) (range (b j))) ∧ range c ∩ range (b μ) = {b μ m} ∧
      (∀ u v, c u = b μ v → (conj (velocity c u) * velocity (b μ) v).im ≠ 0) ∧
      (∀ i s t, a i s = c t → (conj (velocity (a i) s) * velocity c t).im ≠ 0) ∧
      IsPreconnected (circleSet (update b μ c))ᶜ ∧
      ∀ H, IsCircleLift f c H → Periodic H (2 * π) := by
  obtain ⟨s₁, rfl⟩ := Circle.exp_surjective m
  obtain ⟨G, c₀, hG, hG0, hGb, hc₀, hc₀b, hfib⟩ := exists_fibre_circle hb hbd hbc μ s₁
  have hcore : range (b μ) = range fun s : ℝ => G (s, 0) := by
    rw [← Circle.exp_surjective.range_comp (b μ),
      ← (Equiv.addRight s₁).surjective.range_comp (b μ ∘ Circle.exp)]
    exact congrArg range (funext fun s => (hG0 s).symm)
  have h00 : G 0 = b μ (Circle.exp s₁) := (hG0 0).trans (by rw [zero_add])
  obtain ⟨hx, htr⟩ := crosses_core_of_fibre hG (hb μ) hc₀ hcore (by norm_num) (by norm_num) hfib
  have hpre := isPreconnected_compl_update hb hbd hbc hc₀ hc₀b hx htr
  have hfibm : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (G p ∈ range c₀ ↔ ∃ k : ℤ, p.1 = k * (2 * π)) := by
    intro p hp
    constructor
    · intro h
      obtain ⟨q, ⟨hq, hq'⟩, e⟩ := hfib.subset ⟨h, p, hp, rfl⟩
      obtain ⟨-, k, hk⟩ := hG.injective p q (hp.trans_lt (by norm_num))
        ((abs_le.2 hq').trans_lt (by norm_num)) e.symm
      exact ⟨k, by rw [← hk, show q.1 = 0 from hq, sub_zero]⟩
    · rintro ⟨k, hk⟩
      refine (hfib.symm.subset ⟨(0, p.2), ⟨rfl, abs_le.1 hp⟩, ?_⟩).1
      rw [← hG.periodic_int k 0 p.2, zero_add, ← hk]
  -- a parameter of the circle, and the winding above the core
  have hz : G (π, 1 / 4) ∉ circleSet (update b μ c₀) := by
    rw [circleSet_update]
    rintro (h | h)
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact hGb (π, 1 / 4) (by norm_num [abs_of_pos]) j hj h
    · obtain ⟨k, hk⟩ := (hfibm (π, 1 / 4) (by norm_num [abs_of_pos])).1 h
      have : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by
        push_cast
        have := Real.pi_pos
        simp only at hk
        field_simp at hk
        linarith
      have : (1 : ℤ) = 2 * k := by exact_mod_cast this
      omega
  have hg : IsAttachingFamily (update b μ c₀) (G (π, 1 / 4)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_, hpre, hz⟩
    · rcases eq_or_ne i μ with rfl | hi
      · rwa [update_self]
      · rw [update_of_ne hi]
        exact hb i
    · simp only [onFun, comp_apply]
      rcases eq_or_ne i μ with rfl | hi
      · rw [update_self, update_of_ne hij.symm]
        exact hc₀b j hij.symm
      rcases eq_or_ne j μ with rfl | hj
      · rw [update_self, update_of_ne hi]
        exact (hc₀b i hi).symm
      · rw [update_of_ne hi, update_of_ne hj]
        exact hbd hij
  have hcurve : update b μ c₀ μ = c₀ := update_self μ c₀ b
  have hT : ∀ t : ℝ, |t| < 1 → |1 / 4 + 1 / 8 * t| ≤ 1 / 2 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hH : IsBand fun p : ℝ × ℝ => G (p.1, 1 / 4 + 1 / 8 * p.2) :=
    (FloerTheory.TorsionNonvanishing.isBand_stripReparam hG (σ := Prod.fst)
      (T := fun t => 1 / 4 + 1 / 8 * t) contDiff_fst (by fun_prop) (fun t => by simp)
      (fun t ht => (hT t ht).trans_lt (by norm_num)) (fun _ _ => rfl) fun p _ => by simp).1
  obtain ⟨c₁, hc₁, hr₁⟩ := exists_isBandRadius hg (j := μ) hH fun p hp => by
    rw [hcurve]
    exact hfibm _ (hT p.2 hp)
  rw [hcurve] at hc₁
  obtain ⟨M, hM, hMG, -, hM2⟩ := exists_bandLift f hG.contMDiff.continuous hG.periodic
    (L := fun s => L (s + s₁)) (hL.1.comp (by fun_prop)) (fun s => by rw [hL.2, hG0]) (n := 1)
    fun s => by rw [add_right_comm, hL2]; simp
  have hH' := isBand_scale hH (c := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, hiff, H₂, hH₂, hper₂⟩ := exists_wound_degree_zero hH' hr₁ f
    (M := fun p => M (p.1, 1 / 4 + 1 / 8 * (1 / 2 * p.2))) (hM.comp (by fun_prop))
    (fun p => hMG _) fun s t => by simp [hM2]
  -- a thin middle of the band in which the fibre misses the circles `a`
  have hac : IsClosed (circleSet a) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (ha i).isEmbedding.continuous).isClosed
  obtain ⟨ε, hε, hε8, hεa⟩ : ∃ ε > 0, ε ≤ 1 / 8 ∧ ∀ t : ℝ, |t| ≤ ε → G (0, t) ∉ circleSet a := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, G (0, t) ∉ circleSet a :=
      (hG.contMDiff.continuous.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))
        ).continuousAt.eventually (hac.isOpen_compl.mem_nhds (h00.symm ▸ hm :))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (r / 2) (1 / 8), by positivity, min_le_right _ _, fun t ht => h ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [min_le_left (r / 2) (1 / 8)]
  -- what the winding keeps
  have hoff : ∀ p : ℝ × ℝ, |p.2| ≤ ε → (G p ∈ range c₂ ↔ G p ∈ range c₀) := fun p hp => by
    refine (hiff _ fun q hq e => ?_).trans (by rw [hc₁])
    have h1 := (hG.injective _ p ((hT _ (abs_mul_lt (c := 1 / 2) (by norm_num) (by norm_num)
      hq)).trans_lt (by norm_num)) (by linarith) e).1
    obtain ⟨h2, -⟩ := abs_lt.1 hq
    simp only at h1
    linarith [(abs_le.1 hp).2]
  have hc₂b : ∀ j ≠ μ, Disjoint (range c₂) (range (b j)) := fun j hj =>
    disjoint_left.2 fun y hy h => disjoint_left.1 (hc₀b j hj) (hc₁ ▸ (hiff y fun q hq e =>
      hGb _ ((hT _ (abs_mul_lt (c := 1 / 2) (by norm_num) (by norm_num) hq)).trans_lt
        (by norm_num)) j hj (e ▸ h)).1 hy) h
  -- general position
  set K : Set S := (⋃ j ∈ {j | j ≠ μ}, range (b j)) ∪ G '' (univ ×ˢ Icc (-ε) ε)
  have hK : IsClosed K := ((toFinite {j | j ≠ μ}).isClosed_biUnion fun j _ =>
    (isCompact_range (hb j).isEmbedding.continuous).isClosed).union hG.isClosed_image_middle
  obtain ⟨N, -, hNK, Φ, hΦ⟩ := Sutured.exists_transversalIsotopy_off (B := fun _ : Fin 1 => c₂) ha
    (fun _ => hc₂) (fun i j h => absurd (Subsingleton.elim i j) h) hK fun i _ s t e h => by
      refine absurd h ?_
      rintro (h | ⟨p, ⟨-, hp⟩, hpe⟩)
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hc₂b j hj) (mem_range_self t) (e ▸ h)
      · have hp' := abs_le.2 hp
        obtain ⟨k, hk⟩ := (hfibm p (by linarith)).1 ((hoff p hp').1 (hpe ▸ e ▸ mem_range_self t))
        refine hεa p.2 hp' (mem_iUnion.2 ⟨i, s, ?_⟩)
        rw [← hpe, ← hG.periodic_int k 0 p.2, zero_add, ← hk]
  have hfix : ∀ y ∈ K, Φ.map 1 y = y := fun y hy =>
    Φ.map_eq_self 1 y fun h => disjoint_left.1 hNK h hy
  have hmem : ∀ y ∈ K, (y ∈ range (Φ.map 1 ∘ c₂) ↔ y ∈ range c₂) := fun y hy =>
    exists_congr fun u => ⟨fun h => (Φ.map 1).injective (h.trans (hfix y hy).symm), fun h => by
      rw [comp_apply, h, hfix y hy]⟩
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hc := hc₂.diffeomorph_comp (Φ.map 1)
  have hcb : ∀ j ≠ μ, Disjoint (range (Φ.map 1 ∘ c₂)) (range (b j)) := fun j hj =>
    disjoint_left.2 fun y hy h => disjoint_left.1 (hc₂b j hj)
      ((hmem y (Or.inl (mem_biUnion hj h))).1 hy) h
  obtain ⟨hx', htr'⟩ := crosses_core_of_fibre hG (hb μ) hc hcore hε (by linarith) (by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hy, p, hp, rfl⟩
      obtain ⟨k, hk⟩ := (hfibm p (by linarith [show |p.2| ≤ ε from hp])).1
        ((hoff p hp).1 ((hmem _ (Or.inr ⟨p, ⟨trivial, abs_le.1 hp⟩, rfl⟩)).1 hy))
      refine ⟨(0, p.2), ⟨rfl, abs_le.1 hp⟩, ?_⟩
      rw [← hG.periodic_int k 0 p.2, zero_add, ← hk]
    · rintro _ ⟨p, ⟨hp0, hp⟩, rfl⟩
      have hp' := abs_le.2 hp
      exact ⟨(hmem _ (Or.inr ⟨p, ⟨trivial, hp⟩, rfl⟩)).2 ((hoff p hp').2
        ((hfibm p (by linarith)).2 ⟨0, by simpa using hp0⟩)), p, hp', rfl⟩)
  refine ⟨_, hc, hcb, h00 ▸ hx', htr', fun i s t => hΦ i 0 s t,
    isPreconnected_compl_update hb hbd hbc hc hcb hx' htr', fun H hH => ?_⟩
  -- the degree is constant under the isotopy
  obtain ⟨M', hM', hMG', -, hM2'⟩ := exists_bandLift f
    (G := fun p : ℝ × ℝ => Φ.map p.2 (c₂ (Circle.exp p.1)))
    (Φ.contMDiff_map.continuous.comp (continuous_snd.prodMk
      (hc₂.isEmbedding.continuous.comp (Circle.exp.continuous.comp continuous_fst))))
    (fun s t => by simp only [Circle.periodic_exp s]) hH₂.1
    (fun s => by rw [hH₂.2, Φ.map_zero]) (n := 0) fun s => by simpa using hper₂ s
  have hlift : IsCircleLift f (Φ.map 1 ∘ c₂) fun s => M' (s, 1) :=
    ⟨hM'.comp (by fun_prop), fun θ => hMG' (θ, 1)⟩
  intro s
  have h1 := hH.sub_eq_sub hlift s (s + 2 * π)
  have h2 := hM2' s 1
  simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
  linarith

end FurtherNotions.KnotFloer

end

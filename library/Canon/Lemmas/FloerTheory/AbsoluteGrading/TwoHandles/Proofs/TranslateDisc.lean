/-
The region between two arcs is a disc.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.BandSwap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateRegions
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.Theta

/-!
# The region between two arcs is a disc

A region that lies on one side of a circle of a system, away from the other circles, can be pushed
off all of them, and so into the plane with finitely many points left out.  There it is the inside
of the Jordan curve of its two arcs, so its closure is a closed disc.

## Main results

* `FloerTheory.AbsoluteGrading.exists_pushOff`: the push.
* `FloerTheory.AbsoluteGrading.exists_disc_of_isLensRegion`: the disc.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {G : ℝ × ℝ → S}

omit [CompactSpace S] in
/-- A set on one side of the core of a band is carried off the core by a homeomorphism that moves
only points of the band. -/
theorem exists_pushOff (hG : IsBand G) {R : Set S} {g h : S → ℝ}
    (hh : ∀ p : ℝ × ℝ, |p.2| < 1 → h (G p) = p.2) (hg : g = h ∨ g = -h)
    (hside : ∀ x ∈ range fun s => G (s, 0), ∀ᶠ y in 𝓝 x, y ∈ R → 0 < g y) :
    ∃ φ : S ≃ₜ S, (∀ x ∉ G '' {p | |p.2| < 1}, φ x = x) ∧
      Disjoint (φ '' closure R) (range fun s => G (s, 0)) := by
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y, g y = σ * h y := by
    rcases hg with rfl | rfl
    exacts [⟨1, Or.inl rfl, fun y => (one_mul _).symm⟩, ⟨-1, Or.inr rfl, fun y => by simp⟩]
  have hloc : ∀ s : ℝ, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), σ * p.2 < 0 → G p ∉ closure R := fun s => by
    obtain ⟨N, hNsub, hNo, hN⟩ := mem_nhds_iff.1 (hside _ ⟨s, rfl⟩)
    filter_upwards [hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (hNo.mem_nhds hN),
      isOpen_strip.mem_nhds (show |((s, 0) : ℝ × ℝ).2| < 1 by simp)] with p hp hp1 hpn hc
    have hopen : IsOpen ((G '' {q | |q.2| < 1 ∧ σ * q.2 < 0}) ∩ N) :=
      (isOpen_image_band hG
        (isOpen_strip.inter (isOpen_lt (continuous_const.mul continuous_snd) continuous_const))
        fun q hq => hq.1).inter hNo
    obtain ⟨y, ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, hyN⟩, hyR⟩ :=
      mem_closure_iff_nhds.1 hc _ (hopen.mem_nhds ⟨⟨p, ⟨hp1, hpn⟩, rfl⟩, hp⟩)
    have := hNsub hyN hyR
    rw [hgσ, hh q hq1] at this
    exact hq2.not_ge this.le
  obtain ⟨ε, hε, hε4, hfree⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ∀ s, G (s, -σ * ε) ∉ closure R := by
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (2 * π), σ * t < 0 → G (s, t) ∉ closure R :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
        ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), s)).eventually (hloc s)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h2
    have hε : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
    refine ⟨_, hε, min_le_right _ _, fun s => ?_⟩
    obtain ⟨t, ht, e⟩ := (show Periodic (fun s => G (s, -σ * min (r / 2) (1 / 4))) (2 * π) from
      fun s => hG.periodic _ _).exists_mem_Ico₀ Real.two_pi_pos s
    rw [show G (s, -σ * min (r / 2) (1 / 4)) = G (t, -σ * min (r / 2) (1 / 4)) from e]
    refine hball ?_ t (Ico_subset_Icc_self ht) ?_
    · rw [Real.dist_eq, sub_zero, abs_mul, abs_neg, abs_of_pos hε]
      rcases hσ with rfl | rfl <;> simp only [abs_one, abs_neg, one_mul] <;>
        linarith [min_le_left (r / 2) (1 / 4 : ℝ)]
    · rcases hσ with rfl | rfl <;> linarith
  obtain ⟨e, -, hfix, hmove⟩ := exists_addHeight hG (u := fun _ => σ * ε) contDiff_const
    fun _ => rfl
  refine ⟨e.toHomeomorph, fun x hx => hfix x fun p hp he => hx ⟨p, hp, he⟩, ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
  have he : e (G (s, -σ * ε)) = G (s, 0) := by
    rw [hmove s (-σ * ε) ?_ ?_]
    · congr 2
      exact add_eq_zero_iff_eq_neg.2 (neg_mul _ _)
    · rw [abs_mul, abs_neg, abs_of_pos hε]
      rcases hσ with rfl | rfl <;> simpa using hε4
    · simp
  exact hfree s (e.injective (he.trans hs) ▸ hy)

/-- **The closed region between two arcs is a closed disc.** -/
theorem exists_disc_of_isLensRegion {d : ℕ} (hS : Surface.IsOfType S d 0 0)
    {b : Fin d → Circle → S} (hb : MOV.IsSystem ∅ b) (i : Fin d) (hG : IsBand G)
    (hcore : (range fun s => G (s, 0)) = range (b i)) {W R : Set S}
    (hGW : Disjoint (G '' {p | |p.2| < 1}) W) (hbW : ∀ j, j ≠ i → range (b j) ⊆ W)
    {g hg' h : S → ℝ} (hh : ∀ p : ℝ × ℝ, |p.2| < 1 → hg' (G p) = p.2) (hg : g = hg' ∨ g = -hg')
    (hsB : IsSided (range fun s => G (s, 0)) g) {δ : ℝ → S} (hsC : IsSided (range δ) h)
    (hδ : Continuous δ) (hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hR : IsLensRegion R W (fun s => G (s, 0)) δ g h) :
    ∃ k : ℂ → S, ContinuousOn k (closedBall 0 1) ∧ InjOn k (closedBall 0 1) ∧
      k '' closedBall 0 1 = closure R := by
  set γ : ℝ → S := fun s => G (s, 0)
  have hγ : Continuous γ := hG.contMDiff.continuous.comp (by fun_prop)
  have hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t he =>
    (hG.injective _ _ (by simp) (by simp) he).2
  obtain ⟨a, a', haa, ha', hends, hcla, hIa⟩ := hR.exists_arc_left
  obtain ⟨c, c', hcc, hc', hendc, hclc, hIc⟩ := hR.exists_arc_right
  -- the push and the plane
  obtain ⟨φ, hfix, hoff⟩ := exists_pushOff hG hh hg hR.eventually_pos_left
  have hoff' : φ '' closure R ⊆ (⋃ j, range (b j))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hm
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    rcases eq_or_ne j i with rfl | hne
    · exact disjoint_left.1 hoff ⟨x, hx, rfl⟩ (hcore.symm ▸ hj)
    · have hW := hbW j hne hj
      have hx' : φ x = x := φ.injective (hfix _ fun hm => disjoint_left.1 hGW hm hW)
      exact disjoint_left.1 hR.disjoint_closure hx (hx' ▸ hW)
  have : NeZero d := ⟨fun h => (h ▸ i).elim0⟩
  obtain ⟨_, -, -, hmodel⟩ := MOV.exists_planeModel hS hb
  obtain ⟨E⟩ : Nonempty (Fin d × Bool ≃ Option (Fin (2 * d - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; have := NeZero.pos d; omega)⟩
  obtain ⟨f, F, -, hfc, hFc, hinv, -, hFm, -⟩ := hmodel E
  set π₁ : S → ℂ := fun x => F (φ x)
  have hπc : ContinuousOn π₁ (closure R) :=
    hFc.continuousOn.comp φ.continuous.continuousOn (mapsTo_iff_image_subset.2 hoff')
  have hπi : InjOn π₁ (closure R) := fun x hx y hy he =>
    φ.injective (hinv.2.injOn (hoff' ⟨x, hx, rfl⟩) (hoff' ⟨y, hy, rfl⟩) he)
  set π₂ : ℂ → S := fun z => φ.symm (f z)
  have hleft : ∀ x ∈ closure R, π₂ (π₁ x) = x := fun x hx => by
    simp only [π₁, π₂, hinv.2 (hoff' ⟨x, hx, rfl⟩), φ.symm_apply_apply]
  set K := π₁ '' closure R
  have hKc : IsCompact K := isClosed_closure.isCompact.image_of_continuousOn hπc
  set U := π₁ '' R
  have hUo : IsOpen U := by
    have hOb : IsOpen (φ '' R) := φ.isOpenMap R hR.isOpen
    have e : U = (range fun l : Fin (2 * d - 1) => ((l : ℕ) : ℂ))ᶜ ∩ f ⁻¹' (φ '' R) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hm := hoff' ⟨x, subset_closure hx, rfl⟩
        exact ⟨hFm hm, x, hx, (hinv.2 hm).symm⟩
      · rintro ⟨hz, x, hx, he⟩
        exact ⟨x, hx, by simp only [π₁, he, hinv.1 hz]⟩
    rw [e]
    exact hfc.continuousOn.isOpen_inter_preimage (finite_range _).isClosed.isOpen_compl hOb
  have hUK : closure U = K := Subset.antisymm
    (closure_minimal (image_mono subset_closure) hKc.isClosed) hπc.image_closure
  -- the arcs
  have hside : ∀ {B : Set S} {k : S → ℝ} {x : S}, IsSided B k → x ∈ B →
      (∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < k y) → x ∈ closure R := fun {B k x} hB hx hev => by
    obtain ⟨N, -, -, -, -, -, hc, -⟩ := hB ∅ isClosed_empty x hx (notMem_empty x)
    refine mem_closure_iff_nhds.2 fun M hM => ?_
    obtain ⟨y, ⟨hyM, hy⟩, -, hyk⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem hM hev)
    exact ⟨y, hyM, hy.2 hyk⟩
  have harc : ∀ {B : Set S} {k : S → ℝ} {η : ℝ → S} {u u' : ℝ}, Continuous η → u < u' →
      IsSided B k → (∀ s, η s ∈ B) → (∀ s ∈ Ioo u u', ∀ᶠ y in 𝓝 (η s), y ∈ R ↔ 0 < k y) →
      ∀ s ∈ Icc u u', η s ∈ closure R := fun {B k η u u'} hη hu hB hm hev s hs => by
    rw [← closure_Ioo hu.ne] at hs
    have hsub : η '' Ioo u u' ⊆ closure R := by
      rintro _ ⟨t, ht, rfl⟩
      exact hside hB (hm t) (hev t ht)
    exact closure_minimal hsub isClosed_closure (image_closure_subset_closure_image hη ⟨s, hs, rfl⟩)
  have hga := harc hγ haa hsB mem_range_self fun s hs => (hIa s hs).2
  have hdc := harc hδ hcc hsC mem_range_self fun s hs => (hIc s hs).2
  obtain ⟨u, u', huu, hu0, hu1⟩ : ∃ u u' : ℝ, (u = c ∧ u' = c' ∨ u = c' ∧ u' = c) ∧
      δ u = γ a ∧ δ u' = γ a' := by
    have h1 : γ a ≠ γ a' := fun e => by
      obtain ⟨n, hn⟩ := hγi _ _ e
      have : -1 < n ∧ n < 0 := ⟨Int.cast_lt.1 (lt_of_mul_lt_mul_right (a := 2 * π)
        (by push_cast; linarith) Real.two_pi_pos.le), Int.cast_lt.1 (lt_of_mul_lt_mul_right
        (a := 2 * π) (by push_cast; linarith) Real.two_pi_pos.le)⟩
      omega
    have he : ({γ a, γ a'} : Set S) = {δ c, δ c'} := by rw [← hends, ← hendc, inter_comm]
    rcases pair_eq_pair_iff.1 he with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact ⟨c, c', Or.inl ⟨rfl, rfl⟩, e.symm, e'.symm⟩
    · exact ⟨c', c, Or.inr ⟨rfl, rfl⟩, e.symm, e'.symm⟩
  set l : ℝ → ℝ → ℝ → ℝ := fun p p' t => p + t * (p' - p)
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, l a a' t ∈ Icc a a' ∧ l u u' t ∈ Icc c c' := by
    intro t ht
    rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [l] <;> nlinarith [ht.1, ht.2]
  have hsurj : ∀ {p p' x : ℝ}, p ≠ p' → (x ∈ Icc p p' ∨ x ∈ Icc p' p) →
      ∃ t ∈ Icc (0 : ℝ) 1, l p p' t = x := fun {p p' x} hpp hx => by
    have h' : x ∈ segment ℝ p p' := by
      rw [segment_eq_uIcc]
      exact hx.elim (fun h => Icc_subset_uIcc h) fun h => Icc_subset_uIcc' h
    rw [segment_eq_image'] at h'
    obtain ⟨t, ht, e⟩ := h'
    exact ⟨t, ht, by simpa [l] using e⟩
  set A : ℝ → ℂ := fun t => π₁ (δ (l u u' t))
  set B : ℝ → ℂ := fun t => π₁ (γ (l a a' t))
  have hAc : ContinuousOn A (Icc 0 1) := hπc.comp (hδ.comp (by fun_prop)).continuousOn
    fun t ht => hdc _ (hIcc t ht).2
  have hBc : ContinuousOn B (Icc 0 1) := hπc.comp (hγ.comp (by fun_prop)).continuousOn
    fun t ht => hga _ (hIcc t ht).1
  have hperiod : ∀ {η : ℝ → S}, (∀ s t, η s = η t → ∃ k : ℤ, s - t = k * (2 * π)) →
      ∀ {p p' : ℝ}, p ≠ p' → |p' - p| < 2 * π → InjOn (fun t => η (l p p' t)) (Icc 0 1) := by
    intro η hη p p' hne hlt t ht r hr he
    obtain ⟨k, hk⟩ := hη _ _ he
    simp only [l, show p + t * (p' - p) - (p + r * (p' - p)) = (t - r) * (p' - p) by ring] at hk
    have h1 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk, abs_mul, abs_of_pos Real.two_pi_pos,
        one_mul]
      have : |t - r| ≤ 1 := abs_le.2
          ⟨neg_le_iff_add_nonneg.2 (sub_le_iff_le_add.1 (sub_le_sub ht.1 hr.2)), sub_le_iff_le_add.2
          (le_add_of_le_of_nonneg ht.2 hr.1)⟩
      exact (mul_le_of_le_one_left (abs_nonneg (p' - p)) this).trans_lt hlt
    have hk0 : k = 0 := Int.abs_lt_one_iff.1
      (by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
    rw [hk0, Int.cast_zero, zero_mul, mul_eq_zero] at hk
    exact sub_eq_zero.1 (hk.resolve_right (sub_ne_zero.2 hne.symm))
  have hau : u ≠ u' ∧ |u' - u| < 2 * π := by
    rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hcc.ne, abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add'.2 hc'⟩⟩
    · exact ⟨hcc.ne', abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hAi : InjOn A (Icc 0 1) := hπi.comp (hperiod hδi hau.1 hau.2)
    fun t ht => hdc _ (hIcc t ht).2
  have hBi : InjOn B (Icc 0 1) :=
    hπi.comp (hperiod hγi haa.ne (abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add'.2 ha'⟩))
      fun t ht => hga _ (hIcc t ht).1
  have hA0 : A 0 = B 0 := by simp only [A, B, l, zero_mul, add_zero, hu0]
  have hA1 : A 1 = B 1 := by simp only [A, B, l, one_mul, add_sub_cancel, hu1]
  have hAB : ∀ t ∈ Ioo (0 : ℝ) 1, A t ∉ B '' Icc 0 1 := fun t ht ⟨r, hr, e⟩ => by
    have e' := hπi (hga _ (hIcc r hr).1) (hdc _ (hIcc t (Ioo_subset_Icc_self ht)).2) e
    have hm : l u u' t ∈ Ioo c c' := by
      rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> simp only [l] <;>
        nlinarith [ht.1, ht.2]
    exact (hIc _ hm).1 ⟨_, e'⟩
  -- the Jordan curve and its inside
  set J := A '' Icc 0 1 ∪ B '' Icc 0 1
  have hJ : Jordan.IsJordanCurve J := by
    refine Jordan.IsArc.isJordanCurve_union (p := A 0) (q := A 1) ⟨A, hAc, hAi, rfl, rfl, rfl⟩
      ⟨fun t => B (1 - t), hBc.comp (by fun_prop) fun t ht => ⟨sub_nonneg.2 ht.2,
        sub_le_self _ ht.1⟩, fun t ht r hr e => by
          linarith [hBi ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
            ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩ e], ?_, by simp [hA1], by simp [hA0]⟩ ?_
    · ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, by simp⟩
    · ext z
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hB⟩
        rcases ht.1.eq_or_lt with rfl | h0
        · exact Or.inl rfl
        rcases ht.2.eq_or_lt with rfl | h1
        · exact Or.inr rfl
        exact absurd hB (hAB t ⟨h0, h1⟩)
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by simp, rfl⟩, 0, by simp, hA0.symm⟩
        · exact ⟨⟨1, by simp, rfl⟩, 1, by simp, hA1.symm⟩
  have hfr : closure R \ R ⊆ γ '' Icc a a' ∪ δ '' Icc c c' := fun x hx => by
    rcases hR.frontier_subset (hR.isOpen.frontier_eq.symm ▸ hx) with h' | h'
    · exact Or.inl (hcla ⟨hx.1, h'⟩)
    · exact Or.inr (hclc ⟨hx.1, h'⟩)
  have hJR : J ⊆ π₁ '' (closure R \ R) := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨_, ⟨hdc _ (hIcc t ht).2, fun h' => hR.subset_compl h' (Or.inr (mem_range_self _))⟩,
        rfl⟩
    · exact ⟨_, ⟨hga _ (hIcc t ht).1, fun h' => hR.subset_compl h' (Or.inl (mem_range_self _))⟩,
        rfl⟩
  have hRJ : π₁ '' (closure R \ R) ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hfr hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hsurj haa.ne (Or.inl hs)
      exact Or.inr ⟨t, ht, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hsurj hau.1 (x := s)
        (huu.elim (fun e => Or.inl (e.1 ▸ e.2 ▸ hs)) fun e => Or.inr (e.1 ▸ e.2 ▸ hs))
      exact Or.inl ⟨t, ht, rfl⟩
  have hUJ : Disjoint U J := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hm
    obtain ⟨y, hy, e⟩ := hJR hm
    exact hy.2 (hπi hy.1 (subset_closure hx) e ▸ hx)
  have hRne : R.Nonempty := closure_nonempty_iff.1 ⟨_, hga a (left_mem_Icc.2 haa.le)⟩
  have hin : Jordan.inside J = U := hJ.inside_eq_of_frontier_subset hUo
    ⟨hRne.image _, hR.isPreconnected.image _ (hπc.mono subset_closure)⟩
    (hKc.isBounded.subset (image_mono subset_closure))
    (by
      rw [hUo.frontier_eq, hUK]
      rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
      exact hRJ ⟨x, ⟨hx, fun h' => hn ⟨x, h', rfl⟩⟩, rfl⟩) hUJ
  obtain ⟨η, hηc, hηi, hη⟩ := hJ
  obtain ⟨D, hDe, hDs, hDr⟩ := Jordan.exists_isEmbedding_closedBall hηc hηi
  set D' : ℂ → ℂ := extend Subtype.val D 0
  have hD' : ∀ z : closedBall (0 : ℂ) 1, D' z = D z := Subtype.val_injective.extend_apply D 0
  have hcell : D' '' closedBall 0 1 = K := by
    have e : Jordan.cell J = K := by
      rw [Jordan.IsJordanCurve.cell_eq_closure ⟨η, hηc, hηi, hη⟩, hin, hUK]
    rw [← e, ← hη, ← hDr]
    ext w
    exact ⟨fun ⟨z, hz, h'⟩ => ⟨⟨z, hz⟩, by rw [← h', ← hD' ⟨z, hz⟩]⟩,
      fun ⟨z, h'⟩ => ⟨z, z.2, by rw [← h', hD' z]⟩⟩
  have hmaps : MapsTo D' (closedBall 0 1) K := mapsTo_iff_image_subset.2 hcell.subset
  have hD'c : ContinuousOn D' (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (by
      convert hDe.continuous using 1
      exact funext hD')
  have hπ₂ : ContinuousOn π₂ K := φ.symm.continuous.comp_continuousOn
    (hfc.continuousOn.mono fun z ⟨x, hx, e⟩ => e ▸ hFm (hoff' ⟨x, hx, rfl⟩))
  refine ⟨π₂ ∘ D', hπ₂.comp hD'c hmaps, fun z hz w hw e => ?_, ?_⟩
  · obtain ⟨x, hx, ex⟩ := hmaps hz
    obtain ⟨y, hy, ey⟩ := hmaps hw
    simp only [comp_apply, ← ex, ← ey, hleft x hx, hleft y hy] at e
    have := hDe.injective ((hD' ⟨z, hz⟩).symm.trans ((by rw [← ex, ← ey, e] : D' z = D' w).trans
      (hD' ⟨w, hw⟩)))
    exact congrArg Subtype.val this
  · rw [image_comp, hcell, image_image, image_congr hleft, image_id']

end FloerTheory.AbsoluteGrading

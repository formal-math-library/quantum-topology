/-
Half twists along chords in an open book with strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.HalfTwistStep
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Crossing
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.Twist
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ThreadedBook
import Canon.Lemmas.Skein.ComponentCount

/-!
# Half twists along chords, with strips

A half twist along a chord of a threaded set gives an open book with one strip more, whose diagrams
have the same classes.  The set is threaded through it with one chord less.

## Main results

* `ContactClass.IsStripBook.exists_chordTwist`: a half twist along a chord off the strips.
* `ContactClass.IsThreadedBook.exists_erase`: the set after the half twist.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist

/-- The angle of the page of a chord. -/
theorem exists_abs_eq_and_exp_eq {τ : ℝ} (h0 : τ ≠ 0) (h1 : |τ| < 1 / 2) :
    ∃ θ : ℝ, |θ| = Real.pi - |τ| ∧
      Complex.exp (θ * Complex.I) = -Complex.exp ((-τ : ℝ) * Complex.I) := by
  have hpi := Real.pi_gt_three
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨-Real.pi - τ, ?_, ?_⟩
    · rw [abs_of_neg h] at h1 ⊢
      rw [abs_of_neg (sub_neg.2 (neg_lt.2 (h1.trans_le (le_trans (by norm_num) hpi.le))))]
      ring
    · push_cast
      rw [sub_mul, sub_eq_add_neg, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
        inv_neg_one, neg_one_mul, neg_mul]
  · refine ⟨Real.pi - τ, ?_, ?_⟩
    · rw [abs_of_pos h] at h1 ⊢
      rw [abs_of_pos (sub_pos.2 (h1.trans_le (le_trans (by norm_num) hpi.le)))]
    · push_cast
      rw [sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, neg_mul]

/-- The angle of an open book after a half twist. -/
theorem pageFunction_eq_bookAngle {M : Type*} {θ τ : ℝ}
    (h : Complex.exp (θ * Complex.I) = -Complex.exp ((-τ : ℝ) * Complex.I)) (F : M → ℂ) :
    pageFunction θ (fun x => F x / (‖F x‖ : ℂ)) = bookAngle τ F := by
  funext x
  rw [pageFunction, bookAngle, Complex.exp_neg, h, inv_neg, ← Complex.exp_neg]
  push_cast
  rw [neg_mul, neg_mul, neg_neg, neg_neg]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {w : M} {Γ R : Set M} {φ : M → ℝ}

/-- The strips lie in the closed page. -/
theorem IsStripBook.eq_neg_one_or_mem (h : IsStripBook o T ρ δ F) (i : Fin d) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : ρ (F i p) = -1 ∨ F i p ∈ L.carrier := by
  obtain ⟨s, u⟩ := p
  have hF := h.isStripSystem
  rcases hp.1.1.eq_or_lt with h0 | h0
  · obtain ⟨j, t, c, k, -, -, -, he⟩ := hF.exists_end_zero i
    refine Or.inr (mem_iUnion.2 ⟨j, t - c * u, ?_⟩)
    have h1 : s = 0 := h0.symm
    rw [h1, he 0 ⟨le_rfl, hF.pos.le⟩ u hp.2, ← T.core]
    simp
  rcases hp.1.2.eq_or_lt with h1 | h1
  · obtain ⟨j, t, c, k, -, -, -, he⟩ := hF.exists_end_one i
    refine Or.inr (mem_iUnion.2 ⟨j, t + c * u, ?_⟩)
    have h2 : s = 1 := h1
    rw [h2, he 1 ⟨sub_le_self _ hF.pos.le, le_rfl⟩ u hp.2, ← T.core]
    simp
  · exact Or.inl (hF.mem_page i (s, u) ⟨⟨h0, h1⟩, hp.2⟩).1

/-- Off the core of its box a half twist changes neither the binding nor the angle. -/
theorem twist_of_notMem {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε θ : ℝ} {m : ℕ} {χ g : ℝ → ℝ}
    (hs : IsBookFunction L (fun x => Complex.exp ((-θ : ℝ) * Complex.I) * ρ x) s)
    (hρ : ∀ x ∈ L.carrier, ρ x = 0) (hΦ : IsTwistBox o s Φ ε) (h : IsTwist m ε χ g) {x : M}
    (hx : x ∉ Φ '' twistCore ε) : (twist χ g s Φ ε x = 0 ↔ x ∈ L.carrier) ∧
      bookAngle θ (twist χ g s Φ ε) x = ρ x := by
  rw [bookAngle, hΦ.twist_of_notMem h hx]
  exact ⟨hs.eq_zero_iff x, congrFun (bookAngle_eq hs hρ) x⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **A half twist along a chord.**  A chord off the strips has a neighbourhood such that a half
twist in a box inside it adds one strip, in the box. -/
theorem IsStripBook.exists_chordTwist (h : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) {c : ℝ → M} {τ θ : ℝ}
    (hc : IsChord L.carrier ρ φ Γ c τ)
    (hcF : ∀ i, Disjoint (c '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))) (hθ : |θ| < Real.pi)
    (hθτ : Complex.exp (θ * Complex.I) = -Complex.exp ((-τ : ℝ) * Complex.I)) :
    ∃ W : Set M, IsOpen W ∧ c '' Icc 0 1 ⊆ W ∧ w ∉ W ∧
      ∀ {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ} {χ g : ℝ → ℝ},
        IsBookFunction L (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * ρ x) s →
        IsTwistBox o s Φ ε → IsTwist 1 ε χ g → |θ| + ε < Real.pi → Φ '' box ε ⊆ W →
        ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (δ' : ℝ)
          (F' : Fin (d + 1) → ℝ × ℝ → M), L'.carrier = {x | twist χ g s Φ ε x = 0} ∧
          IsStripBook o T' (bookAngle τ (twist χ g s Φ ε)) δ' F' ∧
          w ∈ openPage L' (bookAngle τ (twist χ g s Φ ε)) ∧
          IsTwistStrip Φ ε θ g (F' (Fin.last d)) ∧
          AddsStrip o w T ρ F T' (bookAngle τ (twist χ g s Φ ε)) F' := by
  obtain ⟨A, hAL, hA, hwA, hstep⟩ := h.exists_shareClasses hw hwF
  have hF : IsClosed (⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (h.isStripSystem.continuousOn i)).isClosed
  refine ⟨(A ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1))ᶜ, (hA.union hF).isOpen_compl, ?_,
    fun hw' => hw' (Or.inl hwA), fun {s Φ ε χ g} hs hΦ hχ hε hΦW => ?_⟩
  · rintro x hx (hxA | hxF)
    · obtain ⟨hx1, hx2⟩ := hAL hxA
      obtain ⟨s, hs, rfl⟩ := hx
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact hx2 hc.apply_zero_mem
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact hx2 hc.apply_one_mem
      · have h1 : Complex.exp (τ * Complex.I) = 1 :=
          neg_injective ((hc.page s ⟨hs0, hs1⟩).2.symm.trans hx1)
        refine exp_mul_I_ne_neg (a := θ) (b := 0) (by rwa [sub_zero]) ?_
        rw [hθτ, Complex.ofReal_neg, neg_mul, Complex.exp_neg, h1]
        simp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxF
      exact Set.disjoint_left.1 (hcF i) hx hi
  · have hs' : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s := by
      rwa [show (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) = fun x =>
        Complex.exp ((-τ : ℝ) * Complex.I) * ρ x from funext fun x => by rw [hθτ, neg_mul, neg_neg]]
    obtain ⟨n', L', T', ρ', δ', F', hL', hρ', hB', hw', hlast, hadd, -⟩ := hstep hs' hΦ hχ hε
      (Set.disjoint_left.2 fun x hx hx' => hΦW hx' (Or.inl hx)) fun i p hp hp' =>
        hΦW hp' (Or.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩))
    rw [pageFunction_eq_bookAngle hθτ] at hρ'
    subst hρ'
    exact ⟨n', L', T', δ', F', hL', hB', hw', hlast, hadd⟩

variable {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ}

open Classical in
/-- **One half twist** along a chord of a threaded set.  The set is threaded through the new open
book with one chord less, and misses the new strip.  Nothing changes off a closed set `C`, which
contains no point of the set on the new binding. -/
theorem IsThreadedBook.exists_erase (h : IsThreadedBook o T ρ δ F w Γ R φ S c τ) {k : ι}
    (hk : k ∈ S) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin (d + 1) → ℝ × ℝ → M) (C : Set M),
      IsThreadedBook o T' ρ' δ' F' w Γ R φ (S.erase k) c τ ∧ AddsStrip o w T ρ F T' ρ' F' ∧
      Disjoint Γ (F' (Fin.last d) '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧ IsClosed C ∧ Disjoint R C ∧
      (∀ x ∈ Γ, x ∈ L'.carrier → x ∉ C) ∧
      (∀ x ∉ C, (x ∈ L'.carrier ↔ x ∈ L.carrier) ∧ ρ' x = ρ x) ∧
      ∀ N, IsForward o L.carrier ρ Γ φ N → ∃ N', IsForward o L.carrier ρ Γ φ N' ∧
        IsForward o L'.carrier ρ' Γ φ N' ∧ N' w = N w := by
  by_contra hgoal
  obtain ⟨v, hv, ht⟩ := h.exists_isThreaded
  have hck := ht.isChord k hk
  have hτ0 := h.phase_ne_zero k hk
  have hc0 : c k 0 ∈ c k '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hτ1 : |τ k| < 1 / 2 := by
    rw [← hck.phase_eq.self_of_nhdsSet _ hc0]
    exact ht.abs_phase_lt _ (hck.subset hc0)
  obtain ⟨θ, hθ, hθτ⟩ := exists_abs_eq_and_exp_eq hτ0 hτ1
  have hτ2 := abs_pos.2 hτ0
  obtain ⟨W, hW, hcW, hwW, hstep⟩ := h.isStripBook.exists_chordTwist h.mem_openPage h.notMem_strip
    hck (fun i => (h.disjoint_strip i).mono_left (subset_sdiff.2 ⟨hck.subset,
      ht.disjoint_root k hk⟩)) (by rw [hθ]; exact sub_lt_self _ hτ2) hθτ
  obtain ⟨s, Φ, ε, hs, hΦ, hε, hΦW, hΓ, hnew⟩ := ht.exists_isTwistBox h.isStripBook.isOpenBook
    h.apply_eq_zero hv hk (hW.sdiff ht.isClosed_root) (fun x hx =>
      ⟨hcW hx, Set.disjoint_left.1 (ht.disjoint_root k hk) hx⟩) (half_pos hτ2)
  obtain ⟨χ, g, hχ, hg⟩ := exists_isTwist_half 1 hΦ.pos
  obtain ⟨n', L', T', δ', F', hL', hB', hw', hlast, hadd⟩ := hstep hs hΦ hχ
    (by rw [hθ]; linarith) fun x hx => (hΦW hx).1
  have hcore := image_mono (f := Φ) (twistCore_subset_box hΦ.pos)
  have hoff := fun x => twist_of_notMem hs h.apply_eq_zero hΦ hχ (x := x)
  set G := twist χ g s Φ ε with hG
  -- in the box the set is positive
  have hbox : ∀ x ∈ Γ, x ∈ Φ '' box ε →
      x ∉ L'.carrier ∧ bookAngle (τ k) G x = Complex.exp (τ k * Complex.I) := by
    rintro _ hx ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := bookAngle_twist_eq hΦ hχ odd_one hg hp ((hΓ p hp).1 hx) (τ k)
    exact ⟨fun h3 => h1 (hL'.subset h3), h2⟩
  obtain ⟨hthr, hfwd⟩ := hnew 1 χ g hχ odd_one hg
  rw [← hG, ← hL'] at hthr hfwd
  obtain ⟨v₁, hv₁⟩ := exists_isTurningField hB'.isOpenBook.1 hB'.apply_tube
  have hΓF : Disjoint Γ (F' (Fin.last d) '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ hxΓ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hbox _ hxΓ (hlast.mem_image p hp)
    have h3 := (hB'.eq_neg_one_or_mem _ hp).resolve_right h1
    refine exp_mul_I_ne_neg (a := τ k) (b := 0) ?_ (by rw [← h2, h3]; simp)
    rw [sub_zero]
    exact (hτ1.le.trans (by norm_num)).trans_lt Real.pi_gt_three
  refine hgoal ⟨n', L', T', _, δ', F', Φ '' twistCore ε, ⟨hB', fun x hx => ?_, hw', Fin.lastCases
    (fun ⟨p, hp, hpw⟩ => hwW (hpw ▸ hΦW (hlast.mem_image p hp)).1) fun i =>
      hadd.image_castSucc i (Icc (-1) 1) ▸ h.notMem_strip i,
    Fin.lastCases (hΓF.mono_left sdiff_subset) fun i =>
      hadd.image_castSucc i (Icc (-1) 1) ▸ h.disjoint_strip i, hthr v₁ hv₁, fun l hl =>
        h.phase_ne_zero l (Finset.mem_of_mem_erase hl)⟩, hadd, hΓF, hΦ.isClosed_image_twistCore,
    Set.disjoint_left.2 fun x hx hx' => (hΦW (hcore hx')).2 hx,
    fun x hx hxL hxC => (hbox x hx (hcore hxC)).1 hxL, fun x hx => ⟨hL' ▸ (hoff x hx).1,
      (hoff x hx).2⟩, fun N hN => ?_⟩
  · rw [bookAngle, show G x = 0 from hL'.subset hx, zero_div, mul_zero]
  · obtain ⟨N', h1, h2, h3⟩ := hfwd N hN
    exact ⟨N', h1, h2, h3 w fun hw => hwW hw.1⟩

omit [ConnectedSpace M] in
/-- The twist box about a chord, turned so that the chord runs against the real axis. -/
theorem IsChord.exists_isTwistBox_crossing (hB : IsSupportingOpenBook.IsOpenBook o L ρ) {c : ℝ → M}
    {τ : ℝ} (h : IsChord L.carrier ρ φ Γ c τ) {W : Set M} (hW : IsOpen W) (hcW : c '' Icc 0 1 ⊆ W)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (s : M → ℂ) (Φ : ℝ × ℂ → M) (ε : ℝ) (X : ℝ → ℝ) (u₀ : ℝ),
      IsBookFunction L (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * ρ x) s ∧
      IsTwistBox o s Φ ε ∧ ε ≤ ε₀ ∧ Φ '' box ε ⊆ W ∧
      (∀ p ∈ box ε, Φ p ∈ Γ ↔ p.1 = 0 ∧ p.2.im = 0) ∧ c '' Icc 0 1 ⊆ Φ '' box ε ∧
      u₀ ∈ Ioo (0 : ℝ) 1 ∧ (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ X u) ∧ X u₀ = 0 ∧ deriv X u₀ < 0 ∧
      ∀ᶠ u in 𝓝 u₀, c u = Φ (0, (X u : ℂ)) := by
  obtain ⟨s, Φ, ε, hs, hΦ, hε, hΦW, hΓ, hcΦ⟩ := h.exists_isTwistBox hB hW hcW hε₀
  obtain ⟨X, u₀, hu₀, hX, hX0, hX', hcX⟩ := h.exists_crossing hΦ (fun x => (hs.eq_zero_iff x).2) hcΦ
  have hcbox : c '' Icc 0 1 ⊆ Φ '' box ε := hcΦ.trans (image_subset_iff.2 fun x hx =>
    ⟨(0, (x : ℂ)), ⟨⟨neg_lt_zero.2 hΦ.pos, hΦ.pos⟩, mem_ball_zero_iff.2 (by
      rw [Complex.norm_real]
      exact (abs_le.2 hx).trans_lt (by norm_num))⟩, rfl⟩)
  rcases lt_or_gt_of_ne hX' with h1 | h1
  · exact ⟨s, Φ, ε, X, u₀, hs, hΦ, hε, hΦW, hΓ, hcbox, hu₀, hX, hX0, h1, hcX⟩
  · have h2 : ∀ p ∈ box ε, ((p.1, -p.2) : ℝ × ℂ) ∈ box ε := fun p hp => ⟨hp.1, by simpa using hp.2⟩
    have h3 : (fun p : ℝ × ℂ => Φ (p.1, -p.2)) '' box ε = Φ '' box ε :=
      subset_antisymm (image_subset_iff.2 fun p hp => ⟨_, h2 p hp, rfl⟩) (image_subset_iff.2
        fun p hp => ⟨_, h2 p hp, by simp⟩)
    refine ⟨s, _, ε, fun u => -X u, u₀, hs, hΦ.neg, hε, h3 ▸ hΦW, fun p hp =>
      (hΓ _ (h2 p hp)).trans (by simp), h3 ▸ hcbox, hu₀, hX.mono fun u hu => hu.neg, by simp [hX0],
      ?_, hcX.mono fun u hu => by simpa using hu⟩
    rw [deriv.fun_neg]
    exact neg_lt_zero.2 h1

/-- **The last half twist.**  A half twist along a chord of phase `π` puts the chord on the page,
where it crosses the middle of the new strip forward.  Nothing changes off a closed set `C` near
the chord. -/
theorem IsStripBook.exists_lastTwist (h : IsStripBook o T ρ δ F) (hρ : ∀ x ∈ L.carrier, ρ x = 0)
    (hw : w ∈ openPage L ρ) (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) {c : ℝ → M}
    (hc : IsChord L.carrier ρ (fun _ => Real.pi) Γ c Real.pi)
    (hcF : ∀ i, Disjoint (c '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))) {W : Set M}
    (hW : IsOpen W) (hcW : c '' Icc 0 1 ⊆ W) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin (d + 1) → ℝ × ℝ → M) (C : Set M), IsStripBook o T' ρ' δ' F' ∧
      (∀ x ∈ L'.carrier, ρ' x = 0) ∧ w ∈ openPage L' ρ' ∧
      (∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧ AddsStrip o w T ρ F T' ρ' F' ∧
      F' (Fin.last d) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F' (Fin.last d) p ∈ Γ ↔ p.1 = 1 / 2) ∧
      (∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ β u) ∧ β u₀ = 0 ∧
        0 < deriv β u₀ ∧ ∀ᶠ u in 𝓝 u₀, c u = F' (Fin.last d) (1 / 2, β u)) ∧
      IsClosed C ∧ C ⊆ W ∧ (∀ x ∈ Γ, x ∈ C ∪ c '' Icc 0 1 → x ∈ openPage L' ρ') ∧
      (∀ x ∉ C, (x ∈ L'.carrier ↔ x ∈ L.carrier) ∧ ρ' x = ρ x) ∧
      ∀ N, IsForward o L.carrier ρ Γ (fun _ => Real.pi) N →
        ∃ N', IsForward o L.carrier ρ Γ (fun _ => Real.pi) N' ∧
          IsForward o L'.carrier ρ' Γ (fun _ => Real.pi) N' ∧ N' w = N w := by
  have hpi := Real.pi_gt_three
  have hθ : Complex.exp ((0 : ℝ) * Complex.I) = -Complex.exp ((-Real.pi : ℝ) * Complex.I) := by
    push_cast
    rw [zero_mul, Complex.exp_zero, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  by_contra hgoal
  obtain ⟨W₁, hW₁, hcW₁, hwW₁, hstep⟩ := h.exists_chordTwist hw hwF hc hcF (θ := 0)
    (by rw [abs_zero]; exact Real.pi_pos) hθ
  obtain ⟨s, Φ, ε, X, u₀, hs, hΦ, hε, hΦW, hΓ, hcbox, hu₀, hX, hX0, hX', hcX⟩ :=
    hc.exists_isTwistBox_crossing h.isOpenBook (hW.inter hW₁) (subset_inter hcW hcW₁) one_pos
  obtain ⟨χ, g, hχ, hg⟩ := exists_isTwist_half 1 hΦ.pos
  obtain ⟨n', L', T', δ', F', hL', hB', hw', hlast, hadd⟩ := hstep hs hΦ hχ
    (by rw [abs_zero]; linarith) fun x hx => (hΦW hx).2
  have hcore := image_mono (f := Φ) (twistCore_subset_box hΦ.pos)
  have hoff := fun x => twist_of_notMem hs hρ hΦ hχ (x := x)
  have hL : {x | s x = 0} = L.carrier := Set.ext hs.eq_zero_iff
  set G := twist χ g s Φ ε with hG
  have hg0 : Complex.exp (g 0 / 2 * Complex.I) = Complex.I := by
    rw [hg, Nat.cast_one, one_mul, Complex.exp_pi_div_two_mul_I]
  obtain ⟨e, he, hmid⟩ := hlast.exists_apply_half
  have hmid0 : ∀ u ∈ Icc (-1 : ℝ) 1,
      F' (Fin.last d) (1 / 2, u) = Φ (0, ((-Real.tan (e * u / 2) : ℝ) : ℂ)) := fun u hu => by
    rw [hmid 0 (by rw [hg]; simp) u hu, hg0, mul_assoc, Complex.I_mul_I, mul_neg_one,
      ← Complex.ofReal_neg]
  refine hgoal ⟨n', L', T', _, δ', F', Φ '' twistCore ε, hB', fun x hx => ?_, hw', Fin.lastCases
    (fun ⟨p, hp, hpw⟩ => hwW₁ (hpw ▸ hΦW (hlast.mem_image p hp)).2) fun i =>
      hadd.image_castSucc i (Icc (-1) 1) ▸ hwF i, hadd,
    image_subset_iff.2 fun p hp => (hΦW (hlast.mem_image p hp)).1,
    fun p hp => ⟨fun hpΓ => ?_, fun hp1 => ?_⟩, ⟨u₀, hu₀, fun u => -(2 / e) * Real.arctan (X u),
      hX.mono fun u hu => ?_, by simp [hX0], ?_, ?_⟩, hΦ.isClosed_image_twistCore,
    fun x hx => (hΦW (hcore hx)).1,
    fun x hxΓ hx => ?_, fun x hx => ⟨hL' ▸ (hoff x hx).1, (hoff x hx).2⟩, fun N hN => ?_⟩
  · rw [bookAngle, show G x = 0 from hL'.subset hx, zero_div, mul_zero]
  · obtain ⟨q, hq, hqp⟩ := hlast.mem_image p hp
    obtain ⟨h1, h2⟩ := (hΓ q hq).1 (hqp ▸ hpΓ)
    refine hlast.eq_half p hp q hq hqp.symm ?_
    rw [h1, Complex.exp_neg, hg0, Complex.inv_I]
    simp [h2]
  · rw [show p = (1 / 2, p.2) from Prod.ext hp1 rfl, hmid0 p.2 hp.2]
    refine (hΓ _ ⟨⟨neg_lt_zero.2 hΦ.pos, hΦ.pos⟩, mem_ball_zero_iff.2 ?_⟩).2
      ⟨rfl, Complex.ofReal_im _⟩
    have h1 : |e * p.2 / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos he.1, abs_two]
      nlinarith [he.1, he.2, abs_le.2 hp.2, abs_nonneg p.2]
    have h2 : 7 / 8 ≤ Real.cos (e * p.2 / 2) := by
      refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
      nlinarith [sq_abs (e * p.2 / 2), abs_nonneg (e * p.2 / 2)]
    rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, Real.tan_eq_sin_div_cos, abs_div,
      div_lt_iff₀ (by positivity)]
    linarith [Real.abs_sin_le_one (e * p.2 / 2), le_abs_self (Real.cos (e * p.2 / 2))]
  · exact contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp u hu)
  · have h1 := ((hX.self_of_nhds.differentiableAt (by simp)).hasDerivAt.arctan).const_mul (-(2 / e))
    rw [h1.deriv, hX0]
    have h2 : 0 < 2 / e := div_pos two_pos he.1
    nlinarith
  · have h1 : ContinuousAt (fun u => -(2 / e) * Real.arctan (X u)) u₀ :=
      continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp hX.self_of_nhds.continuousAt)
    filter_upwards [hcX, h1.eventually (Icc_mem_nhds (a := -1) (b := 1) (by simp [hX0])
      (by simp [hX0]))] with u hu hu'
    rw [hu, hmid0 _ hu', show e * (-(2 / e) * Real.arctan (X u)) / 2 = -Real.arctan (X u) by
      field_simp [he.1.ne'], Real.tan_neg, neg_neg, Real.tan_arctan]
  · obtain ⟨p, hp, rfl⟩ : x ∈ Φ '' box ε := hx.elim (fun hx => hcore hx) fun hx => hcbox hx
    obtain ⟨h1, h2⟩ := bookAngle_twist_eq hΦ hχ odd_one hg hp ((hΓ p hp).1 hxΓ) Real.pi
    exact ⟨h2.trans Complex.exp_pi_mul_I, fun h3 => h1 (hL'.subset h3)⟩
  · have hangle := bookAngle_eq hs hρ
    obtain ⟨N', h1, h2, h3⟩ := IsForward.exists_twist (τ := Real.pi) (s := s)
      (φ := fun _ => Real.pi) (N := N) (by rwa [hL, hangle]) hs.contMDiff hΦ hχ odd_one hg
      (fun p hp => (hΓ p hp).1) fun _ _ => rfl
    rw [hL, hangle] at h1
    rw [← hG, ← hL'] at h2
    exact ⟨N', h1, h2, h3 w fun hw => hwW₁ (hΦW hw).2⟩

end FurtherProofs.ContactClass

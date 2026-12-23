/-
Loops at one point whose rose is fingered are threaded through the open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.Threading
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RoseEmbedded
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Loops

/-!
# Fingered roses are threaded loops

Embedded loops at a point of the page of angle `π` are joined to a rose.  If the rose reaches over
the binding in fingers, at least once in each loop, then it is threaded through the open book, and
the root is the star of the common point: each loop leaves it at its first point on the binding and
comes back to it at the last one.

## Main results

* `FurtherProofs.ContactClass.IsFingered.exists_isThreadedLoops`: fingered roses are threaded
  loops.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {ψ : Fin n → ℝ → ℝ} {ε : ℝ} {m : ℕ}
  {p q θ : ℤ → ℝ}

namespace IsFingered

variable {γ : ℝ → M} (hK : IsFingered π T γ ψ ε m p q θ)

include hK

/-- The beginnings of the fingers grow. -/
theorem strictMono_left : StrictMono p :=
  strictMono_int_of_lt_succ fun k => (hK.left_lt k).trans (hK.right_lt k)

/-- Every arc between two fingers is one of the first period. -/
theorem exists_mem_Ico (hγ : Periodic γ (2 * Real.pi)) (l : ℤ) : ∃ k ∈ Ico (0 : ℤ) m, θ k = θ l ∧
    γ '' Icc (q k) (p (k + 1)) = γ '' Icc (q l) (p (l + 1)) := by
  have hper : Periodic (fun l => (θ l, γ '' Icc (q l) (p (l + 1)))) (m : ℤ) := fun l => by
    obtain ⟨i, t, h⟩ := mem_iUnion.1 (hK.apply_mem (k := l) (Or.inr rfl))
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← hK.phase_right h.symm, hK.phase_right (k := l + m) (i := i) (t := t)]
      rw [hK.right_add, hγ, h]
    · dsimp only
      rw [add_right_comm, hK.right_add, hK.left_add, ← image_add_const_Icc, image_image]
      simp only [hγ _]
  obtain ⟨k, hk, h⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hK.pos) l
  exact ⟨k, hk, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- Points in the page of angle `π` are in the root. -/
theorem exists_mem_root (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {u : ℝ}
    (hu : γ u ∉ ⋃ i, range (L i)) (hu' : π (γ u) = -1) :
    ∃ k, θ k = 0 ∧ u ∈ Ioo (q k) (p (k + 1)) := by
  have hpi := Real.pi_gt_three
  obtain ⟨k, hk | hk⟩ := hK.exists_mem u
  · have h1 : u ∈ Ioo (q k) (p (k + 1)) :=
      ⟨lt_of_le_of_ne hk.1 fun h => hu (hK.apply_mem (Or.inr h.symm)),
        lt_of_le_of_ne hk.2 fun h => hu (hK.apply_mem (Or.inl h))⟩
    refine ⟨k, ?_, h1⟩
    have h2 := congrArg Complex.re (neg_injective ((hK.page k u h1).2.symm.trans hu'))
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
    have h3 := abs_lt.1 (hK.abs_phase_arc_lt k)
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2
  · obtain ⟨i, t, σ, hσ, -, h⟩ := hK.exists_apply_eq hk
    have h0 : (σ : ℂ) * Complex.exp (ψ i t * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.ne') (Complex.exp_ne_zero _)
    rw [h, hπ i t _ h0, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hσ.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hσ.ne')] at hu'
    have h2 := congrArg Complex.re hu'
    rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at h2
    have h3 := abs_lt.1 (hK.abs_phase_lt i t)
    linarith [Real.cos_pos_of_mem_Ioo (x := ψ i t) ⟨by linarith, by linarith⟩]

end IsFingered

/-- **Fingered roses are threaded loops**, and the turning field, bent along the binding, moves them
forward. -/
theorem IsFingered.exists_isThreadedLoops [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {w : M}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField (⋃ i, range (L i)) π v)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2))
    {κ : Type*} {K : κ → ℝ → M} (hKs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (K k))
    (hK' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K k) u ≠ 0) (h0 : ∀ k, K k 0 = w)
    (h1 : ∀ k, K k 1 = w)
    (hinj : ∀ k l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, K k u = K l u' → k = l ∧ u = u')
    (hw : w ∉ (⋃ i, range (L i)) ∧ π w = -1) {d : ℕ} [NeZero d] (e : ZMod d ≃ κ) {ϱ : ℝ}
    (hϱ : 0 < ϱ) (hϱ' : ϱ ≤ 1 / 2)
    (hK : IsFingered π T (rose ϱ fun i => K (e i)) ψ ε m p q θ)
    (hp : ∀ i : ℤ, ∃ k, p k ∈ Ioo (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d))
    (hθ : ∀ k, θ k = 0 → ∃ i : ℤ, 2 * Real.pi * i / d ∈ Ioo (q k) (p (k + 1))) :
    ∃ (a b : κ → ℝ) (φ : M → ℝ) (S : Finset ℤ) (c : ℤ → ℝ → M),
      IsThreadedLoops (⋃ i, range (L i)) π v w K a b φ S c θ ∧
      (∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, ∃ l, θ l = 0 ∧
        K k u ∈ (rose ϱ fun i => K (e i)) '' Icc (q l) (p (l + 1))) ∧
      ∀ {N : (x : M) → TangentSpace (𝓡 3) x} {χ : ℂ → ℝ},
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)) →
        (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
          N (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2)) →
        (∀ x ∉ T.closedTube, N x = v x) → 0 < χ 0 →
        (∀ w i e, χ w * deriv (ψ i) e < 1) →
        IsForward o (⋃ i, range (L i)) π (⋃ k, K k '' Icc 0 1) φ N := by
  have hBc : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have h0' : ∀ i, K (e i) 0 = w := fun i => h0 _
  have h1' : ∀ i, K (e i) 1 = w := fun i => h1 _
  have hγ : IsEmbeddedOff (rose ϱ fun i => K (e i)) (restSet ϱ d) :=
    isEmbeddedOff_rose hϱ hϱ' h0' h1' (fun i => hKs _) (fun i => hK' _) fun i j u hu u' hu' h =>
      (hinj _ _ u hu u' hu' h).imp_left fun h => e.injective h
  have hrest : ∀ u, rose ϱ (fun i => K (e i)) u = w → ∃ k, θ k = 0 ∧ u ∈ Ioo (q k) (p (k + 1)) :=
    fun u hu => hK.exists_mem_root hπ (hu ▸ hw.1) (hu ▸ hw.2)
  obtain ⟨φ, hφ, hN⟩ := hK.exists_isThreaded hB hT hπ hv hvT hγ fun u hu =>
    hrest u (rose_eq_of_mem_restSet hϱ hϱ' h0' h1' hu)
  choose t hmono ht0 ht1 hsurj ht using fun i : ℤ =>
    exists_time_rose hϱ hϱ' h0' h1' (fun i => hKs (e i)) i
  set γ := rose ϱ fun i => K (e i)
  have hint : ∀ k, ∃ i : ℤ, e i = k := fun k => by
    obtain ⟨i, hi⟩ := ZMod.intCast_surjective (e.symm k)
    exact ⟨i, by rw [hi, e.apply_symm_apply]⟩
  have hBw : ∀ {u}, γ u ∈ ⋃ i, range (L i) → γ u ≠ w := fun hu h => hw.1 (h ▸ hu)
  have hlt : ∀ i : ℤ, 2 * Real.pi * i / d ≤ 2 * Real.pi * (i + 1) / d := fun i => by
    obtain ⟨k, hk⟩ := hp i
    exact (hk.1.trans hk.2).le
  -- the first and the last point of each loop on the binding
  have hmem : ∀ i : ℤ, ∀ x ∈ Icc (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d),
      γ x ∈ ⋃ i, range (L i) → t i x ∈ Icc 0 1 ∩ K (e i) ⁻¹' ⋃ i, range (L i) :=
    fun i x hx hxB => ⟨(ht i x hx).1, mem_preimage.2 ((ht i x hx).2.1 ▸ hxB)⟩
  have hfinger : ∀ i : ℤ, ∃ x ∈ Icc (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d),
      ∃ y ∈ Icc (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d), x < y ∧
        γ x ∈ ⋃ i, range (L i) ∧ γ y ∈ ⋃ i, range (L i) := fun i => by
    obtain ⟨k, hk⟩ := hp i
    obtain ⟨l, -, hl⟩ := hrest (2 * Real.pi * (i + 1) / d)
      (by rw [(ht i _ ⟨hlt i, le_rfl⟩).2.1, ht1, h1])
    refine ⟨p k, ⟨hk.1.le, hk.2.le⟩, q k, ⟨(hk.1.trans (hK.left_lt k)).le, not_lt.1 fun h => ?_⟩,
      hK.left_lt k, hK.apply_mem (Or.inl rfl), hK.apply_mem (Or.inr rfl)⟩
    have h2 := hK.strictMono_left.monotone
      (Int.add_one_le_iff.2 (hK.strictMono.lt_iff_lt.1 (hl.1.trans h)))
    linarith [hl.2, hk.2]
  have hcomp : ∀ k, IsCompact (Icc (0 : ℝ) 1 ∩ K k ⁻¹' ⋃ i, range (L i)) := fun k =>
    isCompact_Icc.inter_right (hBc.preimage (hKs k).continuous)
  have hne : ∀ k, (Icc (0 : ℝ) 1 ∩ K k ⁻¹' ⋃ i, range (L i)).Nonempty := fun k => by
    obtain ⟨i, rfl⟩ := hint k
    obtain ⟨x, hx, -, -, -, hxB, -⟩ := hfinger i
    exact ⟨_, hmem i x hx hxB⟩
  choose a ha using fun k => (hcomp k).exists_isLeast (hne k)
  choose b hb using fun k => (hcomp k).exists_isGreatest (hne k)
  have hstar : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, ∃ l, θ l = 0 ∧
      K k u ∈ γ '' Icc (q l) (p (l + 1)) := by
    intro k u hu
    obtain ⟨i, rfl⟩ := hint k
    rcases hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := hsurj i u ⟨hu.1, hu.2.trans (ha _).1.1.2⟩
      obtain ⟨l, hl, hl'⟩ := hrest (2 * Real.pi * i / d)
        (by rw [(ht i _ ⟨le_rfl, hlt i⟩).2.1, ht0, h0])
      refine ⟨l, hl, x, ⟨hl'.1.le.trans hx.1, not_lt.1 fun h => ?_⟩, (ht i x hx).2.1⟩
      have h2 : p (l + 1) ∈ Icc (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d) :=
        ⟨hl'.2.le, h.le.trans hx.2⟩
      have h3 := hK.apply_mem (k := l + 1) (Or.inl rfl)
      exact ((ha _).2 (hmem i _ h2 h3)).not_gt
        ((((ht i _ h2).2.2 (hBw h3)).1 x h).trans_le hu.2)
    · obtain ⟨x, hx, rfl⟩ := hsurj i u ⟨(hb _).1.1.1.trans hu.1, hu.2⟩
      obtain ⟨l, hl, hl'⟩ := hrest (2 * Real.pi * (i + 1) / d)
        (by rw [(ht i _ ⟨hlt i, le_rfl⟩).2.1, ht1, h1])
      refine ⟨l, hl, x, ⟨not_lt.1 fun h => ?_, hx.2.trans hl'.2.le⟩, (ht i x hx).2.1⟩
      have h2 : q l ∈ Icc (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d) :=
        ⟨hx.1.trans h.le, hl'.1.le⟩
      have h3 := hK.apply_mem (k := l) (Or.inr rfl)
      exact ((hb _).2 (hmem i _ h2 h3)).not_gt
        (hu.1.trans_lt (((ht i _ h2).2.2 (hBw h3)).2.1 x h))
  have hroot : ∀ l, θ l = 0 → ∀ x ∈ Icc (q l) (p (l + 1)),
      ∃ k, γ x ∈ K k '' (Icc 0 (a k) ∪ Icc (b k) 1) := by
    intro l hl x hx
    obtain ⟨i, hi⟩ := hθ l hl
    rcases le_total (2 * Real.pi * i / d) x with h | h
    · obtain ⟨k, hk⟩ := hp i
      have h2 : l < k := lt_of_not_ge fun h2 =>
        ((hK.strictMono_left.monotone h2).trans_lt (hK.left_lt l)).not_gt (hi.1.trans hk.1)
      have hx' : x ∈ Icc (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d) :=
        ⟨h, hx.2.trans ((hK.strictMono_left.monotone h2).trans hk.2.le)⟩
      refine ⟨e i, t i x, Or.inl ⟨(ht i x hx').1.1, not_lt.1 fun h3 => ?_⟩, (ht i x hx').2.1.symm⟩
      obtain ⟨y, hy, hya⟩ := hsurj i (a (e i)) (ha _).1.1
      have h4 : y < x := lt_of_not_ge fun h => (hmono i h).not_gt (hya ▸ h3)
      refine (hK.page l y ⟨hi.1.trans_le hy.1, h4.trans_le hx.2⟩).1 ?_
      rw [(ht i y hy).2.1, hya]
      exact (ha _).1.2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
      push_cast at hi h
      obtain ⟨k, hk⟩ := hp j
      have h2 : k ≤ l := Int.lt_add_one_iff.1 (hK.strictMono_left.lt_iff_lt.1 (hk.2.trans hi.2))
      have hx' : x ∈ Icc (2 * Real.pi * j / d) (2 * Real.pi * (j + 1) / d) :=
        ⟨(hk.1.le.trans (hK.strictMono_left.monotone h2)).trans ((hK.left_lt l).le.trans hx.1), h⟩
      refine ⟨e j, t j x, Or.inr ⟨not_lt.1 fun h3 => ?_, (ht j x hx').1.2⟩, (ht j x hx').2.1.symm⟩
      obtain ⟨y, hy, hyb⟩ := hsurj j (b (e j)) (hb _).1.1
      have h4 : x < y := lt_of_not_ge fun h => (hmono j h).not_gt (hyb ▸ h3)
      refine (hK.page l y ⟨hx.1.trans_lt h4, hy.2.trans_lt hi.2⟩).1 ?_
      rw [(ht j y hy).2.1, hyb]
      exact (hb _).1.2
  have hrange : range γ = ⋃ k, K k '' Icc 0 1 := by
    refine Subset.antisymm ?_ (iUnion_subset fun k => ?_)
    · rintro _ ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨_, _, restTime_mem hϱ hϱ' _, rfl⟩
    · obtain ⟨i, rfl⟩ := hint k
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hsurj i u hu
      exact ⟨x, (ht i x hx).2.1⟩
  have hroot' : (⋃ k ∈ {k ∈ Finset.Ico (0 : ℤ) m | θ k = 0}, γ '' Icc (q k) (p (k + 1))) =
      ⋃ k, K k '' (Icc 0 (a k) ∪ Icc (b k) 1) := by
    refine Subset.antisymm (iUnion₂_subset fun l hl => ?_) (iUnion_subset fun k => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 (hroot l (Finset.mem_filter.1 hl).2 x hx)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨l, hl, h⟩ := hstar k u hu
      obtain ⟨l', hl', hl'', h'⟩ := hK.exists_mem_Ico hγ.periodic l
      exact mem_iUnion₂.2 ⟨l', Finset.mem_filter.2 ⟨Finset.mem_Ico.2 hl', hl''.trans hl⟩,
        h'.ge h⟩
  rw [hrange, hroot'] at hφ
  refine ⟨a, b, φ, _, _, ⟨hφ, fun i hi => (Finset.mem_filter.1 hi).2, hKs, hK', h0, h1, hinj,
    fun k => ⟨lt_of_le_of_ne (ha k).1.1.1 fun h => ?_, ?_, lt_of_le_of_ne (hb k).1.1.2 fun h => ?_⟩,
    fun k => (ha k).1.2, fun k => (hb k).1.2, fun k u hu hu' => ?_, fun k u hu hu' => ?_⟩, hstar,
    fun h1 h2 h3 h4 h5 => hrange ▸ hN h1 h2 h3 h4 h5⟩
  · exact hw.1 (h0 k ▸ h ▸ (ha k).1.2)
  · obtain ⟨i, rfl⟩ := hint k
    obtain ⟨x, hx, y, hy, hxy, hxB, hyB⟩ := hfinger i
    exact ((ha _).2 (hmem i x hx hxB)).trans_lt
      ((((ht i x hx).2.2 (hBw hxB)).1 y hxy).trans_le ((hb _).2 (hmem i y hy hyB)))
  · exact hw.1 (h1 k ▸ h ▸ (hb k).1.2)
  · rcases hu with hu | hu
    · exact ((ha k).2 ⟨⟨hu.1, hu.2.le.trans (ha k).1.1.2⟩, hu'⟩).not_gt hu.2
    · exact ((hb k).2 ⟨⟨(hb k).1.1.1.trans hu.1.le, hu.2⟩, hu'⟩).not_gt hu.1
  · obtain ⟨i, rfl⟩ := hint k
    obtain ⟨x, hx, rfl⟩ := hsurj i u hu
    obtain ⟨-, hxK, h⟩ := ht i x hx
    rw [← hxK] at hu'
    obtain ⟨-, -, c, hc, hd⟩ := h (hBw hu')
    obtain ⟨f, hf, hfd⟩ := hK.transverse hγ.contMDiff (fun x hx => (hB.1 x hx).1) hπ hu'
    refine ⟨f, hxK ▸ hf, fun h0 => hfd ?_⟩
    let D : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := fun y => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f y
    let y : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K (e i)) (t i x) (1 : ℝ)
    have h2 : D (γ x) y = 0 := hxK ▸ h0
    have h3 : D (γ x) (c • y) = 0 := by rw [map_smul, h2, smul_zero]
    exact (congrArg (D (γ x)) hd).trans h3

end FurtherProofs.ContactClass

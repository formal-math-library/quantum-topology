/-
Windows and far points beside the middle arc of a band path, with its potential.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners.Rectangle

/-!
# Windows beside a band path

There are window data of the fixed curves and the cores that avoid the middle arc of a band path,
with given far points, a far point in every region and two beside the arc at the height `δ / 2`.
For every function constant off the curves and a closed set that misses the windows, the values
change within a region by one potential of the sides of the arc.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBandPath.exists_windows`: the windows and the potential.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} [Nonempty (Fin d)] {K : Set S} {G : Fin d → ℝ × ℝ → S} {s j : Fin d} {ψ : ℝ × ℝ → S}
  {u₀ w₀ δ : ℝ} {a b : Fin d → Circle → S}

/-- **Windows beside a band path**, with the potential of its middle arc. -/
theorem IsBandPath.exists_windows (h : IsBandPath G (circleSet a) s j ψ u₀ w₀ δ)
    (hG : Isotopy.IsBandFamily K G) (hb : ∀ k, range (b k) = range fun u => G k (u, 0))
    (ha : IsCurveFamily a) (hbf : IsCurveFamily b) (hab : Crosses a b) {w : Set S} (hw : w.Finite)
    (hwT : w ⊆ univ \ (circleSet a ∪ circleSet b))
    (hwR : Disjoint w (pathRect ψ δ 1)) :
    ∃ (Q Kw : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) (side : S → ℤ),
      w ⊆ Q ∧ FarFloer.Signs.IsWindowData a b Q Kw circ lo hi ch q ∧
      Disjoint Kw (ψ '' ({0} ×ˢ Icc 0 1)) ∧
      ∀ D, Disjoint D Kw → ∀ f : S → ℤ,
        (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D,
          ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
        ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
          f v - f u = (side v - side u) * (f (ψ (δ / 2, δ / 2)) - f (ψ (-(δ / 2), δ / 2))) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : T2Space S := RiemannSurface.toT2Space
  have hδ := h.pos
  have hδ' := h.lt
  set T := univ \ (circleSet a ∪ circleSet b) with hT
  set A := ψ '' ({0} ×ˢ Icc 0 1) with hA
  have hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet b) :=
    ⟨isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed,
      isClosed_iUnion_of_finite fun k => (isCompact_range (hbf.continuous k)).isClosed⟩
  have hunion : T = (⋃ k, range (a k) ∪ range (b k))ᶜ := by
    rw [hT, iUnion_union_distrib, ← compl_eq_univ_sdiff]
    rfl
  have hTo : IsOpen T := isOpen_univ.sdiff (hclosed.1.union hclosed.2)
  obtain ⟨E₀, hE₀, -, hE₀off, hE₀meet⟩ :=
    Diag.exists_finite_meetsEveryRegion ha hbf hab finite_empty (empty_disjoint _)
  have hmove : ∀ e ∈ E₀, ∃ e', e' ∈ T \ A ∧ e' ∈ connectedComponentIn T e := fun e he => by
    have heT : e ∈ T := by rw [hunion]; exact fun hm => disjoint_left.1 hE₀off he hm
    by_cases heA : e ∈ A
    swap
    · exact ⟨e, ⟨heT, heA⟩, mem_connectedComponentIn heT⟩
    -- a point of the arc is moved to one side
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := heA
    obtain rfl : x = 0 := hx
    have hpre : ∀ᶠ x in 𝓝 (0 : ℝ), ψ (x, y) ∈ connectedComponentIn T (ψ (0, y)) :=
      ((h.continuousAt (h.arc_subset ⟨mem_singleton _, hy⟩)).comp
        (f := fun x : ℝ => ((x, y) : ℝ × ℝ)) (x := 0) (by fun_prop)).preimage_mem_nhds
          (hTo.connectedComponentIn.mem_nhds (mem_connectedComponentIn heT))
    have hpre' : ∀ᶠ x in 𝓝[>] (0 : ℝ), ψ (x, y) ∈ connectedComponentIn T (ψ (0, y)) :=
      nhdsWithin_le_nhds hpre
    obtain ⟨x, hx, hx0, hxδ⟩ := (hpre'.and
      (Ioo_mem_nhdsGT hδ : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 δ)).exists
    refine ⟨_, ⟨connectedComponentIn_subset _ _ hx, ?_⟩, hx⟩
    rintro ⟨q, hq, he'⟩
    obtain rfl := h.injOn (x₂ := (x, y)) (h.arc_subset hq)
      ⟨⟨by linarith, le_of_lt hxδ⟩, hy⟩ he'
    exact ne_of_gt hx0 hq.1
  choose! mv hmv hmv' using hmove
  set P : Set S := {ψ (δ / 2, δ / 2), ψ (-(δ / 2), δ / 2)} with hPdef
  have hPoff : P ⊆ T \ A := by
    have key : ∀ x, |x| ≤ δ → x ≠ 0 → ψ (x, δ / 2) ∈ T \ A := fun x hx hx0 => by
      have hy : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨⟨trivial, fun hm => hm.elim (h.notMem_of_mem hx (Ioo_subset_Icc_self hy))
        fun hmb => ?_⟩, ?_⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hmb
        rw [hb k] at hk
        obtain ⟨u, hu⟩ := hk
        exact h.apply_ne_core hG hx hy k u hu.symm
      · rintro ⟨q, hq, he⟩
        obtain rfl := h.injOn (h.arc_subset hq) ⟨abs_le.1 hx, Ioo_subset_Icc_self hy⟩ he
        exact hx0 hq.1
    rintro _ (rfl | rfl)
    · exact key _ (by rw [abs_of_pos (half_pos hδ)]; linarith) (half_pos hδ).ne'
    · exact key _ (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)
        (neg_ne_zero.2 (half_pos hδ).ne')
  set E := w ∪ P ∪ mv '' E₀ with hE
  have hEoff : E ⊆ T \ A := by
    rintro x ((hx | hx) | ⟨e, he, rfl⟩)
    · refine ⟨hwT hx, fun hxA => disjoint_left.1 hwR hx ?_⟩
      obtain ⟨p, hp, rfl⟩ := hxA
      exact ⟨p, h.arc_subset hp, rfl⟩
    · exact hPoff hx
    · exact hmv e he
  have hEmeet : ∀ x ∈ T, (connectedComponentIn T x ∩ E).Nonempty := fun x hx => by
    obtain ⟨e, he, hex⟩ := hE₀meet x (by rwa [hunion] at hx)
    have hex' : e ∈ connectedComponentIn T x := by rw [hunion]; exact hex
    refine ⟨mv e, ?_, Or.inr ⟨e, he, rfl⟩⟩
    rw [connectedComponentIn_eq hex']
    exact hmv' e he
  have hAa : Disjoint A (circleSet a) := disjoint_left.2 fun x hx hxa => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact disjoint_left.1 h.disjoint ⟨p, h.arc_subset hp, rfl⟩ hxa
  have hEfin : E.Finite :=
    (hw.union ((finite_singleton _).insert _)).union (hE₀.image _)
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, hEQ, -, hKA, hfar, hjoin⟩ :=
    FarFloer.Signs.exists_windowData_cut ha hbf hab h.isCompact_arc.isClosed hAa hEfin hEoff hEmeet
  obtain ⟨side, hside⟩ := h.exists_side hG hb hclosed (Q := Q) (Kw := Kw)
    (fun x hx => ⟨hfar.off hx, fun hxA => disjoint_left.1 hKA (hfar.subset hx) hxA⟩)
    (hEQ (Or.inl (Or.inr (Or.inl rfl)))) (hEQ (Or.inl (Or.inr (Or.inr rfl)))) hjoin
  exact ⟨Q, Kw, circ, lo, hi, ch, q, side, fun x hx => hEQ (Or.inl (Or.inl hx)), hfar, hKA, hside⟩

end FloerTheory.BorderedUniqueness.Lower

end

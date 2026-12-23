/-
The triples of a pushed frame as triples of a two-handle with their top generator.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.FrameTriple
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopLenses
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# The triples of a pushed frame

The lower circles, the meridian system and the middle family of a frame are the triple of a
two-handle on one component: the middle circle of every band is a translate of its core with two
crossings, and the middle curve of the torus crosses the meridian once.  The first top lies on top
of the generators of these two families, as the lenses of a band are classes of degree drop one.
Both hold at the basepoint of every frame with the same curves, as of a pushed frame (Ozsváth and
Szabó, Section 9 of *Holomorphic disks and three-manifold invariants: properties and applications*).

## Main results

* `FloerTheory.NegativeDefinite.isTwoHandleTriple_frame`: the triple of the handle.
* `FloerTheory.NegativeDefinite.isTopIntersectionPoint_topFirst`: its top generator.
* `FloerTheory.NegativeDefinite.frame_triples`: both at the basepoint of a frame with the same curves.
* `FloerTheory.NegativeDefinite.pushFrame_triples`: both at all basepoints of a pushed frame.
-/

open scoped Manifold ContDiff Real unitInterval
open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The values on the lower lenses vanish and those on the upper ones are one where the second
choice differs from the first: these are the corners of the two choices. -/
theorem hasCorners_choiceTuple {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}
    {a b : Fin (n + 1) → Set S} {W : Set S}
    {T : RegionTable a b W (Fin n × Bool) ((Fin n × Bool) ⊕ Unit)}
    (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hq' : ∀ j, T.quarter (.inr ()) j = none) (s : Fin n → Bool) :
    DomainBoundary.HasCorners (curveUnion a) (curveUnion b)
      (T.spread fun c => if c.2 && !(s c.1) then 1 else 0)
      (LensTable.choiceTuple T fun _ => true) (LensTable.choiceTuple T s) := by
  classical
  intro p hp
  obtain ⟨c, hc⟩ := T.crossing.surjective ⟨p, hp⟩
  obtain rfl : (T.crossing c : S) = p := congrArg Subtype.val hc
  refine ⟨T.chart c, T.straightening c, T.axes c, ?_⟩
  rw [T.alternatingSum_eq]
  obtain c | ⟨⟩ := c
  · rw [(LensTable.quarterValue_sums hq _ c).1, LensTable.count_choiceTuple,
      LensTable.count_choiceTuple]
    obtain ⟨i, _ | _⟩ := c <;> cases hs : s i <;> simp [pairValue, hs]
  · rw [LensTable.choiceTuple, LensTable.choiceTuple, DomainBoundary.count_points_mk,
      DomainBoundary.count_points_mk, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [RegionTable.quarterValue, hq', Subtype.val_injective.eq_iff, T.crossing.injective.eq_iff]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

section Members

variable {t : ℕ} (F : TriangleFrame S t) {ε : ℝ}

/-- A point of a tunnel on a meridian circle is on the circle of that tunnel. -/
theorem eq_castSucc_of_band_mem_meridianSystem {i : Fin (t + 1)} {k : Fin t} {p : ℝ × ℝ}
    (hp : |p.2| < 1) (h : F.band k p ∈ range (F.meridianSystem i)) : i = k.castSucc := by
  induction i using Fin.lastCases with
  | last =>
    rw [meridianSystem, Fin.snoc_last, range_meridian] at h
    obtain ⟨v, e⟩ := h
    exact absurd e.symm (F.band_ne_torus k p hp _ (F.meridian_mem_cross v))
  | cast i =>
    rw [meridianSystem, Fin.snoc_castSucc, F.range_band_graph i fun _ => rfl] at h
    obtain ⟨s, e⟩ := h
    rw [F.band_disjoint i k (s, 0) p (by simp) hp e]

/-- A point of a tunnel on a middle circle is on the circle of that tunnel. -/
theorem eq_castSucc_of_band_mem_middleSystem (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius)
    {i : Fin (t + 1)} {k : Fin t} {p : ℝ × ℝ} (hp : |p.2| < 1)
    (h : F.band k p ∈ range (F.middleSystem hε (by linarith) i)) : i = k.castSucc := by
  obtain ⟨v, hv⟩ := h
  induction i using Fin.lastCases with
  | last =>
    simp only [middleSystem, Fin.snoc_last, graphCircle, Manifold.circleDescent] at hv
    exact absurd hv.symm (F.band_ne_torus k p hp _
      (diagonalHeight_mem_cross (by norm_num) (by norm_num) hε (by linarith) (by norm_num)
        (by norm_num) hr _))
  | cast i =>
    simp only [middleSystem, Fin.snoc_castSucc, graphCircle, Manifold.circleDescent] at hv
    rw [F.band_disjoint i k _ p (abs_middleGraph_lt hε (by linarith) _) hp hv]

/-- The crossing on the torus is on the last meridian circle alone. -/
theorem eq_last_of_torus_mem_meridianSystem {i : Fin (t + 1)}
    (h : F.torus (0, 3 / 10 * ε) ∈ range (F.meridianSystem i)) : i = Fin.last t := by
  induction i using Fin.lastCases with
  | last => rfl
  | cast i =>
    rw [meridianSystem, Fin.snoc_castSucc, F.range_band_graph i fun _ => rfl] at h
    obtain ⟨s, e⟩ := h
    exact absurd e (F.band_ne_torus i (s, 0) (by simp) _ (F.meridian_mem_cross _))

/-- The crossing on the torus is on the last middle circle alone. -/
theorem eq_last_of_torus_mem_middleSystem (hε : 0 < ε) (hε' : ε < 1 / 2) {i : Fin (t + 1)}
    (h : F.torus (0, 3 / 10 * ε) ∈ range (F.middleSystem hε (by linarith) i)) :
    i = Fin.last t := by
  obtain ⟨v, hv⟩ := h
  induction i using Fin.lastCases with
  | last => rfl
  | cast i =>
    simp only [middleSystem, Fin.snoc_castSucc, graphCircle, Manifold.circleDescent] at hv
    exact absurd hv (F.band_ne_torus i _ (abs_middleGraph_lt hε (by linarith) _) _
      (F.meridian_mem_cross _))

/-- A meridian circle meets only the middle circle of its own tunnel or torus, in one point on
the torus and in the two points of the core at the angles `0` and `π` in a tunnel. -/
theorem meridian_inter_middle (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) :
    (∀ i j, j ≠ i → Disjoint (range (F.meridianSystem i))
      (range (F.middleSystem hε (by linarith) j))) ∧
    (range (F.meridianSystem (Fin.last t)) ∩
        range (F.middleSystem hε (by linarith) (Fin.last t))).ncard = 1 ∧
    ∀ k : Fin t, (range (F.meridianSystem k.castSucc) ∩
        range (F.middleSystem hε (by linarith) k.castSucc)).ncard = 2 := by
  have hε1 : ε ≤ 1 := by linarith
  have hmem : ∀ {i j p}, p ∈ range (F.meridianSystem i) → p ∈ range (F.middleSystem hε hε1 j) →
      (∃ k s, Real.sin s = 0 ∧ p = F.band k (s, 0) ∧ i = k.castSucc ∧ j = k.castSucc) ∨
        (p = F.torus (0, 3 / 10 * ε) ∧ i = Fin.last t ∧ j = Fin.last t) := fun {i j p} hb hc => by
    rcases F.mem_meridian_middle hε hε' hr
      ⟨mem_iUnion.2 ⟨i, hb⟩, mem_iUnion.2 ⟨j, hc⟩⟩ with ⟨k, s, hs, rfl⟩ | rfl
    · exact Or.inl ⟨k, s, hs, rfl, eq_castSucc_of_band_mem_meridianSystem F (by simp) hb,
        eq_castSucc_of_band_mem_middleSystem F hε hε' hr (by simp) hc⟩
    · exact Or.inr ⟨rfl, eq_last_of_torus_mem_meridianSystem F hb,
        eq_last_of_torus_mem_middleSystem F hε hε' hc⟩
  refine ⟨fun i j hji => disjoint_left.2 fun p hb hc => ?_, ?_, fun k => ?_⟩
  · rcases hmem hb hc with ⟨k, s, -, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact hji rfl
  · rw [ncard_eq_one]
    refine ⟨F.torus (0, 3 / 10 * ε), Subset.antisymm (fun p hp => ?_) (singleton_subset_iff.2
      ⟨?_, (F.torus_mem_middle hε hε1).1⟩)⟩
    · rcases hmem hp.1 hp.2 with ⟨k, s, -, -, hk, -⟩ | ⟨e, -, -⟩
      · exact absurd hk.symm (Fin.castSucc_ne_last k)
      · exact e
    · rw [meridianSystem, Fin.snoc_last, range_meridian]
      exact ⟨_, rfl⟩
  · have hne : F.band k (0, 0) ≠ F.band k (π, 0) := fun e => by
      obtain ⟨-, l, hl⟩ := (F.isBand k).injective (0, 0) (π, 0) (by simp) (by simp) e
      have h2 : (2 * l + 1 : ℤ) = (0 : ℤ) := by
        have hl' : ((2 * l + 1 : ℤ) : ℝ) * π = 0 := by push_cast; simp only at hl; linarith
        exact_mod_cast (mul_eq_zero.1 hl').resolve_right Real.pi_pos.ne'
      omega
    rw [← ncard_pair hne]
    refine congrArg ncard (Subset.antisymm (fun p hp => ?_) ?_)
    · rcases hmem hp.1 hp.2 with ⟨k', s, hs, rfl, hk, -⟩ | ⟨-, hk, -⟩
      · obtain rfl := Fin.castSucc_injective t hk
        obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.1 hs
        have hper : Periodic (fun u => F.band k (u, (0 : ℝ))) (2 * π) := fun u =>
          (F.isBand k).periodic u 0
        rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
        · left
          rw [show (((2 * l : ℤ)) : ℝ) * π = 0 + l * (2 * π) by push_cast; ring]
          exact (hper.int_mul l) 0
        · right
          rw [show (((2 * l + 1 : ℤ)) : ℝ) * π = π + l * (2 * π) by push_cast; ring]
          exact (hper.int_mul l) π
      · exact absurd hk (Fin.castSucc_ne_last k)
    · rintro _ (rfl | rfl) <;>
        refine ⟨?_, ?_⟩ <;>
        simp only [meridianSystem, middleSystem, Fin.snoc_castSucc] <;>
        exact F.mem_range_graphCircle_band k (fun s => by simp) (by simp)

end Members

variable [RiemannSurface S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The middle family is subordinate to the meridian system**: one framing and translates. -/
theorem hasSubordinatePosition_frame (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    HasSubordinatePosition F.meridianSystem (F.middleSystem hε hε') F.base 1 := by
  obtain ⟨hdisj, hone, htwo⟩ := meridian_inter_middle F hε h.lt_half h.le_radius
  refine ⟨Equiv.refl _, {Fin.last t}, Finset.card_singleton _, hdisj,
    fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hone, fun i hi => ?_⟩
  induction i using Fin.lastCases with
  | last => simp at hi
  | cast k =>
    have hper : ∀ r : ℝ, Periodic (fun s => F.band k (s, r * (ε * Real.sin s))) (2 * π) :=
      fun r => (F.isBand k).periodic_graph fun s => by simp
    set H : I × Circle → S :=
      fun p => circleDescent (fun s => F.band k (s, (p.1 : ℝ) * (ε * Real.sin s))) p.2 with hH
    have h1 : (fun u => H (1, u)) = F.middleSystem hε hε' k.castSucc := funext fun u => by
      simp [hH, middleSystem, graphCircle, Manifold.circleDescent]
    refine ⟨htwo k, H, ?_, fun u => ?_, ?_, ?_, fun p => ?_⟩
    · refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap
          |>.continuous_iff.2 ?_
      have hc : Continuous fun p : I × ℝ => F.band k (p.2, (p.1 : ℝ) * (ε * Real.sin p.2)) :=
        (F.isBand k).contMDiff.continuous.comp (by fun_prop)
      exact hc.congr fun p => (circleDescent_exp (hper p.1) p.2).symm
    · simp [hH, meridianSystem, graphCircle, Manifold.circleDescent]
    · rw [h1]
      exact (F.isSmoothEmbedding_middleSystem hε (by linarith [h.lt_half]) h.le_radius
        k.castSucc).isEmbedding.injective
    · rw [h1]
      rfl
    · obtain ⟨r, u⟩ := p
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      have hy : |(r : ℝ) * (ε * Real.sin s)| < 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg r.2.1, abs_of_pos hε]
        have := h.lt_half
        nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s), r.2.1, r.2.2,
          mul_le_mul r.2.2 (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one s))
            (by positivity) zero_le_one]
      have hy1 : |(r : ℝ) * (ε * Real.sin s)| < 1 := by linarith
      have e : H (r, Circle.exp s) = F.band k (s, (r : ℝ) * (ε * Real.sin s)) :=
        circleDescent_exp (hper r) s
      rw [e]
      rintro (hz | hm | hm)
      · exact F.base_outside (Or.inl (mem_iUnion.2 ⟨k, _, hy, hz⟩))
      · obtain hm | hm := hm
        · exact hm
        · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
          exact hj (eq_castSucc_of_band_mem_meridianSystem F hy1 hm)
      · obtain hm | hm := hm
        · exact hm
        · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
          exact hj (eq_castSucc_of_band_mem_middleSystem F hε h.lt_half h.le_radius hy1 hm)

variable [CompactSpace S]

/-- **The triple of a frame is that of a two-handle** on one component. -/
theorem isTwoHandleTriple_frame (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) :
    IsTwoHandleTriple F.lower F.meridianSystem (F.middleSystem hε hε') F.base 1 :=
  ⟨isPointedTriple_frame h hS hc, hasSubordinatePosition_frame h⟩

variable [Nonempty S]

/-- **The first top is the top generator** of the meridian system and the middle family: to the
choice of the crossings at the angle `π` in some tunnels a class of lenses drops by their
number. -/
theorem isTopIntersectionPoint_topFirst (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε16 : ε < 1 / 16) (hεr : ε ≤ F.radius / 2)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) :
    IsTopIntersectionPoint (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') F.base
      (F.topFirst ε) := by
  refine ⟨F.topFirst_mem hε hε', fun θ hθ => ?_⟩
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := h.exists_table_topFirst hε16 hεr
  set D := (F.quadruple h hS hc).pair 1 2 (by decide)
  have hmeridian : ∀ c : Fin t × Bool,
      (T.crossing (.inl c) : S) ∈ range (F.meridianSystem c.1.castSucc) := fun c => by
    rw [hcr]
    simp only [meridianSystem, Fin.snoc_castSucc]
    exact F.mem_range_graphCircle_band c.1 (fun _ => rfl) rfl
  have hlast : (T.crossing (.inr ()) : S) ∈ range (F.meridianSystem (Fin.last t)) := by
    rw [hcq, meridianSystem, Fin.snoc_last, range_meridian]
    exact ⟨_, rfl⟩
  obtain ⟨s, rfl⟩ := LensTable.exists_eq_choiceTuple T
    (a := range ∘ F.meridianSystem) (fun k l hkl => D.lower_disjoint hkl) hmeridian hlast hθ
  have htop : F.topFirst ε = LensTable.choiceTuple T fun _ => true := by
    simp [LensTable.choiceTuple, TriangleFrame.topFirst, hcr, hcq, Isotopy.cornerAngle]
  have hoff : F.base ∈ offCurves (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') := by
    obtain ⟨-, n₁, n₂, -⟩ := h.base_notMem
    rintro (hm | hm)
    exacts [n₁ hm, n₂ hm]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    obtain ⟨φ, f, hf, hμ, hw, -⟩ :=
      h.exists_periodicClass_topFirst hε16 hεr hS hc (fun i => i.elim0)
    have e : LensTable.choiceTuple T s = F.topFirst ε := by
      rw [htop]
      exact congrArg _ (funext fun i => i.elim0)
    rw [e]
    exact ⟨φ, 0, 0, hμ, (hf F.base hoff 0).2 hw.symm,
      by simp [degreeDrop]⟩
  · set v : Fin t × Bool → ℤ := fun c => if c.2 && !(s c.1) then 1 else 0 with hv
    set x : D.Generator := ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
    set y : D.Generator := ⟨LensTable.choiceTuple T s, hθ⟩
    obtain ⟨φ, hφ⟩ := D.exists_isDomain_of_hasCorners (Nat.succ_le_succ ht) x y
      (fun p hp r hr => T.spread_constant v p hp r hr)
      (show DomainBoundary.HasCorners _ _ (T.spread v) (F.topFirst ε) (LensTable.choiceTuple T s) by
        rw [htop]; exact hasCorners_choiceTuple hT hT' s)
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := x) (y := y) φ
    have h4 : (μ : ℚ) = ((∑ i, pairValue v i : ℤ) : ℚ) :=
      (D.maslovIndex_eq_measures x y hμ hφ).trans (by
        show eulerMeasure (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') (T.spread v) +
          pointMeasure (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') (T.spread v)
            (F.topFirst ε) + pointMeasure (range ∘ F.meridianSystem)
            (range ∘ F.middleSystem hε hε') (T.spread v) (LensTable.choiceTuple T s) = _
        rw [htop]
        exact LensTable.measures_choiceTuple hT hT' v _ _)
    have hnn : 0 ≤ μ := by
      rw [show μ = ∑ i, pairValue v i by exact_mod_cast h4]
      exact Finset.sum_nonneg fun i _ => by
        simp only [pairValue, hv]
        split_ifs <;> norm_num
    refine ⟨φ, μ, 0, hμ, (hφ F.base hoff 0).2
      (T.spread_eq_zero v (mem_range_self (0 : Fin 1))
        (mem_connectedComponentIn (D.w_notMem (0 : Fin 1)))).symm, ?_⟩
    simpa [degreeDrop] using hnn

omit [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The frame triple at one basepoint is off its three families. -/
theorem base_mem_offTriple_frame (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    F.base ∈ offTriple F.lower F.meridianSystem (F.middleSystem hε hε') := by
  obtain ⟨n₀, n₁, n₂, -⟩ := h.base_notMem
  rintro ((hm | hm) | hm)
  exacts [n₀ hm, n₁ hm, n₂ hm]

/-- If the frame `G` has the curves and the first top of the frame `F`, then at the basepoint of `G`
the triple of `F` is a triple of a two-handle off which the basepoint lies, and the first top is its
top generator. -/
theorem frame_triples {F G : TriangleFrame S t} (hlower : G.lower = F.lower)
    (hmeridian : G.meridianSystem = F.meridianSystem)
    (hmiddle : G.middleSystem hε hε' = F.middleSystem hε hε')
    (htop : G.topFirst ε = F.topFirst ε)
    (hs : G.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16) (hεr : ε ≤ G.radius / 2)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet (G.families hε hε' k))ᶜ) :
    IsPointedTriple F.lower F.meridianSystem (F.middleSystem hε hε') G.base ∧
      G.base ∈ offTriple F.lower F.meridianSystem (F.middleSystem hε hε') ∧
      IsTwoHandleTriple F.lower F.meridianSystem (F.middleSystem hε hε') G.base 1 ∧
      IsTopIntersectionPoint (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') G.base
        (F.topFirst ε) := by
  rw [← hlower, ← hmeridian, ← hmiddle, ← htop]
  exact ⟨isPointedTriple_frame hs hS hc, base_mem_offTriple_frame hs,
    isTwoHandleTriple_frame hs hS hc, isTopIntersectionPoint_topFirst hs hε16 hεr hS hc⟩

open FloerAnalysis.Winding in
/-- **The triples at all basepoints of a pushed frame**: at the basepoint of `i` turns the triple of
the frame of `m` turns is a triple of a two-handle off which the basepoint lies, and the first top
is its top generator. -/
theorem pushFrame_triples {a : ℕ} {w : ℝ} (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a)
    (hia : i ≤ a) (hs : (h.frame ha hia).IsSmall Q K circ lo hi ch q hε hε') (hεw : 4 * ε ≤ w)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ) :
    IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) ∧
      pushPoint F w a i ∈ offTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') ∧
      IsTwoHandleTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) 1 ∧
      IsTopIntersectionPoint (range ∘ (h.frame ha hm).meridianSystem)
        (range ∘ (h.frame ha hm).middleSystem hε hε') (pushPoint F w a i)
        ((h.frame ha hm).topFirst ε) := by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  exact frame_triples (F := h.frame ha hm) (G := h.frame ha hia) rfl rfl rfl rfl hs (by linarith)
    (show ε ≤ w / 2 by linarith) hS hc

end FloerTheory.NegativeDefinite

end

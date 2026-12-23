import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.LongitudeStrands
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.ShearedFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.CoreCoordinates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Tunnel.Frame

/-!
# The twisted frames

A positively oriented tube has a frame `F` with coordinates `A` and at least one tunnel, a width
`W₀`, a small offset `c` and strands of the lower circles across `|x.2| < W₀`.  For every width
`W ≤ W₀` every large negative framing `N` has, on the same surface with the same lower circles and
bands, a frame of the tube round the new core of the `N` surgery with coordinates
`x ↦ A (x.2 + c + N * step x.1, -x.1)`.  The step climbs within `W` of the integers, so the
meridian `x.1 = 0` is in the middle of the turns.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_twistedFrames`: the frames.
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Diag
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

/-- Some small offset moves finitely many levels off a finite set modulo one. -/
theorem exists_offset {Z E : Set ℝ} (hZ : Z.Countable) (hE : E.Countable) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo (0 : ℝ) η, ∀ e ∈ E, ∀ j : ℤ, c + e + j ∉ Z := by
  have hbad : (⋃ e ∈ E, ⋃ j : ℤ, (fun z => z - e - j) '' Z).Countable :=
    hE.biUnion fun e _ => countable_iUnion fun j => hZ.image _
  obtain ⟨c, hc, hcb⟩ := not_subset.1 fun h : Ioo (0 : ℝ) η ⊆ _ =>
    (Cardinal.Real.Ioo_countable_iff (x := (0 : ℝ)) (y := η)).not.2 (not_le.2 hη) (hbad.mono h)
  exact ⟨c, hc, fun e he j hm => hcb (mem_biUnion he (mem_iUnion.2 ⟨j, _, hm, by ring⟩))⟩

/-- **The twisted frames** of the surgeries with large negative framing. -/
theorem exists_twistedFrames (hT : T.PreservesOrientation oY) :
    ∃ (n : ℕ) (φ : Fin n → E3 → Y) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y) (S : Type)
      (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S) (_ : Nonempty S)
      (_ : CompactSpace S) (_ : ConnectedSpace S) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
      (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (a₀ θ₀ R : ℝ) (F : TriangleFrame S n) (W₀ c L : ℝ) (m : ℕ)
      (circ : Fin m → Fin (n + 1)) (gam : Fin m → ℝ → ℝ),
      0 < n ∧ IsTunnelCharts T.closedTube φ ∧ IsSmoothHandlebody (n + 1) (tunnelExterior T φ) ∧
      SurfaceCollar oY T φ oX C ∧
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      oS.Preserves oX Φ ∧ _root_.Surface.IsOfType S (n + 1) 0 0 ∧
      IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus ∧ F.radius ≤ R ∧
      (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
        ((level C ∘ Φ) '' range (F.lower k))) ∧
      F.IsAuxGeneric ∧
      0 < W₀ ∧ 4 * W₀ < F.radius ∧ |c| < F.radius / 2 ∧ 0 ≤ L ∧
      (∀ e ∈ ({0, 1 / 2} : Set ℝ), ∀ x : ℝ × ℝ, |x.1| ≤ W₀ → |x.2| ≤ W₀ →
        F.torus (c + e + x.1, x.2) ∉ circleSet F.lower) ∧
      ∀ W, 0 < W → W ≤ W₀ →
      (∀ p, ∃ η, IsStrand F.torus F.lower (circ p) (gam p 0) η W L (gam p)) ∧
      (∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
        ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j) ∧
      ∃ N₀ : ℕ, ∀ N : ℤ, N ≤ -(N₀ : ℤ) → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
        IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => 1) oM →
        ∃ (K' : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K') (ψ : Fin n → E3 → M) (C' : X × ℝ → M)
          (a₁ θ₁ R₁ : ℝ) (G : TriangleFrame S n),
          T'.PreservesOrientation oM ∧
          (∃ (E : Filling oM T' 0 1 (-1) 0 Y oY) (γ : ℝ → ℝ),
            range E.e = (K.complement : Set Y) ∧ ContDiff ℝ ∞ γ ∧
            (∀ a, γ (a + 2 * π) = γ a + N * (2 * π)) ∧
            ∀ a w, E.h (a, w) =
              T 0 (-a, Complex.exp ((γ (-a) : ℂ) * Complex.I) * (starRingEnd ℂ) w)) ∧
          (∀ {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace E3 M₁] [IsManifold (𝓡 3) ∞ M₁]
            (o₁ : Manifold.Orientation (𝓡 3) M₁),
            IsOrientedDehnSurgery oY T (fun _ => N - 1) (fun _ => 1) o₁ →
              IsOrientedDehnSurgery oM T' (fun _ => 1) (fun _ => 1) o₁) ∧
          IsTunnelCharts T'.closedTube ψ ∧ IsSmoothHandlebody (n + 1) (tunnelExterior T' ψ) ∧
          SurfaceCollar oM T' ψ oX C' ∧
          IsTriangleCoordinates T' ψ (level C' ∘ Φ) a₁ θ₁ R₁ G.band G.torus ∧ G.radius ≤ R₁ ∧
          (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T' ψ)
            ((level C' ∘ Φ) '' range (G.lower k))) ∧
          G.IsAuxGeneric ∧ G.lower = F.lower ∧ G.band = F.band ∧ G.radius ≤ W / 4 ∧
          (G.torus = fun x =>
            F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1)) ∧
          G.base = G.torus (3 * G.radius / 4, 3 * G.radius / 4) ∧
          (∀ x : ℝ × ℝ, |x.1| < W →
            IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G.torus x ∧
            0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G.torus x ((1 : ℝ), (0 : ℝ)))
              (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G.torus x ((0 : ℝ), (1 : ℝ))) ∧
            (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
            ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
              (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j) := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S, _, _, _, _, _, _, oS, Φ, a₀, θ₀, R, F, hn, hφ, hH, hC,
    hoS, hΦ, H, hFr, hαD, haux⟩ := exists_triangleFrame_pos (oY := oY) hT
  have hS := (hC.isOfType hT hφ hH).of_homeomorph Φ.symm.toHomeomorph
  have hr := F.radius_pos
  have hr2 := F.radius_lt
  -- the offset, the width and the number of turns
  obtain ⟨δ, hδ, hδr, L', hslope⟩ := exists_hasStripSlope F
  obtain ⟨c, ⟨hc0, hcδ⟩, hgen⟩ := exists_offset
    (Z := {u ∈ Icc (0 : ℝ) 1 | F.torus (u, 0) ∈ circleSet F.lower})
    (E := {0, 1 / 2, middleStep (1 / 8) (19 / 40), 1 / 2 + middleStep (1 / 8) (19 / 40)})
    F.finite_longitude_crossings.countable (to_countable _) hδ
  have hoff : ∀ e ∈ ({0, 1 / 2, middleStep (1 / 8) (19 / 40),
      1 / 2 + middleStep (1 / 8) (19 / 40)} : Set ℝ),
      F.torus (c + e, 0) ∉ circleSet F.lower := fun e he hm =>
    hgen e he (-⌊c + e⌋) ⟨⟨by push_cast; linarith [Int.floor_le (c + e)],
      by push_cast; linarith [Int.lt_floor_add_one (c + e)]⟩, by
        rwa [F.torus_eq_of_sub (x := (c + e + ((-⌊c + e⌋ : ℤ) : ℝ), (0 : ℝ))) (y := (c + e, 0))
          ⟨-⌊c + e⌋, by push_cast; ring⟩ ⟨0, by simp⟩]⟩
  have hcl : IsClosed (circleSet F.lower) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (F.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  have hsq : ∀ e ∈ ({0, 1 / 2} : Set ℝ), ∃ s > 0, ∀ x : ℝ × ℝ, |x.1| < s → |x.2| < s →
      F.torus (c + e + x.1, x.2) ∉ circleSet F.lower := fun e he => by
    have hlim : ContinuousAt (fun x : ℝ × ℝ => F.torus (c + e + x.1, x.2)) 0 :=
      ContinuousAt.comp (g := F.torus) (f := fun x : ℝ × ℝ => (c + e + x.1, x.2))
        (F.torus_isLocalDiffeomorphAt (c + e + (0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2)
          (by simpa using F.longitude_mem_cross (c + e))).contMDiffAt.continuousAt (by fun_prop)
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 (hlim.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds (by
        simpa using hoff e (by rcases he with rfl | rfl <;> simp))))
    refine ⟨s, hs, fun x h1 h2 => hball (show x ∈ Metric.ball 0 s from ?_)⟩
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt h1 h2
  obtain ⟨s₀, hs₀, hsq₀⟩ := hsq 0 (Or.inl rfl)
  obtain ⟨s₁, hs₁, hsq₁⟩ := hsq (1 / 2) (Or.inr rfl)
  obtain ⟨W₁, hW₁, -, L, m, circ, gam, hL, hstrands⟩ := F.exists_longitude_strands
  set W₀ := min W₁ (min (F.radius / 8) (min (s₀ / 2) (s₁ / 2)))
  have hW₀ : 0 < W₀ := lt_min hW₁ (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hW8 : W₀ ≤ F.radius / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hWs₀ : W₀ ≤ s₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hWs₁ : W₀ ≤ s₁ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsquare₀ : ∀ e ∈ ({0, 1 / 2} : Set ℝ), ∀ x : ℝ × ℝ, |x.1| ≤ W₀ → |x.2| ≤ W₀ →
      F.torus (c + e + x.1, x.2) ∉ circleSet F.lower := fun e he x h1 h2 => by
    rcases he with rfl | rfl
    exacts [hsq₀ x (by linarith) (by linarith), hsq₁ x (by linarith) (by linarith)]
  have hcr : |c| < F.radius / 2 := by rw [abs_of_pos hc0]; linarith
  refine ⟨n, φ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX,
    C, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oS, Φ, a₀, θ₀, R, F, W₀, c, L, m, circ, gam, hn, hφ, hH, hC, hoS, hΦ, hS, H, hFr, hαD, haux,
    hW₀, by linarith, hcr, hL, hsquare₀, fun W hW hWW => ?_⟩
  have hW2 : W < 1 / 2 := by linarith
  obtain ⟨hstr, hall⟩ := hstrands W hW (hWW.trans (min_le_left _ _))
  have hsquare : ∀ e ∈ ({0, 1 / 2} : Set ℝ), ∀ x : ℝ × ℝ, |x.1| ≤ W → |x.2| ≤ W →
      F.torus (c + e + x.1, x.2) ∉ circleSet F.lower := fun e he x h1 h2 =>
    hsquare₀ e he x (h1.trans hWW) (h2.trans hWW)
  obtain ⟨N₀, hN₀⟩ := exists_step_slope hW hW2 hW L
  refine ⟨hstr, hall, N₀, fun N hN M _ _ _ _ oM hM => ?_⟩
  -- the twist
  set step := Real.periodicStep 0 (2 * W) id with hstep
  set g : ℝ → ℝ := fun u => c + N * step u with hg
  have hstepC : ContDiff ℝ ∞ step := contDiff_periodicStep_id hW hW2
  have hgC : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hstepC)
  have hgadd : ∀ u (k : ℤ), g (u + k) = g u + N * k := fun u k => by
    simp only [hg, hstep, Real.periodicStep_add_int]
    ring
  have hint : ∀ u : ℝ, (∀ i : ℤ, W ≤ |u - i|) → (∃ i : ℤ, g u = c + N * i) ∧ deriv g u = 0 :=
    fun u hu => by
      obtain ⟨i, hi, hd⟩ := exists_periodicStep_id_eventuallyEq_int hW hW2 hu
      exact ⟨⟨i, by simp only [hg, hstep, hi]⟩,
        by simpa [hg] using ((hd.const_mul (N : ℝ)).const_add c).deriv⟩
  -- the places the twist takes the square about the crossing
  obtain ⟨e₀, he₀, k₀, hk₀⟩ : ∃ e₀ ∈ ({0, 1 / 2} : Set ℝ), ∃ k₀ : ℤ, g 0 = c + e₀ + k₀ := by
    have h0 : step 0 = 1 / 2 := by
      rw [hstep, periodicStep_id_eq hW hW2 0 (by simp; linarith)]
      have hh : (0 - -W) / (W - -W) = 1 / 2 := by field_simp; ring
      simp only [Int.cast_zero, sub_zero, zero_add, Real.smoothStep, hh, Real.smoothTransition,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      field_simp
      ring
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' N
    · exact ⟨0, Or.inl rfl, k, by simp only [hg, h0, hk]; push_cast; ring⟩
    · exact ⟨1 / 2, Or.inr rfl, k, by simp only [hg, h0, hk]; push_cast; ring⟩
  obtain ⟨η, hη, hgη⟩ := Metric.continuousAt_iff.1
    (hgC.continuous.continuousAt (x := (0 : ℝ))) (W / 2) (half_pos hW)
  set r := min (W / 4) (η / 2) with hrdef
  have hr0 : 0 < r := lt_min (by linarith) (half_pos hη)
  have hrW : r ≤ W / 4 := min_le_left _ _
  have hcross : ∀ x : ℝ × ℝ, ((∃ i : ℤ, |x.1 - i| < W) ∨ x ∈ cross r) →
      (x.2 + g x.1, -x.1) ∈ cross F.radius := fun x hx => by
    by_cases hin : ∃ i : ℤ, |x.1 - i| < W
    · obtain ⟨i, hi⟩ := hin
      refine mem_cross.2 (Or.inr ⟨-i, ?_⟩)
      rw [show -x.1 - ((-i : ℤ) : ℝ) = -(x.1 - i) by push_cast; ring, abs_neg]
      linarith
    · have hx' := (mem_cross.1 (hx.resolve_left hin))
      push Not at hin
      obtain ⟨j, hj⟩ := hx'.resolve_left fun ⟨i, hi⟩ => by linarith [hin i]
      obtain ⟨⟨i, hi⟩, -⟩ := hint x.1 hin
      refine mem_cross.2 (Or.inl ⟨j + N * i, ?_⟩)
      rw [hi, show x.2 + (c + N * i) - ((j + N * i : ℤ) : ℝ) = (x.2 - j) + c by push_cast; ring]
      calc |x.2 - j + c| ≤ |x.2 - j| + |c| := abs_add_le _ _
        _ < F.radius := by linarith
  obtain ⟨K', T', ψ, C', hT', hY, hsurg, hψ, hψH, hC', H', hdisc⟩ :=
    exists_coreCoordinates hT hφ hH hC H hgC (N := N) (fun u => by simpa using hgadd u 1) hr0
      (by linarith) (fun x hx => mem_cross.2 ((mem_cross.1 (hcross x (Or.inr hx))).imp
        (fun ⟨i, hi⟩ => ⟨i, hi.trans_le hFr⟩) fun ⟨i, hi⟩ => ⟨i, hi.trans_le hFr⟩)) hM
  -- the square and the points of the meridian
  have hzero : ∀ v : ℝ, F.torus (v + g 0, -0) = F.torus (c + (e₀ + v), 0) := fun v =>
    F.torus_eq_of_sub ⟨k₀, by rw [hk₀]; ring⟩ ⟨0, by simp⟩
  have hsquare' : ∀ x : ℝ × ℝ, |x.1| ≤ r → |x.2| ≤ r →
      F.torus (x.2 + g x.1, -x.1) ∉ circleSet F.lower := fun x h1 h2 => by
    have hd := hgη (x := x.1) (by
      rw [Real.dist_eq, sub_zero]
      linarith [min_le_right (W / 4) (η / 2)])
    rw [Real.dist_eq] at hd
    rw [F.torus_eq_of_sub (x := (x.2 + g x.1, -x.1))
      (y := (c + e₀ + (x.2 + (g x.1 - g 0)), -x.1)) ⟨k₀, by rw [hk₀]; ring⟩ ⟨0, by simp⟩]
    refine hsquare e₀ he₀ (x.2 + (g x.1 - g 0), -x.1) ((abs_add_le _ _).trans ?_) ?_
    · linarith
    · rw [abs_neg]; linarith
  have hb : (3 * r / 4, 3 * r / 4) ∈ cross r := mem_cross.2 (Or.inl ⟨0, by
    rw [Int.cast_zero, sub_zero, abs_of_pos (by linarith)]; linarith⟩)
  have hband : ∀ i (p : ℝ × ℝ), |p.2| < 1 → ∀ x : ℝ × ℝ,
      ((∃ i : ℤ, |x.1 - i| < W) ∨ x ∈ cross r) → F.band i p ≠ F.torus (x.2 + g x.1, -x.1) :=
    fun i p hp x hx => F.band_ne_torus i p hp _ (hcross x hx)
  have hinj : ∀ x y : ℝ × ℝ, ((∃ i : ℤ, |x.1 - i| < W) ∨ x ∈ cross r) →
      ((∃ i : ℤ, |y.1 - i| < W) ∨ y ∈ cross r) →
      F.torus (x.2 + g x.1, -x.1) = F.torus (y.2 + g y.1, -y.1) →
      (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j := fun x y hx hy e => by
    obtain ⟨⟨j, hj⟩, i, hi⟩ := F.torus_injective _ (hcross x hx) _ (hcross y hy) e
    dsimp only at hi hj
    refine ⟨⟨-i, by push_cast; linarith⟩, j + N * i, ?_⟩
    have := hgadd x.1 i
    rw [show x.1 + i = y.1 by linarith] at this
    push_cast
    linarith
  let G : TriangleFrame S n :=
    { lower := F.lower, band := F.band, torus := fun x => F.torus (x.2 + g x.1, -x.1)
      radius := r, base := F.torus (3 * r / 4 + g (3 * r / 4), -(3 * r / 4))
      radius_pos := hr0, radius_lt := by linarith
      lower_isSmoothEmbedding := F.lower_isSmoothEmbedding, lower_disjoint := F.lower_disjoint
      isBand := F.isBand, band_pos := F.band_pos, band_disjoint := F.band_disjoint
      torus_periodic := H'.periodic
      torus_isLocalDiffeomorphAt := H'.isLocalDiffeomorphAt
      torus_injective := H'.injective
      torus_pos := H'.torus_pos
      band_ne_torus := fun i p hp x hx => hband i p hp x (Or.inr hx)
      lower_transverse_core := F.lower_transverse_core
      lower_transverse_meridian := fun k θ v e =>
        twisted_transverse_meridian ((hgC.differentiable (by simp)) 0).hasDerivAt k θ v e
      lower_transverse_longitude := fun k θ u e =>
        twisted_transverse_longitude hgC (by linarith) (le_of_lt (by rwa [abs_of_pos hc0]))
          (by linarith) hslope hstr (fun x hx hm => (hall x hx hm).exists) hint
          (fun u i hi hm => ?_) k θ u e
      lower_avoids := hsquare'
      lower_avoids_phases := F.lower_avoids_phases
      lower_isPreconnected := F.lower_isPreconnected
      base_notMem := hsquare' (3 * r / 4, 3 * r / 4) (by rw [abs_of_pos] <;> linarith)
        (by rw [abs_of_pos] <;> linarith)
      base_outside := ?_
      outside_isPreconnected :=
        H'.isPreconnected_outside hC' hψ (half_pos hr0) (half_lt_self hr0) }
  rotate_left
  · -- steepness
    have hd : HasDerivAt g (N * deriv step u) u :=
      (((hstepC.differentiable (by simp)) u).hasDerivAt.const_mul (N : ℝ)).const_add c
    rw [hd.deriv]
    refine hN₀ N (le_trans (by omega) (neg_le_abs N)) u fun j => le_of_not_gt fun hlt => ?_
    rw [F.torus_eq_of_sub (x := (g u, -u)) (y := (c + 0 + (N * step u - j), -(u - i)))
      ⟨j, by simp only [hg]; ring⟩ ⟨-i, by push_cast; ring⟩] at hm
    exact hsquare 0 (Or.inl rfl) (N * step u - j, -(u - i)) hlt.le
      (by rw [abs_neg]; exact hi.le) hm
  · rintro (hm | ⟨x, hx, e⟩)
    · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
      exact hband i p ((show |p.2| < 1 / 2 from hp).trans (by norm_num)) _ (Or.inr hb) e
    · have hxr : x ∈ cross r := mem_cross.2 ((mem_cross.1 hx).imp
        (fun ⟨i, hi⟩ => ⟨i, hi.trans_le (by linarith)⟩)
        fun ⟨i, hi⟩ => ⟨i, hi.trans_le (by linarith)⟩)
      obtain ⟨⟨i, hi⟩, j, hj⟩ := H'.injective x hxr _ hb e
      have far : ∀ k : ℤ, ¬|3 * r / 4 + k| < r / 2 := fun k hk => by
        obtain ⟨k1, k2⟩ := abs_lt.1 hk
        have a : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
        have b : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
        omega
      dsimp only at hi hj
      rcases mem_cross.1 hx with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine far (i - k) ?_
        rwa [Int.cast_sub, show 3 * r / 4 + ((i : ℝ) - k) = x.1 - k by linarith]
      · refine far (j - k) ?_
        rwa [Int.cast_sub, show 3 * r / 4 + ((j : ℝ) - k) = x.2 - k by linarith]
  refine ⟨K', T', ψ, C', -θ₀, a₀, r, G, hT', hY, hsurg, hψ, hψH, hC', H', le_rfl,
    fun k => hdisc _ (hαD k), ⟨haux.phases, ?_⟩, rfl, rfl, hrW, ?_, rfl, fun x hx => ?_⟩
  · show F.torus (middleStep (1 / 8) (19 / 40) + g 0, -0) ∉ circleSet F.lower
    rw [hzero]
    exact hoff _ (by rcases he₀ with rfl | rfl <;> simp)
  · funext x
    show F.torus (x.2 + g x.1, -x.1) = _
    simp only [hg, add_assoc]
  · have hx' : (∃ i : ℤ, |x.1 - i| < W) ∨ x ∈ cross r := Or.inl ⟨0, by simpa using hx⟩
    exact ⟨(isLocalDiffeomorphAt_shear hgC x).comp _ _
        (F.torus_isLocalDiffeomorphAt _ (hcross x hx')),
      signedArea_shear_pos ((hgC.differentiable (by simp)) x.1).hasDerivAt
        ((F.torus_isLocalDiffeomorphAt _ (hcross x hx')).mdifferentiableAt (by simp))
        (F.torus_pos _ (hcross x hx')),
      fun i p hp => hband i p hp x hx',
      fun y hy e => hinj x y hx' (hy.imp (fun h => ⟨0, by simpa using h⟩) id) e⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end

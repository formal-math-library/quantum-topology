/-
Bifold bundles over cones with other charts.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Charts
import Canon.Lemmas.FurtherProofs.ConicalBifolds.GlobalLifts
import Canon.Lemmas.FurtherProofs.FoamMaps.FramedBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalIso

/-!
# Bifold bundles over cones with other charts

Two bifolds are the same off finitely many points, at which they have charts with this point as the
origin.  Then the charts of the first one off these points and small charts of the second one at
them are an atlas of the second one.  Each bundle over the first bifold extends to this atlas, and
it is flat in the small charts.

## Main results

* `InstantonWeb.BifoldAtlas.HasLifts.of_isIsoAt`: atlases for which the identity is an isomorphism.
* `InstantonWeb.BifoldBundle.exists_isPart_corners`: the atlas and the bundle over it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function GaugeAnalysis FoamBifolds FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open InstantonWeb.FlatModel (isRotation_one one_mem_signGroup signAct_one)

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A A' : BifoldAtlas n I M S}

/-- Atlases for which the identity is an isomorphism have lifts. -/
theorem BifoldAtlas.HasLifts.of_isIsoAt (h : ∀ p, A.IsIsoAt A' id p) : A.HasLifts A' :=
    fun i j x hx y hy e => by
  obtain ⟨ψ, hψ, h1, h2⟩ := (h (A.chart i x)).exists_lift hx rfl hy e.symm
  obtain ⟨U, hU, hxU, hUD, hm, hs, he⟩ := IsChangeAt.exists_isOpen ⟨hψ ▸ hy, h1, h2⟩
    (A.isOpen_domain i) (A'.isOpen_domain j) hx
  exact ⟨U, ψ, hU, hxU, hUD, hψ, hm, hs, he⟩

namespace BifoldBundle

private theorem isSimplyConnected_ball (hn : 2 < n) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (Metric.ball (0 : Coord n) r \ {0}) := by
  have := Metric.simplyConnectedSpace_sphere (E := Coord n) (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Fintype.card_fin]
    exact_mod_cast hn)
  exact Metric.isSimplyConnected_ball_diff_singleton hr

private theorem signAct_zero (s : Fin n → ℤˣ) : signAct s (0 : Coord n) = 0 := by
  ext k
  simp [signAct]

private theorem eq_zero_of_signAct {s : Fin n → ℤˣ} {x : Coord n} (h : signAct s x = 0) :
    x = 0 := by
  ext k
  have h1 := congrArg (fun y : Coord n => y k) h
  rcases Int.units_eq_one_or (s k) with hk | hk <;> simpa [signAct, hk] using h1

/-- **Flat frames** at the origin of a chart: the sign changes act by constant rotations. -/
private theorem exists_flatFrame (P : BifoldBundle A) {i : A.Index} (h0 : 0 ∈ A.domain i) :
    ∃ ε > 0, Metric.ball 0 ε ⊆ A.domain i ∧ ∃ θ : Coord n → End3, (∀ y, IsRotation (θ y)) ∧
      ContDiffOn ℝ ∞ θ (Metric.ball 0 ε) ∧ ∀ s ∈ signGroup (A.axes i), ∃ u, ∀ y ∈ Metric.ball 0 ε,
        IsFree (A.axes i) y → θ (signAct s y) * frame P i (signAct s y) =
          u * (θ y * frame P i y) := by
  classical
  obtain ⟨h, hP⟩ := exists_signFrames P i
  have hh := isSignCocycle hP
  have hk : IsSignCocycle (A.axes i) (A.domain i) fun s _ => h s 0 :=
    ⟨fun _ => contDiffOn_const, fun hs _ => hh.isRotation hs h0, fun {s t} _ hs ht _ => by
      simpa only [signAct_zero] using hh.map_mul hs ht h0⟩
  obtain ⟨V, θ, hV, h0V, hVd, hθ, hr, -, he⟩ := hh.exists_eq (A.isOpen_domain i) hk h0
    isRotation_one fun s _ => (one_mul _).trans (mul_one _).symm
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  have h1 (y : Coord n) (hy : y ∈ V) : (if y ∈ V then θ y else 1) = θ y := if_pos hy
  refine ⟨ε, hε, hεV.trans hVd, fun y => if y ∈ V then θ y else 1, fun y => ?_,
    (hθ.mono hεV).congr fun y hy => h1 y (hεV hy), fun s hs => ⟨h s 0, fun y hy hf => ?_⟩⟩
  · dsimp only
    split_ifs with hy
    exacts [hr y hy, isRotation_one]
  · have h2 : A.IsRegularPoint i y := ⟨hVd (hεV hy), hf⟩
    have hs' := isLift_signAct i hs
    have h3 : A.IsRegularPoint i (signAct s y) :=
      ⟨hs'.2.2.1 h2.1, (isFree_iff_of_isLift hs' h2.1).2 hf⟩
    have h4 := hεV (mapsTo_signAct_ball (fun _ _ => rfl) hs ε hy)
    dsimp only
    rw [h1 _ h4, h1 _ (hεV hy), ← transition_mul_frame h2 h3 (hs'.2.2.2.2 y h2.1).symm,
      ← (hP s hs).apply_eq h2.1 hf, ← mul_assoc, he s hs y (hεV hy), mul_assoc]

/-- Two different sign changes which are not the identity. -/
private theorem exists_mem_signGroup {J : Finset (Fin n)} (hJ : 2 < J.card) :
    ∃ s ∈ signGroup J, ∃ t ∈ signGroup J, s ≠ 1 ∧ t ≠ 1 ∧ s ≠ t := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hJ
  have h1 {d e : Fin n} (h : d ≠ e) : twoSigns d e d = -1 := by simp [twoSigns, h.symm]
  have h2 {d e : Fin n} (h : d ≠ e) : twoSigns d e e = -1 := by simp [twoSigns, h]
  have h3 : twoSigns a c b = 1 := by simp [twoSigns, hab.symm, hbc]
  have h4 : (-1 : ℤˣ) ≠ 1 := by decide
  exact ⟨_, twoSigns_mem ha hb, _, twoSigns_mem ha hc,
    fun h => h4 ((h1 hab).symm.trans (congrFun h a)),
    fun h => h4 ((h1 hac).symm.trans (congrFun h a)),
    fun h => h4 ((h2 hab).symm.trans ((congrFun h b).trans h3))⟩

/-- The origin is not free. -/
theorem not_isFree_zero {J : Finset (Fin n)} (hJ : 2 < J.card) : ¬IsFree J (0 : Coord n) :=
  fun h => have ⟨s, hs, _, _, hs1, _⟩ := exists_mem_signGroup hJ
  hs1 (h s hs (signAct_zero s))

set_option maxSynthPendingDepth 3 in
/-- **Bundles extend over cones with other charts.** -/
theorem exists_isPart_corners [T2Space M] (P : BifoldBundle A) {O : Set M} (hO : IsOpen O)
    (hOf : Oᶜ.Finite) (h : ∀ p ∈ O, A.IsIsoAt A' id p)
    (hA : ∀ p ∉ O, ∃ i, 0 ∈ A.domain i ∧ A.chart i 0 = p)
    (hA' : ∀ p ∉ O, ∃ j, 2 < (A'.axes j).card ∧ 0 ∈ A'.domain j ∧ A'.chart j 0 = p) :
    ∃ (B : BifoldAtlas n I M S) (f : A.Index → B.Index) (K : Set B.Index) (R : BifoldBundle B),
      Injective f ∧ A.IsPart B f O ∧ (∀ i, B.domain (f i) ⊆ A.chart i ⁻¹' O) ∧ B.HasLifts A' ∧
      A'.HasLifts B ∧ P.IsPart R f ∧ IsConnectionIn R K 0 ∧
        ∀ p ∉ O, ∃ b ∈ K, ∃ x ∈ B.domain b, B.chart b x = p := by
  classical
  have := hOf.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥Oᶜ
  let q (k : Fin m) : M := e.symm k
  have hq (k) : q k ∉ O := (e.symm k).2
  have hqi : Injective q := Subtype.val_injective.comp e.symm.injective
  have hqO {p} (hp : p ∉ O) : ∃ k, q k = p := ⟨e ⟨p, hp⟩, by simp [q]⟩
  choose i hi0 hiq using fun k => hA (q k) (hq k)
  choose j hj hj0 hjq using fun k => hA' (q k) (hq k)
  choose ε hε hεd θ hθr hθ hθs using fun k => exists_flatFrame P (hi0 k)
  obtain ⟨N, hN, hNd⟩ := hOf.t2_separation
  have h1 (k) : ∃ r > 0, ∀ x ∈ Metric.ball 0 r, x ∈ A'.domain (j k) ∧ A'.chart (j k) x ∈ N (q k) ∧
      A'.chart (j k) x ∈ A.chart (i k) '' Metric.ball 0 (ε k) := by
    refine Metric.mem_nhds_iff.1 (inter_mem ((A'.isOpen_domain _).mem_nhds (hj0 k))
      ((BifoldAtlas.continuousAt_chart (hj0 k)).preimage_mem_nhds (inter_mem ?_ ?_)))
    · exact (hN _).2.mem_nhds (hjq k ▸ (hN _).1)
    · exact (A.isOpen_image _ _ Metric.isOpen_ball (hεd k)).mem_nhds
        ⟨0, Metric.mem_ball_self (hε k), (hiq k).trans (hjq k).symm⟩
  choose r hr h1 using h1
  let T : A.Index ⊕ Fin m → Finset (Fin n) := Sum.elim A.axes fun k => A'.axes (j k)
  let D : A.Index ⊕ Fin m → Set (Coord n) :=
    Sum.elim (fun i => A.domain i ∩ A.chart i ⁻¹' O) fun k => Metric.ball 0 (r k)
  let c : A.Index ⊕ Fin m → Coord n → M := Sum.elim A.chart fun k => A'.chart (j k)
  have hB : ∀ b, IsChartOf A' (T b) (D b) (c b) := Sum.rec
    (fun i => isChartOf_of_isIsoAt i
      ((A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO) inter_subset_left
      (fun s hs x hx => ⟨A.stable_domain i s hs hx.1, mem_preimage.2
        ((isLift_signAct i hs).2.2.2.2 x hx.1 ▸ hx.2)⟩) fun x hx => h _ hx.2)
    fun k => isChartOf_of_isIsoAt (j k) Metric.isOpen_ball (fun x hx => (h1 k x hx).1)
      (fun s hs => mapsTo_signAct_ball (fun _ _ => rfl) hs _) fun x _ => .refl A' _
  have hc (p) : ∃ b, ∃ x ∈ D b, c b x = p := by
    by_cases hp : p ∈ O
    · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
      exact ⟨.inl i, x, ⟨hx, hp⟩, rfl⟩
    · obtain ⟨k, rfl⟩ := hqO hp
      exact ⟨.inr k, 0, Metric.mem_ball_self (hr k), hjq k⟩
  let B := IsChartOf.atlas hB hc
  have hf : A.IsPart B Sum.inl O := ⟨fun _ => rfl, fun i => by
    show A.domain i ∩ A.chart i ⁻¹' O ∩ A.chart i ⁻¹' O = _
    rw [inter_assoc, inter_self], fun _ => rfl⟩
  have hd (i) : B.domain (.inl i) ⊆ A.domain i := inter_subset_left
  -- the points of the small charts
  have hN' {k l x y} (hx : x ∈ Metric.ball 0 (r k)) (hy : y ∈ Metric.ball 0 (r l))
      (e : A'.chart (j k) x = A'.chart (j l) y) : k = l := by_contra fun hkl =>
    disjoint_left.1 (hNd (hq k) (hq l) (hqi.ne hkl)) (h1 k x hx).2.1 (e ▸ (h1 l y hy).2.1)
  have hO' {k x} (hx : x ∈ Metric.ball 0 (r k)) (hx0 : x ≠ 0) : A'.chart (j k) x ∈ O := by
    by_contra hp
    obtain ⟨l, hl⟩ := hqO hp
    obtain rfl := hN' (Metric.mem_ball_self (hr l)) hx ((hjq l).trans hl)
    obtain ⟨s, -, e⟩ := (A'.chart_eq_iff (j l) 0 (hj0 l) x (h1 l x hx).1).1 ((hjq l).trans hl)
    exact hx0 (e.trans (signAct_zero s))
  have hsc (k) : IsSimplyConnected (Metric.ball (0 : Coord n) (r k) \ {0}) :=
    isSimplyConnected_ball ((hj k).trans_le (by simpa using Finset.card_le_univ (A'.axes (j k))))
      (hr k)
  have hF (k) : ∃ F, B.IsLift (.inr k) (.inl (i k)) (Metric.ball 0 (r k) \ {0}) F :=
    BifoldAtlas.exists_isLift_of_isSimplyConnected (Metric.isOpen_ball.sdiff isClosed_singleton)
      (hsc k) sdiff_subset fun x hx => by
      obtain ⟨y, hy, e⟩ := (h1 k x hx.1).2.2
      exact ⟨y, ⟨hεd k hy, mem_preimage.2 (e ▸ hO' hx.1 hx.2)⟩, e⟩
  choose F hF using hF
  have hFε {k x} (hx : x ∈ Metric.ball 0 (r k) \ {0}) : F k x ∈ Metric.ball 0 (ε k) := by
    obtain ⟨y, hy, e⟩ := (h1 k x hx.1).2.2
    obtain ⟨s, hs, e'⟩ := (A.chart_eq_iff (i k) y (hεd k hy) _ ((hF k).2.2.1 hx).1).1
      (e.trans ((hF k).2.2.2.2 x hx).symm)
    exact e' ▸ mapsTo_signAct_ball (fun _ _ => rfl) hs _ hy
  -- the frames
  let g : B.Index → Coord n → End3 :=
    Sum.elim (frame P) fun k x => θ k (F k x) * frame P (i k) (F k x)
  have hg : ∀ b y, IsRotation (g b y) := Sum.rec isRotation_frame fun k y =>
    isRotation_mul (hθr k _) (isRotation_frame _ _)
  have hgO : ∀ b, ∀ x ∈ B.domain b, B.chart b x ∈ O → IsFrameAt P Sum.inl b (g b) x := by
    rintro (i' | k) x hx hxO
    · exact ⟨i', B.domain (.inl i'), id, .refl _, hx, .refl _ _ _⟩
    · have hx0 : x ≠ 0 := by
        rintro rfl
        exact hq k (hjq k ▸ hxO)
      exact ⟨i k, _, F k, hF k, ⟨hx, hx0⟩, _, θ k ∘ F k, (hF k).1, ⟨hx, hx0⟩,
        (hθ k).comp (hF k).2.2.2.1 fun y hy => hFε hy, fun _ _ => rfl⟩
  -- in the small charts the sign changes act by constant rotations
  have hgs {k s} (hs : s ∈ signGroup (A'.axes (j k))) : ∃ u, ∀ x ∈ Metric.ball 0 (r k),
      IsFree (A'.axes (j k)) x → g (.inr k) (signAct s x) = u * g (.inr k) x := by
    obtain ⟨t, ht, h2⟩ := (hF k).exists_signAct ((hF k).comp (isLift_signAct (A := B) (.inr k) hs))
      (hsc k).isPathConnected.isConnected.isPreconnected subset_rfl fun x hx =>
        ⟨hx.1, mapsTo_signAct_ball (fun _ _ => rfl) hs _ hx.1, fun h => hx.2 (eq_zero_of_signAct h)⟩
    obtain ⟨u, hu⟩ := hθs k t ht
    refine ⟨u, fun x hx hxf => ?_⟩
    have hx' : x ∈ Metric.ball 0 (r k) \ {0} := ⟨hx, fun h => not_isFree_zero (hj k) (h ▸ hxf)⟩
    show θ k (F k (signAct s x)) * frame P (i k) (F k (signAct s x)) = _
    rw [show F k (signAct s x) = _ from h2 x hx']
    exact hu _ (hFε hx') ((isFree_iff_of_isLift (hF k) hx').2 hxf)
  have hgl {k l V ψ x} (hl : B.IsLift (.inr k) (.inr l) V ψ) (hx : x ∈ V) :
      ∃ u, ∀ᶠ y in 𝓝 x, IsFree (A'.axes (j k)) y → g (.inr l) (ψ y) = u * g (.inr k) y := by
    obtain rfl := hN' (hl.2.1 hx) (hl.2.2.1 hx) (hl.2.2.2.2 x hx).symm
    obtain ⟨s, hs, e⟩ := (BifoldAtlas.IsLift.refl (A := B) (.inr k)).exists_eventuallyEq_signAct hl
      (hl.2.1 hx) hx
    obtain ⟨u, hu⟩ := hgs hs
    refine ⟨u, ?_⟩
    filter_upwards [e, hl.1.mem_nhds hx] with y hy hyV hyf
    rw [hy]
    exact hu y (hl.2.1 hyV) hyf
  have hgs {b c : B.Index} {V ψ x} (hl : B.IsLift b c V ψ) (hx : x ∈ V) :
      IsSmoothChange {y | IsFree (B.axes b) y} x (g b) (g c ∘ ψ) := by
    by_cases hxO : B.chart b x ∈ O
    · exact (hgO b x (hl.2.1 hx) hxO).isSmoothChange hf hd (hg b) hl hx
        (hgO c _ (hl.2.2.1 hx) (hl.2.2.2.2 x hx ▸ hxO))
    rcases b with i | k
    · exact (hxO (hl.2.1 hx).2).elim
    rcases c with i | l
    · exact (hxO (hl.2.2.2.2 x hx ▸ (hl.2.2.1 hx).2)).elim
    obtain ⟨u, hu⟩ := hgl hl hx
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hu
    exact ⟨W, fun _ => u, hWo, hxW, contDiffOn_const, fun y hy => (hW y hy.1 hy.2).symm⟩
  obtain ⟨R, hR, hRg⟩ := exists_isPart_of_frames hf hd Sum.inl_injective hg (fun _ => rfl) hgs
    fun {b x s} hx hs hst => by
      by_cases hxO : B.chart b x ∈ O
      · exact hgO b x hx hxO
      rcases b with i | k
      · exact (hxO hx.2).elim
      have hx0 : x = 0 := by_contra fun h => hxO (hO' hx h)
      obtain ⟨s₁, hs₁, s₂, hs₂, h2, h3, h4⟩ := exists_mem_signGroup (hj k)
      have h5 := (hst s₁ hs₁ (hx0 ▸ signAct_zero s₁)).resolve_left h2
      have h6 := (hst s₂ hs₂ (hx0 ▸ signAct_zero s₂)).resolve_left h3
      exact (h4 (h5.trans h6.symm)).elim
  refine ⟨B, .inl, range .inr, R, Sum.inl_injective, hf, fun i => inter_subset_right,
    .of_isIsoAt fun p => (IsChartOf.isIsoAt hB hc p).symm (.of_forall fun _ => rfl),
    .of_isIsoAt (IsChartOf.isIsoAt hB hc), hR,
    ⟨fun _ _ => contDiffOn_const, fun _ _ _ => (star_zero End3).trans neg_zero.symm, ?_⟩,
    fun p hp => ?_⟩
  · rintro _ _ V ψ x ⟨k, rfl⟩ ⟨l, rfl⟩ hl hx hxf μ
    obtain ⟨u, hu⟩ := hgl hl hx
    have h2 : (fun t => R.transition (.inr k) (.inr l) t (ψ t)) =ᶠ[𝓝 x] fun _ => u := by
      filter_upwards [hu, hl.1.mem_nhds hx, (isOpen_setOf_isFree _).mem_nhds hxf] with y hy hyV hyf
      rw [hRg _ _ _ _ ⟨hl.2.1 hyV, hyf⟩ ⟨hl.2.2.1 hyV, (isFree_iff_of_isLift hl hyV).2 hyf⟩
        (hl.2.2.2.2 y hyV).symm, hy hyf, mul_assoc]
      exact (congrArg (u * ·) (mul_star_of_isRotation (hg _ _))).trans (mul_one u)
    have h3 : pderiv μ (fun t => R.transition (.inr k) (.inr l) t (ψ t)) x = 0 := by
      rw [pderiv, h2.fderiv_eq]
      simp
    show (∑ ν, jacobian ψ x ν μ • (0 : End3)) * _ = _ * (0 : End3) - _
    simp [h3]
  · obtain ⟨k, rfl⟩ := hqO hp
    exact ⟨.inr k, ⟨k, rfl⟩, 0, Metric.mem_ball_self (hr k), hjq k⟩

end BifoldBundle

end InstantonWeb

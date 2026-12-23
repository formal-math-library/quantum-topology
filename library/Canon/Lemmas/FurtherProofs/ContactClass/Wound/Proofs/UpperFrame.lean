/-
The frame of a tube with tunnels whose lower circles have tips beside the longitude.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.FrameMap
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.UpperTips

/-!
# The frame of lower circles with upper arcs

Lower circles with upper arcs on the surface of a tube with tunnels, and a map to the circle that is
`1` on them, are carried by a diffeomorphism that fixes the upper arcs to the lower circles of a
frame for winding diagrams, with far data and with tips of fingers beside the longitude.

## Main results

* `FurtherProofs.ContactClass.exists_tubeFrame_of_upperArcs`
-/

open Set Filter Function Topology Manifold3 Manifold3.TunnelFilling FloerAnalysis HeegaardFloer MOV
open HeegaardFloer.CurveFamily
open FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- A circle that bounds a singular disc does so after an isotopy of the surface. -/
theorem boundsSingularDisc_isotopy {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S]
    [ChartedSpace ℂ S] {ι : S → Y} (hι : IsEmbedding ι) {Z : Set Y} (hιZ : ∀ x, ι x ∈ Z)
    {P : Set S} (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P) {α : Circle → S} (hα : IsEmbedding α)
    (h : Bridge.BoundsSingularDisc Z (ι '' range α)) :
    Bridge.BoundsSingularDisc Z (ι '' range (D.map 1 ∘ α)) := by
  rw [range_comp (D.map 1)]
  exact h.of_homotopy hι hιZ (Φ := fun t => D.map t) D.contMDiff_map.continuous D.map_zero
    (D.map 1).toHomeomorph.isEmbedding hα rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {L : Knot.Link (𝓡 3) Y 1} {d : ℕ} {T : Knot.Tube L} {φ : Fin d → E3 → Y}

/-- Above the core a radius of one band starts in a box of another one with the same core. -/
theorem exists_radius_mem_box {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : S → Y} {a₀ θ₀ δ δ' : ℝ} {α α' : Fin (d + 1) → Circle → S}
    {B B' : Fin (d + 1) → ℝ × ℝ → S} {c : Circle → S} {σ σ' : ℝ × ℝ → ℝ}
    (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) (R' : IsRadialBands T φ ι a₀ θ₀ α' B' c δ' σ')
    (h0 : ∀ s, B' (Fin.last d) (s, 0) = B (Fin.last d) (s, 0)) {s a b η : ℝ} (hs : s ∈ Ioo a b)
    (hη : η ∈ Ioc (0 : ℝ) 1) : ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioc 0 u₀,
      B' (Fin.last d) (s, u) ∈ B (Fin.last d) '' (Ioo a b ×ˢ Ioo 0 η) := by
  have hG := R.isBand (Fin.last d)
  have ho : B (Fin.last d) '' (Ioo a b ×ˢ Ioo (-η) η) ∈ 𝓝 (B' (Fin.last d) (s, 0)) := by
    rw [h0]
    exact (hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
      (abs_lt.2 hp.2).trans_le hη.2).mem_nhds (mem_image_of_mem _ ⟨hs, by linarith [hη.1], hη.1⟩)
  have hev := ((R'.isBand (Fin.last d)).contMDiff.continuous.comp
    (Continuous.prodMk_right s)).continuousAt (x := 0) |>.eventually ho
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε 1 / 2, ⟨by positivity, by linarith [min_le_right ε 1]⟩, fun u hu => ?_⟩
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hu1 : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2, min_le_right ε 1]⟩
  obtain ⟨⟨r, t⟩, ⟨hr, ht⟩, e⟩ := hball (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    linarith [hu.2, min_le_left ε 1])
  refine ⟨(r, t), ⟨hr, ?_, ht.2⟩, e⟩
  have ht1 : |t| < 1 := (abs_lt.2 ht).trans_le hη.2
  have e' := congrArg ι e
  simp only [comp_apply] at e'
  rw [R.level_band (r, t) ht1, R'.level_band (s, u) hu1] at e'
  obtain ⟨-, -, k, hk⟩ := T.injective e'
  have hu2 : 0 < δ' * u ∧ δ' * u < 1 := ⟨mul_pos R'.pos hu.1,
    (mul_le_of_le_one_left hu.1.le R'.le_one).trans_lt (abs_lt.1 hu1).2⟩
  have ht2 : |δ * t| < 1 := by
    rw [abs_mul, abs_of_pos R.pos]
    exact (mul_le_of_le_one_left (abs_nonneg t) R.le_one).trans_lt ht1
  obtain ⟨h1, h2⟩ := abs_lt.1 ht2
  obtain rfl : k = 0 := by
    have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
    have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_gt_three]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  refine pos_of_mul_pos_right (a := δ) ?_ R.pos.le
  rw [Int.cast_zero, zero_mul] at hk
  linarith

/-- **Tips beside the longitude of a thin frame.**  The frame consists of the radial bands `B` with
the height scaled by `w`, and tips of a point on a radius above the meridian lie off its bands. -/
theorem hasTipsBeside_of_radialBands {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : S → Y} {a₀ θ₀ δ : ℝ} {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S}
    {c : Circle → S} {σ : ℝ × ℝ → ℝ} (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ)
    {F : WindingFrame S (d + 1)} {w : ℝ} (hw : 0 < w) (hμ : F.μ = Fin.last d) (hlower : F.lower = α)
    (hs₀ : F.s₀ = θ₀) (hband : F.band = fun j p => B j (p.1, w * p.2))
    (hlong : range F.long = range c) {s u : ℝ} (hs : s ∈ Ioo (θ₀ - 2 * π) θ₀)
    (hlev : ∀ i, ∀ r ∈ Icc s θ₀, B (Fin.last d) (r, 0) ∉ range (α i)) (hwu : w ≤ u) (hu : u < 1)
    {Γ : Set S} {i₀ : Fin (d + 1)} {N : ℕ} (h : HasTips α i₀ Γ (B (Fin.last d) (s, u)) N)
    (hΓc : Disjoint Γ (range c)) (hΓ : ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 → B j (p.1, w * p.2) ∉ Γ) :
    HasTipsBeside F i₀ N := by
  have hw1 : w < 1 := hwu.trans_lt hu
  have hlow : ∀ i, ∀ r ∈ Icc s θ₀, ∀ v : ℝ, |v| < 1 → B (Fin.last d) (r, v) ∉ range (α i) :=
    fun i r hr v hv h => hlev i r hr (((R.isRadial _).mem_iff (some i) (r, v) hv).1 h)
  refine ⟨s, by rwa [hs₀], fun i r hr hm => ?_, fun t ht => ?_⟩
  · have hm' := ((F.isRadial F.μ).mem_iff i (r, 0) (by simp)).2 hm
    rw [hband, hlower, hμ] at hm'
    simp only [mul_zero] at hm'
    exact hlev i r (hs₀ ▸ hr) hm'
  have hwt : 0 < w * t := mul_pos hw ht.1
  have hwtu : w * t ≤ u := (mul_le_of_le_one_right hw.le ht.2.le).trans hwu
  have hp : F.band F.μ (s, t) = B (Fin.last d) (s, w * t) := by rw [hband, hμ]
  rw [hlower, hp]
  refine h.of_joinedIn (fun p hp => ⟨?_, fun j q hq e => ?_⟩) ?_
  · rw [hlong]
    exact disjoint_left.1 hΓc hp
  · rw [hband] at e
    exact hΓ j q (hq.le.trans ht.2.le) ((show B j (q.1, w * q.2) = p from e) ▸ hp)
  · refine ((((convex_Icc (w * t) u).isPathConnected (nonempty_Icc.2 hwtu)).joinedIn (w * t)
      (left_mem_Icc.2 hwtu) u (right_mem_Icc.2 hwtu)).map
      ((R.isBand (Fin.last d)).contMDiff.continuous.comp (Continuous.prodMk_right s))).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : |v| < 1 := abs_lt.2 ⟨by linarith [hv.1], hv.2.trans_lt hu⟩
    refine ⟨⟨by rw [hlong]; exact notMem_long_of_mem_Ioo R hs hv1, fun j q hq e => ?_⟩,
      fun hm => ?_⟩
    · rw [hband] at e
      have hq1 : |w * q.2| < w * t := by
        rw [abs_mul, abs_of_pos hw]
        exact mul_lt_mul_of_pos_left hq hw
      have hq2 : |w * q.2| < 1 := hq1.trans_le (hwtu.trans hu.le)
      obtain rfl := R.band_disjoint j _ (q.1, w * q.2) (s, v) hq2 hv1 e
      have h2 := ((R.isBand _).injective (q.1, w * q.2) (s, v) hq2 hv1 e).1
      simp only at h2
      rw [h2, abs_of_pos (hwt.trans_le hv.1)] at hq1
      exact hq1.not_ge hv.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hlow i s ⟨le_rfl, hs.2.le⟩ v hv1 hi

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The frame of lower circles with upper arcs.** -/
theorem exists_tubeFrame_of_upperArcs (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hS : _root_.Surface.IsOfType S (d + 1) 0 0)
    {a₀ δ θ₀ : ℝ} {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S}
    {c : Circle → S} {σ : ℝ × ℝ → ℝ}
    (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i))) (f : C(X, Circle)) (hf1 : ∀ i v, f (Φ (α i v)) = 1)
    (hfside : ∀ (i : Fin d) (k : C(Circle, X)),
      ⇑k = Φ ∘ graphCircle (B i.castSucc) 0 → Circle.degree (f.comp k) = 0)
    (hfμ : ∀ k : C(Circle, X),
      ⇑k = Φ ∘ graphCircle (B (Fin.last d)) 0 → Circle.degree (f.comp k) = 1)
    (hflong : ∀ (k : C(Circle, X)) (A : ℝ → ℝ), Continuous A →
      (∀ s, A (s + 2 * π) = A s + (-1) * (2 * π)) →
      (∀ s, level C (k (Circle.exp s)) = T 0 (A s, (Circle.exp θ₀ : ℂ))) →
      Circle.degree (f.comp k) = 0)
    {i₀ : Fin (d + 1)} {K O : Set S} {x : ℝ}
    (hK : IsUpperArcs α (fun j => graphCircle (B j) 0) (Fin.last d) i₀ K O) (hx : θ₀ < x)
    (hxπ : x < θ₀ + 2 * π)
    (hx₀ : range (α i₀) ∩ range (graphCircle (B (Fin.last d)) 0) = {B (Fin.last d) (x, 0)})
    (hfree : ∀ i, ∀ s ∈ Ico θ₀ x, B (Fin.last d) (s, 0) ∉ range (α i)) {N : ℕ} (hN : 0 < N) :
    ∃ (F : WindingFrame S (d + 1)) (δ' : ℝ) (σ' : ℝ × ℝ → ℝ)
      (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
        (range (α i₀) ∪ K ∪ B (Fin.last d) '' (Icc θ₀ x ×ˢ {0}))),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ δ' σ' ∧ F.lower = (fun i => D.map 1 ∘ α i) ∧
      F.s₀ = θ₀ ∧ (∀ j s, F.band j (s, 0) = B j (s, 0)) ∧ range F.long = range c ∧
      (∀ (i : Fin d) (p : ℝ × ℝ), |p.2| < 1 →
        (level C ∘ Φ) (F.band i.castSucc p) ∉ T.boundaryTorus 0) ∧
      (∀ p, F.map (D.map 1 p) = f (Φ p)) ∧ HasTipsBeside F i₀ N ∧
      ∃ (Q K' : Set S) (circ : S → Fin (d + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  have hι : IsEmbedding (level C ∘ Φ) :=
    ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      (fun x y e => Φ.injective (congrArg Prod.fst (h.injective e))) |>.isEmbedding
  have hιT : ∀ x, (level C ∘ Φ) x ∈ tunnelExterior T φ := fun x =>
    frontier_subset_closure (by
      rw [frontier_compl, ← h.range_level]
      exact mem_range_self _)
  have hαs := (R.isRadial_lower (Fin.last d)).isSmoothEmbedding
  -- the cores do not separate
  have hac : IsPreconnected (⋃ j, range (graphCircle (B j) 0))ᶜ := by
    obtain ⟨F, -, -, -, hband, -⟩ := h.exists_tubeFrame_of_radialBands_of_map hφ Φ hS R hαc hαD f
      hf1 hfside hfμ hflong one_pos le_rfl
    have h := F.core_isPreconnected
    simp only [circleSet, hband, one_mul] at h
    exact h
  -- the isotopy
  let P : Set S := range fun p : Fin (d + 1) × Bool =>
    B p.1 ((if p.1 = Fin.last d then θ₀ else 0) + if p.2 then π else 0, 0)
  have hPα : ∀ i, Disjoint (range (α i)) P := fun i => disjoint_left.2 fun z hz => by
    rintro ⟨⟨j, e⟩, rfl⟩
    cases e
    · exact R.zero_notMem j i 0 (by simpa using hz)
    · exact R.zero_notMem j i 1 (by simpa using hz)
  obtain ⟨D, hDx, hDc, s₁, hs₁, η, hη, hDfree, htip⟩ :=
    exists_tips_of_upperArcs R hαc hac hK hx hxπ hx₀ hfree (finite_range _ : P.Finite) hPα hN
  set α' : Fin (d + 1) → Circle → S := fun i => D.map 1 ∘ α i with hα'
  have hα's : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α' i) := fun i =>
    (hαs i).diffeomorph_comp (D.map 1)
  have hα'd : Pairwise fun i j => Disjoint (range (α' i)) (range (α' j)) := fun i j hij => by
    simpa only [hα', range_comp] using
      (disjoint_image_iff (f := ⇑(D.map 1)) (D.map 1).injective).2 (R.lower_disjoint hij)
  have hα'c : IsPreconnected (⋃ i, range (α' i))ᶜ := by
    have e : (⋃ i, range (α' i))ᶜ = D.map 1 '' (⋃ i, range (α i))ᶜ := by
      rw [image_compl_eq (f := ⇑(D.map 1)) (D.map 1).bijective, image_iUnion]
      simp only [hα', range_comp]
    exact e ▸ hαc.image _ (D.map 1).continuous.continuousOn
  obtain ⟨B', δ', σ', R', h0⟩ := exists_radialBands_of_crosses R (ψ := 0) rfl hα's hα'd hDx hDc
    fun j i m hm => by
      rw [Pi.zero_apply, add_zero] at hm
      obtain ⟨e, he⟩ := exists_halfTurn_eq (R.isBand j) (if j = Fin.last d then θ₀ else 0) m
      have hP : B j ((if j = Fin.last d then θ₀ else 0) + m * π, 0) ∈ P := he ▸ ⟨(j, e), rfl⟩
      obtain ⟨u, hu⟩ := hm
      exact disjoint_left.1 (hPα i)
        ⟨u, (D.map 1).injective (hu.trans (D.map_eq_self 1 _ (Or.inr hP)).symm)⟩ hP
  simp only [Pi.zero_apply, add_zero] at h0
  have hgraph : ∀ j, graphCircle (B' j) 0 = graphCircle (B j) 0 := fun j =>
    graphCircle_zero_congr (h0 j)
  -- the width of the bands
  obtain ⟨s₂, hs₂, hs₂'⟩ := exists_between hs₁.2
  obtain ⟨u₀, hu₀, hbox⟩ := exists_radius_mem_box R R' (h0 (Fin.last d)) ⟨hs₂, hs₂'⟩
    ⟨hη.1, hη.2.trans (by norm_num)⟩
  obtain ⟨Γ, hΓU, hΓc, hΓ⟩ : ∃ Γ ⊆ (range c ∪ ⋃ j, range (graphCircle (B j) 0))ᶜ,
      IsCompact Γ ∧ HasTips α' i₀ Γ (B' (Fin.last d) (s₂, u₀)) N := by
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, e⟩ := hbox u₀ ⟨hu₀.1, le_rfl⟩
    exact (e ▸ htip s hs t ht).exists_isCompact
  obtain ⟨ε, hε, hε1, hεΓ⟩ := exists_strips_notMem R'.isBand hΓc.isClosed one_pos
    fun j s hm => hΓU hm (Or.inr (mem_iUnion.2 ⟨j, Circle.exp s, by
      rw [graphCircle_zero_exp (R.isBand j), h0]⟩))
  set w₁ := min ε u₀
  have hw₁ : 0 < w₁ := lt_min hε hu₀.1
  have hw₁1 : w₁ ≤ 1 := (min_le_right _ _).trans hu₀.2.le
  have hlt : ∀ {u : ℝ}, |u| < 1 → |w₁ * u| < 1 := fun hu => abs_mul_lt hw₁ hw₁1 hu
  -- far data
  set B₁ : Fin (d + 1) → ℝ × ℝ → S := fun j p => B' j (p.1, w₁ * p.2) with hB₁
  have hB₁g : ∀ j, graphCircle (B₁ j) 0 = graphCircle (B' j) 0 := fun j =>
    graphCircle_zero_congr fun s => by simp [hB₁]
  have hB₁b : ∀ j, IsBand (B₁ j) := fun j => isBand_scale (R'.isBand j) hw₁ hw₁1
  have hB₁d : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B₁ i p = B₁ j q → i = j :=
    fun i j p q hp hq e => R'.band_disjoint i j _ _ (hlt hp) (hlt hq) e
  obtain ⟨w₂, hw₂, hw₂1, Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂, hK'⟩ :=
    exists_thin_farData hB₁b hB₁d (fun j => (R'.isRadial_lower j).scale hw₁ hw₁1)
      (TorusChart.isCurveFamily hα's hα'd)
      (TorusChart.isCurveFamily (fun j => (hB₁b j).isSmoothEmbedding_graph contDiff_const
        (fun _ => rfl) fun _ => by simp) fun i j hij => disjoint_left.2 fun z hz hz' => by
          obtain ⟨u, rfl⟩ := hz
          obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (hB₁b i) u
          obtain ⟨v, hv⟩ := hz'
          obtain ⟨r', -, hr'⟩ := exists_graphCircle_zero_eq (hB₁b j) v
          exact hij (hB₁d i j (r, 0) (r', 0) (by simp) (by simp)
            (hr.symm.trans (hv.symm.trans hr'))))
      (by simpa only [hB₁g] using R'.crosses_core) (μ := Fin.last d) (s₀ := θ₀)
      fun i hi => R'.zero_notMem (Fin.last d) i 0 (by simpa using hi)
  have hw : 0 < w₁ * w₂ := mul_pos hw₁ hw₂
  have hww₁ : w₁ * w₂ ≤ w₁ := mul_le_of_le_one_right hw₁.le (hw₂1.trans (by norm_num))
  -- the map to the circle
  let f' : C(X, Circle) := f.comp ⟨fun z => Φ (D.back 1 (Φ.symm z)),
    Φ.continuous.comp ((D.back 1).continuous.comp Φ.symm.continuous)⟩
  have hff' : ∀ k : C(Circle, X), Circle.degree (f'.comp k) = Circle.degree (f.comp k) := fun k =>
    (Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => f (Φ (D.back p.1 (Φ.symm (k p.2))))
      continuous_toFun := f.continuous.comp (Φ.continuous.comp (D.continuous_back.comp
        (continuous_fst.prodMk (Φ.symm.continuous.comp (k.continuous.comp continuous_snd)))))
      map_zero_left := fun z => by simp [D.back_zero]
      map_one_left := fun _ => rfl }⟩).symm
  have hback : ∀ p, D.back 1 (D.map 1 p) = p := fun p => by
    show (D.map ((1 : unitInterval) : ℝ)).symm _ = p
    rw [Set.Icc.coe_one]
    exact (D.map 1).toEquiv.symm_apply_apply p
  have hf' : ∀ p, f' (Φ (D.map 1 p)) = f (Φ p) := fun p => by
    show f (Φ (D.back 1 (Φ.symm (Φ (D.map 1 p))))) = _
    rw [Φ.symm_apply_apply, hback]
  obtain ⟨F, hF, hlow, hs₀, hband, hlong, hmap⟩ := exists_tubeFrame_map_eq h hφ Φ hS R' hα'c
    (fun i => boundsSingularDisc_isotopy hι hιT D (hαs i).isEmbedding (hαD i)) f'
    (fun i v => (hf' _).trans (hf1 i v))
    (fun i k hk => (hff' k).trans (hfside i k (hk.trans (congrArg (Φ ∘ ·) (hgraph _)))))
    (fun k hk => (hff' k).trans (hfμ k (hk.trans (congrArg (Φ ∘ ·) (hgraph _)))))
    (fun k A hA hA2 hkA => (hff' k).trans (hflong k A hA hA2 hkA)) hw (hww₁.trans hw₁1)
  have hband' : F.band = fun j p => B₁ j (p.1, w₂ * p.2) := by
    rw [hband]
    simp only [hB₁, mul_assoc]
  refine ⟨F, _, _, D.restrict subset_union_left, hF, hlow, hs₀, fun j s => ?_, hlong,
    fun i p hp => ?_, fun p => (hmap _).trans (hf' p), ?_, Q, K', circ, lo, hi, ch, q, ?_, ?_, ?_,
    fun j p hp => ?_⟩
  · rw [hband]
    simp [h0]
  · rw [hband]
    exact R'.notMem_torus i _ (abs_mul_lt hw (hww₁.trans hw₁1) hp)
  · refine hasTipsBeside_of_radialBands R' hw hF.index_eq hlow hs₀ hband hlong
      ⟨hs₁.1.trans hs₂, hs₂'⟩ (fun i r hr => ?_) (hww₁.trans (min_le_right _ _)) hu₀.2 hΓ
      (disjoint_left.2 fun z hz hc => hΓU hz (Or.inl hc)) fun j p hp => ?_
    · rw [h0]
      exact hDfree i r ⟨hs₂.le.trans hr.1, hr.2⟩
    · have hε' : w₁ * w₂ * p.2 = ε * (w₁ * w₂ / ε * p.2) := by field_simp
      rw [hε']
      refine hεΓ j (p.1, w₁ * w₂ / ε * p.2) ?_
      rw [abs_mul, abs_of_pos (div_pos hw hε)]
      exact mul_le_one₀ ((div_le_one hε).2 (hww₁.trans (min_le_left _ _))) (abs_nonneg _) hp
  · rw [hlow, show F.core = fun j => graphCircle (B₁ j) 0 from funext fun j => by
      rw [WindingFrame.core, hband']
      exact graphCircle_zero_congr fun s => by simp]
    exact hfar
  · rw [hband', hs₀, hF.index_eq]
    exact hQ₁
  · rw [hband', hs₀, hF.index_eq]
    exact hQ₂
  · rw [hband']
    exact hK' j p hp

end FurtherProofs.ContactClass

end

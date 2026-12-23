/-
Ribbon graphs of smooth squares and bands.
-/
import Canon.Lemmas.Links2.Proofs.BandGraph.Bands

/-!
# Squares and bands from a ribbon graph

The discs and bands of a ribbon graph, `Published2.BandGraph`, are images of a square and of a
rectangle under continuous maps.  A ribbon graph in an oriented surface is called smooth here if
these maps are smooth and preserve the orientation, up to the boundaries, and if the ends of the
bands lie inside the sides of the squares, at most one on each side.  The squares and bands of a
smooth ribbon graph are those of a band graph in the sense of the proofs,
`Canon.Skein.BandModel.IsBandGraph`.

## Main definitions and results

* `Published2.Links.BandGraph.IsSmooth`: the smooth ribbon graphs.
* `Published2.Links.BandGraph.exists_straight`: straight bands of a smooth ribbon graph.
* `Published2.Links.BandGraph.exists_isBandGraph`: the band graph of a smooth ribbon graph.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BandGraph

open Canon.Skein.BandModel _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Canon.ManifoldOrientation I F} {V A : Type*}

/-- The map `f` *is a positive patch near* the set `s` of pairs of numbers if it agrees on `s` with
a smooth injective map of a neighbourhood of `s` in the plane to the interior of the surface that
preserves the orientations. -/
def IsPatchNear (o : Canon.ManifoldOrientation I F) (s : Set (ℝ × ℝ)) (f : ℝ × ℝ → F) : Prop :=
  ∃ (U : Set Plane) (g : Plane → F), IsOpen U ∧ IsPositivePatch o U g ∧
    ∀ p ∈ s, pt p ∈ U ∧ g (pt p) = f p

/-- A ribbon graph in an oriented surface *is smooth* if its discs are the images of the square
under positive patches `D v`, its bands are positive patches, and every end of a band lies inside a
side of a square, different ends on different sides. -/
def IsSmooth [T2Space F] (o : Canon.ManifoldOrientation I F) (B : Published2.BandGraph V A F) :
    Prop :=
  ∃ (D : V → ℝ × ℝ → F) (k : A → Bool → Fin 4),
    (∀ v, IsPatchNear o (closedBall 0 1) (D v) ∧
      D v '' closedBall 0 1 = B.disc v '' closedBall 0 1) ∧
    (∀ e, IsPatchNear o (Icc 0 1 ×ˢ Icc (-1) 1) (B.band e)) ∧
    (∀ e b, ∀ s ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Ioo (-1 : ℝ) 1,
      B.band e (if b then 1 else 0, s) = D (B.ends e b) (sidePoint (k e b) y)) ∧
    ∀ e b e' b', B.ends e b = B.ends e' b' → k e b = k e' b' → e = e' ∧ b = b'

/-- Disjoint compact images stay disjoint near the compact sets. -/
theorem eventually_disjoint [T2Space F] {ι : Type*} [Finite ι] {f : ι → Plane → F} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ i, ∀ p ∈ rect a b, ContinuousAt (f i) p)
    (hd : Pairwise fun i j => Disjoint (f i '' rect a b) (f j '' rect a b)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pairwise fun i j =>
      Disjoint (f i '' openRect a b ε) (f j '' openRect a b ε) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun ε h => absurd hij h
  have hc (i : ι) : IsCompact (f i '' rect a b) :=
    (isCompact_rect a b).image_of_continuousOn fun p hp => (hf i p hp).continuousWithinAt
  obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd hij)
  have hn {i : ι} {O : Set F} (hO : IsOpen O) (h : f i '' rect a b ⊆ O) :
      f i ⁻¹' O ∈ 𝓝ˢ (rect a b) := mem_nhdsSet_iff_forall.2 fun p hp =>
    (hf i p hp).preimage_mem_nhds (hO.mem_nhds (h (mem_image_of_mem _ hp)))
  filter_upwards [eventually_openRect_subset hab (hn hO h1),
    eventually_openRect_subset hab (hn hO' h2)] with ε h4 h5 _
  exact h3.mono (image_subset_iff.2 h4) (image_subset_iff.2 h5)

/-- The coordinates of the points of the square. -/
theorem mem_closedBall_iff {p : Plane} :
    (p 0, p 1) ∈ closedBall (0 : ℝ × ℝ) 1 ↔ p ∈ vertexSquare := by
  rw [← mem_vertexSquare_iff, pt_coordinates]

/-- A positive patch on a smaller set. -/
theorem patch_mono {f : Plane → F} {s t : Set Plane} (h : IsPositivePatch o t f) (hs : s ⊆ t) :
    IsPositivePatch o s f :=
  ⟨h.smooth.mono hs, h.injOn.mono hs, h.mapsTo.mono_left hs, fun p hp => h.positive p (hs hp)⟩

/-- **Straight bands.** The bands of a smooth ribbon graph leave its squares as straight strips
through the middles of the sides if the squares are parametrised and the bands are continued outside
their rectangles in a suitable way. -/
theorem exists_straight [T2Space F] {B : Published2.BandGraph V A F} (h : IsSmooth o B) :
    ∃ (k : A → Bool → Fin 4) (ε : ℝ) (D : V → Plane → F) (β : A → Plane → F), 0 < ε ∧
      (∀ v, IsPositivePatch o (openRect (-1) 1 ε) (D v)) ∧
      (Pairwise fun v w => Disjoint (D v '' openRect (-1) 1 ε) (D w '' openRect (-1) 1 ε)) ∧
      (∀ v, D v '' vertexSquare = B.disc v '' closedBall 0 1) ∧
      (∀ e, ∀ p ∈ rect 0 1, β e p = B.band e (p 0, p 1)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e, IsPositivePatch o (openRect 0 1 η) (β e) ∧
        ∀ b, ∀ p ∈ openRect 0 0 η, β e (flip b p) =
          D (B.ends e b) (quarterTurn (k e b) !₂[1 + p 0, 1 / 8 * p 1]) := by
  classical
  have := B.finite_vertices
  have := B.finite_edges
  obtain ⟨D', k, hD', hβ', hk, hkinj⟩ := h
  choose U D hUo hU hUD using fun v => (hD' v).1
  choose W β hWo hW hWβ using hβ'
  replace hUD (v : V) {p : Plane} (hp : p ∈ vertexSquare) : p ∈ U v ∧ D v p = D' v (p 0, p 1) := by
    simpa only [pt_coordinates] using hUD v _ (mem_closedBall_iff.2 hp)
  have hDB (v : V) {p : Plane} (hp : p ∈ vertexSquare) :
      ∃ q ∈ closedBall (0 : ℝ × ℝ) 1, B.disc v q = D v p := by
    rw [(hUD v hp).2]
    exact (hD' v).2.le (mem_image_of_mem _ (mem_closedBall_iff.2 hp))
  replace hWβ (e : A) {p : Plane} (hp : p ∈ rect 0 1) :
      p ∈ W e ∧ β e p = B.band e (p 0, p 1) := by
    simpa only [pt_coordinates] using hWβ e (p 0, p 1) ⟨hp.1, abs_le.1 hp.2⟩
  have hDc (v : V) : ∀ p ∈ rect (-1) 1, ContinuousAt (D v) p := fun p hp =>
    ((hU v).smooth.contMDiffAt
      ((hUo v).mem_nhds (hUD v (vertexSquare_eq ▸ hp)).1)).continuousAt
  have hDd : Pairwise fun v w => Disjoint (D v '' rect (-1) 1) (D w '' rect (-1) 1) := by
    refine fun v w hvw => disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    rw [← vertexSquare_eq] at hp hq
    obtain ⟨p', hp', h1⟩ := hDB v hp
    obtain ⟨q', hq', h2⟩ := hDB w hq
    exact hvw (B.disc_injective v w p' hp' q' hq' (h1.trans (h.symm.trans h2.symm))).1
  obtain ⟨ε, ⟨hεU, hεd⟩, hε⟩ := ((eventually_all.2 fun v => eventually_openRect_subset
    (by norm_num : (-1 : ℝ) ≤ 1) ((hUo v).mem_nhdsSet.2 fun p hp =>
      (hUD v (vertexSquare_eq ▸ hp)).1)).and (eventually_disjoint (by norm_num) hDc hDd) |>.and
        self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  set X := openRect (-1) 1 ε with hX
  have hXo : IsOpen X := isOpen_openRect _ _ _
  have hQX : vertexSquare ⊆ X := fun p hp => mem_openRect_iff.2 fun i => by linarith [hp i]
  have hDX (v : V) : IsPositivePatch o X (D v) := patch_mono (hU v) (hεU v)
  have hturn (j : Fin 4) {p : Plane} : quarterTurn j p ∈ X ↔ p ∈ X := by
    rw [mem_openRect_iff, mem_openRect_iff]
    exact forall_abs_quarterTurn (P := (· < 1 + ε)) j p
  have hturnQ (j : Fin 4) {p : Plane} : quarterTurn j p ∈ vertexSquare ↔ p ∈ vertexSquare :=
    forall_abs_quarterTurn (P := (· ≤ 1)) j p
  have hDk (v : V) (j : Fin 4) : IsPositivePatch o X fun p => D v (quarterTurn j p) := by
    have hd (p : Plane) : HasFDerivAt (quarterTurn j)
        (turn j).toContinuousLinearEquiv.toContinuousLinearMap p :=
      (turn j).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    refine patch_comp (hDX v) hXo hXo (turn j).toContinuousLinearEquiv.contDiff.contDiffOn
      (fun p hp => (hturn j).2 hp) (turn j).injective.injOn fun p _ => ?_
    rw [(hd p).fderiv]
    exact zero_lt_one.trans_eq (det_turn j).symm
  -- the bands with straight ends
  have hband (e : A) := exists_band (o := o) hXo hQX (hWo e) (fun p hp => (hWβ e hp).1)
    (D := fun b p => D (B.ends e b) (quarterTurn (k e b) p)) (fun b => hDk _ _) (hW e)
    (fun b t ht => by
      have ht' := abs_le.1 ht
      obtain ⟨y, hy, h⟩ := hk e b (if b then -t else t) (by
        cases b
        · exact ht'
        · exact ⟨by simpa using ht'.2, by simpa using neg_le.1 ht'.1⟩)
      have hy' : quarterTurn (k e b) !₂[1, y] ∈ vertexSquare := (hturnQ _).2 fun i => by
        fin_cases i
        · simp
        · exact (abs_lt.2 hy).le
      refine ⟨y, abs_lt.2 hy, ?_⟩
      rw [(hWβ e (flip_mem_rect b (p := !₂[0, t]) ⟨by simp, by simpa⟩)).2, (hUD _ hy').2,
        quarterTurn_one]
      refine Eq.trans ?_ h
      cases b <;> simp [flip])
    (fun b p hp0 hp1 => by
      rintro ⟨q, hq, h⟩
      obtain ⟨q', hq', h'⟩ := hDB (B.ends e b) ((hturnQ (k e b)).2 hq)
      rcases (B.attach e _ (p 0, p 1) ⟨⟨hp0.1.le, hp0.2.le⟩, abs_le.1 hp1⟩ q' hq'
        ((hWβ e ⟨⟨hp0.1.le, hp0.2.le⟩, hp1⟩).2.symm.trans (h.symm.trans h'.symm))).1 with h | h
      exacts [hp0.1.ne' h, hp0.2.ne h]) (m := 1 / 8) (by norm_num) (by norm_num) hε
  choose β' Θ hβ' hΘ hev using hband
  -- the maps of the squares that make all bands straight
  let Θ' : V → Fin 4 → ℝ → Plane → Plane := fun v j =>
    if h : ∃ x : A × Bool, B.ends x.1 x.2 = v ∧ k x.1 x.2 = j then Θ h.choose.1 h.choose.2
    else fun _ p => p
  have hΘ'1 (v : V) (j : Fin 4) : IsSupportedFamily (sector ε) (Θ' v j) ∧
      ∀ p, Θ' v j 1 p 0 ≤ 1 ↔ p 0 ≤ 1 := by
    by_cases h : ∃ x : A × Bool, B.ends x.1 x.2 = v ∧ k x.1 x.2 = j
    · simp only [Θ', dif_pos h]
      exact hΘ _ _
    · simp only [Θ', dif_neg h]
      exact ⟨.refl _, by simp⟩
  have hΘ'2 (e : A) (b : Bool) : Θ' (B.ends e b) (k e b) = Θ e b := by
    have h : ∃ x : A × Bool, B.ends x.1 x.2 = B.ends e b ∧ k x.1 x.2 = k e b := ⟨(e, b), rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hkinj _ _ _ _ h.choose_spec.1 h.choose_spec.2
    simp only [Θ', dif_pos h, h1, h2]
  choose Φ hΦ hΦQ hΦk using fun v => exists_squareMap (fun j => (hΘ'1 v j).1) fun j => (hΘ'1 v j).2
  refine ⟨k, ε, fun v p => D v (Φ v 1 p), β', hε, fun v => ?_, fun v w hvw => ?_, fun v => ?_,
    fun e p hp => ?_, ?_⟩
  · exact patch_comp (hDX v) hXo hXo ((hΦ v).contDiff 1).contDiffOn ((hΦ v).mapsTo 1)
      ((hΦ v).bijective 1).1.injOn fun p _ => (hΦ v).det_fderiv_pos 1 p
  · refine (hεd hvw).mono ?_ ?_ <;> rintro _ ⟨p, hp, rfl⟩
    exacts [mem_image_of_mem _ ((hΦ v).mapsTo 1 hp), mem_image_of_mem _ ((hΦ w).mapsTo 1 hp)]
  · rw [← (hD' v).2]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' := (hΦQ v p).2 hp
      exact ⟨_, mem_closedBall_iff.2 hp', (hUD v hp').2.symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp⟩ := ((hΦ v).bijective 1).2 !₂[q.1, q.2]
      have hq' : Φ v 1 p ∈ vertexSquare := hp ▸ mem_closedBall_iff.1 hq
      exact ⟨p, (hΦQ v p).1 hq', (hUD v hq').2.trans (by rw [hp]; rfl)⟩
  · exact (hβ' e p hp).trans (hWβ e hp).2
  · filter_upwards [eventually_all.2 hev, Ioo_mem_nhdsGT (lt_min hε one_half_pos)] with η hη hηε e
    refine ⟨(hη e).1, fun b p hp => ?_⟩
    have h1 : η < ε := hηε.2.trans_le (min_le_left _ _)
    have h2 : η < 1 / 2 := hηε.2.trans_le (min_le_right _ _)
    have h3 : |1 / 8 * p 1| < 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [hp.2]
    rw [hΦk, hΘ'2]
    · exact ((hη e).2 b p hp).2
    · exact ⟨h3.trans (by simp; linarith [hp.1.1]), by simp; linarith [hp.1.2]⟩

/-- **Squares and bands from a ribbon graph.** For every smooth ribbon graph `B` there is a band
graph `G` in the sense of the proofs with the same squares, the same bands, which are cut to the
half width `c`, and the same ends. -/
theorem exists_isBandGraph [T2Space F] {B : Published2.BandGraph V A F} (h : IsSmooth o B) :
    ∃ (G : BandData F) (a : Fin G.numVertices ≃ V) (b : Fin G.numEdges ≃ A) (c : ℝ),
      IsBandGraph o G ∧ c ∈ Ioo 0 1 ∧
      (∀ v, G.disc v '' vertexSquare = B.disc (a v) '' closedBall 0 1) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        G.band e !₂[G.length e * s, c * t] = B.band (b e) (s, t)) ∧
      ∀ e, a (G.src e) = B.ends (b e) false ∧ a (G.tgt e) = B.ends (b e) true := by
  have := B.finite_vertices
  have := B.finite_edges
  obtain ⟨k, ε, D, β, hε, hD, hDd, hDB, hβ, hev⟩ := exists_straight h
  set X := openRect (-1) 1 ε with hX
  have hXo : IsOpen X := isOpen_openRect _ _ _
  have hQX : vertexSquare ⊆ X := fun p hp => mem_openRect_iff.2 fun i => by linarith [hp i]
  -- equal points of squares
  have hinj {v w : V} {p q : Plane} (hp : p ∈ X) (hq : q ∈ X) (h : D v p = D w q) :
      v = w ∧ p = q := by
    obtain rfl : v = w := by_contra fun hv => disjoint_left.1 (hDd hv)
      (mem_image_of_mem _ hp) ⟨q, hq, h.symm⟩
    exact ⟨rfl, (hD v).injOn hp hq h⟩
  have hport (j : Fin 4) {x y : ℝ} (hx : |x| < ε) (hx' : |x| < 1) (hy : |y| < 1) :
      quarterTurn j !₂[1 + x, y] ∈ X := by
    refine mem_openRect_iff.2 ((forall_abs_quarterTurn (P := (· < 1 + ε)) j _).2 fun i => ?_)
    rw [abs_lt] at hx hx'
    fin_cases i
    · exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
    · exact hy.trans (by linarith)
  -- between its ends a band does not meet the squares, outside its rectangle neither
  have hQc : IsClosed (⋃ v, D v '' vertexSquare) := isClosed_iUnion_of_finite fun v => by
    rw [vertexSquare_eq]
    exact ((isCompact_rect _ _).image_of_continuousOn ((hD v).smooth.continuousOn.mono
      (vertexSquare_eq ▸ hQX))).isClosed
  have hfree (e : A) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ openRect 0 1 η, p 0 ∈ Ioo (0 : ℝ) 1 →
      β e p ∉ ⋃ v, D v '' vertexSquare := by
    obtain ⟨κ, hκ, hκ0, hκ1⟩ := (hev.and (Ioo_mem_nhdsGT (lt_min hε one_half_pos))).exists
    obtain ⟨hκε, hκ1⟩ := lt_min_iff.1 hκ1
    have hnear (b : Bool) {p : Plane} (hp : p ∈ openRect 0 0 κ) (h0 : 0 < p 0) :
        β e (flip b p) ∉ ⋃ v, D v '' vertexSquare := by
      rw [(hκ e).2 b p hp]
      intro hmem
      obtain ⟨v, q, hq, h⟩ := mem_iUnion.1 hmem
      have h1 : |p 0| < κ := abs_lt.2 ⟨by linarith, by linarith [hp.1.2]⟩
      have h2 : |1 / 8 * p 1| < 1 := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [hp.2]
      have h3 := (hinj (hQX hq) (hport (k e b) (h1.trans hκε) (by linarith) h2) h).2
      rw [h3] at hq
      have h4 := (le_abs_self _).trans ((forall_abs_quarterTurn (P := (· ≤ 1)) _ _).1 hq 0)
      simp only [Matrix.cons_val_zero] at h4
      linarith
    have hmid : β e ⁻¹' (⋃ v, D v '' vertexSquare)ᶜ ∈ 𝓝ˢ (rect (κ / 2) (1 - κ / 2)) := by
      refine mem_nhdsSet_iff_forall.2 fun p hp => ?_
      have hpR : p ∈ rect 0 1 := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      have hpκ : p ∈ openRect 0 1 κ :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2]⟩
      refine ((hκ e).1.smooth.contMDiffAt ((isOpen_openRect _ _ _).mem_nhds
        hpκ)).continuousAt.preimage_mem_nhds (hQc.isOpen_compl.mem_nhds ?_)
      rw [hβ e p hpR]
      intro hmem
      obtain ⟨v, hv⟩ := mem_iUnion.1 hmem
      rw [hDB] at hv
      obtain ⟨q, hq, h⟩ := hv
      rcases (B.attach e v (p 0, p 1) ⟨hpR.1, abs_le.1 hp.2⟩ _ hq h.symm).1 with h | h
      · linarith [hp.1.1.trans_eq h]
      · linarith [h.symm.trans_le hp.1.2]
    filter_upwards [eventually_openRect_subset (by linarith) hmid, Ioo_mem_nhdsGT (half_pos hκ0)]
      with η hη hηκ p hp hp0
    rcases lt_or_ge (p 0) κ with h | h
    · exact hnear false (p := p)
        ⟨⟨by linarith [hp0.1], by linarith⟩, by linarith [hp.2, hηκ.2]⟩ hp0.1
    rcases lt_or_ge (1 - κ) (p 0) with h' | h'
    · have h2 := hnear true (p := flip true p) ?_ ?_
      · rwa [flip_flip] at h2
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [flip]
          linarith [hp0.2]
        · simp [flip]
          linarith [hp0.2]
        · simp [flip]
          linarith [hp.2, hηκ.2]
      · simpa [flip] using hp0.2
    · exact hη ⟨⟨by linarith [hηκ.1], by linarith [hηκ.1]⟩, hp.2⟩
  have hβd : Pairwise fun e e' => Disjoint (β e '' rect 0 1) (β e' '' rect 0 1) := by
    refine fun e e' he => disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    rw [hβ e p hp, hβ e' q hq] at h
    exact he (B.band_injective e' e _ ⟨hq.1, abs_le.1 hq.2⟩ _ ⟨hp.1, abs_le.1 hp.2⟩ h).1.symm
  have hβc (e : A) : ∀ p ∈ rect 0 1, ContinuousAt (β e) p := fun p hp => by
    obtain ⟨κ, hκ, hκ0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hκ0 : 0 < κ := hκ0
    exact ((hκ e).1.smooth.contMDiffAt ((isOpen_openRect _ _ _).mem_nhds
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2]⟩)).continuousAt
  -- the sizes
  obtain ⟨η, ⟨hη, hηfree, hηd⟩, hη0, hη1⟩ := (hev.and ((eventually_all.2 hfree).and
    (eventually_disjoint zero_le_one hβc hβd)) |>.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨L, hL, hLε, hLη⟩ : ∃ L : ℝ, 1 ≤ L ∧ 2 / L < ε ∧ 1 / L < η := by
    refine ⟨2 / ε + 1 / η + 1, ?_, ?_, ?_⟩
    · have : 0 < 2 / ε + 1 / η := by positivity
      linarith
    · rw [div_lt_comm₀ (by positivity) hε]
      have : 0 < 1 / η := by positivity
      linarith
    · rw [div_lt_comm₀ (by positivity) hη0]
      have : 0 < 2 / ε := by positivity
      linarith
  have hL0 : 0 < L := by linarith
  set c : ℝ := (1 + η / 2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hci : c⁻¹ = 1 + η / 2 := inv_inv _
  obtain ⟨Λ, hΛ, hΛi, hΛd, hΛQ, hΛX, hΛk⟩ := exists_squeeze hL
  have hΛX' : MapsTo Λ vertexBox X := fun p hp => mem_openRect_iff.2 fun i => by
    linarith [mem_openRect_iff.1 (hΛX hp) i]
  have hdisc (v : V) : IsPositivePatch o vertexBox fun p => D v (Λ p) :=
    patch_comp (hD v) hXo isOpen_vertexBox hΛ.contDiffOn hΛX' hΛi.injOn fun p _ => hΛd p
  have himage (v : V) : (fun p => D v (Λ p)) '' vertexSquare = D v '' vertexSquare := by
    rw [← image_image (D v) Λ, hΛQ]
  have hscale {p : Plane} (hp : p ∈ bandBox L) : scale L⁻¹ c⁻¹ p ∈ openRect 0 1 η := by
    obtain ⟨h0, h1, h2⟩ := hp
    rw [one_div] at hLη
    have hLi : 0 < L⁻¹ := inv_pos.2 hL0
    have h3 : L⁻¹ * (L + 1 / 2) = 1 + L⁻¹ / 2 := by field_simp
    have hs0 : scale L⁻¹ c⁻¹ p 0 = L⁻¹ * p 0 := by simp [scale_apply]
    have hs1 : scale L⁻¹ c⁻¹ p 1 = c⁻¹ * p 1 := by simp [scale_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hs0]
      nlinarith
    · rw [hs0]
      nlinarith
    · rw [hs1, hci, abs_mul, abs_of_pos (by positivity)]
      nlinarith [abs_nonneg (p 1)]
  have hbandp (e : A) : IsPositivePatch o (bandBox L) fun p => β e (scale L⁻¹ c⁻¹ p) := by
    refine patch_comp (hη e).1 (isOpen_openRect _ _ _) (isOpen_bandBox L)
      (scale L⁻¹ c⁻¹).contDiff.contDiffOn (fun p hp => hscale hp) ?_ fun p _ => ?_
    · intro p _ q _ h
      rw [scale_apply, scale_apply] at h
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      ext i; fin_cases i
      exacts [mul_left_cancel₀ (inv_ne_zero hL0.ne') h0, mul_left_cancel₀ (inv_ne_zero hc0.ne') h1]
    · rw [(scale L⁻¹ c⁻¹).fderiv, det_eq]
      simp only [scale_apply]
      simp
      positivity
  -- near its ends a band is a straight strip of the squares
  have hstraight (e : A) (b : Bool) {p : Plane} (hp : p ∈ openRect 0 0 η)
      (hpL : |L * p 0| ≤ 1 / 2) : β e (flip b p) =
        D (B.ends e b) (Λ (quarterTurn (k e b) !₂[1 + L * p 0, 1 / 8 * p 1])) := by
    have h1 : |1 / 8 * p 1| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [hp.2]
    have h2 : L * p 0 / L = p 0 := by field_simp
    rw [hΛk _ _ _ hpL h1, h2, (hη e).2 b p hp]
  -- the band graph
  let a : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  let b : Fin (Nat.card A) ≃ A := (Finite.equivFin A).symm
  let G : BandData F :=
    { numVertices := Nat.card V
      numEdges := Nat.card A
      disc := fun v p => D (a v) (Λ p)
      band := fun e p => β (b e) (scale L⁻¹ c⁻¹ p)
      src := fun e => a.symm (B.ends (b e) false)
      tgt := fun e => a.symm (B.ends (b e) true)
      srcSide := fun e => k (b e) false
      tgtSide := fun e => k (b e) true
      width := 1 / 8 * c⁻¹
      length := fun _ => L }
  have hw : 1 / 8 * c⁻¹ ≤ 1 / 2 := by
    rw [hci]
    linarith
  have hs (p : Plane) : L * scale L⁻¹ c⁻¹ p 0 = p 0 ∧
      1 / 8 * scale L⁻¹ c⁻¹ p 1 = 1 / 8 * c⁻¹ * p 1 := by
    constructor
    · simp [scale_apply, hL0.ne']
    · simp [scale_apply]
      ring
  have hLη' {x : ℝ} (hx : L * x ≤ 1 / 2) : x < η := by
    have : L * x < L * η := hx.trans_lt (by linarith [(div_lt_iff₀ hL0).1 hLη])
    exact lt_of_mul_lt_mul_left this hL0.le
  have hstart (e : A) {p : Plane} (hp : p ∈ bandBox L) (hp0 : p 0 < 1 / 2) :
      β e (scale L⁻¹ c⁻¹ p) =
        D (B.ends e false) (Λ (outPort (k e false) (1 / 8 * c⁻¹) p)) := by
    obtain ⟨h1, h2⟩ := hs p
    have h3 := hscale hp
    have h4 := hstraight e false (p := scale L⁻¹ c⁻¹ p) ⟨⟨h3.1.1, ?_⟩, h3.2⟩ (by
      rw [h1, abs_le]
      exact ⟨hp.1.le, hp0.le⟩)
    · rwa [h1, h2] at h4
    · rw [zero_add]
      exact hLη' (h1.trans_le hp0.le)
  have hend (e : A) {p : Plane} (hp : p ∈ bandBox L) (hp0 : L - 1 / 2 < p 0) :
      β e (scale L⁻¹ c⁻¹ p) =
        D (B.ends e true) (Λ (inPort (k e true) (1 / 8 * c⁻¹) L p)) := by
    obtain ⟨h1, h2⟩ := hs p
    have h3 := hscale hp
    have h5 : L * flip true (scale L⁻¹ c⁻¹ p) 0 = L - p 0 := by
      simp [flip, mul_sub, h1]
    have h6 : 1 / 8 * flip true (scale L⁻¹ c⁻¹ p) 1 = -(1 / 8 * c⁻¹ * p 1) := by
      rw [← h2]
      simp [flip]
    have h4 := hstraight e true (p := flip true (scale L⁻¹ c⁻¹ p)) ⟨⟨?_, ?_⟩, ?_⟩ (by
      rw [h5, abs_le]
      exact ⟨by linarith [hp.2.1], by linarith⟩)
    · rwa [flip_flip, h5, h6] at h4
    · have := h3.1.2
      simp [flip]
      linarith
    · rw [zero_add]
      exact hLη' (h5.trans_le (by linarith))
    · simpa [flip] using h3.2
  -- equal points of the larger squares
  have hsq {v w : V} {p q : Plane} (hp : p ∈ vertexBox) (hq : q ∈ vertexBox)
      (h : D v (Λ p) = D w (Λ q)) : v = w := (hinj (hΛX' hp) (hΛX' hq) h).1
  refine ⟨G, a, b, c, ?_, ⟨hc0, hc1⟩, fun v => (himage (a v)).trans (hDB (a v)),
    fun e s hs t ht => ?_, fun e => ⟨a.apply_symm_apply _, a.apply_symm_apply _⟩⟩
  · exact
      { width_pos := by positivity
        width_le := hw
        one_le_length := fun _ => hL
        disc_patch := fun v => hdisc (a v)
        disc_disjoint := fun v w hvw => disjoint_left.2 (by
          rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
          exact hvw (a.injective (hsq hq hp h).symm))
        band_patch := fun e => hbandp (b e)
        band_disjoint := fun e e' he => (hηd (b.injective.ne he)).mono
          (by
            rintro _ ⟨p, hp, rfl⟩
            exact mem_image_of_mem _ (hscale hp))
          (by
            rintro _ ⟨p, hp, rfl⟩
            exact mem_image_of_mem _ (hscale hp))
        band_start := fun e p hp hp0 => by
          show _ = D (a (a.symm _)) _
          rw [a.apply_symm_apply]
          exact hstart (b e) hp hp0
        band_end := fun e p hp hp0 => by
          show _ = D (a (a.symm _)) _
          rw [a.apply_symm_apply]
          exact hend (b e) hp hp0
        band_square := fun e v p hp hmem => by
          have hport {x : ℝ} (hx : |x| < 1) (j : Fin 4) {y : ℝ} (hy : |y| < 1) :
              quarterTurn j !₂[1 + x, y] ∈ vertexBox := by
            refine (forall_abs_quarterTurn (P := (· < 3)) j _).2 fun i => ?_
            rw [abs_lt] at hx
            fin_cases i
            · exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
            · exact hy.trans (by norm_num)
          have hwp : |1 / 8 * c⁻¹ * p 1| < 1 := by
            rw [abs_mul, abs_of_pos (by positivity)]
            nlinarith [hp.2.2, abs_nonneg (p 1)]
          have heq {w : V} {q : Plane} (hq : q ∈ vertexBox)
              (h : β (b e) (scale L⁻¹ c⁻¹ p) = D w (Λ q)) : v = a.symm w := by
            obtain ⟨q', hq', h'⟩ := hmem
            exact a.eq_symm_apply.2 (hsq (fun i => (hq' i).trans_lt (by norm_num)) hq (h'.trans h))
          rcases le_or_gt (p 0) 0 with h0 | h0
          · exact .inl ⟨h0, heq (hport (abs_lt.2 ⟨by linarith [hp.1], by linarith⟩) _ hwp)
              (hstart (b e) hp (by linarith))⟩
          rcases le_or_gt L (p 0) with h1 | h1
          · exact .inr ⟨h1, heq (hport (abs_lt.2 ⟨by linarith [hp.2.1], by linarith⟩) _
              (by rwa [abs_neg])) (hend (b e) hp (by linarith))⟩
          refine absurd (mem_iUnion.2 ⟨a v, (himage (a v)).le hmem⟩)
            (hηfree (b e) _ (hscale hp) ⟨?_, ?_⟩)
          · exact pos_of_mul_pos_right ((hs p).1.symm ▸ h0) hL0.le
          · refine lt_of_mul_lt_mul_left ?_ hL0.le
            rwa [(hs p).1, mul_one] }
  · have h1 : scale L⁻¹ c⁻¹ !₂[L * s, c * t] = !₂[s, t] := by
      rw [scale_apply]
      ext i; fin_cases i <;> simp [hL0.ne', hc0.ne']
    show β (b e) (scale L⁻¹ c⁻¹ !₂[L * s, c * t]) = _
    rw [h1]
    exact hβ (b e) _ ⟨hs, abs_le.2 ht⟩

end Published2.Links.BandGraph

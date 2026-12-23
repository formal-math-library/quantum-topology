/-
The manifold comes back when another one is cut along tori and solid tori are glued in.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.TightWeb.HopfCollar

/-!
# The given manifold as a component

A part of the manifold `N` lies in `Z`, which is cut along tori.  When the disjoint union of `Z` and
copies of the three-sphere is cut along tori and glued crosswise, then `N` is a component of the
result.

## Main result

* `FurtherProofs.TightWeb.IsHopfSum.exists_isHopfFilling`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs

open Orbifold

namespace Orbifold.MetricBundle.AgreesAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

theorem map_nhds_eq {f : X' → X} {x : X'} (h : F'.AgreesAt F f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨j, hj, h1, -⟩ := h
  rw [← map_congr h1, j.map_nhds_eq hj, h1.eq_of_nhds]

/-- A map is known where its composite with another one is. -/
theorem of_eq_comp [FiniteDimensional ℝ V] {f : X'' → X'} {g : X' → X} {c : X'' → X} {x : X''}
    (hc : F''.AgreesAt F c x) (hg : F'.AgreesAt F g (f x)) (hf : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, c y = g (f y)) : F''.AgreesAt F' f x := by
  obtain ⟨i, hi, h1, h2⟩ := hc
  obtain ⟨j, hj, h3, h4⟩ := hg
  refine ⟨i.trans j.symm, ⟨hi, ?_⟩, ?_, h2.trans h4.symm⟩
  · show i x ∈ j.target
    rw [h1.eq_of_nhds, h.self_of_nhds, ← h3.eq_of_nhds]
    exact j.map_source hj
  · filter_upwards [h1, h, hf.eventually h3, hf.eventually (j.open_source.mem_nhds hj)]
      with y h5 h6 h7 h8
    exact (congrArg j.symm (h5.trans (h6.trans h7.symm))).trans (j.left_inv h8)

end Orbifold.MetricBundle.AgreesAt

namespace TightWeb

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Each complex number has an angle. -/
theorem exists_eq_norm_mul (w : ℂ) : ∃ b : Circle, w = ‖w‖ * b :=
  ⟨Circle.exp w.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-- The core of a tube is not in the collar. -/
private theorem hopfTube_zero_notMem (s : Bool) (z : Circle) :
    ¬∃ q, hopfCollar q = hopfTube s (z, 0) := fun h => by
  have h1 : hopfTube s (z, 0) ∈ hopfLinkᶜ := range_hopfCollar ▸ h
  refine h1 ?_
  cases s <;> simp [hopfLink, hopfTube]

/-- The middle torus is the boundary of the solid tori of radius one. -/
private theorem norm_eq_one_of_eq {s : Bool} {p : Circle × ℂ} {y : Circle × Circle}
    (h : hopfCollar (y, 0) = hopfTube s p) : ‖p.2‖ = 1 := by
  have h1 := hopfTube_mul s (if s then y.2 else y.1) (if s then y.1 else y.2) one_pos
  have h2 := (isOpenEmbedding_hopfTube s).injective ((h1.trans (by cases s <;> simp)).trans h)
  rw [← congrArg Prod.snd h2, Complex.ofReal_one, one_mul, Circle.norm_coe]

/-- The tubes round different circles. -/
private theorem norm_mul_norm_eq_one {p q : Circle × ℂ} (h : hopfTube true p = hopfTube false q) :
    ‖p.2‖ * ‖q.2‖ = 1 := by
  have h0 := congrArg (fun x : S3 => x.1 0 ^ 2 + x.1 1 ^ 2) h
  have h1 : (q.1 : ℂ).re ^ 2 + (q.1 : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have h2 : p.2.re ^ 2 + p.2.im ^ 2 = ‖p.2‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have h3 : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
  have h4 : 0 < 1 + ‖q.2‖ ^ 2 := by positivity
  have h5 : (‖p.2‖ * ‖q.2‖) ^ 2 = 1 := by
    have h5 : (1 + ‖p.2‖ ^ 2)⁻¹ * ‖p.2‖ ^ 2 = (1 + ‖q.2‖ ^ 2)⁻¹ := by
      simpa [hopfTube, mul_pow, Real.sq_sqrt h3.le, Real.sq_sqrt h4.le, ← mul_add, h1, h2] using h0
    field_simp at h5
    linear_combination h5
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h5

variable {N Z ι μ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oN : Manifold.Orientation (𝓡 3) N} {oZ : Manifold.Orientation (𝓡 3) Z}
  {U : ι → (Circle × Circle) × ℝ → Z} {V : μ → Circle × ℂ → N} {j : N → Z} {m : μ → ι × Bool}

namespace IsTorusCut

variable (hV : IsTorusCut oN oZ V j U m)
include hV

/-- The solid tori of radius one. -/
theorem mem_iff {k : μ} {p : Circle × ℂ} :
    V k p ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} ↔ ‖p.2‖ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion_of_mem k ⟨p, h, rfl⟩⟩
  obtain ⟨l, q, hq, h⟩ := mem_iUnion.1 h
  obtain rfl : l = k := by
    by_contra hl
    exact disjoint_left.1 (hV.disjoint_tube hl) ⟨q, rfl⟩ ⟨p, h.symm⟩
  rwa [← (hV.isOpenEmbedding_tube l).injective h]

private theorem isClosed_iUnion [T2Space N] [Finite μ] :
    IsClosed (⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) := by
  refine isClosed_iUnion_of_finite fun k =>
    (IsCompact.image ?_ (hV.isOpenEmbedding_tube k).continuous).isClosed
  have h : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall 0 1 := by
    ext p
    simp
  exact h ▸ isCompact_univ.prod (isCompact_closedBall 0 1)

/-- The points outside the solid tori are not on the middle tori. -/
private theorem apply_ne [T2Space N] [Finite μ] (hm : ∀ i, ∃ k, (m k).1 = i) {x : N}
    (hx : x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) (i : ι) (y : Circle × Circle) : U i (y, 0) ≠ j x := by
  intro h
  obtain ⟨k, rfl⟩ := hm i
  let q : Circle × Circle := if (m k).2 then y.swap else y
  have hq {r : ℝ} (h1 : 1 < r) (h2 : r < 2) : j (V k (q.1, r * q.2)) =
      U (m k).1 (y, if (m k).2 then Real.log r else -Real.log r) := by
    rw [hV.apply_tube k q.1 q.2 r h1 h2]
    cases hs : (m k).2 <;> simp [q, hs]
  have h1 : Tendsto (fun r : ℝ => V k (q.1, r * q.2)) (𝓝[>] 1) (𝓝 (V k (q.1, q.2))) :=
    (((hV.isOpenEmbedding_tube k).continuous.comp (by fun_prop :
      Continuous fun r : ℝ => ((q.1, r * q.2) : Circle × ℂ))).tendsto' 1 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ => U (m k).1 (y, if (m k).2 then Real.log r else -Real.log r))
      (𝓝[>] 1) (𝓝 (j x)) := by
    have h3 : ContinuousAt (fun r => if (m k).2 then Real.log r else -Real.log r) 1 := by
      have h4 := Real.continuousAt_log one_ne_zero
      split_ifs
      exacts [h4, h4.neg]
    have h4 := (hV.isOpenEmbedding (m k).1).continuous.continuousAt.comp
      (ContinuousAt.prodMk (continuousAt_const (y := y)) h3)
    rw [← h]
    simpa [ContinuousAt, comp_def] using h4.mono_left nhdsWithin_le_nhds
  obtain ⟨A, B, hA, hB, hVA, hxB, hAB⟩ := t2_separation (x := V k (q.1, q.2)) (y := x) fun h3 =>
    hx (h3 ▸ hV.mem_iff.2 (Circle.norm_coe _).le)
  have h3 : j '' (B ∩ (⋃ k, V k '' {p | ‖p.2‖ ≤ 1})ᶜ) ∈ 𝓝 (j x) := by
    rw [← (hV.isLocalDiffeomorphAt x hx).map_nhds_eq']
    exact image_mem_map (inter_mem (hB.mem_nhds hxB)
      (hV.isClosed_iUnion.isOpen_compl.mem_nhds hx))
  obtain ⟨r, hrA, ⟨x', ⟨hx'B, hx'⟩, he⟩, hr1, hr2⟩ := ((h1.eventually_mem (hA.mem_nhds hVA)).and
    ((h2.eventually_mem h3).and (Ioo_mem_nhdsGT one_lt_two))).exists
  have h4 : V k (q.1, r * q.2) = x' := hV.injOn (fun h4 => hr1.not_ge (by
    simpa [abs_of_pos (one_pos.trans hr1), Circle.norm_coe] using hV.mem_iff.1 h4)) hx'
      ((hq hr1 hr2).trans he.symm)
  exact disjoint_left.1 hAB hrA (h4 ▸ hx'B)

end IsTorusCut

variable {Y' : Type} [TopologicalSpace Y']

/-- The three-sphere without one of the circles as a part of the orbifold `Y'`. -/
private def piece (v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y')
    (f : ι → S3 → Y') (n : ι × Bool) : S3 → Y' :=
  extend hopfCollar (fun q => v (!n.2) (q.2, ⟨n.1, q.1⟩)) (f n.1)

private theorem piece_hopfCollar
    (v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y') (f : ι → S3 → Y')
    (n : ι × Bool) (q : (Circle × Circle) × ℝ) :
    piece v f n (hopfCollar q) = v (!n.2) (q.2, ⟨n.1, q.1⟩) :=
  injective_hopfCollar.extend_apply _ _ _

variable [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀} {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {Y : Type} [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {a : Z → Y}
  {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y}

namespace IsHopfSum

variable (hY : IsHopfSum F₀ oZ P U F a b u)
include hY

/-- Points off the middle tori. -/
private theorem ne_of_norm_lt (i : ι) {s : Bool} {p : Circle × ℂ} (hp : ‖p.2‖ < 1) (t : Bool)
    (σ : Σ _ : ι, Circle × Circle) : u t (0, σ) ≠ b i (hopfTube s p) := fun h => by
  obtain ⟨i', y⟩ := σ
  have hb (i : ι) (x : S3) : b i x ∈ (b i).target := (b i).map_source (hY.source_eq i ▸ mem_univ x)
  cases t
  · rw [hY.apply_false] at h
    obtain rfl : i' = i := by
      by_contra hi
      exact disjoint_left.1 (hY.disjoint hi) (hb i' _) (h ▸ hb i _)
    exact hp.ne (norm_eq_one_of_eq ((b i').injOn (hY.source_eq i' ▸ mem_univ _)
      (hY.source_eq i' ▸ mem_univ _) h))
  · rw [hY.apply_true] at h
    exact (hY.compl_range.ge (mem_iUnion_of_mem i (hb i _))) ⟨_, h⟩

/-- The points outside the solid tori are not on the middles of the collars. -/
private theorem ne_of_notMem [T2Space N] [Finite μ] (hV : IsTorusCut oN oZ V j U m)
    (hm : ∀ i, ∃ k, (m k).1 = i) {x : N} (hx : x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) (t : Bool)
    (σ : Σ _ : ι, Circle × Circle) : u t (0, σ) ≠ a (j x) := fun h => by
  obtain ⟨i, y⟩ := σ
  cases t
  · rw [hY.apply_false] at h
    exact hY.compl_range.ge (mem_iUnion_of_mem i ((b i).map_source (hY.source_eq i ▸ mem_univ _)))
      ⟨_, h.symm⟩
  · obtain ⟨_, _, -, -, hw⟩ := hY.isWindow
    rw [hY.apply_true] at h
    exact hV.apply_ne hm hx i y (hw.isOpenEmbedding.injective h)

end IsHopfSum

variable [OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle)]
  {TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle) 2} {G : QuaternionBundle TS}
  [OrbifoldSpace (𝓡 3) Y'] {T' : MetricFrame (𝓡 3) Y' 3} {F' : QuaternionBundle T'}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y'} {Ψ : Y ≃ Y'}

namespace IsHopfSum

variable (hY : IsHopfSum F₀ oZ P U F a b u) (hΨ : Join.IsCrossing G F F' u v Ψ)
include hY hΨ

/-- The piece on the solid torus of radius one. -/
private theorem piece_hopfTube (n : ι × Bool) {p : Circle × ℂ} (hp : ‖p.2‖ < 1) :
    piece v (fun i x => Ψ (b i x)) n (hopfTube n.2 p) = Ψ (b n.1 (hopfTube n.2 p)) := by
  obtain ⟨i, s⟩ := n
  obtain ⟨z, w⟩ := p
  obtain rfl | hw := eq_or_ne w 0
  · exact extend_apply' _ _ _ (hopfTube_zero_notMem s z)
  · obtain ⟨c, hc⟩ := exists_eq_norm_mul w
    rw [hc, hopfTube_mul s z c (norm_pos_iff.2 hw), piece_hopfCollar]
    have h1 := Real.log_neg (norm_pos_iff.2 hw) hp
    cases s
    · exact ((hΨ.apply_of_pos false _ _ (neg_pos.2 h1)).symm.trans
        (congrArg Ψ (hY.apply_false _ i _)))
    · exact ((hΨ.apply_of_nonpos false _ _ h1.le).symm.trans
        (congrArg Ψ (hY.apply_false _ i _)))

/-- **The pieces** of the new orbifold. -/
private theorem agreesAt_piece (n : ι × Bool) (p : Circle × ℂ) :
    F₀.AgreesAt F'.toMetricBundle (piece v (fun i x => Ψ (b i x)) n) (hopfTube n.2 p) := by
  have hb (x : S3) : x ∈ (b n.1).source := hY.source_eq n.1 ▸ mem_univ x
  obtain hp | hp := lt_or_ge ‖p.2‖ 1
  · refine ((hΨ.agreesAt _ fun t σ => ne_of_norm_lt hY n.1 hp t σ).comp
      ((hY.agreesAlong n.1).agreesAt (hb _))).congr ?_
    have h1 : IsOpen (hopfTube n.2 '' {p | ‖p.2‖ < 1}) := (isOpenEmbedding_hopfTube n.2).isOpenMap _
      (isOpen_lt continuous_snd.norm continuous_const)
    filter_upwards [h1.mem_nhds (mem_image_of_mem _ hp)]
    rintro _ ⟨q, hq, rfl⟩
    exact piece_hopfTube hY hΨ n hq
  · obtain ⟨i, s⟩ := n
    obtain ⟨z, w⟩ := p
    obtain ⟨c, hc⟩ := exists_eq_norm_mul w
    rw [hc, hopfTube_mul s z c (one_pos.trans_le hp)]
    generalize (if s then ((c, z), Real.log ‖w‖) else ((z, c), -Real.log ‖w‖)) = q
    let f : (ℝ × Σ _ : ι, Circle × Circle) → S3 := fun w => hopfCollar (w.2.2, w.1)
    have hf : Continuous f := isLocalDiffeomorph_hopfCollar.contMDiff.continuous.comp
      (((continuous_sigma fun _ => continuous_id).comp continuous_snd).prodMk continuous_fst)
    have h1 : ∀ᶠ w : ℝ × Σ _ : ι, Circle × Circle in 𝓝 (q.2, ⟨i, q.1⟩), w.2.1 = i :=
      ((isOpen_sigma_fst_preimage {i}).preimage continuous_snd).mem_nhds rfl
    have h2 : G.cylinder.AgreesAt F₀.toMetricBundle f (q.2, ⟨i, q.1⟩) :=
      ((hΨ.agreesAlong false).agreesAt (hΨ.isPair.mem_source _ _)).of_eq_comp
        ((hY.agreesAlong i).agreesAt (hb _)) hf.continuousAt (h1.mono fun w hw => by
          obtain ⟨x, i', y⟩ := w
          obtain rfl : i' = i := hw
          exact hY.apply_false x i' y)
    refine h2.of_comp_eq ((hΨ.agreesAlong' (!s)).agreesAt (hΨ.isPair'.mem_source _ _))
      (h1.mono fun w hw => ?_)
    obtain ⟨x, i', y⟩ := w
    obtain rfl : i' = i := hw
    exact piece_hopfCollar v _ (i', s) (y, x)

/-- **The manifold in the new orbifold.** -/
private theorem exists_isOpenEmbedding [T2Space N] [Finite μ] (hV : IsTorusCut oN oZ V j U m)
    (hm : ∀ i, ∃ k, (m k).1 = i) : ∃ c : N → Y', IsOpenEmbedding c ∧
    (∀ x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}, c x = Ψ (a (j x))) ∧ ∀ k p, ‖p.2‖ < 2 →
      c (V k p) = piece v (fun i x => Ψ (b i x)) (m k) (hopfTube (m k).2 p) := by
  have ⟨_, _, _, _, hw⟩ := hY.isWindow
  have hb (i : ι) (x : S3) : x ∈ (b i).source := hY.source_eq i ▸ mem_univ x
  let e : {w : μ × (Circle × ℂ) // ‖w.2.2‖ ≤ 1} → N := fun w => V w.1.1 w.1.2
  have he : Injective e := fun ⟨⟨k, p⟩, hp⟩ ⟨⟨k', p'⟩, hp'⟩ h => by
    obtain rfl : k = k' := by
      by_contra hk
      exact disjoint_left.1 (hV.disjoint_tube hk) ⟨p, rfl⟩ ⟨p', h.symm⟩
    obtain rfl := (hV.isOpenEmbedding_tube k).injective h
    rfl
  let q (k : μ) (p : Circle × ℂ) : Y' := piece v (fun i x => Ψ (b i x)) (m k) (hopfTube (m k).2 p)
  let c : N → Y' := extend e (fun w => q w.1.1 w.1.2) fun x => Ψ (a (j x))
  have h1 : ∀ x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}, c x = Ψ (a (j x)) := fun x hx =>
    extend_apply' _ _ _ fun ⟨w, hw⟩ => hx (hw ▸ hV.mem_iff.2 w.2)
  have h2 (k p) (hp : ‖p.2‖ < 2) : c (V k p) = q k p := by
    obtain hp' | hp' := le_or_gt ‖p.2‖ 1
    · exact he.extend_apply _ _ (⟨(k, p), hp'⟩ : {w : μ × (Circle × ℂ) // ‖w.2.2‖ ≤ 1})
    · rw [h1 _ fun h => hp'.not_ge (hV.mem_iff.1 h)]
      obtain ⟨z, w⟩ := p
      obtain ⟨z', hz'⟩ := exists_eq_norm_mul w
      have h3 := Real.log_pos hp'
      simp only [q]
      rw [hz', hV.apply_tube k z z' _ hp' hp, hopfTube_mul _ _ _ (one_pos.trans hp'),
        piece_hopfCollar, ← hY.apply_true]
      cases (m k).2
      exacts [hΨ.apply_of_nonpos true _ _ (neg_neg_of_pos h3).le, hΨ.apply_of_pos true _ _ h3]
  have h3 (x : N) : map c (𝓝 x) = 𝓝 (c x) := by
    by_cases hx : x ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      have hp2 : ‖p.2‖ < 2 := hp.trans_lt one_lt_two
      rw [← (hV.isOpenEmbedding_tube k).map_nhds_eq, map_map, h2 k p hp2,
        ← (agreesAt_piece hY hΨ (m k) p).map_nhds_eq, ← (isOpenEmbedding_hopfTube _).map_nhds_eq,
        map_map]
      refine Filter.map_congr ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp2] with r hr
        using h2 k r hr
    · rw [Filter.map_congr ((hV.isClosed_iUnion.isOpen_compl.eventually_mem hx).mono h1), h1 x hx,
        ← (hΨ.agreesAt _ (ne_of_notMem hY hV hm hx)).map_nhds_eq,
        ← hw.isOpenEmbedding.map_nhds_eq, ← (hV.isLocalDiffeomorphAt x hx).map_nhds_eq', map_map,
        map_map]
      rfl
  have h4 (k p) (hp : ‖p.2‖ < 1) : c (V k p) = Ψ (b (m k).1 (hopfTube (m k).2 p)) :=
    (h2 k p (hp.trans one_lt_two)).trans (piece_hopfTube hY hΨ (m k) hp)
  have h5 (k) (p : Circle × ℂ) (hp : ‖p.2‖ = 1) : ∃ y, hopfTube (m k).2 p = hopfCollar (y, 0) ∧
      c (V k p) = v (!(m k).2) (0, ⟨(m k).1, y⟩) := by
    obtain ⟨z, w⟩ := p
    obtain ⟨z', hz'⟩ := exists_eq_norm_mul w
    have h6 : hopfTube (m k).2 (z, w) =
        hopfCollar (if (m k).2 then (z', z) else (z, z'), 0) := by
      rw [hz', hp, hopfTube_mul _ _ _ one_pos]
      cases (m k).2 <;> simp
    refine ⟨_, h6, (h2 k _ (hp.trans_lt one_lt_two)).trans ?_⟩
    simp only [q]
    rw [h6, piece_hopfCollar]
  have h6 (t σ) : v t (0, σ) = Ψ (u t (0, σ)) := (hΨ.apply_of_nonpos t 0 σ le_rfl).symm
  have h7 {x} (hx : x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) (k) {p} (hp : ‖p.2‖ ≤ 1) :
      c x ≠ c (V k p) := fun h => by
    rw [h1 x hx] at h
    obtain hp | hp := hp.lt_or_eq
    · rw [h4 k p hp] at h
      exact hY.compl_range.ge (mem_iUnion_of_mem _ ((b _).map_source (hb _ _)))
        ⟨_, Ψ.injective h⟩
    · obtain ⟨y, -, hy⟩ := h5 k p hp
      rw [hy, h6] at h
      exact ne_of_notMem hY hV hm hx _ _ (Ψ.injective h).symm
  have h8 {k l} {p r : Circle × ℂ} (hi : (m k).1 = (m l).1)
      (h : hopfTube (m k).2 p = hopfTube (m l).2 r)
      (hs : (m k).2 ≠ (m l).2 → ‖p.2‖ * ‖r.2‖ ≠ 1) : V k p = V l r := by
    by_cases hkl : (m k).2 = (m l).2
    · obtain rfl := hV.injective (Prod.ext hi hkl)
      rw [(isOpenEmbedding_hopfTube _).injective h]
    · refine absurd ?_ (hs hkl)
      cases hk : (m k).2 <;> cases hl : (m l).2 <;> rw [hk, hl] at h hkl
      exacts [(hkl rfl).elim, (mul_comm _ _).trans (norm_mul_norm_eq_one h.symm),
        norm_mul_norm_eq_one h, (hkl rfl).elim]
  have h9 : Injective c := fun x x' h => by
    by_cases hx : x ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} <;>
      by_cases hx' : x' ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨l, r, hr, rfl⟩ := mem_iUnion.1 hx'
      obtain hp | hp := (show ‖p.2‖ ≤ 1 from hp).lt_or_eq <;>
        obtain hr | hr := (show ‖r.2‖ ≤ 1 from hr).lt_or_eq
      · rw [h4 k p hp, h4 l r hr] at h
        have h10 := Ψ.injective h
        have hi : (m k).1 = (m l).1 := by
          by_contra hi
          exact disjoint_left.1 (hY.disjoint hi) ((b _).map_source (hb _ (hopfTube (m k).2 p)))
            (h10 ▸ (b _).map_source (hb _ _))
        rw [hi] at h10
        exact h8 hi ((b _).injOn (hb _ _) (hb _ _) h10) fun _ =>
          (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hp hr.le).ne
      · obtain ⟨y, -, hy⟩ := h5 l r hr
        rw [h4 k p hp, hy, h6] at h
        exact absurd (Ψ.injective h).symm (ne_of_norm_lt hY _ hp _ _)
      · obtain ⟨y, -, hy⟩ := h5 k p hp
        rw [h4 l r hr, hy, h6] at h
        exact absurd (Ψ.injective h) (ne_of_norm_lt hY _ hr _ _)
      · obtain ⟨y, hy, hy'⟩ := h5 k p hp
        obtain ⟨y₁, hy₁, hy₁'⟩ := h5 l r hr
        rw [hy', hy₁'] at h
        obtain ⟨hs, h10⟩ := hΨ.isPair'.apply_eq_iff.1 h
        simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h10
        obtain ⟨hi, rfl⟩ := h10
        exact h8 hi (hy.trans hy₁.symm) fun h11 => (h11 (Bool.not_inj hs)).elim
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact (h7 hx' k hp h.symm).elim
    · obtain ⟨l, r, hr, rfl⟩ := mem_iUnion.1 hx'
      exact (h7 hx l hr h).elim
    · rw [h1 x hx, h1 x' hx'] at h
      exact hV.injOn hx hx' (hw.isOpenEmbedding.injective (Ψ.injective h))
  exact ⟨c, .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x => (h3 x).le) h9
    (isOpenMap_iff_nhds_le.2 fun x => (h3 x).ge), h1, h2⟩

end IsHopfSum

/-- **The manifold comes back** as a component of the orbifold which arises by cutting along tori
and gluing crosswise. -/
theorem IsHopfSum.exists_isHopfFilling [T2Space N] [CompactSpace N] [Nonempty N] [T2Space Y']
    [Finite μ] (hY : IsHopfSum F₀ oZ P U F a b u) (hΨ : Join.IsCrossing G F F' u v Ψ)
    (hV : IsTorusCut oN oZ V j U m)
    (hm : ∀ i, ∃ k, (m k).1 = i) :
    ∃ (_ : OrbifoldSpace (𝓡 3) N) (TN : MetricFrame (𝓡 3) N 3) (FN : QuaternionBundle TN)
      (c : OpenPartialHomeomorph N Y'), c.source = univ ∧
      FN.AgreesAlong F'.toMetricBundle c ∧ IsHopfFilling F₀ F a V j m FN := by
  obtain ⟨c, hc, h1, h2⟩ := exists_isOpenEmbedding hY hΨ hV hm
  have ⟨_, _, _, _, hw⟩ := hY.isWindow
  let C := hc.toOpenPartialHomeomorph c
  have hC : C.symm.source.Nonempty := ⟨_, C.map_source (mem_univ (Classical.arbitrary N))⟩
  obtain ⟨_, TN, FN, h3, -⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (F := F') (F' := F')
    (a := C.symm) (a' := C.symm) hC hC (union_self _)
    ((MetricBundle.AgreesAlong.refl _).of_eqOn (subset_univ _) fun y hy => C.right_inv hy.1)
  have h4 : FN.AgreesAlong F'.toMetricBundle C := h3.symm
  have h5 (x : N) : FN.AgreesAt F'.toMetricBundle c x := h4.agreesAt (mem_univ x)
  refine ⟨_, TN, FN, C, rfl, h4, ⟨fun {x} hx => ?_, fun k => ?_⟩⟩
  · have h6 : ContinuousAt j x := (hV.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
    exact (h5 x).of_eq_comp (hΨ.agreesAt _ (ne_of_notMem hY hV hm hx))
      (hw.isOpenEmbedding.continuous.continuousAt.comp h6)
      ((hV.isClosed_iUnion.isOpen_compl.eventually_mem hx).mono h1)
  · have hV' := hV.isOpenEmbedding_tube k
    have hO : IsOpen {p : Circle × ℂ | ‖p.2‖ < 2} := isOpen_lt continuous_snd.norm continuous_const
    let f := hV'.toOpenPartialHomeomorph
    let t := (f.symm.trans ((isOpenEmbedding_hopfTube (m k).2).toOpenPartialHomeomorph _)).restrOpen
      (V k '' {p | ‖p.2‖ < 2}) (hV'.isOpenMap _ hO)
    have ht (p : Circle × ℂ) : t (V k p) = hopfTube (m k).2 p :=
      congrArg (hopfTube (m k).2) (f.left_inv (mem_univ p))
    have hs : t.source = V k '' {p | ‖p.2‖ < 2} :=
      inter_eq_right.2 (image_subset_iff.2 fun p _ => ⟨f.map_source (mem_univ p), mem_univ _⟩)
    refine ⟨t, hs, fun p _ => ht p, .of_forall fun x hx => ?_⟩
    have hx' := hs ▸ hx
    obtain ⟨p, hp, rfl⟩ := id hx'
    refine (h5 (V k p)).of_eq_comp (g := piece v (fun i x => Ψ (b i x)) (m k))
      (ht p ▸ agreesAt_piece hY hΨ (m k) p) (t.continuousAt hx) ?_
    filter_upwards [(hV'.isOpenMap _ hO).mem_nhds hx']
    rintro _ ⟨r, hr, rfl⟩
    rw [ht, h2 k r hr]

end TightWeb

end FurtherProofs

end

/-
Unique continuation on a sum of two four-manifolds along a thin tube about a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Leaves

/-!
# Unique continuation on sums along a circle

A cylinder and a closed four-manifold are joined along a thin tube about a circle.  The terms of an
equation on the sum see the slices of the cylinder without the tube, and on the other side circles
which are parallel to the axis of the tube.  A section which solves such an equation and vanishes
far out on the ends is zero.

## Main definition

* `FurtherProofs.InstantonKnot.CircleSum.leaf S a R x`: what the terms at the point `x` see.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.ae_eq_zero_of_leaves`: unique continuation.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Metric
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

section Leaves

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} (S : CircleSum Y L M u ℓ)

/-- The closed tube about the knot in the three-manifold. -/
def closedTube : Set Y := S.tube '' {p | ‖p.2‖ ≤ S.size 2}

/-- What the terms at the point `x` see: on the side of the cylinder the slice, without the tube
until the time `a`, and on the other side the circle parallel to the axis, between the distances
`R / 2` and `R`. -/
def leaf (a R : ℝ) (x : M) : Set M :=
  {y | (∃ t b c, S.outer (t, b) = x ∧ S.outer (t, c) = y ∧
      (|t| ≤ a → b ∉ S.closedTube ∧ c ∉ S.closedTube)) ∨
    ∃ v w, S.inner (u v) = x ∧ S.inner (u w) = y ∧ v.2 = w.2 ∧ R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R}

variable {S} {a R t : ℝ} {b : Y} {x y : M}

theorem notMem_tubeBox (ha : S.size 2 < a) (h : |t| ≤ a → b ∉ S.closedTube) :
    (t, b) ∉ tubeBox S.tube (S.size 2) := fun ⟨h1, p, hp, h2⟩ => h (h1.trans ha.le) ⟨p, hp, h2⟩

end Leaves

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [IsManifold (𝓡 4) ∞ L] {T₄ : MetricFrame (𝓡 4) L 4} {ℓ c ρ : ℝ} {U : FlatTube T₄ ℓ c (-1) ρ}

section Points

variable {M : Type*} [TopologicalSpace M] {S : CircleSum Y L M U.map ℓ} {a R : ℝ} {x y : M}

theorem mem_source_outer_of_notMem {q : ℝ × Y} (h : q ∉ tubeBox S.tube (S.size 2)) :
    q ∈ S.outer.source :=
  mem_source_outer fun h' => h (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h')

/-- On the side of the cylinder the terms see the slices. -/
theorem exists_outer_of_mem_leaf (ha : S.size 2 < a) (hR : S.radius 2 < R / 2) (hρ : R < ρ)
    (hy : y ∈ S.leaf a R x) (h : x ∈ S.outer.target ∨ y ∈ S.outer.target) :
    ∃ t b c, (t, b) ∉ tubeBox S.tube (S.size 2) ∧ (t, c) ∉ tubeBox S.tube (S.size 2) ∧
      S.outer (t, b) = x ∧ S.outer (t, c) = y ∧
        (|t| ≤ a → b ∉ S.closedTube ∧ c ∉ S.closedTube) := by
  obtain ⟨t, b, c, h1, h2, h3⟩ | ⟨v, w, h1, h2, h3, h4, h5⟩ := hy
  · exact ⟨t, b, c, notMem_tubeBox ha fun h => (h3 h).1, notMem_tubeBox ha fun h => (h3 h).2,
      h1, h2, h3⟩
  have key {v : ℝ × EuclideanSpace ℝ (Fin 3)} (h4 : R / 2 ≤ ‖v.2‖) (h5 : ‖v.2‖ ≤ R) :
      S.inner (U.map v) ∉ S.outer.target := S.inner_notMem fun h =>
    ((U.map_mem_core_iff neg_one_lt_zero ((hR.trans_le h4).trans (h5.trans_lt hρ))
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), h5.trans_lt hρ⟩).1 h).not_gt (hR.trans_le h4)
  obtain h | h := h
  · exact absurd (h1 ▸ h) (key h4 h5)
  · exact absurd (h2 ▸ h) (key (h3 ▸ h4) (h3 ▸ h5))

/-- On the other side the terms see the circles. -/
theorem exists_inner_of_mem_leaf (ha : S.size 2 < a) (hy : y ∈ S.leaf a R x)
    (h : x ∈ S.inner.target ∨ y ∈ S.inner.target) : ∃ v w, S.inner (U.map v) = x ∧
      S.inner (U.map w) = y ∧ v.2 = w.2 ∧ R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R := by
  obtain ⟨t, b, c, h1, h2, h3⟩ | h1 := hy
  · obtain h | h := h
    · exact absurd (h1 ▸ h) (S.outer_notMem (notMem_tubeBox ha fun h => (h3 h).1))
    · exact absurd (h2 ▸ h) (S.outer_notMem (notMem_tubeBox ha fun h => (h3 h).2))
  · exact h1

end Points

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {T₃ : MetricFrame (𝓡 3) Y 3}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : CircleSum Y L M U.map ℓ} {a R : ℝ}

omit [CompactSpace Y] [T2Space Y] in
/-- The time on the side of the cylinder. -/
private theorem contMDiffOn_time (hj : T₃.cylinder.IsIdentification T S.outer) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (S.outer.symm x).1) S.outer.target :=
  contMDiff_fst.comp_contMDiffOn hj.contMDiffOn_symm

omit [CompactSpace Y] [T2Space Y] in
private theorem exists_frameDeriv_ne_zero (hj : T₃.cylinder.IsIdentification T S.outer) {x : M}
    (hx : x ∈ S.outer.target) :
    ∃ i, frameDeriv T.frame i (fun x => (S.outer.symm x).1) x ≠ 0 := by
  refine ⟨0, ?_⟩
  obtain ⟨q, hq, rfl⟩ := S.outer.image_source_eq_target.superset hx
  rw [← hj.frameDeriv_comp hq 0 (((contMDiffOn_time hj).contMDiffAt
    (S.outer.open_target.mem_nhds hx)).mdifferentiableAt (by simp))]
  have h1 : (fun x => (S.outer.symm x).1) ∘ S.outer =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [S.outer.open_source.mem_nhds hq] with q hq
    exact congrArg Prod.fst (S.outer.left_inv hq)
  have h2 := T₃.frameDeriv_fst 0 q
  rw [frameDeriv, ← h1.mfderiv_eq] at h2
  exact h2.trans_ne (by simp)

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
variable (S) in
private theorem isClosed_image_tube (b : ℝ) : IsClosed (S.tube '' {p | ‖p.2‖ ≤ b}) := by
  have h1 : {p : Circle × ℂ | ‖p.2‖ ≤ b} = univ ×ˢ closedBall 0 b := by ext; simp
  rw [h1]
  exact ((isCompact_univ.prod (isCompact_closedBall 0 _)).image
    S.isTube.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- A cut-off on the side of the cylinder, which off the tube is a function of the time. -/
private theorem exists_cutoff [T2Space M] (hj : T₃.cylinder.IsIdentification T S.outer) {K : Set ℝ}
    (hK : IsCompact K) (hKa : K ⊆ Ioo (-a) a) :
    ∃ (ψ : M → ℝ) (φ : ℝ → ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x ∈ tsupport ψ, ∃ q : ℝ × Y, |q.1| < a ∧ q.2 ∉ S.tube '' {p | ‖p.2‖ ≤ S.size 0} ∧
        S.outer q = x) ∧
      (∀ q : ℝ × Y, q.1 ∈ K → q.2 ∉ S.tube '' {p | ‖p.2‖ < S.size 2} →
        ψ =ᶠ[𝓝 (S.outer q)] fun _ => 1) ∧
      (∀ t, a ≤ |t| → φ t = 0) ∧
      (∀ q ∉ tubeBox S.tube (S.size 2), (|q.1| ≤ a → q.2 ∉ S.closedTube) →
        ψ (S.outer q) = φ q.1) ∧
      ∀ x ∉ S.outer.target, ψ x = 0 := by
  obtain ⟨K', hK', hKK', hK'a⟩ := exists_compact_between hK isOpen_Ioo hKa
  obtain ⟨φ, hφ1, hφ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ)
    hK.isClosed hKK'
  have ho (b : ℝ) : IsOpen (S.tube '' {p | ‖p.2‖ < b}) :=
    S.isTube.isLocalDiffeomorph.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)
  have hle {b b' : ℝ} (h : b < b') :
      S.tube '' {p | ‖p.2‖ ≤ b} ⊆ S.tube '' {p | ‖p.2‖ < b'} :=
    image_mono fun p hp => lt_of_le_of_lt hp h
  have hlt (b : ℝ) : S.tube '' {p | ‖p.2‖ < b} ⊆ S.tube '' {p | ‖p.2‖ ≤ b} :=
    image_mono fun p (hp : ‖p.2‖ < b) => hp.le
  have h01 : S.size 0 < S.size 1 := S.strictMono_size (by decide)
  have h12 : S.size 1 < S.size 2 := S.strictMono_size (by decide)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (S.isClosed_image_tube (S.size 1)) (ho (S.size 2)).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (hle h12))
  set g : M → ℝ := fun x => φ (S.outer.symm x).1 * χ (S.outer.symm x).2
  have hg {x : M} (hx : x ∈ S.outer.target) : ContMDiffAt I 𝓘(ℝ) ∞ g x := by
    have h1 := hj.contMDiffOn_symm.contMDiffAt (S.outer.open_target.mem_nhds hx)
    exact (φ.contMDiff.comp contMDiff_fst |>.contMDiffAt.comp x h1).mul
      (χ.contMDiff.comp contMDiff_snd |>.contMDiffAt.comp x h1)
  have hgq {q : ℝ × Y} (hq : q ∈ S.outer.source) :
      S.outer.target.indicator g (S.outer q) = φ q.1 * χ q.2 := by
    rw [indicator_of_mem (S.outer.map_source hq)]
    show φ (S.outer.symm (S.outer q)).1 * χ (S.outer.symm (S.outer q)).2 = _
    rw [S.outer.left_inv hq]
  set C : Set (ℝ × Y) := K' ×ˢ (S.tube '' {p | ‖p.2‖ < S.size 1})ᶜ
  have hC : IsCompact C := hK'.prod (ho _).isClosed_compl.isCompact
  have hC0 {q : ℝ × Y} (hq : q ∈ C) : q.2 ∉ S.tube '' {p | ‖p.2‖ ≤ S.size 0} := fun h =>
    hq.2 (hle h01 h)
  have hCs : C ⊆ S.outer.source := fun q hq => mem_source_outer fun h => hC0 hq
    (h.2.imp fun p hp => ⟨hp.1, hp.2⟩)
  have hCc : IsCompact (S.outer '' C) := hC.image_of_continuousOn (S.outer.continuousOn.mono hCs)
  have hψ : tsupport (S.outer.target.indicator g) ⊆ S.outer '' C := by
    refine closure_minimal (fun x hx => ?_) hCc.isClosed
    have hx' := mem_of_indicator_ne_zero hx
    rw [Function.mem_support, indicator_of_mem hx'] at hx
    refine ⟨S.outer.symm x, ⟨?_, fun h => right_ne_zero_of_mul hx ?_⟩, S.outer.right_inv hx'⟩
    · exact not_not.1 fun h => left_ne_zero_of_mul hx (hφ0 _ h)
    · exact hχ0.self_of_nhdsSet _ (hlt _ h)
  refine ⟨S.outer.target.indicator g, φ, contMDiff_of_tsupport fun x hx => ?_,
    hCc.of_isClosed_subset (isClosed_tsupport _) hψ, fun x hx => ?_, fun q hq hq' => ?_,
    fun t ht => hφ0 t fun h => ?_, fun q hq hq' => ?_, fun x hx => indicator_of_notMem hx g⟩
  · obtain ⟨q, hq, rfl⟩ := hψ hx
    have h1 := S.outer.map_source (hCs hq)
    refine (hg h1).congr_of_eventuallyEq ?_
    filter_upwards [S.outer.open_target.mem_nhds h1] with y hy using indicator_of_mem hy g
  · obtain ⟨q, hq, rfl⟩ := hψ hx
    exact ⟨q, abs_lt.2 (hK'a hq.1), hC0 hq, rfl⟩
  · have hqs : q ∈ S.outer.source := mem_source_outer fun h => hq' (hle (h01.trans h12)
      (h.2.imp fun p hp => ⟨hp.1, hp.2⟩))
    rw [Filter.EventuallyEq, ← S.outer.map_nhds_eq hqs, Filter.eventually_map]
    filter_upwards [S.outer.open_source.mem_nhds hqs,
      continuous_fst.continuousAt.eventually (hφ1.filter_mono (nhds_le_nhdsSet hq)),
      continuous_snd.continuousAt.eventually (hχ1.filter_mono (nhds_le_nhdsSet hq'))]
      with p h1 h2 h3
    rw [hgq h1, h2, h3, one_mul]
  · exact (abs_lt.2 (hK'a h)).not_ge ht
  · rw [hgq (mem_source_outer_of_notMem hq)]
    by_cases h : |q.1| ≤ a
    · rw [hχ1.self_of_nhdsSet _ fun h' => hq' h (hlt _ h'), mul_one]
    · rw [hφ0 _ fun h' => h (abs_lt.2 (hK'a h')).le, zero_mul]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {G G₀ : T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle (T.stretch G) V} {F' : MetricBundle (T.stretch G) W} {γ : Fin 4 → V →L[ℝ] W}
  {f : M → V} {g : M → PiLp 2 fun _ : Fin 4 => V}

/-- An annulus in the plane is connected. -/
private theorem isPreconnected_annulus {r s : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {w : ℂ | r < ‖w‖ ∧ ‖w‖ < s} := by
  have h1 : {w : ℂ | r < ‖w‖ ∧ ‖w‖ < s} = (fun q : ℝ × ℂ => q.1 • q.2) ''
      (Ioo r s ×ˢ sphere 0 1) := by
    ext w
    constructor
    · intro h
      have hw : ‖w‖ ≠ 0 := (hr.trans_lt h.1).ne'
      exact ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨h, by simp [hw]⟩, smul_inv_smul₀ hw _⟩
    · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      have h1 : ‖t • z‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg
          (hr.trans ht.1.le)]
      exact ⟨ht.1.trans_eq h1.symm, h1.trans_lt ht.2⟩
  rw [h1]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere (by simp) _ _)).image _ (by fun_prop)

section Outer

variable (h : F.IsSolutionAlong F' γ (S.leaf a R) f g) (hF : IsParallelSymbol F F' γ)
  (hγ : IsDiracSymbol γ) (hj : T₃.cylinder.IsIdentification T S.outer) (ha : S.size 2 < a)
  (hR : S.radius 2 < R / 2) (hρ : R < ρ)
include h hF hγ hj ha hR hρ

omit [T2Space Y] in
/-- Unique continuation on the ends. -/
private theorem ae_eq_zero_of_times {J O : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJS : ∀ s ∈ J, S.size 2 < |s|) (hO : IsOpen O) (hne : (J ∩ O).Nonempty)
    (h0 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' {q | q.1 ∈ O} → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' {q | q.1 ∈ J} → f x = 0 := by
  have hs {q : ℝ × Y} (hq : q.1 ∈ J) : q ∈ S.outer.source :=
    mem_source_outer_of_notMem fun h => h.1.not_gt (hJS _ hq)
  have hsx {x : M} : x ∈ S.outer '' (Prod.fst ⁻¹' J) → x ∈ S.outer.target := by
    rintro ⟨q, hq, rfl⟩
    exact S.outer.map_source (hs hq)
  have hP := (MetricFrame.isProduct_stretch G).2
    ((T₃.isProduct_cylinder.inter_preimage hJ hJc (subset_univ _)).image hj fun q hq => hs hq.2)
  rw [univ_inter] at hP
  refine h.ae_eq_zero_of_isProduct hF hγ hP (fun x y hy hxy => ?_) hO hne ?_
  · obtain ⟨t, b, c, h1, h2, rfl, rfl, -⟩ :=
      exists_outer_of_mem_leaf ha hR hρ hy (hxy.imp hsx hsx)
    have h1 := mem_source_outer_of_notMem h1
    have h2 := mem_source_outer_of_notMem h2
    have ht : t ∈ J := by
      obtain ⟨q, hq, e⟩ | ⟨q, hq, e⟩ := hxy
      · exact mem_of_eq_of_mem (congrArg Prod.fst (S.outer.injOn (hs hq) h1 e)).symm hq
      · exact mem_of_eq_of_mem (congrArg Prod.fst (S.outer.injOn (hs hq) h2 e)).symm hq
    exact ⟨⟨_, ht, rfl⟩, ⟨_, ht, rfl⟩, (congrArg Prod.fst (S.outer.left_inv h2)).trans
      (congrArg Prod.fst (S.outer.left_inv h1)).symm⟩
  · filter_upwards [h0] with x hx hxJ hxO
    exact hx ⟨S.outer.symm x, hxO, S.outer.right_inv (hsx hxJ)⟩

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] hj in
/-- Unique continuation near the tube about the knot. -/
private theorem ae_eq_zero_of_tube {O : Set (ℝ × Circle × ℂ)} (hO : IsOpen O)
    (hOc : IsPreconnected O) (hOS : ∀ p ∈ O, |p.1| < a ∧ ‖p.2.2‖ < S.size 2 ∧
      (S.size 0 < |p.1| ∨ S.size 0 < ‖p.2.2‖)) (hne : ∃ p ∈ O, S.size 2 < |p.1|)
    (h0 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' {q | S.size 2 < |q.1|} → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' (Prod.map id S.tube '' O) → f x = 0 := by
  have hs : Prod.map id S.tube '' O ⊆ S.outer.source := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_source_outer ?_
    rintro ⟨h1, p', h2, h3⟩
    exact (hOS p hp).2.2.elim h1.not_gt (S.isTube.injective h3 ▸ h2).not_gt
  have hs' : {q : ℝ × Y | S.size 2 < |q.1|} ⊆ S.outer.source := fun q hq =>
    mem_source_outer_of_notMem fun h => h.1.not_gt hq
  have ho : IsOpen (Prod.map id S.tube '' O) :=
    (IsOpenMap.id.prodMap S.isTube.isLocalDiffeomorph.isOpenMap) _ hO
  refine h.ae_eq_zero_of_isPreconnected hF hγ (S.outer.isOpen_image_of_subset_source ho hs)
    ((hOc.image _ (continuous_id.prodMap
      S.isTube.isLocalDiffeomorph.contMDiff.continuous).continuousOn).image _
        (S.outer.continuousOn.mono hs)) (fun x => disjoint_left.2 fun y hy hyO => ?_)
    (S.outer.isOpen_image_of_subset_source
      (isOpen_lt continuous_const continuous_fst.abs) hs') ?_ h0
  · obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hyO
    obtain ⟨t, b, c, -, h2, -, h3, h4⟩ := exists_outer_of_mem_leaf ha hR hρ hy
      (.inr (S.outer.map_source (hs (mem_image_of_mem _ hp))))
    have h5 := S.outer.injOn (mem_source_outer_of_notMem h2) (hs (mem_image_of_mem _ hp)) h3
    have h6 : t = p.1 := congrArg Prod.fst h5
    exact (h4 (h6 ▸ (hOS p hp).1.le)).2 ⟨p.2, (hOS p hp).2.1.le, (congrArg Prod.snd h5).symm⟩
  · obtain ⟨p, hp, hp'⟩ := hne
    exact ⟨S.outer (Prod.map id S.tube p), mem_image_of_mem _ (mem_image_of_mem _ hp),
      mem_image_of_mem _ hp'⟩

/-- **Unique continuation on the side of the cylinder.** -/
private theorem ae_eq_zero_of_mem_target
    (h0 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' {q | S.size 2 < |q.1|} → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer.target → f x = 0 := by
  have h02 : S.size 0 < S.size 2 := S.strictMono_size (by decide)
  have hs0 := S.size_pos
  obtain ⟨s, hs, hsa⟩ := exists_between ha
  -- near the tube
  have h1 := ae_eq_zero_of_tube h hF hγ ha hR hρ
    (O := Ioo (S.size 0) a ×ˢ univ ×ˢ ball 0 (S.size 2))
    (isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball))
    (isPreconnected_Ioo.prod (isPreconnected_univ.prod (convex_ball _ _).isPreconnected))
    (fun p hp => ⟨abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩, mem_ball_zero_iff.1 hp.2.2,
      .inl (hp.1.1.trans_le (le_abs_self _))⟩)
    ⟨(s, 1, 0), ⟨⟨h02.trans hs, hsa⟩, mem_univ _, mem_ball_self (hs0.trans h02)⟩,
      hs.trans_le (le_abs_self s)⟩ h0
  have h2 := ae_eq_zero_of_tube h hF hγ ha hR hρ
    (O := Ioo (-a) (-S.size 0) ×ˢ univ ×ˢ ball 0 (S.size 2))
    (isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball))
    (isPreconnected_Ioo.prod (isPreconnected_univ.prod (convex_ball _ _).isPreconnected))
    (fun p hp => ⟨abs_lt.2 ⟨hp.1.1, by linarith [hp.1.2]⟩, mem_ball_zero_iff.1 hp.2.2,
      .inl (lt_abs.2 (.inr (by linarith [hp.1.2])))⟩)
    ⟨(-s, 1, 0), ⟨⟨neg_lt_neg hsa, neg_lt_neg (h02.trans hs)⟩, mem_univ _,
      mem_ball_self (hs0.trans h02)⟩, (abs_neg s).symm ▸ hs.trans_le (le_abs_self s)⟩ h0
  have h3 := ae_eq_zero_of_tube h hF hγ ha hR hρ
    (O := Ioo (-a) a ×ˢ univ ×ˢ {w | S.size 0 < ‖w‖ ∧ ‖w‖ < S.size 2})
    (isOpen_Ioo.prod (isOpen_univ.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))))
    (isPreconnected_Ioo.prod (isPreconnected_univ.prod (isPreconnected_annulus hs0.le)))
    (fun p hp => ⟨abs_lt.2 hp.1, hp.2.2.2, .inr hp.2.2.1⟩)
    ⟨(s, 1, ((S.size 0 + S.size 2) / 2 : ℝ)), ⟨⟨by linarith, hsa⟩, mem_univ _, ?_⟩,
      hs.trans_le (le_abs_self s)⟩ h0
  swap
  · have h1 : ‖(((S.size 0 + S.size 2) / 2 : ℝ) : ℂ)‖ = (S.size 0 + S.size 2) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩
  -- off the tube
  set N : Set M := S.outer '' {q | |q.1| < a ∧ q.2 ∉ S.tube '' {p | ‖p.2‖ ≤ S.size 0}}
  have hNs {q : ℝ × Y} (hq : q.2 ∉ S.tube '' {p | ‖p.2‖ ≤ S.size 0}) : q ∈ S.outer.source :=
    mem_source_outer fun h => hq (h.2.imp fun p hp => ⟨hp.1, hp.2⟩)
  have hN : IsOpen N := S.outer.isOpen_image_of_subset_source
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      ((S.isClosed_image_tube _).isOpen_compl.preimage continuous_snd)) fun q hq => hNs hq.2
  have hNt : N ⊆ S.outer.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact S.outer.map_source (hNs hq.2)
  have h4 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ N → f x = 0 := by
    refine h.ae_eq_zero_of_levels hF hγ hN ((contMDiffOn_time hj).mono hNt) (fun x hx =>
      (MetricFrame.exists_frameDeriv_stretch_ne_zero G).2 (exists_frameDeriv_ne_zero hj (hNt hx)))
        isOpen_Ioo ordConnected_Ioo (J := Ioo (-a) a) ?_ (fun K hK hKc => ?_) isOpen_Ioi
          (O := Ioi (S.size 2)) ⟨s, ⟨by linarith, hsa⟩, hs⟩ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact mem_of_eq_of_mem (congrArg Prod.fst (S.outer.left_inv (hNs hq.2))) (abs_lt.1 hq.1)
    · obtain ⟨ψ, φ, h5, h6, h7, h8, h9, h10, h11⟩ := exists_cutoff hj hKc hK
      refine ⟨ψ, h5, h6, fun x hx => ?_, ?_, fun x y hy => ?_⟩
      · obtain ⟨q, hq, hq', rfl⟩ := h7 x hx
        exact ⟨q, ⟨hq, hq'⟩, rfl⟩
      · filter_upwards [h3] with x hx hxN hxK hfx
        obtain ⟨q, hq, rfl⟩ := hxN
        refine h8 q (mem_of_eq_of_mem (congrArg Prod.fst (S.outer.left_inv (hNs hq.2))).symm hxK) ?_
        rintro ⟨p, hp, e⟩
        exact hfx (hx ⟨q, ⟨(q.1, p), ⟨abs_lt.1 hq.1, mem_univ _,
          not_le.1 fun h => hq.2 ⟨p, h, e⟩, hp⟩, Prod.ext rfl e⟩, rfl⟩)
      · by_cases hxy : x ∈ S.outer.target ∨ y ∈ S.outer.target
        · obtain ⟨t, b, c, k1, k2, rfl, rfl, k3⟩ := exists_outer_of_mem_leaf ha hR hρ hy hxy
          refine ⟨(h10 _ k2 fun h => (k3 h).2).trans (h10 _ k1 fun h => (k3 h).1).symm, fun _ => ?_⟩
          rw [S.outer.left_inv (mem_source_outer_of_notMem k1),
            S.outer.left_inv (mem_source_outer_of_notMem k2)]
        · rw [not_or] at hxy
          exact ⟨(h11 y hxy.2).trans (h11 x hxy.1).symm, fun h => absurd (h11 x hxy.1) h⟩
    · filter_upwards [h0] with x hx hxN hxt
      exact hx ⟨S.outer.symm x, (mem_Ioi.1 hxt).trans_le (le_abs_self (S.outer.symm x).1),
        S.outer.right_inv (hNt hxN)⟩
  filter_upwards [h0, h1, h2, h3, h4] with x h0 h1 h2 h3 h4 hx
  obtain ⟨q, hq, rfl⟩ := S.outer.image_source_eq_target.superset hx
  rw [S.source_outer] at hq
  by_cases hq2 : S.size 2 < |q.1|
  · exact h0 ⟨q, hq2, rfl⟩
  have hqa : |q.1| < a := (not_lt.1 hq2).trans_lt ha
  by_cases ht : q.2 ∈ S.tube '' {p | ‖p.2‖ ≤ S.size 0}
  · obtain ⟨p, hp, e⟩ := ht
    have hp2 : ‖p.2‖ < S.size 2 := lt_of_le_of_lt hp h02
    have hq0 : S.size 0 < |q.1| := not_le.1 fun h => hq ⟨h, p, hp, e⟩
    obtain hq0 | hq0 := lt_abs.1 hq0
    · exact h1 ⟨q, ⟨(q.1, p), ⟨⟨hq0, (abs_lt.1 hqa).2⟩, mem_univ _, mem_ball_zero_iff.2 hp2⟩,
        Prod.ext rfl e⟩, rfl⟩
    · exact h2 ⟨q, ⟨(q.1, p), ⟨⟨(abs_lt.1 hqa).1, by linarith⟩, mem_univ _,
        mem_ball_zero_iff.2 hp2⟩, Prod.ext rfl e⟩, rfl⟩
  · exact h4 ⟨q, ⟨hqa, ht⟩, rfl⟩

/-- **Unique continuation on the side of the cylinder** from the ends. -/
private theorem ae_eq_zero_of_ends {b : ℝ}
    (h0 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' {q | b < |q.1|} → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer.target → f x = 0 := by
  obtain ⟨s, hs⟩ := exists_gt (max (S.size 2) b)
  obtain ⟨hs, hsb⟩ := max_lt_iff.1 hs
  have h2 := ae_eq_zero_of_times h hF hγ hj ha hR hρ (J := Ioi (S.size 2)) (O := Ioi b) isOpen_Ioi
    ordConnected_Ioi (fun s hs => (mem_Ioi.1 hs).trans_le (le_abs_self s)) isOpen_Ioi
    ⟨s, hs, hsb⟩ (h0.mono fun x hx ⟨q, hq, e⟩ =>
      hx ⟨q, show b < |q.1| from (mem_Ioi.1 hq).trans_le (le_abs_self q.1), e⟩)
  have h3 := ae_eq_zero_of_times h hF hγ hj ha hR hρ (J := Iio (-S.size 2)) (O := Iio (-b))
    isOpen_Iio ordConnected_Iio (fun s hs => lt_abs.2 (.inr (lt_neg_of_lt_neg hs))) isOpen_Iio
    ⟨-s, neg_lt_neg hs, neg_lt_neg hsb⟩ (h0.mono fun x hx ⟨q, hq, e⟩ =>
      hx ⟨q, show b < |q.1| from lt_abs.2 (.inr (lt_neg_of_lt_neg (mem_Iio.1 hq))), e⟩)
  refine ae_eq_zero_of_mem_target h hF hγ hj ha hR hρ ?_
  filter_upwards [h2, h3] with x h2 h3
  rintro ⟨q, hq, rfl⟩
  exact (lt_abs.1 hq).elim (fun h => h2 ⟨q, h, rfl⟩) fun h =>
    h3 ⟨q, show q.1 < -S.size 2 from lt_neg_of_lt_neg h, rfl⟩

end Outer

/-- The complement of a tube in a connected manifold is connected. -/
private theorem isPreconnected_compl_core [CompactSpace L] [T2Space L] [PreconnectedSpace L]
    (U : FlatTube T₄ ℓ c (-1) ρ) (hℓ : 0 < ℓ) (hc : c ≠ 0) (hR : 0 < R) (hρ : R < ρ) :
    IsPreconnected (U.core R)ᶜ := by
  have hd {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ < ρ) : v ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv⟩
  have hC := (U.isCompact_core hℓ neg_one_lt_zero hρ).isClosed
  refine isPreconnected_compl_of_frontier_subset hC
    (U.isOpen_image hc (isOpen_tubeDomain (R / 2) ρ) fun v hv => hd hv.2) (fun x hx => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := hC.frontier_subset hx
    refine ⟨v, ⟨?_, lt_of_le_of_lt hv hρ⟩, rfl⟩
    by_contra! h
    refine hx.2 (mem_interior.2 ⟨U.map '' {v | ‖v.2‖ < R},
      image_mono fun v (hv : ‖v.2‖ < R) => hv.le,
      U.isOpen_image hc (isOpen_lt continuous_snd.norm continuous_const) fun v hv =>
        hd (lt_trans hv hρ), v, ?_, rfl⟩)
    exact h.trans_lt (half_lt_self hR)
  · have h1 : U.map '' tubeDomain (R / 2) ρ \ U.core R = U.map '' tubeDomain R ρ := by
      ext x
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, h⟩
        exact ⟨v, ⟨not_le.1 fun h' => h ⟨v, h', rfl⟩, hv.2⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, ⟨(half_lt_self hR).trans hv.1, hv.2⟩, rfl⟩, fun h =>
          ((U.map_mem_core_iff neg_one_lt_zero hρ (hd hv.2)).1 h).not_gt hv.1⟩
    rw [h1]
    exact (isPreconnected_tubeDomain hR.le).image _
      (U.contMDiffOn_map.continuousOn.mono fun v hv => hd hv.2)

section Inner

variable (h : F.IsSolutionAlong F' γ (S.leaf a R) f g) (hF : IsParallelSymbol F F' γ)
  (hγ : IsDiracSymbol γ) (hℓ : 0 < ℓ) (hc : c ≠ 0) (ha : S.size 2 < a) (hR : S.radius 2 < R / 2)
  (hρ : R < ρ)
include h hF hγ hℓ hc ha hR hρ

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- Unique continuation in the tube about the circle. -/
private theorem ae_eq_zero_of_shell (hi : T₄.IsIdentification (T.stretch G₀) S.inner)
    (h0 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer.target → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume,
      x ∈ S.inner '' (U.map '' tubeDomain (S.radius 0) ρ) → f x = 0 := by
  have h01 : S.radius 0 < S.radius 1 := S.strictMono_radius (by decide)
  have h12 : S.radius 1 < S.radius 2 := S.strictMono_radius (by decide)
  have hr0 := S.radius_pos
  have hd {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ < ρ) : v ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv⟩
  have hs {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain (S.radius 0) ρ) :
      U.map v ∈ S.inner.source := map_mem_source_inner hv.1 hv.2
  have hd2 {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain (S.radius 0) ρ) :
      (U.distSq ∘ S.inner.symm) (S.inner (U.map v)) = ‖v.2‖ ^ 2 := by
    rw [Function.comp_apply, S.inner.left_inv (hs hv), U.distSq_map (hd hv.2)]
  have hP := (MetricFrame.isProduct_stretch G).2 ((MetricFrame.isProduct_stretch G₀).1
    ((U.isProduct_image hℓ hc hr0.le (by linarith) (by linarith) le_rfl).image hi
      (image_subset_iff.2 fun v hv => hs hv)))
  refine h.ae_eq_zero_of_isProduct hF hγ hP (fun x y hy hxy => ?_) (O := Iio (S.radius 1 ^ 2))
    isOpen_Iio ?_ ?_
  · have ht {x : M} (hx : x ∈ S.inner '' (U.map '' tubeDomain (S.radius 0) ρ)) :
        x ∈ S.inner.target := by
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
      exact S.inner.map_source (hs hv)
    obtain ⟨v, w, rfl, rfl, e, hv, hv'⟩ := exists_inner_of_mem_leaf ha hy (hxy.imp ht ht)
    have h1 : v ∈ tubeDomain (S.radius 0) ρ := ⟨by linarith, by linarith⟩
    have h2 : w ∈ tubeDomain (S.radius 0) ρ := by
      rw [tubeDomain, mem_ofPred_eq, ← e]
      exact h1
    exact ⟨mem_image_of_mem _ (mem_image_of_mem _ h1), mem_image_of_mem _ (mem_image_of_mem _ h2),
      by rw [hd2 h1, hd2 h2, e]⟩
  · obtain ⟨r, hr, hr'⟩ := exists_between (pow_lt_pow_left₀ h01 hr0.le two_ne_zero)
    exact ⟨r, ⟨hr, hr'.trans (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)⟩, hr'⟩
  · filter_upwards [h0] with x hx hxN hxt
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hxN
    rw [hd2 hv] at hxt
    exact hx (inner_map_mem_target (by linarith) hv.1
      (lt_of_pow_lt_pow_left₀ 2 (by linarith) hxt).le)

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- Unique continuation off the tube about the circle. -/
private theorem ae_eq_zero_of_compl_core [CompactSpace L] [T2Space L] [PreconnectedSpace L]
    (h0 : ∀ᵐ x ∂(T.stretch G).volume,
      x ∈ S.inner '' (U.map '' tubeDomain (S.radius 0) ρ) → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.inner '' (U.core R)ᶜ → f x = 0 := by
  have h01 : S.radius 0 < S.radius 1 := S.strictMono_radius (by decide)
  have h12 : S.radius 1 < S.radius 2 := S.strictMono_radius (by decide)
  have hr0 := S.radius_pos
  have hd {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ < ρ) : v ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv⟩
  have hs : (U.core R)ᶜ ⊆ S.inner.source := fun p hp => by
    rw [S.source_inner]
    exact fun h => hp (U.core_mono (by linarith) h)
  have hs' : U.map '' tubeDomain (S.radius 0) ρ ⊆ S.inner.source :=
    image_subset_iff.2 fun v hv => map_mem_source_inner hv.1 hv.2
  refine h.ae_eq_zero_of_isPreconnected hF hγ (S.inner.isOpen_image_of_subset_source
    (U.isCompact_core hℓ neg_one_lt_zero hρ).isClosed.isOpen_compl hs)
    ((isPreconnected_compl_core U hℓ hc (by linarith) hρ).image _ (S.inner.continuousOn.mono hs))
      (fun x => disjoint_left.2 fun y hy hyO => ?_) (S.inner.isOpen_image_of_subset_source
        (U.isOpen_image hc (isOpen_tubeDomain _ _) fun v hv => hd hv.2) hs') ?_ h0
  · obtain ⟨p, hp, rfl⟩ := hyO
    obtain ⟨v, w, -, h4, e, h5, h6⟩ :=
      exists_inner_of_mem_leaf ha hy (.inr (S.inner.map_source (hs hp)))
    rw [e] at h5 h6
    refine hp ?_
    rw [← S.inner.injOn (map_mem_source_inner (by linarith) (by linarith)) (hs hp) h4]
    exact ⟨w, h6, rfl⟩
  · obtain ⟨r, hr, hr'⟩ := exists_between hρ
    obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (show 0 ≤ r by linarith)
    have h1 : ((0 : ℝ), y) ∈ tubeDomain (S.radius 0) ρ :=
      ⟨(show S.radius 0 < r by linarith).trans_eq hy.symm, hy.trans_lt hr'⟩
    have h2 : U.map (0, y) ∈ (U.core R)ᶜ := fun h =>
      ((U.map_mem_core_iff neg_one_lt_zero hρ (hd h1.2)).1 h).not_gt (hr.trans_eq hy.symm)
    exact ⟨S.inner (U.map (0, y)), mem_image_of_mem _ h2,
      mem_image_of_mem _ (mem_image_of_mem _ h1)⟩

end Inner

/-- **Unique continuation on a sum along a circle** from the ends. -/
theorem ae_eq_zero_of_leaves [CompactSpace L] [T2Space L] [PreconnectedSpace L]
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {S : CircleSum Y L M u ℓ} (hu : U.map = u)
    (h : F.IsSolutionAlong F' γ (S.leaf a R) f g) (hF : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hj : T₃.cylinder.IsIdentification T S.outer)
    (hi : T₄.IsIdentification (T.stretch G₀) S.inner) (hℓ : 0 < ℓ) (hc : c ≠ 0) (ha : S.size 2 < a)
    (hR : S.radius 2 < R / 2) (hρ : R < ρ) {b : ℝ}
    (h0 : ∀ᵐ x ∂(T.stretch G).volume, x ∈ S.outer '' {q | b < |q.1|} → f x = 0) :
    ∀ᵐ x ∂(T.stretch G).volume, f x = 0 := by
  subst hu
  have h1 := ae_eq_zero_of_ends h hF hγ hj ha hR hρ h0
  have h2 := ae_eq_zero_of_shell h hF hγ hℓ hc ha hR hρ hi h1
  have h3 := ae_eq_zero_of_compl_core h hF hγ hℓ hc ha hR hρ h2
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  obtain ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ := S.exists_eq x
  · exact h1 (S.outer.map_source (mem_source_outer fun h => hq
      (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h)))
  · by_cases hpR : p ∈ U.core R
    · obtain ⟨v, hv, rfl⟩ := hpR
      have h01 : S.radius 0 < S.radius 1 := S.strictMono_radius (by decide)
      exact h2 ⟨_, ⟨v, ⟨h01.trans (not_le.1 fun h => hp ⟨v, h, rfl⟩), lt_of_le_of_lt hv hρ⟩, rfl⟩,
        rfl⟩
    · exact h3 ⟨p, hpR, rfl⟩

end FurtherProofs.InstantonKnot.CircleSum

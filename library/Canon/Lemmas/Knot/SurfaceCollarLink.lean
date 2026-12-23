/-
Pairwise disjoint collars of the components of a link in a surface with edge the link.
-/
import Canon.Lemmas.Knot.SurfaceCollar
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# Disjoint collars of the boundary circles of a surface

Let `F` be a subset of `ℝ³` with a structure of smooth surface with boundary for which the
inclusion is a smooth domain, and let `F` be, near every point of a link `L`, a smooth surface
with boundary curve `L`.  Every component of `L` has a collar in `F`
(`Knot.exists_collar_of_isSmoothDomain`); this file makes the collars of the components pairwise
disjoint, by shrinking them.

## Main results

* `Manifold.collarShrink`: the map of `[0, ∞) × N` into itself that shrinks the half line onto
  `[0, ε)`; it is an injective local diffeomorphism.
* `Manifold.exists_pos_forall_ne_of_continuous`: continuous maps of `[0, ∞) × N`, with `N`
  compact, that have pairwise disjoint images of `{0} × N` have pairwise disjoint images of
  `[0, ε) × N` for some `ε > 0`.
* `Knot.IsSurfaceWithEdgeAt.component`: a surface with boundary curve a link is, near every point
  of a component, a surface with boundary curve that component.
* `Knot.exists_disjoint_collars_of_isSmoothDomain`: pairwise disjoint collars of the components
  of the link.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

section Shrink

variable {N : Type}

/-- The map of `[0, ∞) × N` into itself that shrinks the half line onto `[0, ε)`: the point with
half-line coordinate `t` goes to the point with coordinate `ε t / (1 + t)`. -/
def collarShrink (ε : ℝ) (p : EuclideanHalfSpace 1 × N) : EuclideanHalfSpace 1 × N :=
  (halfLineMk (ε * halfLineCoord p.1 / (1 + halfLineCoord p.1)), p.2)

/-- The half-line coordinate of a shrunk point. -/
theorem halfLineCoord_collarShrink {ε : ℝ} (hε : 0 < ε) (p : EuclideanHalfSpace 1 × N) :
    halfLineCoord (collarShrink ε p).1 = ε * halfLineCoord p.1 / (1 + halfLineCoord p.1) := by
  have h0 := halfLineCoord_nonneg p.1
  exact halfLineCoord_mk_of_nonneg (by positivity)

/-- The shrunk points have half-line coordinate less than `ε`. -/
theorem halfLineCoord_collarShrink_lt {ε : ℝ} (hε : 0 < ε) (p : EuclideanHalfSpace 1 × N) :
    halfLineCoord (collarShrink ε p).1 < ε := by
  have h0 := halfLineCoord_nonneg p.1
  rw [halfLineCoord_collarShrink hε, div_lt_iff₀ (by linarith)]
  nlinarith

/-- A shrunk point has half-line coordinate `0` exactly when the point has. -/
theorem halfLineCoord_collarShrink_eq_zero_iff {ε : ℝ} (hε : 0 < ε)
    (p : EuclideanHalfSpace 1 × N) :
    halfLineCoord (collarShrink ε p).1 = 0 ↔ halfLineCoord p.1 = 0 := by
  have h0 := halfLineCoord_nonneg p.1
  have h1 : (1 + halfLineCoord p.1) ≠ 0 := by linarith
  rw [halfLineCoord_collarShrink hε, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (mul_eq_zero.1 h).resolve_left hε.ne'
    · exact absurd h h1
  · intro h
    left
    rw [h, mul_zero]

/-- The shrinking map is injective. -/
theorem injective_collarShrink {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (collarShrink (N := N) ε) := by
  intro p q h
  have hp := halfLineCoord_nonneg p.1
  have hq := halfLineCoord_nonneg q.1
  have h1 : halfLineCoord (collarShrink ε p).1 = halfLineCoord (collarShrink ε q).1 := by rw [h]
  rw [halfLineCoord_collarShrink hε, halfLineCoord_collarShrink hε,
    div_eq_div_iff (by linarith) (by linarith)] at h1
  have h2 : halfLineCoord p.1 = halfLineCoord q.1 := by
    have h3 : ε * (halfLineCoord p.1 - halfLineCoord q.1) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left hε.ne'
    linarith
  have h5 : (collarShrink ε p).2 = (collarShrink ε q).2 := by rw [h]
  exact Prod.ext (halfLine_ext h2) h5

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The shrinking map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarShrink {ε : ℝ} (hε : 0 < ε) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (collarShrink (N := N) ε) := by
  intro p
  have hφ : ContDiffOn ℝ ∞ (fun t : ℝ => ε * t / (1 + t)) (Ioi (-1)) :=
    (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id) fun t ht => by
      have : -1 < t := ht
      linarith
  have hψ : ContDiffOn ℝ ∞ (fun s : ℝ => s / (ε - s)) (Iio ε) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun s hs => (sub_pos.2 hs).ne'
  refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := Ioi (-1)) (V := Iio ε) isOpen_Ioi isOpen_Iio (φ := fun t => ε * t / (1 + t))
    (ψ := fun s => s / (ε - s)) hφ hψ (fun t _ ht => ?_) (fun s hs hs0 => ?_) (fun t _ ht => ?_)
    (fun s hs hs0 => ?_) (p := p) ?_
  · have ht0 : (0 : ℝ) ≤ t := ht
    refine ⟨?_, ?_⟩
    · show ε * t / (1 + t) < ε
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    · show (0 : ℝ) ≤ ε * t / (1 + t)
      positivity
  · have hs1 : s < ε := hs
    have hs2 : (0 : ℝ) ≤ s := hs0
    have h3 : 0 ≤ s / (ε - s) := div_nonneg hs2 (sub_pos.2 hs1).le
    exact ⟨by show -1 < s / (ε - s); linarith, h3⟩
  · have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    show ε * t / (1 + t) / (ε - ε * t / (1 + t)) = t
    have h2 : ε - ε * t / (1 + t) = ε / (1 + t) := by
      field_simp
      ring
    rw [h2]
    field_simp
  · have hs1 : s < ε := hs
    have h1 : (ε - s) ≠ 0 := (sub_pos.2 hs1).ne'
    show ε * (s / (ε - s)) / (1 + s / (ε - s)) = s
    have h2 : 1 + s / (ε - s) = ε / (ε - s) := by
      field_simp
      ring
    rw [h2]
    field_simp
  · show -1 < halfLineCoord p.1
    linarith [halfLineCoord_nonneg p.1]

end Shrink

/-- Continuous maps `c i` of `[0, ∞) × N` into a Hausdorff space, with `N` compact, whose
restrictions to `{0} × N` have pairwise disjoint images, have pairwise disjoint restrictions to
`[0, ε) × N` for some `ε > 0`. -/
theorem exists_pos_forall_ne_of_continuous {ι N W : Type*} [Finite ι] [TopologicalSpace N]
    [CompactSpace N] [TopologicalSpace W] [T2Space W] {c : ι → EuclideanHalfSpace 1 × N → W}
    (hc : ∀ i, Continuous (c i))
    (hdisj : ∀ i j, i ≠ j → ∀ z z' : N, c i (halfLineMk 0, z) ≠ c j (halfLineMk 0, z')) :
    ∃ ε > 0, ∀ i j, i ≠ j → ∀ p q : EuclideanHalfSpace 1 × N,
      halfLineCoord p.1 < ε → halfLineCoord q.1 < ε → c i p ≠ c j q := by
  set n : Set ((EuclideanHalfSpace 1 × EuclideanHalfSpace 1) × (N × N)) :=
    ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | c i (x.1.1, x.2.1) ≠ c j (x.1.2, x.2.2)} with hn
  have hopen : IsOpen n :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun ((hc i).comp (by fun_prop)) ((hc j).comp (by fun_prop))
  have hsub : ({((halfLineMk 0, halfLineMk 0) : EuclideanHalfSpace 1 × EuclideanHalfSpace 1)} :
      Set _) ×ˢ (univ : Set (N × N)) ⊆ n := by
    rintro ⟨⟨a, b⟩, z, z'⟩ ⟨hab, -⟩
    have hab' : (a, b) = (halfLineMk 0, halfLineMk 0) := hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab'
    simp only [hn, mem_iInter]
    exact fun i j hij => hdisj i j hij z z'
  obtain ⟨u, v, hu, -, hsu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := mem_nhds_prod_iff.1 (hu.mem_nhds (hsu rfl))
  have h1 : halfLineMk ⁻¹' u₁ ∩ halfLineMk ⁻¹' u₂ ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (continuous_halfLineMk.continuousAt.preimage_mem_nhds hu₁)
      (continuous_halfLineMk.continuousAt.preimage_mem_nhds hu₂)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hmem : ∀ a : EuclideanHalfSpace 1, halfLineCoord a < ε → a ∈ u₁ ∧ a ∈ u₂ := by
    intro a ha
    have hb : halfLineCoord a ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg a)]
      exact ha
    have h2 := hball hb
    simp only [mem_inter_iff, mem_preimage, halfLineMk_coord] at h2
    exact h2
  refine ⟨ε, hε, fun i j hij p q hp hq => ?_⟩
  have h3 : ((p.1, q.1), (p.2, q.2)) ∈ n :=
    huv ⟨h12 ⟨(hmem p.1 hp).1, (hmem q.1 hq).2⟩, htv (mem_univ _)⟩
  simp only [hn, mem_iInter] at h3
  exact h3 i j hij

end Manifold

namespace Knot

open Manifold

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A set which near a point `p` of a component of a link `L` is a smooth surface with boundary
curve `L` is, near `p`, a smooth surface with boundary curve that component: the other
components are closed sets that miss `p`. -/
theorem IsSurfaceWithEdgeAt.component {i : Fin n} {p : EuclideanSpace ℝ (Fin 3)}
    (h : IsSurfaceWithEdgeAt F L.carrier p) (hp : p ∈ range (L i)) :
    IsSurfaceWithEdgeAt F (L.component i).carrier p := by
  have hclosed : IsClosed (⋃ j : {j : Fin n // j ≠ i}, range (L j)) :=
    isClosed_iUnion_of_finite fun j => (L.isCompact_range_component j).isClosed
  refine h.of_inter_eq hclosed.isOpen_compl ?_ rfl ?_
  · rintro hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨s, hs⟩ := hj
    exact j.2 (L.injective hs).1
  · rw [Link.carrier_component]
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases hji : j = i
      · exact ⟨hji ▸ hj, hxU⟩
      · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hxU
    · rintro ⟨hx, hxU⟩
      exact ⟨mem_iUnion.2 ⟨i, hx⟩, hxU⟩

/-- **Pairwise disjoint collars of the components of a link.**  Let `F` carry a structure of
smooth surface with boundary for which the inclusion into `ℝ³` is a smooth domain, and let `F`
be, near every point of the link `L`, a smooth surface with boundary curve `L`.  Then the
components of `L` have pairwise disjoint collars in `F`: injective local diffeomorphisms `c i`
of `[0, ∞) × S¹` into `F`, with pairwise disjoint images, such that `c i` maps `{0} × S¹` onto
the `i`-th component. -/
theorem exists_disjoint_collars_of_isSmoothDomain {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) :
    ∃ c : Fin n → EuclideanHalfSpace 1 × Circle → F,
      (∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c i)) ∧
      (∀ i, Function.Injective (c i)) ∧
      (∀ i, c i '' {p | p.1.1 0 = 0} = Subtype.val ⁻¹' Set.range (L i)) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (c i)) := by
  -- a collar of every component
  have hcollar : ∀ i, ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
        c '' {p | p.1.1 0 = 0} = Subtype.val ⁻¹' Set.range (L i) := by
    intro i
    have hi : ∀ p ∈ (L.component i).carrier,
        IsSurfaceWithEdgeAt F (L.component i).carrier p := by
      intro p hp
      rw [Link.carrier_component] at hp
      exact (hedge p (mem_iUnion.2 ⟨i, hp⟩)).component hp
    obtain ⟨c, hc, hci, hcv, -⟩ := exists_collar_of_isSmoothDomain hsd hi
    rw [Link.carrier_component] at hcv
    exact ⟨c, hc, hci, hcv⟩
  choose c₀ hc₀ hinj₀ himg₀ using hcollar
  -- the collars are disjoint near the components
  have hzero : ∀ (i : Fin n) (z : Circle), ((c₀ i (halfLineMk 0, z) : F) :
      EuclideanSpace ℝ (Fin 3)) ∈ range (L i) := by
    intro i z
    have h1 : c₀ i (halfLineMk 0, z) ∈ c₀ i '' {p | p.1.1 0 = 0} :=
      mem_image_of_mem _ (halfLineCoord_mk_of_nonneg le_rfl)
    rw [himg₀ i] at h1
    exact h1
  obtain ⟨ε, hε, hne⟩ := exists_pos_forall_ne_of_continuous (c := c₀)
    (fun i => (hc₀ i).contMDiff.continuous) (fun i j hij z z' heq => by
      obtain ⟨s, hs⟩ := hzero i z
      obtain ⟨t, ht⟩ := hzero j z'
      rw [heq] at hs
      exact hij (L.injective (hs.trans ht.symm)).1)
  -- the shrunk collars
  refine ⟨fun i => c₀ i ∘ collarShrink ε, fun i p => ?_, fun i => ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) F (isLocalDiffeomorph_collarShrink hε p) (hc₀ i _)
  · exact (hinj₀ i).comp (injective_collarShrink hε)
  · rw [← himg₀ i, image_comp]
    congr 1
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (halfLineCoord_collarShrink_eq_zero_iff hε p).2 hp
    · intro hq
      refine ⟨q, hq, Prod.ext (halfLine_ext ?_) rfl⟩
      have hq' : halfLineCoord q.1 = 0 := hq
      rw [hq']
      exact (halfLineCoord_collarShrink_eq_zero_iff hε q).2 hq'
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hne i j hij _ _ (halfLineCoord_collarShrink_lt hε p)
      (halfLineCoord_collarShrink_lt hε q) hq.symm

end Knot

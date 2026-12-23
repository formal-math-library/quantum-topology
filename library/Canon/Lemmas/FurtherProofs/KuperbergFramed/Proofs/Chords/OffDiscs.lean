/-
A homotopy of vector fields without zeros over a handlebody with discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimFields

/-!
# A homotopy of vector fields without zeros over a handlebody with discs

A homotopy of vector fields is given on a closed manifold, and a field over one side of a surface,
cut along discs. First both are changed near the base points of the discs, then the homotopy is
found over the discs and over the side.

## Main results

* `FurtherProofs.KuperbergFramed.exists_homotopy_off_discs`.
-/

open Set Metric Filter Function Topology Manifold Canon.Chartwise Manifold3.KKT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Where a field has a limit, a vector which is no non-negative multiple of the limit is off the
rays of the field. -/
theorem isOffRays_of_tendsto {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set M} {V : unitInterval × M → E} {q : unitInterval × M} {u v : E}
    (hV : Tendsto V (𝓝[univ ×ˢ U] q) (𝓝 v)) (hv : v ≠ 0) (hu : ∀ c : ℝ, 0 ≤ c → u ≠ c • v) :
    IsOffRays U V q u := by
  refine ⟨fun h => hu 0 le_rfl (by rw [h, zero_smul]), ?_⟩
  have h0 : ‖u‖ • v ≠ ‖v‖ • u := fun h => by
    refine hu (‖v‖⁻¹ * ‖u‖) (by positivity) ?_
    rw [mul_smul, h, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  have h1 : ∀ᶠ w in 𝓝 u ×ˢ 𝓝[univ ×ˢ U] q, ‖w.1‖ • V w.2 ≠ ‖V w.2‖ • w.1 := by
    have h3 : Tendsto (fun w : E × unitInterval × M => w.1) (𝓝 u ×ˢ 𝓝[univ ×ˢ U] q) (𝓝 u) :=
      tendsto_fst
    have h4 := hV.comp (tendsto_snd (f := 𝓝 u) (g := 𝓝[univ ×ˢ U] q))
    have h5 := (h3.norm.smul h4).sub (h4.norm.smul h3)
    filter_upwards [h5.eventually_ne (sub_ne_zero.2 h0)] with w hw using sub_ne_zero.1 hw
  have h2 : 𝓝 u ×ˢ 𝓝[univ ×ˢ U] q = 𝓝 u ×ˢ 𝓝 q ⊓ 𝓟 {w | w.2.2 ∈ U} := by
    rw [nhdsWithin, prod_eq_inf, prod_eq_inf, comap_inf, comap_principal, inf_assoc]
    congr 3
    ext w
    simp
  rw [h2, eventually_inf_principal] at h1
  filter_upwards [h1] with w hw hwU c hc h
  refine hw hwU ?_
  rw [h, norm_smul, Real.norm_of_nonneg hc, smul_smul, mul_comm]

/-- The condition depends on the germ of the field only. -/
theorem IsOffRays.congr {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set M} {V V' : unitInterval × M → E} {q : unitInterval × M} {u : E}
    (h : IsOffRays U V q u) (hV : V' =ᶠ[𝓝 q] V) : IsOffRays U V' q u := by
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, tendsto_snd.eventually hV] with x hx hx' hxU c hc
  rw [hx']
  exact hx hxU c hc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {k : M → ℝ} {E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : ℕ}

/-- **A homotopy of vector fields without zeros over a handlebody with discs.** The homotopy `b` is
given, and a field `V` over the side `U` of the surface `k = 0`, cut along discs with the base
points `e j (u j, 0)`; on the surface `V` has the direction of its normal `N`. On the surface `b` is
no non-negative multiple of `N` except at the base points and at `p₀`, along the discs it is not in
the plane of `N` and a crossing field `a j`, and at both ends it is never a non-negative multiple of
`V`. Then there is a homotopy without zeros between its ends. -/
theorem exists_homotopy_off_discs (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hE : IsFraming o E)
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, IsMeridianChart k (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) {U : Set M}
    (hU : U = ({p | 0 ≤ k p} \ {p | k p ≤ 0}) \ ⋃ j, meridianDisc (e j)) {u : Fin g → Circle}
    {p₀ : M} (hp₀ : ∀ j, p₀ ∉ meridianDisc (e j)) {b N V : unitInterval × M → VecThree}
    {a : Fin g → unitInterval × M → VecThree} (hb : Continuous b) (hN : Continuous N)
    (ha : ∀ j, Continuous (a j)) (hb0 : ∀ t p, k p ≤ 0 → b (t, p) ≠ 0)
    (hN0 : ∀ t p, k p = 0 → 0 < inner ℝ (gradVec E k p) (N (t, p)))
    (hND : ∀ t j z, ‖z‖ ≤ 1 → inner ℝ (gradVec E (fun q => ((e j).symm q).2) (e j (z, 0)))
      (N (t, e j (z, 0))) = 0)
    (hbS : ∀ t p, k p = 0 → (∀ j, p ≠ e j (u j, 0)) → p ≠ p₀ → ∀ c : ℝ, 0 ≤ c →
      b (t, p) ≠ c • N (t, p))
    (hbu : ∀ t j, ∃ c : ℝ, 0 < c ∧ b (t, e j (u j, 0)) = c • N (t, e j (u j, 0)))
    (hba : ∀ j, ∀ᶠ p in 𝓝 (e j (u j, 0)), ∀ t,
      0 < inner ℝ (gradVec E (fun q => ((e j).symm q).2) p) (a j (t, p)) ∧
      (p ∈ e j '' (sphere 0 1 ×ˢ {0}) → p ≠ e j (u j, 0) → ∀ c d : ℝ,
        b (t, p) ≠ c • N (t, p) + d • a j (t, p)))
    (hV : ContinuousOn V (univ ×ˢ U)) (hV1 : ∀ t, ∀ q ∈ U, ‖V (t, q)‖ = 1)
    (hVS : ∀ t p, k p = 0 → (∀ j, p ≠ e j (u j, 0)) → p ≠ p₀ →
      Tendsto V (𝓝[univ ×ˢ U] (t, p)) (𝓝 (N (t, p))))
    (hVD : ∀ t j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * ((e j).symm q.2).2}] (t, e j (z, 0))) (𝓝 v) ∧
        0 < ε * inner ℝ (gradVec E (fun q => ((e j).symm q).2) (e j (z, 0))) v ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, e j (z, 0)) ≠ c • v))
    (hVu : ∀ j, ∀ c > 0, ∀ᶠ q in 𝓝 (e j (u j, 0)), q ∈ U → ∀ t, -c * |((e j).symm q).2| ≤
      ((e j).symm q).2 * inner ℝ (gradVec E (fun q => ((e j).symm q).2) q) (V (t, q)))
    (h01 : ∀ t, t = 0 ∨ t = 1 → ∀ q ∈ U, ∀ c : ℝ, 0 ≤ c → b (t, q) ≠ c • V (t, q))
    (h01u : ∀ j, ∀ᶠ q in 𝓝 (e j (u j, 0)), q ∈ U → ∀ t, t = 0 ∨ t = 1 → ∀ c d : ℝ, 0 ≤ c →
      0 ≤ d * ((e j).symm q).2 → b (t, q) ≠ c • V (t, q) + d • a j (t, q))
    (hVp₀ : ∀ᶠ q in 𝓝 p₀, q ∈ U → ∀ t, ∀ c : ℝ, 0 ≤ c → b (t, q) ≠ c • V (t, q)) :
    ∃ b' : unitInterval × M → VecThree, Continuous b' ∧ (∀ q, b' q ≠ 0) ∧
      ∀ t, t = 0 ∨ t = 1 → ∀ p, b' (t, p) = b (t, p) := by
  have hzD : ∀ j (z : ℂ), ‖z‖ ≤ 1 → e j (z, 0) ∈ meridianDisc (e j) := fun j z hz =>
    mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hzs : ∀ j (z : ℂ), ‖z‖ ≤ 1 → (z, (0 : ℝ)) ∈ (e j).source := fun j z hz =>
    (he j).disc_subset ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hk0 : ∀ j (z : ℂ), ‖z‖ = 1 → k (e j (z, 0)) = 0 := fun j z hz =>
    ((he j).eq_zero_iff _ (hzs j z hz.le)).2 hz
  -- disjoint neighbourhoods of the discs
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j =>
    𝓝ˢ (meridianDisc (e j))) fun i j hij => disjoint_nhdsSet_nhdsSet
      (isCompact_meridianDisc (he i)).isClosed (isCompact_meridianDisc (he j)).isClosed (hd hij)
  have hDW : ∀ j, meridianDisc (e j) ⊆ W j := fun j => subset_of_mem_nhdsSet (hW j)
  have huD : ∀ j, e j (u j, 0) ∈ meridianDisc (e j) := fun j => hzD j _ (u j).norm_coe.le
  have hO : ∀ j, W j \ {p₀} ∈ 𝓝 (e j (u j, 0)) := fun j =>
    inter_mem (mem_nhdsSet_iff_forall.1 (hW j) _ (huD j))
      (compl_singleton_mem_nhds fun h => hp₀ j (h ▸ huD j))
  have hO' : ∀ j, ∀ p ∈ W j \ {p₀}, p ≠ e j (u j, 0) → (∀ i, p ≠ e i (u i, 0)) ∧ p ≠ p₀ :=
      fun j p hp hpu => by
    refine ⟨fun i h => ?_, hp.2⟩
    by_cases hij : i = j
    · subst hij
      exact hpu h
    · exact disjoint_left.1 (hWd hij) (h ▸ hDW i (huD i)) hp.1
  -- the fields near the base points
  choose K B b₁ V₁ hK hB hKB hBO huB hoff h₁01 hb₁ hV₁ hV₁0 h₁U hout hdisc using fun j =>
    exists_fields_at_rim (a := a j) hk (he j) hE
      (eventually_mem_iff_of_mem_meridianDisc he hd hU (huD j)) hb hN (ha j)
      (fun t => hN0 t _ (hk0 j _ (u j).norm_coe)) (fun t => hND t j) (fun t => hbu t j)
      (by filter_upwards [hO j] with p hp hp0 hpu t using
        hbS t p hp0 (hO' j p hp hpu).1 (hO' j p hp hpu).2) (hba j) hV hV1
      (by filter_upwards [hO j] with p hp hp0 hpu t using
        hVS t p hp0 (hO' j p hp hpu).1 (hO' j p hp hpu).2) (fun t => hVD t j) (hVu j) (h01u j)
      (hO j)
  let b₂ : unitInterval × M → VecThree := fun q => b q + ∑ j, (b₁ j q - b q)
  let V₂ : unitInterval × M → VecThree := fun q => V q + ∑ j, (V₁ j q - V q)
  -- near the points of the balls
  have hin : ∀ j, ∀ t, ∀ q ∈ B j, b₂ (t, q) = b₁ j (t, q) ∧ V₂ (t, q) = V₁ j (t, q) :=
      fun j t q hq => by
    have h1 : ∀ i, i ≠ j → b₁ i (t, q) = b (t, q) ∧ V₁ i (t, q) = V (t, q) := fun i hij =>
      hoff i t q fun h => disjoint_left.1 (hWd hij) (hBO i (hKB i h)).1 (hBO j hq).1
    constructor
    · simp only [b₂]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [(h1 i hij).1, sub_self]) (by simp),
        add_sub_cancel]
    · simp only [V₂]
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [(h1 i hij).2, sub_self]) (by simp),
        add_sub_cancel]
  have hinn : ∀ j, ∀ t, ∀ q ∈ B j, V₂ =ᶠ[𝓝 (t, q)] V₁ j := fun j t q hq => by
    filter_upwards [continuous_snd.continuousAt.eventually ((hB j).mem_nhds hq)] with x hx
    exact (hin j x.1 x.2 hx).2
  -- and off them
  have hoffn : ∀ t q, (∀ j, q ∉ B j) → ∀ᶠ x in 𝓝 (t, q), b₂ x = b x ∧ V₂ x = V x :=
      fun t q hq => by
    have h2 : ∀ᶠ p in 𝓝 q, ∀ j, p ∉ K j := eventually_all.2 fun j =>
      (hK j).isOpen_compl.mem_nhds fun h => hq j (hKB j h)
    filter_upwards [continuous_snd.continuousAt.eventually h2] with x hx
    have h1 : ∀ i, b₁ i x = b x ∧ V₁ i x = V x := fun i => hoff i x.1 x.2 (hx i)
    simp [b₂, V₂, h1]
  -- the points of the surface off the balls
  have hsurf : ∀ t q, k q = 0 → q ≠ p₀ → (∀ j, q ∉ B j) → IsOffRays U V₂ (t, q) (b₂ (t, q)) :=
      fun t q hq hq0 hqB => by
    have h1 : ∀ j, q ≠ e j (u j, 0) := fun j h => hqB j (h ▸ huB j)
    have h2 := hoffn t q hqB
    rw [h2.self_of_nhds.1]
    refine (isOffRays_of_tendsto (hVS t q hq h1 hq0) (fun h => ?_) (hbS t q hq h1 hq0)).congr
      (h2.mono fun x hx => hx.2)
    have h3 := hN0 t q hq
    rw [h, inner_zero_right] at h3
    exact lt_irrefl _ h3
  have hDB : ∀ j, ∀ q ∈ meridianDisc (e j), ∀ i, q ∈ B i → i = j := fun j q hq i hqi => by
    by_contra hij
    exact disjoint_left.1 (hWd hij) (hBO i hqi).1 (hDW j hq)
  have hUk : ∀ q ∈ U, 0 < k q := fun q hq => by
    rw [hU] at hq
    exact not_le.1 hq.1.2
  have hUo : IsOpen U := by
    have h1 : U = {p | 0 < k p} \ ⋃ j, meridianDisc (e j) := by
      rw [hU]
      ext p
      refine and_congr_left fun _ => ⟨fun hp => show 0 < k p from not_le.1 hp.2,
        fun (hp : 0 < k p) => ⟨hp.le, hp.not_ge⟩⟩
    rw [h1]
    exact (isOpen_lt continuous_const hk.continuous).sdiff
      (isClosed_iUnion_of_finite fun j => (isCompact_meridianDisc (he j)).isClosed)
  have hb₂ : Continuous b₂ := hb.add (continuous_finsetSum _ fun j _ => (hb₁ j).sub hb)
  have hb₂01 : ∀ t, t = 0 ∨ t = 1 → ∀ q, b₂ (t, q) = b (t, q) := fun t ht q => by
    simp [b₂, h₁01 _ t ht q]
  choose R hR hRs hRk using fun j => exists_discReading hk (he j) hE
  have key := exists_field_homotopy_discs (e := e) (V := V₂) (L := fun j q => R j (e j (q.2, 0)))
    (fun j => (he j).disc_subset) hd hUo ?_ ?_ ?_ hb₂
    (hV.add (continuousOn_finsetSum _ fun j _ => (hV₁ j).sub hV)) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨b₃, hb₃, hb₃0, hb₃1⟩ := key
    exact ⟨b₃, hb₃, hb₃0, fun t ht p => (hb₃1 t ht p).trans (hb₂01 t ht p)⟩
  · -- the discs are disjoint from the side without the discs
    intro j
    rw [hU]
    exact disjoint_left.2 fun q hq hq' => hq.2 (mem_iUnion.2 ⟨j, hq'⟩)
  · -- the side abuts on the discs
    intro j
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ < 1 → s ≠ 0 → e j (z, s) ∈ U := by
      refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      have h2 := hzs j z (mem_closedBall_zero_iff.1 hz)
      have h3 : Tendsto (fun x : ℝ × ℂ => (x.2, x.1)) (𝓝 (0, z)) (𝓝 (z, 0)) :=
        continuous_swap.tendsto _
      filter_upwards [h3.eventually ((e j).open_source.mem_nhds h2),
        (((e j).continuousAt h2).tendsto.comp h3).eventually
          (eventually_mem_iff_of_mem_meridianDisc he hd hU
            (hzD j z (mem_closedBall_zero_iff.1 hz)))]
        with x hx hxU hx1 hx2
      refine hxU.2 ⟨((he j).pos_iff _ hx).2 hx1, ?_⟩
      rwa [comp_apply, (e j).left_inv hx]
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0 z hz
    exact hs z (mem_closedBall_zero_iff.2 hz.le) hz hs0
  · -- the coordinates of the tangent vectors at the discs
    intro j
    refine (hR j).comp ((e j).continuousOn.comp (by fun_prop) fun q hq => (he j).disc_subset
      ⟨hq.2, rfl⟩) fun q hq => (e j).map_source ((he j).disc_subset ⟨hq.2, rfl⟩)
  · intro t q hq
    by_cases hqB : ∃ j, q ∈ B j
    · obtain ⟨j, hj⟩ := hqB
      rw [(hin j t q hj).2]
      exact hV₁0 j t q hj hq
    · rw [(hoffn t q fun j h => hqB ⟨j, h⟩).self_of_nhds.2]
      exact norm_ne_zero_iff.1 (by rw [hV1 t q hq]; exact one_ne_zero)
  · intro t ht q hq c hc
    rw [hb₂01 t ht]
    by_cases hqB : ∃ j, q ∈ B j
    · obtain ⟨j, hj⟩ := hqB
      rw [(hin j t q hj).2]
      exact h₁U j t ht q hj hq c hc
    · rw [(hoffn t q fun j h => hqB ⟨j, h⟩).self_of_nhds.2]
      exact h01 t ht q hq c hc
  · -- the points off the side
    intro t q hqU hqD
    have hq0 : k q ≤ 0 := by
      by_contra! h
      refine hqU ?_
      rw [hU]
      exact ⟨⟨h.le, h.not_ge⟩, fun h' => (mem_iUnion.1 h').elim hqD⟩
    by_cases hqB : ∃ j, q ∈ B j
    · obtain ⟨j, hj⟩ := hqB
      have h1 := (hout j t q hj hq0).congr (hinn j t q hj)
      rw [← (hin j t q hj).1] at h1
      exact ⟨h1.1, h1.eventually_ne hb₂.continuousAt rfl⟩
    · have hqB' : ∀ j, q ∉ B j := fun j h => hqB ⟨j, h⟩
      have h2 := hoffn t q hqB'
      refine ⟨h2.self_of_nhds.1 ▸ hb0 t q hq0, ?_⟩
      rcases hq0.lt_or_eq with hq1 | hq1
      · filter_upwards [(hk.continuous.comp continuous_snd).continuousAt.eventually
          (gt_mem_nhds hq1)] with x hx hxU
        exact absurd (hUk _ hxU) (lt_asymm hx)
      · by_cases hqp : q = p₀
        · filter_upwards [h2, continuous_snd.continuousAt.eventually (hqp ▸ hVp₀)]
            with x hx hxV hxU c hc
          rw [hx.1, hx.2]
          exact hxV hxU x.1 c hc
        · exact (hsurf t q hq1 hqp hqB').eventually_ne hb₂.continuousAt rfl
  · -- the rims of the discs
    intro t j z hz
    by_cases hqB : e j (z, 0) ∈ B j
    · have h1 := (hout j t _ hqB (hk0 j z hz).le).congr (hinn j t _ hqB)
      rwa [← (hin j t _ hqB).1] at h1
    · exact hsurf t _ (hk0 j z hz) (fun h => hp₀ j (h ▸ hzD j z hz.le)) fun i hi =>
        hqB (hDB j _ (hzD j z hz.le) i hi ▸ hi)
  · -- the inner points of the discs
    intro t j z hz ε hε
    have hLs : ∀ v, (R j (e j (z, 0)) v).2 =
        inner ℝ (gradVec E (fun q => ((e j).symm q).2) (e j (z, 0))) v :=
      hRs j _ ((e j).map_source (hzs j z hz.le))
    simp only [hLs]
    by_cases hqB : e j (z, 0) ∈ B j
    · obtain ⟨v, hv, hv1, hv2⟩ := hdisc j t z hz hqB ε hε
      refine ⟨v, hv.congr' ?_, hv1, fun ht => hb₂01 t ht _ ▸ hv2 ht⟩
      exact (hinn j t _ hqB).symm.filter_mono nhdsWithin_le_nhds
    · obtain ⟨v, hv, hv1, hv2⟩ := hVD t j z hz ε hε
      refine ⟨v, hv.congr' ?_, hv1, fun ht => hb₂01 t ht _ ▸ hv2 ht⟩
      filter_upwards [(hoffn t _ fun i hi => hqB (hDB j _ (hzD j z hz.le) i hi ▸ hi)).filter_mono
        nhdsWithin_le_nhds] with y hy using hy.2.symm

end FurtherProofs.KuperbergFramed

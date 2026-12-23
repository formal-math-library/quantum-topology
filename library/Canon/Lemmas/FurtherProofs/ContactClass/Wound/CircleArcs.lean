/-
An arc that crosses a circle once has joined sides beside the crossing.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.SURG.RadialBands
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.DualMap
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.JoinedSides

/-!
# Arcs across circles

A closed set `K` meets a circle of a disjoint family in a single point, near which it is the union
of circles that cross the family.  Then beside this point a way round the circle leads from one
side of `K` to the other.

## Main results

* `FurtherProofs.ContactClass.eventually_hasJoinedSides`: the way round.
* `FurtherProofs.ContactClass.isPreconnected_compl_union_arcs`: the circles and the arcs do not
  separate the surface.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer
open Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Beside a single crossing with a circle the sides are joined.** -/
theorem eventually_hasJoinedSides [CompactSpace S] {ι κ : Type*} [Finite ι] [Finite κ]
    {α : ι → Circle → S} {a : κ → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (ha : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a j))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hx : ∀ i j s t, α i s = a j t → (conj (velocity (α i) s) * velocity (a j) t).im ≠ 0)
    {K : Set S} (hK : IsClosed K) {i : ι} {c : S} (hc : K ∩ range (α i) = {c})
    (hloc : ∀ᶠ p in 𝓝 c, p ∈ K ↔ ∃ j, p ∈ range (a j)) :
    ∀ᶠ p in 𝓝 c, p ∈ K → p ≠ c → HasJoinedSides ((⋃ i, range (α i)) ∪ K) p := by
  obtain ⟨G₀, hG₀, hG₀0⟩ := DualCore.exists_isBand_core
    (b := ⟨α i, (hα i).contMDiff.continuous⟩) (hα i)
  have hcore : Surgery.graphCircle G₀ 0 = α i := funext fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [Surgery.graphCircle_zero_exp hG₀]
    exact hG₀0 s
  obtain ⟨η, -, -, G, hG, hG0, -, hrad⟩ := hG₀.exists_straighten ha
    (fun k l s hk hl => by_contra fun h => disjoint_left.1 (had h) hk hl) fun k u s hu => by
      rw [← Surgery.velocity_graphCircle_zero hG₀, hcore]
      have h := hx i k (Circle.exp s) u ((hG₀0 s).symm.trans hu.symm)
      intro h0
      refine h ?_
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith
  have hGα : ∀ s, G (s, 0) = α i (Circle.exp s) := fun s => (hG0 s).trans (hG₀0 s)
  have hGc := hG.contMDiff.continuous
  set L : κ → Set ℝ := fun j => {s | G₀ (s, 0) ∈ range (a j)}
  obtain ⟨hcK, u, hu⟩ := hc.symm.subset rfl
  obtain ⟨q, rfl⟩ := Circle.exp_surjective u
  obtain rfl : c = G (q, 0) := hu.symm.trans (hGα q).symm
  have hmem : ∀ p : ℝ × ℝ, |p.2| < 1 → ((∃ j, G p ∈ range (a j)) ↔ ∃ j, p.1 ∈ L j) :=
    fun p hp => exists_congr fun j => hrad.mem_iff j p hp
  -- near the crossing `K` is the radius
  have hnear : ∀ᶠ s in 𝓝 q, (∃ j, s ∈ L j) ↔ s = q := by
    have h : ∀ᶠ s in 𝓝 q, ∀ j, s ∈ L j → s = q := eventually_all.2 fun j => by
      by_cases hj : q ∈ L j
      · exact hrad.discrete j q hj
      · have hcl : IsClosed (L j) := (isCompact_range (ha j).contMDiff.continuous).isClosed.preimage
          (hG₀.contMDiff.continuous.comp (Continuous.prodMk_left 0))
        filter_upwards [hcl.isOpen_compl.mem_nhds hj] with s hs h using absurd h hs
    have hq : ∃ j, q ∈ L j := (hmem (q, 0) (by simp)).1 (hloc.self_of_nhds.1 hcK)
    filter_upwards [h] with s hs using ⟨fun ⟨j, hj⟩ => hs j hj, fun h => h ▸ hq⟩
  have hev : ∀ᶠ p in 𝓝 (q, (0 : ℝ)), |p.2| < 1 ∧ (G p ∈ K ↔ p.1 = q) := by
    filter_upwards [hGc.continuousAt.eventually hloc, continuousAt_fst.eventually hnear,
      (continuous_snd.abs.continuousAt (x := (q, (0 : ℝ)))).eventually_lt_const
        (show |(0 : ℝ)| < 1 by simp)] with p h1 h2 h3
    exact ⟨h3, h1.trans ((hmem p h3).trans h2)⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hwin : ∀ s t : ℝ, |s - q| < ε → |t| < ε → (G (s, t) ∈ K ↔ s = q) := fun s t hs ht =>
    (hball (y := (s, t)) (max_lt (hs.trans_le (min_le_left _ _))
      (by rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_left _ _)))).2
  have hint : ∀ {k : ℤ} {x : ℝ}, x = k * (2 * π) → |x| < 2 * π → k = 0 := fun {k x} hx h => by
    rw [hx, abs_mul, abs_of_pos Real.two_pi_pos] at h
    have h1 : |(k : ℝ)| < 1 := by
      by_contra h1
      exact (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 h1)).not_gt h
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  -- the rest of the circle is off `K` and the other circles
  have hoff : ∀ {E : Set S} {b d : ℝ}, IsClosed E → (∀ s ∈ Icc b d, G (s, 0) ∉ E) →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc b d, G (s, t) ∉ E := fun hE h =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hGc.comp continuous_swap).continuousAt (x := (0, s)) |>.eventually
        (hE.isOpen_compl.mem_nhds (h s hs))
  have h1 := hoff (b := q + ε / 2) (d := q + 2 * π - ε / 2) hK fun s hs h => by
    obtain ⟨-, k, hk⟩ := hG.injective (s, 0) (q, 0) (by simp) (by simp)
      (hc.subset ⟨h, hGα s ▸ mem_range_self _⟩)
    obtain rfl := hint hk (abs_lt.2 ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩)
    rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact hs.1.not_gt (lt_add_of_le_of_pos hk.le (div_pos hε zero_lt_two))
  have h2 := hoff (E := ⋃ k ∈ ({i}ᶜ : Set ι), range (α k)) (b := q - ε / 2)
    (d := q - ε / 2 + 2 * π) ((Set.toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_range (hα k).contMDiff.continuous).isClosed) fun s _ h => by
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hαd hk) h (hGα s ▸ mem_range_self _)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set w := min (min ε δ) 1
  have hw : 0 < w := lt_min (lt_min hε hδ) one_pos
  have hZ : ∀ s t : ℝ, |t| < w → t ≠ 0 →
      (G (s, t) ∈ (⋃ i, range (α i)) ∪ K ↔ ∃ k : ℤ, s = q + k * (2 * π)) := by
    intro s t ht h0
    obtain ⟨ht', ht1⟩ := lt_min_iff.1 ht
    obtain ⟨htε, htδ⟩ := lt_min_iff.1 ht'
    obtain ⟨hK', hE⟩ := hd (y := t) (by rwa [Real.dist_eq, sub_zero])
    have hm := toIcoMod_mem_Ico Real.two_pi_pos (q - ε / 2) s
    have hs := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (q - ε / 2) s
    set r := toIcoMod Real.two_pi_pos (q - ε / 2) s
    set k := toIcoDiv Real.two_pi_pos (q - ε / 2) s
    rw [zsmul_eq_mul] at hs
    rw [← hs, hG.periodic_int]
    have hα' : G (r, t) ∉ ⋃ i, range (α i) := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hji : j = i
      · subst hji
        obtain ⟨u, hu⟩ := hj
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        exact h0 (hG.injective (r, t) (θ, 0) ht1 (by simp) (by rw [hGα, hu])).1
      · exact hE r (Ico_subset_Icc_self hm) (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    rw [mem_union, or_iff_right hα']
    by_cases hr : r < q + ε / 2
    · rw [hwin r t (abs_lt.2 ⟨by linarith [hm.1], by linarith⟩) htε]
      refine ⟨fun h => ⟨k, by rw [h]⟩, fun ⟨m, hm'⟩ => ?_⟩
      have hk : r - q = (m - k : ℤ) * (2 * π) := by push_cast; linarith
      have h := hint hk (abs_lt.2 ⟨by linarith [hm.1, Real.pi_gt_three],
        by linarith [Real.pi_gt_three]⟩)
      rwa [h, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    · refine iff_of_false (hK' r ⟨not_lt.1 hr, by linarith [hm.2]⟩) fun ⟨m, hm'⟩ => hr ?_
      have hk : r - q = (m - k : ℤ) * (2 * π) := by push_cast; linarith
      have h := hint hk (abs_lt.2 ⟨by linarith [not_lt.1 hr, Real.pi_pos], by linarith [hm.2]⟩)
      rw [h, Int.cast_zero, zero_mul] at hk
      exact lt_add_of_le_of_pos (sub_nonpos.1 hk.le) (div_pos hε zero_lt_two)
  filter_upwards [(hG.isOpen_image (O := Ioo (q - ε) (q + ε) ×ˢ Ioo (-w) w)
    (isOpen_Ioo.prod isOpen_Ioo) fun p hp => (abs_lt.2 hp.2).trans_le (min_le_right _ _)).mem_nhds
    (mem_image_of_mem G ⟨⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩, neg_lt_zero.2 hw, hw⟩)]
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hp hne
  have ht' := abs_lt.2 ht
  obtain rfl := (hwin s t (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hs.1, sub_lt_iff_lt_add'.2 hs.2⟩)
    (ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1 hp
  exact hasJoinedSides_radius hG (min_le_right _ _) hZ ht' fun h => hne (by rw [h])

/-- The complement of disjoint smooth circles is dense. -/
theorem dense_compl_circles [CompactSpace S] {κ : Type*} [Finite κ] {a : κ → Circle → S}
    (ha : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a j))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) :
    Dense (⋃ j, range (a j))ᶜ := by
  let e := (Finite.equivFin κ).symm
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles (fun j => ha (e j))
    fun i j hij => had (e.injective.ne hij)
  have h := F.dense_compl_union
  simp only [Isotopy.CutFamily.union, hF] at h
  rwa [e.surjective.iUnion_comp (g := fun j => range (a j))] at h

/-- **Circles and arcs that do not separate.**  The circles `α` do not separate the surface, the
closed set `K` consists of arcs of the circles `a` and is open in them inside `O`.  If from every
point of `K` off the circles `α` the set `K` leads inside `O` to a crossing with a circle that `K`
meets only there, then the union has a connected complement. -/
theorem isPreconnected_compl_union_arcs [CompactSpace S] {ι κ : Type*} [Finite ι] [Finite κ]
    {α : ι → Circle → S} {a : κ → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (ha : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a j))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hx : ∀ i j s t, α i s = a j t → (conj (velocity (α i) s) * velocity (a j) t).im ≠ 0)
    (hconn : IsPreconnected (⋃ i, range (α i))ᶜ) {K O : Set S} (hK : IsClosed K)
    (hKa : K ⊆ ⋃ j, range (a j)) (hO : IsOpen O) (hOK : O ∩ (⋃ j, range (a j)) ⊆ K)
    (h : ∀ p ∈ K, p ∉ (⋃ i, range (α i)) → ∃ P ⊆ ((O ∩ K) \ ⋃ i, range (α i)), IsPreconnected P ∧
      p ∈ P ∧ ∃ i, ∃ c ∈ O ∩ closure P, K ∩ range (α i) = {c}) :
    IsPreconnected ((⋃ i, range (α i)) ∪ K)ᶜ ∧ Dense ((⋃ i, range (α i)) ∪ K)ᶜ := by
  have hWc : IsClosed (⋃ i, range (α i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hα i).contMDiff.continuous).isClosed
  have hac : ∀ j, IsClosed (range (a j)) := fun j =>
    (isCompact_range (ha j).contMDiff.continuous).isClosed
  have hloc : ∀ c ∈ O, ∀ᶠ z in 𝓝 c, z ∈ K ↔ ∃ j, z ∈ range (a j) := fun c hc => by
    filter_upwards [hO.mem_nhds hc] with z hz
    exact ⟨fun h => mem_iUnion.1 (hKa h), fun h => hOK ⟨hz, mem_iUnion.2 h⟩⟩
  have hd : Dense ((⋃ i, range (α i)) ∪ K)ᶜ := by
    refine ((dense_compl_circles hα hαd).inter_of_isOpen_left (dense_compl_circles ha had)
      hWc.isOpen_compl).mono ?_
    rw [← compl_union]
    exact compl_subset_compl.2 (union_subset_union_right _ hKa)
  refine ⟨isPreconnected_compl_of_joinedSides subset_union_left hconn hd fun p hp hpW => ?_, hd⟩
  obtain ⟨P, hPO, hP, hpP, i, c, ⟨hcO, hcP⟩, hci⟩ := h p (hp.resolve_left hpW) hpW
  -- a point beside the crossing
  obtain ⟨z, hz, hzP⟩ := mem_closure_iff_nhds.1 hcP _
    (eventually_hasJoinedSides hα hαd ha had hx hK hci (hloc c hcO))
  refine (hz (hPO hzP).1.2 ?_).of_isPreconnected hP (fun p hp => ?_) hzP hpP
  · rintro rfl
    exact (hPO hzP).2 (mem_iUnion.2 ⟨i, (hci.symm.subset rfl).2⟩)
  obtain ⟨⟨hpO, hpK⟩, hpW⟩ := hPO hp
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 (hKa hpK)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨G, hG, hG0⟩ := DualCore.exists_isBand_core
    (b := ⟨a j, (ha j).contMDiff.continuous⟩) (ha j)
  have hG0' : ∀ s, G (s, 0) = a j (Circle.exp s) := hG0
  refine ⟨G, hG, s, hG0' s, ?_⟩
  have hU : (⋃ k ∈ ({j}ᶜ : Set κ), range (a k))ᶜ ∈ 𝓝 (G (s, 0)) := by
    refine ((Set.toFinite _).isClosed_biUnion fun k _ => hac k).isOpen_compl.mem_nhds fun h => ?_
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (had hk) h (hG0' s ▸ mem_range_self _)
  have hGc := hG.contMDiff.continuous.continuousAt (x := (s, (0 : ℝ)))
  filter_upwards [hGc.eventually hU, hGc.eventually (hloc _ (hG0' s ▸ hpO)),
    hGc.eventually (hWc.isOpen_compl.mem_nhds (hG0' s ▸ hpW)),
    (continuous_snd.abs.continuousAt (x := (s, (0 : ℝ)))).eventually_lt_const
      (show |(0 : ℝ)| < 1 by simp)] with z h1 h2 h3 h4
  rw [mem_union, or_iff_right h3, h2]
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h0 => ⟨j, Circle.exp z.1, ?_⟩⟩
  · obtain rfl : k = j := by_contra fun hkj => h1 (mem_iUnion₂.2 ⟨k, hkj, hk⟩)
    obtain ⟨u, hu⟩ := hk
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact (hG.injective z (θ, 0) h4 (by simp) (by rw [hG0', hu])).1
  · rw [← hG0', ← h0]

end FurtherProofs.ContactClass

end

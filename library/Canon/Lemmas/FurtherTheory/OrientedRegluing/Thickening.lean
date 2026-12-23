import Canon.Lemmas.FurtherTheory.OrientedRegluing.CutSurgery
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Thickening a surface on one side

A compact surface with a bicollar in a space is thickened on one side of the bicollar; the boundary
of the thickening is a closed surface with a bicollar of its own.  The surface may have boundary,
away from which it is shrunk first.

## Main results

* `FurtherTheory.exists_gauge`: a compact manifold shrinks away from its boundary.
* `FurtherTheory.isTwoSidedSplitting_thickening`: a thickened surface and the rest of the space are
  the two sides of a closed two-sided surface.
-/

open Set Filter Topology Function TopManifold
open scoped unitInterval

noncomputable section

namespace FurtherTheory

section Gauge

variable {n : ℕ} [NeZero n] {E : Type*} [TopologicalSpace E] [CompactSpace E]

/-- The boundary of a compact manifold has a collar that misses a given closed set of interior
points. -/
theorem exists_boundaryCollar_disjoint (hE : IsTopologicalManifold n E) {K : Set E}
    (hK : IsClosed K) (hKb : Disjoint K (boundary n E)) :
    ∃ k : C(boundary n E × I, E), IsClosedEmbedding k ∧ (∀ y, k (y, 0) = y) ∧
      IsOpen (k '' {p | (p.2 : ℝ) < 1}) ∧ Disjoint K (range k) := by
  have : T2Space E := hE.t2Space
  obtain ⟨k, hk, hk0, -, hko⟩ := exists_boundaryCollar hE
  have hY : IsClosed (boundary n E) :=
    isClosed_boundary_of_forall_exists_chart fun x => hE.exists_halfSpace_chart x
  have : CompactSpace (boundary n E) := isCompact_iff_compactSpace.1 hY.isCompact
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (s := (univ : Set (boundary n E)))
    isCompact_univ (t := {(0 : I)}) isCompact_singleton (hK.isOpen_compl.preimage k.continuous) (by
      rintro ⟨y, t⟩ ⟨-, rfl : t = 0⟩ hy
      rw [hk0] at hy
      exact hKb.le_bot ⟨hy, y.2⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (h0 rfl))
  let a : ℝ := min (ε / 2) 1
  have ha : 0 < a := lt_min (half_pos hε) one_pos
  let s : I → I := fun t => ⟨a * t, mul_nonneg ha.le t.2.1,
    mul_le_one₀ (min_le_right _ _) t.2.1 t.2.2⟩
  have hs : Continuous s := by fun_prop
  have hsi : Injective s := fun t t' h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ ha.ne' this)
  have hsv : ∀ t, s t ∈ v := fun t => hεv (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [s, Set.Icc.coe_zero, sub_zero, abs_of_nonneg (mul_nonneg ha.le t.2.1)]
    calc a * t ≤ a := mul_le_of_le_one_right ha.le t.2.2
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε)
  have hse : IsClosedEmbedding s := hs.isClosedEmbedding hsi
  refine ⟨⟨fun p => k (p.1, s p.2), by fun_prop⟩, hk.comp (IsClosedEmbedding.id.prodMap hse),
    fun y => ?_, ?_, disjoint_left.2 ?_⟩
  · rw [← hk0 y]
    exact congrArg k (Prod.ext rfl (Subtype.ext (by simp [s])))
  · have h1 : (fun p : boundary n E × I => k (p.1, s p.2)) '' {p | (p.2 : ℝ) < 1} =
        k '' {p | (p.2 : ℝ) < a} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, by simpa [s] using mul_lt_of_lt_one_right ha hp, rfl⟩
      · rintro ⟨⟨y, t⟩, hp, rfl⟩
        have ht : (t : ℝ) / a < 1 := (div_lt_one ha).2 hp
        refine ⟨(y, ⟨t / a, div_nonneg t.2.1 ha.le, ht.le⟩), ht, ?_⟩
        exact congrArg k (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ ha.ne')))
    obtain ⟨W, hW, hWk⟩ := hk.isInducing.isOpen_iff.1
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
        IsOpen {p : boundary n E × I | (p.2 : ℝ) < a})
    have h2 : k '' {p | (p.2 : ℝ) < a} = W ∩ k '' {p | (p.2 : ℝ) < 1} := by
      rw [← hWk, inter_comm, ← image_inter_preimage, hWk]
      congr 1
      ext p
      exact ⟨fun h => ⟨(lt_of_lt_of_le h (min_le_right _ _) : (p.2 : ℝ) < 1), h⟩, fun h => h.2⟩
    show IsOpen ((fun p : boundary n E × I => k (p.1, s p.2)) '' {p | (p.2 : ℝ) < 1})
    rw [h1, h2]
    exact hW.inter hko
  · rintro x hx ⟨p, rfl⟩
    exact huv (⟨hu trivial, hsv p.2⟩ : (p.1, s p.2) ∈ u ×ˢ v) hx

/-- **Shrinking away from the boundary.**  A compact manifold has a gauge `v`, less than `1` off
the boundary only and zero on a given closed set `K` of interior points, and maps `m r` which
multiply the gauge by `r`, as far as this gives values up to `1`, and compose there like
numbers. -/
theorem exists_gauge (hE : IsTopologicalManifold n E) {K : Set E}
    (hK : IsClosed K) (hKb : Disjoint K (boundary n E)) :
    ∃ (v : E → ℝ) (m : ℝ → E → E), Continuous v ∧ Continuous (uncurry m) ∧
      (∀ x ∈ K, v x = 0) ∧ (∀ x, v x < 1 → x ∉ boundary n E) ∧ (∀ x, m 1 x = x) ∧
      (∀ r x, 0 ≤ r → r * v x ≤ 1 → v (m r x) = r * v x) ∧
      ∀ r s x, 0 ≤ r → r * v x ≤ 1 → m s (m r x) = m (s * r) x := by
  classical
  have : T2Space E := hE.t2Space
  obtain ⟨k, hk, hk0, hko, hkK⟩ := exists_boundaryCollar_disjoint hE hK hKb
  let e : boundary n E × I ≃ₜ range k := hk.isEmbedding.toHomeomorph
  have he : ∀ p, e.symm ⟨k p, mem_range_self p⟩ = p := fun p => e.symm_apply_apply p
  let v : E → ℝ := fun x => if h : x ∈ range k then 1 - ((e.symm ⟨x, h⟩).2 : ℝ) else 0
  let q : ℝ → boundary n E × I → boundary n E × I := fun r p =>
    (p.1, projIcc 0 1 zero_le_one (1 - r * (1 - p.2)))
  let m : ℝ → E → E := fun r x => if h : x ∈ range k then k (q r (e.symm ⟨x, h⟩)) else x
  have hvk : ∀ p, v (k p) = 1 - p.2 := fun p => by
    simp only [v, dif_pos (mem_range_self p), he]
  have hmk : ∀ r p, m r (k p) = k (q r p) := fun r p => by
    simp only [m, dif_pos (mem_range_self p), he]
  have hv' : ∀ x, x ∉ range k → v x = 0 := fun x hx => dif_neg hx
  have hm' : ∀ r x, x ∉ range k → m r x = x := fun r x hx => dif_neg hx
  have hq : ∀ (r : ℝ) (p : boundary n E × I), 0 ≤ r → r * (1 - (p.2 : ℝ)) ≤ 1 →
      ((q r p).2 : ℝ) = 1 - r * (1 - (p.2 : ℝ)) := fun r p hr h => by
    have h1 : 0 ≤ r * (1 - (p.2 : ℝ)) := mul_nonneg hr (sub_nonneg.2 p.2.2.2)
    simp only [q, coe_projIcc]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hone : ∀ x, x ∈ (k '' {p | (p.2 : ℝ) < 1})ᶜ → x ∈ range k → ∃ y, x = k (y, 1) := by
    rintro x hx ⟨⟨y, t⟩, rfl⟩
    have ht : ¬ (t : ℝ) < 1 := fun ht => hx ⟨_, ht, rfl⟩
    exact ⟨y, congrArg k (Prod.ext rfl (Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht))))⟩
  have hcover : range k ∪ (k '' {p | (p.2 : ℝ) < 1})ᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ range k)).imp id fun h h' => h (image_subset_range _ _ h')
  refine ⟨v, m, ?_, ?_, fun x hx => hv' x (disjoint_left.1 hkK hx), fun x hx hb => ?_,
    fun x => ?_, fun r x hr h => ?_, fun r s x hr h => ?_⟩
  · rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hk.isClosed_range hko.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (range k).domRestrict v = (fun p : boundary n E × I => 1 - (p.2 : ℝ)) ∘ e.symm := by
        funext x
        exact dif_pos x.2
      rw [this]
      fun_prop
    · refine continuousOn_const.congr (f := fun _ => (0 : ℝ)) fun x hx => ?_
      by_cases h : x ∈ range k
      · obtain ⟨y, rfl⟩ := hone x hx h
        simp [hvk]
      · exact hv' x h
  · have hcov : (univ : Set ℝ) ×ˢ range k ∪ univ ×ˢ (k '' {p | (p.2 : ℝ) < 1})ᶜ = univ := by
      rw [← prod_union, hcover, univ_prod_univ]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hk.isClosed_range)
      (isClosed_univ.prod hko.isClosed_compl)
    · have hc : Continuous fun p : ℝ × range k => k (q p.1 (e.symm p.2)) := by
        simp only [q]
        fun_prop
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hc.comp (g := fun p : ℝ × range k => k (q p.1 (e.symm p.2)))
        (f := fun z : ↥((univ : Set ℝ) ×ˢ range k) => (z.1.1, ⟨z.1.2, z.2.2⟩))
          (by fun_prop)).congr fun z => ?_
      obtain ⟨p, hp⟩ := z.2.2
      have h : (⟨z.1.2, z.2.2⟩ : range k) = ⟨k p, mem_range_self p⟩ := Subtype.ext hp.symm
      show k (q z.1.1 (e.symm ⟨z.1.2, z.2.2⟩)) = m z.1.1 z.1.2
      rw [h, he, ← hp, hmk]
    · refine continuous_snd.continuousOn.congr fun z hz => ?_
      obtain ⟨r, x⟩ := z
      by_cases h : x ∈ range k
      · obtain ⟨y, rfl⟩ := hone x hz.2 h
        simp [hmk, q]
      · exact hm' r x h
  · have h := hvk (⟨x, hb⟩, 0)
    rw [hk0] at h
    simp [h] at hx
  · by_cases h : x ∈ range k
    · obtain ⟨p, rfl⟩ := h
      rw [hmk]
      exact congrArg k (Prod.ext rfl (by simp [q]))
    · exact hm' 1 x h
  · by_cases h' : x ∈ range k
    · obtain ⟨p, rfl⟩ := h'
      rw [hvk] at h ⊢
      rw [hmk, hvk, hq r p hr h]
      ring
    · rw [hm' r x h', hv' x h', mul_zero]
  · by_cases h' : x ∈ range k
    · obtain ⟨p, rfl⟩ := h'
      rw [hvk] at h
      rw [hmk, hmk, hmk]
      refine congrArg k (Prod.ext rfl ?_)
      show projIcc 0 1 zero_le_one (1 - s * (1 - ((q r p).2 : ℝ))) = _
      rw [hq r p hr h]
      simp only [q]
      congr 1
      ring
    · rw [hm' r x h', hm' s x h', hm' _ x h']

end Gauge

/-- **The boundary of a thickened surface is two-sided.**  Let `v` be a gauge on the compact space
`E` with scaling maps `m r`, and let `c` map the part of `E × (-1, 1)` with gauge below `1`
homeomorphically to an open part of `X`.  The image of the points `(x, t)` with `2 v x ≤ 1` and
`0 ≤ t ≤ 1 / 2` is one side of a two-sided splitting of `X`. -/
theorem isTwoSidedSplitting_thickening {E X : Type*} [TopologicalSpace E] [CompactSpace E]
    [T2Space E] [TopologicalSpace X] [T2Space X] {v : E → ℝ} {m : ℝ → E → E}
    (hv : Continuous v) (hm : Continuous (uncurry m)) (h1 : ∀ x, m 1 x = x)
    (hvm : ∀ r x, 0 ≤ r → r * v x ≤ 1 → v (m r x) = r * v x)
    (hmm : ∀ r s x, 0 ≤ r → r * v x ≤ 1 → m s (m r x) = m (s * r) x)
    {c : E × ℝ → X} (hc : ∀ p : E × ℝ, v p.1 < 1 → p.2 ∈ Ioo (-1 : ℝ) 1 → map c (𝓝 p) = 𝓝 (c p))
    (hi : InjOn c {p | v p.1 < 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1}) :
    Manifold3.IsTwoSidedSplitting (c '' {p | 2 * v p.1 < 1 ∧ p.2 ∈ Ioo (0 : ℝ) (1 / 2)})ᶜ
      (c '' {p | 2 * v p.1 ≤ 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 / 2)}) := by
  let g : E × ℝ → ℝ := fun p => max (2 * v p.1) (4 * |p.2 - 1 / 4|)
  have hg : Continuous g := by fun_prop
  have hlt : {p : E × ℝ | 2 * v p.1 < 1 ∧ p.2 ∈ Ioo (0 : ℝ) (1 / 2)} = {p | g p < 1} := by
    ext p
    simp only [g, mem_ofPred_eq, max_lt_iff, mem_Ioo]
    refine and_congr_right fun _ => ?_
    rw [← lt_div_iff₀' (by norm_num), abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hle : {p : E × ℝ | 2 * v p.1 ≤ 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 / 2)} = {p | g p ≤ 1} := by
    ext p
    simp only [g, mem_ofPred_eq, max_le_iff, mem_Icc]
    refine and_congr_right fun _ => ?_
    rw [← le_div_iff₀' (by norm_num), abs_le]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hD : ∀ {p}, g p < 2 → v p.1 < 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 := fun {p} hp => by
    simp only [g, max_lt_iff] at hp
    have := abs_lt.1 ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 4)).2 hp.2)
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [hlt, hle]
  have hcc : ContinuousOn c {p | g p < 2} := fun p hp =>
    (show ContinuousAt c p from (hc p (hD hp).1 (hD hp).2).le).continuousWithinAt
  have hci : InjOn c {p | g p < 2} := hi.mono fun p hp => hD hp
  have hK : IsCompact {p | g p ≤ 1} := by
    refine (isCompact_univ.prod isCompact_Icc :
      IsCompact ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset
        (isClosed_le hg continuous_const) fun p hp => ⟨trivial, ?_⟩
    have := (hD (lt_of_le_of_lt hp one_lt_two)).2
    exact ⟨this.1.le, this.2.le⟩
  -- radial scaling about the middle level
  let b : ℝ → E × ℝ → E × ℝ := fun r p => (m r p.1, 1 / 4 + r * (p.2 - 1 / 4))
  have hb : Continuous (uncurry b) :=
    (hm.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk (by fun_prop)
  have hb1 : ∀ p, b 1 p = p := fun p => Prod.ext (h1 p.1) (by simp [b])
  have hgb : ∀ r p, 0 ≤ r → r * g p ≤ 2 → g (b r p) = r * g p := fun r p hr h => by
    have h' : r * v p.1 ≤ 1 := by
      have : r * (2 * v p.1) ≤ r * g p := mul_le_mul_of_nonneg_left (le_max_left _ _) hr
      linarith
    simp only [g, b, hvm r p.1 hr h', add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
    rw [mul_max_of_nonneg _ _ hr]
    congr 1 <;> ring
  have hbb : ∀ r s p, 0 ≤ r → r * g p ≤ 2 → b s (b r p) = b (s * r) p := fun r s p hr h => by
    have h' : r * v p.1 ≤ 1 := by
      have : r * (2 * v p.1) ≤ r * g p := mul_le_mul_of_nonneg_left (le_max_left _ _) hr
      linarith
    exact Prod.ext (hmm r s p.1 hr h') (by simp only [b]; ring)
  let W : Set (E × ℝ) := {p | 0 < g p ∧ g p < 2}
  let S : Set (E × ℝ) := {p | g p = 1}
  have hW : IsOpen W := (isOpen_lt continuous_const hg).inter (isOpen_lt hg continuous_const)
  have hS : ∀ (q : S × Ioo (0 : ℝ) 2), g (b q.2 q.1) = q.2 := fun q => by
    have h := hgb q.2 q.1 q.2.2.1.le (by rw [q.1.2, mul_one]; exact q.2.2.2.le)
    rwa [q.1.2, mul_one] at h
  have hinv : ∀ w : W, (g w)⁻¹ * g w = 1 := fun w => inv_mul_cancel₀ w.2.1.ne'
  have hinv' : ∀ w : W, (g w)⁻¹ * g w ≤ 2 := fun w => (hinv w).trans_le one_le_two
  let Θ : S × Ioo (0 : ℝ) 2 ≃ₜ W :=
    { toFun := fun q => ⟨b q.2 q.1, q.2.2.1.trans_eq (hS q).symm, (hS q).trans_lt q.2.2.2⟩
      invFun := fun w => (⟨b (g w)⁻¹ w,
        (hgb _ _ (inv_nonneg.2 w.2.1.le) (hinv' w)).trans (hinv w)⟩, ⟨g w, w.2⟩)
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hS q))
        show b (g (b q.2 q.1))⁻¹ (b q.2 q.1) = q.1
        rw [hS q, hbb _ _ _ q.2.2.1.le (by rw [q.1.2, mul_one]; exact q.2.2.2.le),
          inv_mul_cancel₀ q.2.2.1.ne', hb1]
      right_inv := fun w => by
        refine Subtype.ext ?_
        show b (g w) (b (g w)⁻¹ w) = w
        rw [hbb _ _ _ (inv_nonneg.2 w.2.1.le) (hinv' w), mul_inv_cancel₀ w.2.1.ne', hb1]
      continuous_toFun := (hb.comp (by fun_prop :
        Continuous fun q : S × Ioo (0 : ℝ) 2 => ((q.2 : ℝ), (q.1 : E × ℝ)))).subtype_mk _
      continuous_invFun := by
        have hgW : Continuous fun w : W => g w := hg.comp continuous_subtype_val
        exact ((hb.comp ((hgW.inv₀ fun w => w.2.1.ne').prodMk
          continuous_subtype_val)).subtype_mk _).prodMk (hgW.subtype_mk _) }
  -- the surface in `X` as the level set of the gauge
  have hmem : ∀ {p}, g p < 2 → (c p ∈ (c '' {p | g p < 1})ᶜ ↔ 1 ≤ g p) := fun {p} hp => by
    rw [mem_compl_iff, hci.mem_image_iff (s₁ := {p | g p < 1})
      (fun q (hq : g q < 1) => (lt_trans hq one_lt_two : g q < 2)) hp]
    exact not_lt (a := g p) (b := 1)
  have hmem' : ∀ {p}, g p < 2 → (c p ∈ c '' {p | g p ≤ 1} ↔ g p ≤ 1) := fun {p} hp =>
    hci.mem_image_iff (s₁ := {p | g p ≤ 1})
      (fun q (hq : g q ≤ 1) => (lt_of_le_of_lt hq one_lt_two : g q < 2)) hp
  have hSc : CompactSpace S := isCompact_iff_compactSpace.1
    (hK.of_isClosed_subset (isClosed_eq hg continuous_const) fun p hp => le_of_eq hp)
  have hS2 : ∀ p : S, g p < 2 := fun p => (p.2 : g p = 1).trans_lt one_lt_two
  let F : Set X := (c '' {p | g p < 1})ᶜ ∩ c '' {p | g p ≤ 1}
  let a : S ≃ F := Equiv.ofBijective
    (fun p => ⟨c p, (hmem (hS2 p)).2 (p.2 : g p = 1).ge, (hmem' (hS2 p)).2 (p.2 : g p = 1).le⟩)
    ⟨fun p q h => Subtype.ext (hci (hS2 p) (hS2 q) (congrArg Subtype.val h)), by
      rintro ⟨_, hx, p, hp, rfl⟩
      exact ⟨⟨p, le_antisymm hp ((hmem (lt_of_le_of_lt hp one_lt_two)).1 hx)⟩, rfl⟩⟩
  let e : S ≃ₜ F := Continuous.homeoOfEquivCompactToT2 (f := a)
    ((continuousOn_iff_continuous_domRestrict.1 (hcc.mono fun p hp => hS2 ⟨p, hp⟩)).subtype_mk _)
  have hcW : IsOpenEmbedding fun w : W => c w := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 (hcc.mono fun p hp => hp.2))
      (fun p q h => Subtype.ext (hci p.2.2 q.2.2 h)) (isOpenMap_iff_nhds_le.2 fun w => ?_)
    rw [← hc w (hD w.2.2).1 (hD w.2.2).2, ← hW.isOpenEmbedding_subtypeVal.map_nhds_eq, map_map]
    rfl
  -- the collar parameter, decreasing from `2` to `0`
  obtain ⟨θ, hθ0, hθ⟩ := exists_homeomorph_Ioo
  let ρ : ℝ ≃ₜ Ioo (0 : ℝ) 2 := θ.trans
    { toFun := fun t => ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩
      invFun := fun t => ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩
      left_inv := fun t => Subtype.ext (sub_sub_cancel _ _)
      right_inv := fun t => Subtype.ext (sub_sub_cancel _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hρ : ∀ t, (ρ t : ℝ) = 1 - θ t := fun _ => rfl
  have ho : IsOpenEmbedding fun q : F × ℝ => c (Θ (e.symm q.1, ρ q.2)) :=
    hcW.comp (Θ.isOpenEmbedding.comp (e.symm.isOpenEmbedding.prodMap ρ.isOpenEmbedding))
  refine ⟨?_, ?_, ?_, isCompact_iff_compactSpace.2 e.compactSpace, _, ho,
    fun x => ⟨?_, fun t => ?_⟩⟩
  · refine (isOpen_iff_mem_nhds.2 ?_).isClosed_compl
    rintro _ ⟨p, hp, rfl⟩
    have hp' : g p < 2 := lt_trans hp one_lt_two
    rw [← hc p (hD hp').1 (hD hp').2]
    exact image_mem_map ((isOpen_lt hg continuous_const).mem_nhds hp)
  · exact (hK.image_of_continuousOn (hcc.mono fun p hp =>
      (lt_of_le_of_lt hp one_lt_two : g p < 2))).isClosed
  · refine eq_univ_of_forall fun x => (em (x ∈ c '' {p | g p < 1})).symm.imp id ?_
    rintro ⟨p, hp, rfl⟩
    exact ⟨p, (le_of_lt (show g p < 1 from hp) : g p ≤ 1), rfl⟩
  · have h : (ρ 0 : ℝ) = 1 := by rw [hρ, hθ0, sub_zero]
    show c (b (ρ 0) (e.symm x)) = x
    rw [h, hb1]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · have h : g (Θ (e.symm x, ρ t)) = 1 - θ t := hS (e.symm x, ρ t)
    have h2 : g (Θ (e.symm x, ρ t)) < 2 := (Θ (e.symm x, ρ t)).2.2
    refine ⟨(hmem h2).trans ?_, (hmem' h2).trans ?_⟩
    · rw [h, ← (hθ t).1]
      constructor <;> intro h <;> linarith
    · rw [h, ← (hθ t).2]
      constructor <;> intro h <;> linarith

end FurtherTheory

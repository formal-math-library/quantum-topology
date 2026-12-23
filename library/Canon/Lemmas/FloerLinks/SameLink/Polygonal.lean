/-
Arcs made polygonal by homeomorphisms of the plane.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Canon.Lemmas.FloerLinks.SameLink.Polyline
import Canon.Lemmas.Jordan.ConvexCrosscut
import Mathlib.Analysis.Complex.Basic

/-!
# Arcs made polygonal

An arc in a polygonal graph is a simple polygonal arc with true bends: it runs straight between
the finitely many ends and crossings of the segments.  If a homeomorphism carries a polygonal
graph onto one, it is changed inside a trapezoid about a free segment with transversal ends on the
graph, so that the segment goes onto a simple polygonal arc.

## Main results

* `FloerLinks.SameLink.exists_reduced_polyline`: arcs in graphs are simple polygonal arcs.
* `FloerLinks.SameLink.exists_polygonal_image`: a free segment is made polygonal.
-/

open Set Filter Topology AffineMap GlFoam Jordan

namespace FloerLinks.SameLink

/-! ### Segments -/

/-- A nondegenerate segment has a coordinate along itself. -/
theorem exists_lineCoordinate {a b : ℝ × ℝ} (hab : a ≠ b) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ∀ r, φ (lineMap a b r) = r := by
  refine ⟨fun z => ((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) /
    ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2), by fun_prop, fun r => ?_⟩
  have hN : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    rcases ne_or_eq a.1 b.1 with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 h.symm)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (sub_ne_zero.2 fun h' => hab (Prod.ext h h'.symm)))
  rw [lineMap_apply_module, div_eq_iff hN.ne']
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- An injective curve inside a segment runs straight between its ends. -/
theorem image_eq_segment {γ : ℝ → ℝ × ℝ} {a b : ℝ × ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγ : ContinuousOn γ (Icc t₀ t₁)) (hinj : InjOn γ (Icc t₀ t₁))
    (hsub : γ '' Icc t₀ t₁ ⊆ segment ℝ a b) :
    γ '' Icc t₀ t₁ = segment ℝ (γ t₀) (γ t₁) := by
  have hne : γ t₀ ≠ γ t₁ := fun h =>
    ht.ne (hinj (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) h)
  have hline : ∀ u ∈ Icc t₀ t₁, ∃ r, lineMap a b r = γ u := fun u hu => by
    have := hsub (mem_image_of_mem γ hu)
    rw [segment_eq_image_lineMap] at this
    obtain ⟨r, -, hr⟩ := this
    exact ⟨r, hr⟩
  obtain ⟨r₀, hr₀⟩ := hline t₀ (left_mem_Icc.2 ht.le)
  obtain ⟨r₁, hr₁⟩ := hline t₁ (right_mem_Icc.2 ht.le)
  have hab : a ≠ b := fun h => hne (by rw [← hr₀, ← hr₁, h, lineMap_same_apply,
    lineMap_same_apply])
  obtain ⟨φ, hφ, hφl⟩ := exists_lineCoordinate hab
  refine (IsArc.eq_of_subset (isArc_segment hne) (IsArc.of_Icc ht hγ hinj) ?_).symm
  rw [segment_eq_image_lineMap]
  rintro _ ⟨s, hs, rfl⟩
  have hmem : lineMap r₀ r₁ s ∈ uIcc (φ (γ t₀)) (φ (γ t₁)) := by
    rw [← hr₀, ← hr₁, hφl, hφl, ← segment_eq_uIcc, segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs
  obtain ⟨u, hu, hφu⟩ := intermediate_value_uIcc (f := φ ∘ γ) (a := t₀) (b := t₁)
    (by rw [uIcc_of_le ht.le]; exact hφ.comp_continuousOn hγ) hmem
  rw [uIcc_of_le ht.le] at hu
  obtain ⟨r, hr⟩ := hline u hu
  refine ⟨u, hu, ?_⟩
  have hr' : r = lineMap r₀ r₁ s := by rw [← hφu, Function.comp_apply, ← hr, hφl]
  rw [← hr, hr', apply_lineMap, hr₀, hr₁]

/-- Segments with two common points lie on one line, so near an inner point of both the one lies
in the other. -/
theorem eventually_mem_segment {a b c d x : ℝ × ℝ} (hxab : x ∈ segment ℝ a b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hxcd : x ∈ segment ℝ c d)
    (hns : ¬(segment ℝ a b ∩ segment ℝ c d).Subsingleton) :
    ∀ᶠ z in 𝓝 x, z ∈ segment ℝ c d → z ∈ segment ℝ a b := by
  rw [Set.not_subsingleton_iff] at hns
  obtain ⟨y₀, ⟨hy₀, hy₀'⟩, y₁, ⟨hy₁, hy₁'⟩, hne⟩ := hns
  rw [segment_eq_image_lineMap] at hy₀ hy₀' hy₁ hy₁' hxab
  obtain ⟨s₀, -, hs₀⟩ := hy₀
  obtain ⟨s₁, -, hs₁⟩ := hy₁
  obtain ⟨r₀, -, hr₀⟩ := hy₀'
  obtain ⟨r₁, -, hr₁⟩ := hy₁'
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hxab
  have hab : a ≠ b := fun h => hne (by rw [← hs₀, ← hs₁, h, lineMap_same_apply,
    lineMap_same_apply])
  have hrne : r₀ ≠ r₁ := fun h => hne (by rw [← hr₀, ← hr₁, h])
  have hs0' : 0 < s := hs0.lt_of_ne fun h => hxa (by rw [← h, lineMap_apply_zero])
  have hs1' : s < 1 := hs1.lt_of_ne fun h => hxb (by rw [h, lineMap_apply_one])
  obtain ⟨φ, hφ, hφl⟩ := exists_lineCoordinate hab
  have hev : ∀ᶠ z in 𝓝 (lineMap a b s), φ z ∈ Ioo (0 : ℝ) 1 :=
    hφ.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hφl]; exact ⟨hs0', hs1'⟩))
  filter_upwards [hev] with z hz hzcd
  rw [segment_eq_image_lineMap] at hzcd ⊢
  obtain ⟨r, -, rfl⟩ := hzcd
  -- the line through `c` and `d` is the one through `a` and `b`
  set k := (r - r₀) / (r₁ - r₀)
  have hk : lineMap r₀ r₁ k = r := by
    rw [lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.2 hrne.symm), sub_add_cancel]
  have he : lineMap c d r = lineMap a b (lineMap s₀ s₁ k) := by
    rw [← hk, apply_lineMap, apply_lineMap, hr₀, hr₁, hs₀, hs₁]
  rw [he, hφl] at hz
  exact ⟨_, Ioo_subset_Icc_self hz, he.symm⟩

/-! ### Arcs in graphs -/

/-- The parameters cut the arc into straight edges. -/
def IsEdgeChain (γ : ℝ → ℝ × ℝ) (t : ℕ → ℝ) (n : ℕ) : Prop :=
  t 0 = 0 ∧ t n = 1 ∧ ∀ i < n, t i < t (i + 1) ∧
    γ '' Icc (t i) (t (i + 1)) = segment ℝ (γ (t i)) (γ (t (i + 1)))

/-- The parameters of a chain increase. -/
theorem IsEdgeChain.le {γ : ℝ → ℝ × ℝ} {t : ℕ → ℝ} {n : ℕ} (h : IsEdgeChain γ t n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.le_succ_iff.1 hij with hij' | rfl
    · exact (ih hij' (Nat.le_of_succ_le hj)).trans (h.2.2 j hj).1.le
    · exact le_rfl

/-- The parameters of a chain lie in the unit interval. -/
theorem IsEdgeChain.mem {γ : ℝ → ℝ × ℝ} {t : ℕ → ℝ} {n : ℕ} (h : IsEdgeChain γ t n) {i : ℕ}
    (hi : i ≤ n) : t i ∈ Icc (0 : ℝ) 1 :=
  ⟨h.1 ▸ h.le (Nat.zero_le i) hi, h.2.1 ▸ h.le hi le_rfl⟩

/-- An injective curve in a polygonal graph has a chain of straight edges. -/
theorem exists_edgeChain {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hinj : InjOn γ (Icc 0 1)) {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X)
    (hsub : γ '' Icc 0 1 ⊆ X) : ∃ t n, IsEdgeChain γ t n := by
  classical
  obtain ⟨S, rfl⟩ := hX
  let seg : (ℝ × ℝ) × (ℝ × ℝ) → Set (ℝ × ℝ) := fun σ => segment ℝ σ.1 σ.2
  let P : Set (ℝ × ℝ) := (⋃ σ ∈ S, {σ.1, σ.2}) ∪
    ⋃ σ ∈ S, ⋃ τ ∈ S, {x ∈ seg σ ∩ seg τ | (seg σ ∩ seg τ).Subsingleton}
  have hP : P.Finite := by
    refine (S.finite_toSet.biUnion fun σ _ => Set.toFinite _).union
      (S.finite_toSet.biUnion fun σ _ => S.finite_toSet.biUnion fun τ _ => ?_)
    exact Subsingleton.finite fun x hx y hy => hx.2 hx.1 hy.1
  -- off `P` every segment through a point holds the graph near it
  have hloc : ∀ σ ∈ S, ∀ x ∈ seg σ, x ∉ P →
      ∀ᶠ z in 𝓝 x, z ∈ (⋃ τ ∈ S, seg τ) → z ∈ seg σ := by
    intro σ hσ x hx hxP
    have h : ∀ᶠ z in 𝓝 x, ∀ τ ∈ S, z ∈ seg τ → z ∈ seg σ := by
      refine S.eventually_all.2 fun τ hτ => ?_
      by_cases hxτ : x ∈ seg τ
      · exact eventually_mem_segment hx
          (fun h => hxP (Or.inl (mem_biUnion hσ (by simp [h]))))
          (fun h => hxP (Or.inl (mem_biUnion hσ (by simp [h])))) hxτ
          fun hs => hxP (Or.inr (mem_biUnion hσ (mem_biUnion hτ ⟨⟨hx, hxτ⟩, hs⟩)))
      · have hcl : IsClosed (seg τ) := by
          simp only [seg, ← convexHull_pair]
          exact (Set.toFinite _).isCompact_convexHull ℝ |>.isClosed
        exact (hcl.isOpen_compl.eventually_mem hxτ).mono fun z hz hz' => absurd hz' hz
    filter_upwards [h] with z hz hzX
    obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hzX
    exact hz τ hτ hzτ
  -- a gap between the parameters of `P` runs in one segment
  have hgap : ∀ a b : ℝ, a < b → Icc a b ⊆ Icc 0 1 → (∀ r ∈ Ioo a b, γ r ∉ P) →
      γ '' Icc a b = segment ℝ (γ a) (γ b) := by
    intro a b hab hsub' hfree
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    obtain ⟨σ, hσ, hmσ⟩ := mem_iUnion₂.1
      (hsub (mem_image_of_mem γ (hsub' (Ioo_subset_Icc_self hm))))
    have hcl : IsClosed (seg σ) := by
      simp only [seg, ← convexHull_pair]
      exact (Set.toFinite _).isCompact_convexHull ℝ |>.isClosed
    have hC : IsPreconnected (γ '' Ioo a b) := isPreconnected_Ioo.image γ
      (hγ.mono (Ioo_subset_Icc_self.trans hsub'))
    have hin : γ '' Ioo a b ⊆ seg σ := by
      intro y hy
      by_contra hyσ
      obtain ⟨z, hzC, hzU, hzV⟩ := hC
        {z | ∀ᶠ w in 𝓝 z, w ∈ (⋃ τ ∈ S, seg τ) → w ∈ seg σ} (seg σ)ᶜ
        (isOpen_setOfPred_eventually_nhds) hcl.isOpen_compl
        (fun z hz => (em (z ∈ seg σ)).imp (fun hzσ => hloc σ hσ z hzσ (by
          obtain ⟨r, hr, rfl⟩ := hz
          exact hfree r hr)) id)
        ⟨_, mem_image_of_mem γ hm, hloc σ hσ _ hmσ (hfree _ hm)⟩ ⟨y, hy, hyσ⟩
      refine hzV (hzU.self_of_nhds ?_)
      obtain ⟨r, hr, rfl⟩ := hzC
      exact hsub (mem_image_of_mem γ (hsub' (Ioo_subset_Icc_self hr)))
    refine image_eq_segment hab (hγ.mono hsub') (hinj.mono hsub') (a := σ.1) (b := σ.2) ?_
    rw [← closure_Ioo hab.ne]
    refine ((hγ.mono hsub').mono (closure_Ioo hab.ne).le).image_closure.trans ?_
    exact closure_minimal hin hcl
  have hT : (({0, 1} : Set ℝ) ∪ (Icc 0 1 ∩ γ ⁻¹' P)).Finite :=
    (Set.toFinite _).union (Set.Finite.of_finite_image
      (hP.subset (by rintro _ ⟨r, hr, rfl⟩; exact hr.2)) (hinj.mono inter_subset_left))
  set T := hT.toFinset
  have hmemT : ∀ r, r ∈ T ↔ r ∈ ({0, 1} : Set ℝ) ∪ (Icc 0 1 ∩ γ ⁻¹' P) := fun r => by simp [T]
  have hTI : ∀ r ∈ T, r ∈ Icc (0 : ℝ) 1 := fun r hr => by
    rcases (hmemT r).1 hr with (rfl | rfl) | h
    · simp
    · simp
    · exact h.1
  have hne : T.Nonempty := ⟨0, (hmemT 0).2 (by simp)⟩
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, (Nat.succ_pred hne.card_pos.ne').symm⟩
  let f : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hn
  let t : ℕ → ℝ := fun i => f ⟨min i n, by omega⟩
  have hrange : ∀ r ∈ T, ∃ i, i ≤ n ∧ t i = r := fun r hr => by
    obtain ⟨i, hi⟩ : r ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hr
    exact ⟨i, Nat.le_of_lt_succ i.2, by
      rw [← hi]; exact congrArg f (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2)))⟩
  have htT : ∀ i, t i ∈ T := fun i => Finset.orderEmbOfFin_mem T hn _
  have hmono : ∀ i j, i ≤ j → t i ≤ t j := fun i j h => f.monotone (by
    show min i n ≤ min j n
    omega)
  have h0 : t 0 = 0 := by
    obtain ⟨i, -, hi⟩ := hrange 0 ((hmemT 0).2 (by simp))
    exact le_antisymm (hi ▸ hmono 0 i (Nat.zero_le i)) (hTI _ (htT 0)).1
  have h1 : t n = 1 := by
    obtain ⟨i, hi', hi⟩ := hrange 1 ((hmemT 1).2 (by simp))
    exact le_antisymm (hTI _ (htT n)).2 (hi ▸ hmono i n hi')
  refine ⟨t, n, h0, h1, fun i hi => ?_⟩
  have hlt : t i < t (i + 1) := f.strictMono (by
    show min i n < min (i + 1) n
    omega)
  refine ⟨hlt, hgap _ _ hlt (Icc_subset_Icc (hTI _ (htT i)).1 (hTI _ (htT (i + 1))).2)
    fun r hr hrP => ?_⟩
  obtain ⟨j, -, rfl⟩ := hrange r ((hmemT r).2 (Or.inr ⟨⟨(hTI _ (htT i)).1.trans hr.1.le,
    hr.2.le.trans (hTI _ (htT (i + 1))).2⟩, hrP⟩))
  rcases le_or_gt j i with h | h
  · exact (hmono j i h).not_gt hr.1
  · exact (hmono (i + 1) j h).not_gt hr.2

/-- An injective curve in a polygonal graph runs along a simple polygonal arc whose inner
vertices are true bends. -/
theorem exists_reduced_polyline {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X) {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ X) :
    ∃ v n, IsSimplePolyline v n ∧ v 0 = γ 0 ∧ v n = γ 1 ∧ polyline v n = γ '' Icc 0 1 ∧
      ∀ i, i + 2 ≤ n → det2 (v (i + 1) - v i) (v (i + 2) - v (i + 1)) ≠ 0 := by
  classical
  have hAX : γ '' Icc 0 1 ⊆ X := image_subset_iff.2 hmaps
  have hex : ∃ n t, IsEdgeChain γ t n := by
    obtain ⟨t, n, h⟩ := exists_edgeChain hγ hinj hX hAX
    exact ⟨n, t, h⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h => by
    have h' := ht.2.1
    rw [h, ht.1] at h'
    exact zero_ne_one h'
  have hsub : ∀ i < n, Icc (t i) (t (i + 1)) ⊆ Icc (0 : ℝ) 1 := fun i hi =>
    Icc_subset_Icc (ht.mem hi.le).1 (ht.mem hi).2
  refine ⟨fun i => γ (t i), n, ⟨fun i hi h => ?_, ?_⟩, congrArg γ ht.1, congrArg γ ht.2.1, ?_,
    fun i hi hdet => ?_⟩
  · exact (ht.2.2 i hi).1.ne (hinj (ht.mem hi.le) (ht.mem hi) h)
  · intro i j hij hj x hx
    simp only [← (ht.2.2 i (hij.trans hj)).2, ← (ht.2.2 j hj).2] at hx
    obtain ⟨⟨a, ha, rfl⟩, b, hb, hab⟩ := hx
    obtain rfl := hinj (hsub j hj hb) (hsub i (hij.trans hj) ha) hab
    have hle := ht.le hij hj.le
    have h := (ha.2.trans hle).antisymm hb.1
    refine ⟨by_contra fun hne => ?_, congrArg γ h⟩
    exact absurd ((hb.1.trans ha.2).trans_lt (ht.2.2 (i + 1) (by omega)).1)
      (not_lt.2 (ht.le (show i + 1 + 1 ≤ j by omega) hj.le))
  · refine subset_antisymm (iUnion₂_subset fun i hi => ?_) ?_
    · rw [← (ht.2.2 i hi).2]
      exact image_mono (hsub i hi)
    · rintro _ ⟨r, hr, rfl⟩
      have hcover : ∀ j ≤ n, r ≤ t j → 0 < j →
          ∃ i < j, r ∈ Icc (t i) (t (i + 1)) := by
        intro j
        induction j with
        | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
        | succ j ih =>
          intro hj hrj _
          by_cases h : t j ≤ r
          · exact ⟨j, j.lt_succ_self, h, hrj⟩
          · rcases j.eq_zero_or_pos with rfl | hj0
            · rw [ht.1] at h
              exact absurd hr.1 h
            · obtain ⟨i, hij, hi⟩ := ih (Nat.le_of_succ_le hj) (not_le.1 h).le hj0
              exact ⟨i, hij.trans j.lt_succ_self, hi⟩
      obtain ⟨i, hi, hir⟩ := hcover n le_rfl (ht.2.1.symm ▸ hr.2) hpos
      refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
      rw [← (ht.2.2 i hi).2]
      exact mem_image_of_mem γ hir
  · -- two edges on one line would be one edge
    obtain ⟨hlt₀, he₀⟩ := ht.2.2 i (by omega)
    obtain ⟨hlt₁, he₁⟩ := ht.2.2 (i + 1) (by omega)
    set a := γ (t i)
    set b := γ (t (i + 1))
    set c := γ (t (i + 2))
    have hab : a ≠ b := fun h =>
      hlt₀.ne (hinj (ht.mem (by omega)) (ht.mem (by omega)) h)
    obtain ⟨k, hk⟩ : ∃ k : ℝ, c - b = k • (b - a) := by
      by_cases h1 : (b - a).1 = 0
      · have h2 : (b - a).2 ≠ 0 := fun h2 =>
          hab (sub_eq_zero.1 (Prod.ext h1 h2)).symm
        refine ⟨(c - b).2 / (b - a).2, Prod.ext ?_ ?_⟩
        · replace hdet : det2 (b - a) (c - b) = 0 := hdet
          simp only [det2, h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, h2, false_or]
            at hdet
          rw [Prod.smul_fst, h1, smul_zero, hdet]
        · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ h2]
      · refine ⟨(c - b).1 / (b - a).1, Prod.ext ?_ ?_⟩
        · rw [Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ h1]
        · rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]
          replace hdet : det2 (b - a) (c - b) = 0 := hdet
          simp only [det2, sub_eq_zero] at hdet
          linarith
    have hc : c = b + k • (b - a) := by rw [← hk, add_sub_cancel]
    have hk0 : 0 < k := by
      by_contra hk0
      rw [not_lt] at hk0
      rcases hk0.eq_or_lt with rfl | hkneg
      · rw [zero_smul, sub_eq_zero] at hk
        exact hlt₁.ne (hinj (ht.mem (by omega)) (ht.mem (by omega)) hk.symm)
      set η := min 1 (-k)
      have hη : 0 < η := lt_min one_pos (neg_pos.2 hkneg)
      have hz₀ : b - η • (b - a) ∈ segment ℝ a b := by
        rw [segment_eq_image_lineMap]
        refine ⟨1 - η, ⟨sub_nonneg.2 (min_le_left _ _), by linarith⟩, ?_⟩
        rw [lineMap_apply_module', sub_smul, one_smul]
        abel
      have hz₁ : b - η • (b - a) ∈ segment ℝ b c := by
        rw [segment_eq_image_lineMap]
        refine ⟨-η / k, ⟨div_nonneg_of_nonpos (neg_nonpos.2 hη.le) hkneg.le, ?_⟩, ?_⟩
        · rw [div_le_one_of_neg hkneg]
          linarith [min_le_right 1 (-k)]
        · rw [lineMap_apply_module', hk, smul_smul, div_mul_cancel₀ _ hkneg.ne, neg_smul]
          abel
      rw [← he₀] at hz₀
      rw [← he₁] at hz₁
      obtain ⟨r₀, hr₀, hz₀⟩ := hz₀
      obtain ⟨r₁, hr₁, hz₁⟩ := hz₁
      obtain rfl := hinj (hsub i (by omega) hr₀) (hsub (i + 1) (by omega) hr₁)
        (hz₀.trans hz₁.symm)
      rw [le_antisymm hr₀.2 hr₁.1] at hz₀
      exact smul_ne_zero hη.ne' (sub_ne_zero.2 hab.symm) (sub_eq_self.1 hz₀.symm)
    have hb : b ∈ segment ℝ a c := by
      rw [segment_eq_image_lineMap]
      refine ⟨1 / (1 + k), ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [lineMap_apply_module', show c - a = (1 + k) • (b - a) by rw [hc]; module, smul_smul,
        div_mul_cancel₀ _ (by linarith), one_smul, sub_add_cancel]
    have hmerge : γ '' Icc (t i) (t (i + 2)) = segment ℝ a c := by
      refine image_eq_segment (hlt₀.trans hlt₁) (hγ.mono (Icc_subset_Icc (ht.mem (by omega)).1
        (ht.mem (by omega)).2)) (hinj.mono (Icc_subset_Icc (ht.mem (by omega)).1
        (ht.mem (by omega)).2)) (a := a) (b := c) ?_
      rw [← Icc_union_Icc_eq_Icc hlt₀.le hlt₁.le, image_union, he₀, he₁]
      exact union_subset
        ((convex_segment a c).segment_subset (left_mem_segment ℝ a c) hb)
        ((convex_segment a c).segment_subset hb (right_mem_segment ℝ a c))
    refine Nat.find_min hex (show n - 1 < n by omega)
      ⟨fun j => if j ≤ i then t j else t (j + 1), ?_, ?_, fun j hj => ?_⟩
    · simp [ht.1]
    · simp only
      rw [if_neg (by omega), show n - 1 + 1 = n by omega, ht.2.1]
    · simp only
      rcases lt_trichotomy j i with hji | rfl | hji
      · rw [if_pos hji.le, if_pos (by omega : j + 1 ≤ i)]
        exact ht.2.2 j (by omega)
      · rw [if_pos le_rfl, if_neg (by omega)]
        exact ⟨hlt₀.trans hlt₁, hmerge⟩
      · rw [if_neg (by omega), if_neg (by omega)]
        exact ht.2.2 (j + 1) (by omega)

/-! ### A free segment made polygonal -/

/-- At the end `p` of the segment to `q` the graph contains the line along `u`, transversal to
the segment, and nothing beside it on the side of `q`. -/
def Docks (Y : Set (ℝ × ℝ)) (p q u : ℝ × ℝ) : Prop :=
  det2 u (q - p) ≠ 0 ∧ ∀ᶠ x in 𝓝 p,
    (x ∈ Y → det2 u (x - p) * det2 u (q - p) ≤ 0) ∧ (det2 u (x - p) = 0 → x ∈ Y)

/-- A docked end has the straight germ along `u` in the graph. -/
theorem Docks.eventually_mem {Y : Set (ℝ × ℝ)} {p q u : ℝ × ℝ} (h : Docks Y p q u) :
    ∀ᶠ r : ℝ in 𝓝 0, p + r • u ∈ Y := by
  filter_upwards [(Continuous.tendsto' (by fun_prop : Continuous fun r : ℝ => p + r • u) 0 p
    (by simp)).eventually h.2] with r hr
  refine hr.2 ?_
  simp only [add_sub_cancel_left, det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Two crosscuts of a compact convex set of the plane are exchanged by a homeomorphism that
moves no point off the interior. -/
theorem exists_homeomorph_crosscut_prod {K L L' : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hK : Convex ℝ K)
    (hKc : IsCompact K) (hL : IsArc L p q) (hL' : IsArc L' p q) (hp : p ∈ frontier K)
    (hq : q ∈ frontier K) (hLK : L ⊆ interior K ∪ {p, q}) (hL'K : L' ⊆ interior K ∪ {p, q}) :
    ∃ Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ z, z ∉ interior K → Φ z = z) ∧ Φ '' L = L' := by
  set e := Complex.equivRealProdCLM.symm with he
  set eh := e.toHomeomorph with heh
  have hint : interior (eh '' K) = eh '' interior K := (eh.image_interior K).symm
  have hfr : frontier (eh '' K) = eh '' frontier K := (eh.image_frontier K).symm
  have hsub : ∀ {M : Set (ℝ × ℝ)}, M ⊆ interior K ∪ {p, q} →
      eh '' M ⊆ interior (eh '' K) ∪ {eh p, eh q} := fun hM => by
    rw [hint, ← image_pair, ← image_union]
    exact image_mono hM
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_homeomorph_crosscut_of_convex (A := eh '' K)
    (hK.linear_image (e.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℂ)) (hKc.image eh.continuous)
    (hL.image eh.continuous.continuousOn eh.injective.injOn)
    (hL'.image eh.continuous.continuousOn eh.injective.injOn)
    (hfr ▸ mem_image_of_mem eh hp) (hfr ▸ mem_image_of_mem eh hq) (hsub hLK) (hsub hL'K)
  refine ⟨eh.trans (Φ.trans eh.symm), fun z hz => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hΦ _ fun h => hz ?_,
      Homeomorph.symm_apply_apply]
    rwa [hint, eh.injective.mem_set_image] at h
  · calc eh.trans (Φ.trans eh.symm) '' L = eh.symm '' (Φ '' (eh '' L)) := by
          simp only [image_image, Homeomorph.trans_apply]
          rfl
      _ = L' := by rw [hΦL, image_image]; simp

/-- Open connected sets of the plane are connected by polygonal arcs. -/
theorem exists_polygonal_arc {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hc : IsPreconnected W)
    {x y : ℝ × ℝ} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ A X, IsArc A x y ∧ A ⊆ W ∧ IsSegmentUnion X ∧ A ⊆ X := by
  refine (hc.induction₂' (fun x y => x = y ∨
    ∃ A X, IsArc A x y ∧ A ⊆ W ∧ IsSegmentUnion X ∧ A ⊆ X) ?_ ?_ hx hy).resolve_left hxy
  · intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with y hy
    by_cases hxy : x = y
    · exact ⟨Or.inl hxy, Or.inl hxy.symm⟩
    · have hseg : segment ℝ x y ⊆ W :=
        ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hball
      have hu : IsSegmentUnion (segment ℝ x y) := ⟨{(x, y)}, by simp⟩
      exact ⟨Or.inr ⟨_, _, isArc_segment hxy, hseg, hu, subset_rfl⟩,
        Or.inr ⟨_, _, (isArc_segment hxy).symm, hseg, hu, subset_rfl⟩⟩
  · intro x y z _ _ _ hxy hyz
    rcases hxy with rfl | ⟨A, X, hA, hAW, hX, hAX⟩
    · exact hyz
    rcases hyz with rfl | ⟨B, Y, hB, hBW, hY, hBY⟩
    · exact Or.inr ⟨A, X, hA, hAW, hX, hAX⟩
    by_cases hxz : x = z
    · exact Or.inl hxz
    obtain ⟨C, hC, hCarc⟩ := hA.exists_subset_union hB hxz
    exact Or.inr ⟨C, X ∪ Y, hCarc, hC.trans (union_subset hAW hBW), hX.union hY,
      hC.trans (union_subset_union hAX hBY)⟩

/-- Near each of its points a polygonal graph is closed under moving away from the point. -/
theorem IsSegmentUnion.eventually_lineMap_mem {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X)
    (o : ℝ × ℝ) :
    ∃ r > 0, ∀ x ∈ Metric.ball o r, ∀ s ∈ Ioc (0 : ℝ) 1, lineMap o x s ∈ X → x ∈ X := by
  obtain ⟨S, rfl⟩ := hX
  -- every segment avoids a ball about `o`, or its ends other than `o` do
  let F : Set (ℝ × ℝ) := ((⋃ σ ∈ S, {σ.1, σ.2}) \ {o}) ∪
    ⋃ σ ∈ {σ : (ℝ × ℝ) × (ℝ × ℝ) | σ ∈ S ∧ o ∉ segment ℝ σ.1 σ.2}, segment ℝ σ.1 σ.2
  have hF : IsClosed F := by
    refine ((S.finite_toSet.biUnion fun σ _ => Set.toFinite _).sdiff.isClosed).union ?_
    refine (S.finite_toSet.subset fun σ hσ => hσ.1).isClosed_biUnion fun σ _ => ?_
    rw [← convexHull_pair]
    exact (Set.toFinite _).isCompact_convexHull ℝ |>.isClosed
  have hoF : o ∉ F := by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨σ, hσ, ho⟩ := mem_iUnion₂.1 h
      exact hσ.2 ho
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl o hoF
  refine ⟨r, hr, fun x hx s ⟨hs0, hs1⟩ hmem => ?_⟩
  obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 hmem
  have hy : lineMap o x s ∈ Metric.ball o r :=
    (convex_ball o r).segment_subset (Metric.mem_ball_self hr) hx
      (segment_eq_image_lineMap ℝ o x ▸ mem_image_of_mem _ ⟨hs0.le, hs1⟩)
  have ho : o ∈ segment ℝ σ.1 σ.2 := by
    by_contra ho
    have hmemF : σ ∈ {σ : (ℝ × ℝ) × (ℝ × ℝ) | σ ∈ S ∧ o ∉ segment ℝ σ.1 σ.2} := ⟨hσ, ho⟩
    exact hball hy (Or.inr (mem_biUnion hmemF hyσ))
  refine mem_iUnion₂.2 ⟨σ, hσ, ?_⟩
  have hfar : ∀ e ∈ ({σ.1, σ.2} : Set (ℝ × ℝ)), e ≠ o → r ≤ dist e o := fun e he hne =>
    not_lt.1 fun h => hball h (Or.inl ⟨mem_biUnion hσ he, hne⟩)
  rw [segment_eq_image_lineMap] at ho hyσ ⊢
  obtain ⟨s₀, ⟨h₀, h₀'⟩, hs₀⟩ := ho
  obtain ⟨s₁, ⟨h₁, h₁'⟩, hs₁⟩ := hyσ
  by_cases hab : σ.1 = σ.2
  · refine ⟨0, by simp, ?_⟩
    rw [hab, lineMap_same_apply] at hs₀ hs₁
    have hox : o = lineMap o x s := hs₀.symm.trans hs₁
    rw [lineMap_apply_module', right_eq_add, smul_eq_zero, sub_eq_zero] at hox
    rw [lineMap_apply_zero, hab, hs₀, hox.resolve_left hs0.ne']
  set s₂ := s₀ + (s₁ - s₀) / s
  have hx' : lineMap σ.1 σ.2 s₂ = x := by
    have h : s₁ = lineMap s₀ s₂ s := by
      simp only [s₂, lineMap_apply_ring']
      field_simp
      ring
    rw [h, apply_lineMap, hs₀, lineMap_apply_module', lineMap_apply_module'] at hs₁
    exact sub_left_injective (smul_right_injective _ hs0.ne' (add_right_cancel hs₁))
  refine ⟨s₂, ?_, hx'⟩
  rw [Metric.mem_ball, ← hx', ← hs₀, dist_lineMap_lineMap, Real.dist_eq] at hx
  have hd : 0 < dist σ.1 σ.2 := dist_pos.2 hab
  constructor
  · rcases h₀.eq_or_lt with rfl | h₀pos
    · simp only [s₂, zero_add, sub_zero]
      positivity
    · have h := hfar σ.1 (by simp) fun h => h₀pos.ne'
        ((lineMap_eq_left_iff.1 (hs₀.trans h.symm)).resolve_left hab)
      rw [← hs₀, dist_left_lineMap, Real.norm_of_nonneg h₀] at h
      nlinarith [neg_abs_le (s₂ - s₀)]
  · rcases h₀'.eq_or_lt with rfl | h₀lt
    · linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h₁') hs0.le]
    · have h := hfar σ.2 (by simp) fun h => h₀lt.ne
        ((lineMap_eq_right_iff.1 (hs₀.trans h.symm)).resolve_left hab)
      rw [← hs₀, dist_right_lineMap, Real.norm_of_nonneg (by linarith)] at h
      nlinarith [le_abs_self (s₂ - s₀)]

/-- Near a point of the frontier of an open set that the image of a graph covers, the image of a
point of the set is joined straight to the image of the point within the image of the set. -/
theorem exists_lineMap_mem_image {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {Y O Q : Set (ℝ × ℝ)}
    (hgY : IsSegmentUnion (g '' Y)) (hO : IsOpen O) (hQ : IsClosed Q) (hOQ : O ⊆ Q)
    (hOY : Disjoint O Y) {o : ℝ × ℝ}
    (hfr : ∀ᶠ z in 𝓝 o, z ∈ Q → z ∉ O → z ∈ Y) :
    ∀ᶠ y in 𝓝 o, y ∈ O → ∀ s ∈ Ioc (0 : ℝ) 1, lineMap (g o) (g y) s ∈ g '' O := by
  obtain ⟨r, hr, hstar⟩ := hgY.eventually_lineMap_mem (g o)
  have hfr' : ∀ᶠ z in 𝓝 (g o), g.symm z ∈ Q → g.symm z ∉ O → g.symm z ∈ Y :=
    (g.symm.continuous.tendsto' _ _ (g.symm_apply_apply o)).eventually hfr
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.1 hfr'
  have hev : ∀ᶠ y in 𝓝 o, g y ∈ Metric.ball (g o) (min r r') :=
    g.continuous.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (lt_min hr hr'))
  filter_upwards [hev] with y hy hyO
  set C := (fun s => lineMap (g o) (g y) s) '' Ioc (0 : ℝ) 1 with hC'
  have hC : IsPreconnected C :=
    isPreconnected_Ioc.image _ lineMap_continuous.continuousOn
  have hnotY : ∀ z ∈ C, g.symm z ∉ Y := by
    rintro _ ⟨s, hs, rfl⟩ h
    have h' := hstar (g y) (Metric.ball_subset_ball (min_le_left _ _) hy) s hs
      ⟨_, h, g.apply_symm_apply _⟩
    exact hOY.notMem_of_mem_left hyO (g.injective.mem_set_image.1 h')
  have hcover : C ⊆ g '' O ∪ (g '' Q)ᶜ := by
    intro z hz
    by_cases hzQ : g.symm z ∈ Q
    · by_cases hzO : g.symm z ∈ O
      · exact Or.inl ⟨_, hzO, g.apply_symm_apply z⟩
      · refine absurd (hball z ?_ hzQ hzO) (hnotY z hz)
        obtain ⟨s, hs, rfl⟩ := hz
        exact Metric.ball_subset_ball (min_le_right _ _) ((convex_ball _ _).segment_subset
          (Metric.mem_ball_self (lt_min hr hr')) hy
          (segment_eq_image_lineMap ℝ (g o) (g y) ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2⟩))
    · exact Or.inr fun ⟨w, hw, hwz⟩ => hzQ (by rwa [← hwz, g.symm_apply_apply])
  intro s hs
  by_contra hnot
  obtain ⟨z, -, hz, hz'⟩ := hC _ _ (g.isOpenMap _ hO) (g.isClosedMap _ hQ).isOpen_compl hcover
    ⟨g y, ⟨1, ⟨one_pos, le_rfl⟩, lineMap_apply_one _ _⟩, mem_image_of_mem g hyO⟩
    ⟨_, mem_image_of_mem _ hs, (hcover (mem_image_of_mem _ hs)).resolve_left hnot⟩
  exact hz' (image_mono hOQ hz)

/-- A homeomorphism that carries the graph `Y` onto a polygonal graph is changed off `Y` and
inside a given neighbourhood of the segment `p q`, whose inner points are off `Y` and whose ends
dock at straight pieces of `Y`, so as to carry the segment onto a simple polygonal arc with true
bends. -/
theorem exists_polygonal_image (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) {Y : Set (ℝ × ℝ)}
    (hY : IsSegmentUnion Y) (hgY : IsSegmentUnion (g '' Y)) {p q u w : ℝ × ℝ} (hpq : p ≠ q)
    (hp : p ∈ Y) (hq : q ∈ Y) (hoff : Disjoint (openSegment ℝ p q) Y) (hdp : Docks Y p q u)
    (hdq : Docks Y q p w) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsegU : segment ℝ p q ⊆ U) :
    ∃ (g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (v : ℕ → ℝ × ℝ) (n : ℕ),
      EqOn g' g Y ∧ EqOn g' g Uᶜ ∧ IsSimplePolyline v n ∧ v 0 = g p ∧ v n = g q ∧
      g' '' segment ℝ p q = polyline v n ∧
      ∀ i, i + 2 ≤ n → det2 (v (i + 1) - v i) (v (i + 2) - v (i + 1)) ≠ 0 := by
  have hu := hdp.1
  have hw : det2 w (q - p) ≠ 0 := fun h => hdq.1 (by
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at h ⊢
    linarith)
  have hpu := hdp.eventually_mem
  have hqw := hdq.eventually_mem
  have hps : ∀ᶠ x in 𝓝 p, x ∈ Y → det2 u (x - p) * det2 u (q - p) ≤ 0 :=
    hdp.2.mono fun x hx => hx.1
  have hqs : ∀ᶠ x in 𝓝 q, x ∈ Y → det2 w (x - q) * det2 w (p - q) ≤ 0 :=
    hdq.2.mono fun x hx => hx.1
  set d := q - p with hd
  set D := det2 d u with hD
  have hD0 : D ≠ 0 := by
    intro h
    refine hu ?_
    simp only [hD, det2] at h
    simp only [det2]
    linarith
  have he0 : det2 d w ≠ 0 := by
    intro h
    refine hw ?_
    simp only [det2] at h ⊢
    linarith
  set b := det2 w u / det2 d w with hb
  -- the coordinates along the segment and along `u`
  let S : ℝ × ℝ → ℝ := fun x => det2 (x - p) u / D
  let T : ℝ × ℝ → ℝ := fun x => det2 d (x - p) / D
  have hSc : Continuous S := by simp only [S, det2]; fun_prop
  have hTc : Continuous T := by simp only [T, det2]; fun_prop
  have hexp : ∀ x, x = p + S x • d + T x • u := fun x => by
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, S, T,
        div_mul_eq_mul_div, add_assoc, ← add_div]
      rw [← sub_eq_iff_eq_add', eq_div_iff hD0, hD]
      simp only [det2, Prod.fst_sub, Prod.snd_sub]
      ring
  have hST : ∀ σ τ : ℝ, S (p + σ • d + τ • u) = σ ∧ T (p + σ • d + τ • u) = τ := fun σ τ => by
    have h1 : det2 (σ • d + τ • u) u = σ * D := by
      simp only [hD, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h2 : det2 d (σ • d + τ • u) = τ * D := by
      simp only [hD, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp only [S, T, add_assoc, add_sub_cancel_left, h1, h2]
    exact ⟨mul_div_cancel_right₀ σ hD0, mul_div_cancel_right₀ τ hD0⟩
  -- the line of `Y` at `q`
  have hwq : ∀ τ : ℝ, p + (1 + b * τ) • d + τ • u = q + (τ * (D / det2 d w)) • w := fun τ => by
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb]
      field_simp
      simp only [hD, hd, det2, Prod.fst_sub, Prod.snd_sub]
      ring
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z => p + (z.1 * (1 + b * z.2)) • d + z.2 • u
  have hΦc : Continuous Φ := by simp only [Φ]; fun_prop
  have hΦ0 : ∀ τ, Φ (τ, 0) = lineMap p q τ := fun τ => by
    simp [Φ, lineMap_apply_module', hd, add_comm]
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + b * t :=
    (Continuous.tendsto' (by fun_prop) (0 : ℝ) (1 : ℝ) (by simp)).eventually
      (lt_mem_nhds zero_lt_one)
  -- a thin trapezoid meets `Y` in the sides at `p` and `q` alone
  have hkey : ∀ᶠ t : ℝ in 𝓝 0, ∀ τ ∈ Icc (0 : ℝ) 1,
      Φ (τ, t) ∈ U ∧ (Φ (τ, t) ∈ Y → τ = 0 ∨ τ = 1) := by
    refine (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun t τ =>
      τ ∈ Icc (0 : ℝ) 1 → Φ (τ, t) ∈ U ∧ (Φ (τ, t) ∈ Y → τ = 0 ∨ τ = 1)) fun τ₀ hτ₀ => ?_).mono
        fun t ht τ hτ => ht τ hτ hτ
    have hcont : ∀ {V : Set (ℝ × ℝ)}, V ∈ 𝓝 (lineMap p q τ₀) →
        ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), τ₀), Φ (z.2, z.1) ∈ V := fun hV =>
      (Continuous.tendsto' (by fun_prop) ((0 : ℝ), τ₀) _ (hΦ0 τ₀)).eventually hV
    have hseg : lineMap p q τ₀ ∈ segment ℝ p q :=
      segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hτ₀
    have hU' := hcont (hU.mem_nhds (hsegU hseg))
    have hpos' : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), τ₀), 0 < 1 + b * z.1 :=
      (continuous_fst.tendsto' ((0 : ℝ), τ₀) 0 rfl).eventually hpos
    have hτ : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), τ₀),
        z.2 ∈ Icc (0 : ℝ) 1 → Φ (z.2, z.1) ∈ Y → z.2 = 0 ∨ z.2 = 1 := by
      rcases hτ₀.1.eq_or_lt with rfl | h0
      · rw [lineMap_apply_zero] at hcont
        filter_upwards [hcont hps, hpos'] with z hz hbz hzI hzY
        refine Or.inl (le_antisymm ?_ hzI.1)
        have h := hz hzY
        rw [show det2 u (Φ (z.2, z.1) - p) = z.2 * (1 + b * z.1) * det2 u d by
          simp only [Φ, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring] at h
        by_contra hne
        nlinarith [mul_pos (mul_pos (not_le.1 hne) hbz) (mul_self_pos.2 hu)]
      rcases hτ₀.2.eq_or_lt with rfl | h1
      · rw [lineMap_apply_one] at hcont
        filter_upwards [hcont hqs, hpos'] with z hz hbz hzI hzY
        refine Or.inr (le_antisymm hzI.2 ?_)
        have h := hz hzY
        rw [show Φ (z.2, z.1) - q =
            ((z.2 - 1) * (1 + b * z.1)) • d + (z.1 * (D / det2 d w)) • w by
          rw [eq_sub_of_add_eq' (hwq z.1).symm]
          simp only [Φ]
          module] at h
        rw [show det2 w (((z.2 - 1) * (1 + b * z.1)) • d + (z.1 * (D / det2 d w)) • w) =
            (z.2 - 1) * (1 + b * z.1) * det2 w d by
          simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring, show det2 w (p - q) = -det2 w d by
          simp only [hd, det2, Prod.fst_sub, Prod.snd_sub]
          ring] at h
        by_contra hne
        nlinarith [mul_pos (mul_pos (sub_pos.2 (not_le.1 hne)) hbz) (mul_self_pos.2 hw)]
      · have hnY : lineMap p q τ₀ ∉ Y := hoff.notMem_of_mem_left
          (openSegment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ ⟨h0, h1⟩)
        filter_upwards [hcont (hY.isCompact.isClosed.isOpen_compl.mem_nhds hnY)] with z hz _ hzY
        exact absurd hzY hz
    filter_upwards [hU', hτ] with z hz hz' hzI
    exact ⟨hz, hz' hzI⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff_ball.1 (hkey.and hpos)
  obtain ⟨ε', hε', hεε⟩ : ∃ ε' > 0, ε' < ε := ⟨ε / 2, by linarith, by linarith⟩
  let Q : Set (ℝ × ℝ) := {x | -ε' ≤ T x ∧ T x ≤ ε' ∧ 0 ≤ S x ∧ S x ≤ 1 + b * T x}
  let O : Set (ℝ × ℝ) := {x | -ε' < T x ∧ T x < ε' ∧ 0 < S x ∧ S x < 1 + b * T x}
  have hOQ : O ⊆ Q := fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  have hO : IsOpen O := (isOpen_lt continuous_const hTc).inter
    ((isOpen_lt hTc continuous_const).inter
      ((isOpen_lt continuous_const hSc).inter (isOpen_lt hSc (by fun_prop))))
  have hQ : IsClosed Q := (isClosed_le continuous_const hTc).inter
    ((isClosed_le hTc continuous_const).inter
      ((isClosed_le continuous_const hSc).inter (isClosed_le hSc (by fun_prop))))
  have hOi : O ⊆ interior Q := interior_maximal hOQ hO
  -- the trapezoid in the coordinates
  have hparam : ∀ x ∈ Q, ∃ τ ∈ Icc (0 : ℝ) 1, Φ (τ, T x) = x ∧ 0 < 1 + b * T x ∧
      |T x| ≤ ε' ∧ S x = τ * (1 + b * T x) := by
    intro x ⟨h1, h2, h3, h4⟩
    have habs : |T x| ≤ ε' := abs_le.2 ⟨h1, h2⟩
    have hb' : 0 < 1 + b * T x :=
      (hεball _ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)).2
    refine ⟨S x / (1 + b * T x), ⟨div_nonneg h3 hb'.le, (div_le_one hb').2 h4⟩, ?_, hb', habs,
      (div_mul_cancel₀ _ hb'.ne').symm⟩
    simp only [Φ, div_mul_cancel₀ _ hb'.ne']
    exact (hexp x).symm
  have hQU : Q ⊆ U := fun x hx => by
    obtain ⟨τ, hτ, hx', -, habs, -⟩ := hparam x hx
    have h :=
      ((hεball (T x) (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)).1 τ hτ).1
    rwa [hx'] at h
  have hQY : ∀ x ∈ Q, x ∈ Y → S x = 0 ∨ S x = 1 + b * T x := fun x hx hxY => by
    obtain ⟨τ, hτ, hx', -, habs, hS⟩ := hparam x hx
    rcases ((hεball (T x) (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)).1 τ hτ).2
      (hx'.symm ▸ hxY) with rfl | rfl
    · exact Or.inl (by rw [hS, zero_mul])
    · exact Or.inr (by rw [hS, one_mul])
  have hint : ∀ x ∈ interior Q, 0 < S x ∧ S x < 1 + b * T x := fun x hx => by
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((Continuous.tendsto' (by fun_prop : Continuous fun r : ℝ => x + r • d) 0 x
        (by simp)).eventually (mem_interior_iff_mem_nhds.1 hx))
    have hmove : ∀ r : ℝ, S (x + r • d) = S x + r ∧ T (x + r • d) = T x := fun r => by
      have h := hST (S x + r) (T x)
      rwa [show p + (S x + r) • d + T x • u = x + r • d by
        conv_rhs => rw [hexp x]
        module] at h
    have h1 := hball (-(η / 2)) (by simp [abs_of_pos hη]; linarith)
    have h2 := hball (η / 2) (by simp [abs_of_pos hη]; linarith)
    simp only [(hmove _).1, (hmove _).2] at h1 h2
    exact ⟨by linarith [h1.2.2.1], by linarith [h2.2.2.2]⟩
  have hiY : ∀ x ∈ interior Q, x ∉ Y := fun x hx hxY =>
    (hQY x (interior_subset hx) hxY).elim (hint x hx).1.ne' (hint x hx).2.ne
  -- the corners, and the frontier near them
  have hpS : S p = 0 ∧ T p = 0 := by simpa using hST 0 0
  have hqS : S q = 1 ∧ T q = 0 := by simpa [hd] using hST 1 0
  have hpQ : p ∈ Q := ⟨by linarith [hpS.2], by linarith [hpS.2], hpS.1.ge, by
    rw [hpS.1, hpS.2]; simp⟩
  have hqQ : q ∈ Q := ⟨by linarith [hqS.2], by linarith [hqS.2], by linarith [hqS.1], by
    rw [hqS.1, hqS.2]; simp⟩
  have hpF : p ∈ frontier Q :=
    ⟨subset_closure hpQ, fun h => (hint p h).1.ne' hpS.1⟩
  have hqF : q ∈ frontier Q :=
    ⟨subset_closure hqQ, fun h => (hint q h).2.ne (by rw [hqS.1, hqS.2]; simp)⟩
  have hfrp : ∀ᶠ z in 𝓝 p, z ∈ Q → z ∉ O → z ∈ Y := by
    have h0 : ∀ᶠ z in 𝓝 p, p + T z • u ∈ Y := (hTc.tendsto' p 0 hpS.2).eventually hpu
    have h1 : ∀ᶠ z in 𝓝 p, -ε' < T z ∧ T z < ε' ∧ S z < 1 + b * T z :=
      (hTc.continuousAt.eventually_const_lt (by rw [hpS.2]; linarith)).and
        ((hTc.continuousAt.eventually_lt_const (by rw [hpS.2]; exact hε')).and
          (hSc.continuousAt.eventually_lt (by fun_prop) (by rw [hpS.1, hpS.2]; simp)))
    filter_upwards [h0, h1] with z hz ⟨ha, hb', hc⟩ hzQ hzO
    have hS0 : S z = 0 := le_antisymm (not_lt.1 fun h => hzO ⟨ha, hb', h, hc⟩) hzQ.2.2.1
    rwa [hexp z, hS0, zero_smul, add_zero]
  have hfrq : ∀ᶠ z in 𝓝 q, z ∈ Q → z ∉ O → z ∈ Y := by
    have h0 : ∀ᶠ z in 𝓝 q, q + (T z * (D / det2 d w)) • w ∈ Y :=
      ((hTc.mul continuous_const).tendsto' q 0 (by simp [hqS.2])).eventually hqw
    have h1 : ∀ᶠ z in 𝓝 q, -ε' < T z ∧ T z < ε' ∧ 0 < S z :=
      (hTc.continuousAt.eventually_const_lt (by rw [hqS.2]; linarith)).and
        ((hTc.continuousAt.eventually_lt_const (by rw [hqS.2]; exact hε')).and
          (hSc.continuousAt.eventually_const_lt (by rw [hqS.1]; exact one_pos)))
    filter_upwards [h0, h1] with z hz ⟨ha, hb', hc⟩ hzQ hzO
    have hS1 : S z = 1 + b * T z :=
      le_antisymm hzQ.2.2.2 (not_lt.1 fun h => hzO ⟨ha, hb', hc, h⟩)
    rwa [hexp z, hS1, hwq]
  have haff : ∀ x y : ℝ × ℝ, ∀ α β : ℝ, α + β = 1 →
      S (α • x + β • y) = α * S x + β * S y ∧ T (α • x + β • y) = α * T x + β * T y :=
    fun x y α β hαβ => by
      obtain rfl : β = 1 - α := by linarith
      have h := hST (α * S x + (1 - α) * S y) (α * T x + (1 - α) * T y)
      rwa [show p + (α * S x + (1 - α) * S y) • d + (α * T x + (1 - α) * T y) • u =
          α • x + (1 - α) • y by
        conv_rhs => rw [hexp x, hexp y]
        module] at h
  have hQconv : Convex ℝ Q := fun x ⟨x1, x2, x3, x4⟩ y ⟨y1, y2, y3, y4⟩ α β hα hβ hαβ => by
    simp only [Q, mem_ofPred_eq, (haff x y α β hαβ).1, (haff x y α β hαβ).2]
    obtain rfl : β = 1 - α := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left x1 hα, mul_le_mul_of_nonneg_left y1 hβ]
    · linarith [mul_le_mul_of_nonneg_left x2 hα, mul_le_mul_of_nonneg_left y2 hβ]
    · linarith [mul_le_mul_of_nonneg_left x3 hα, mul_le_mul_of_nonneg_left y3 hβ]
    · linarith [mul_le_mul_of_nonneg_left x4 hα, mul_le_mul_of_nonneg_left y4 hβ]
  have hOconv : Convex ℝ O := fun x ⟨x1, x2, x3, x4⟩ y ⟨y1, y2, y3, y4⟩ α β hα hβ hαβ => by
    simp only [O, mem_ofPred_eq, (haff x y α β hαβ).1, (haff x y α β hαβ).2]
    obtain rfl : β = 1 - α := by linarith
    rcases hα.eq_or_lt with rfl | hα'
    · simpa using ⟨y1, y2, y3, y4⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [mul_lt_mul_of_pos_left x1 hα', mul_le_mul_of_nonneg_left y1.le hβ]
      · linarith [mul_lt_mul_of_pos_left x2 hα', mul_le_mul_of_nonneg_left y2.le hβ]
      · linarith [mul_lt_mul_of_pos_left x3 hα', mul_le_mul_of_nonneg_left y3.le hβ]
      · linarith [mul_lt_mul_of_pos_left x4 hα', mul_le_mul_of_nonneg_left y4.le hβ]
  have hQc : IsCompact Q := by
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -ε') (b := ε'))).image hΦc).of_isClosed_subset hQ fun x hx => ?_
    obtain ⟨τ, hτ, hx', -, habs, -⟩ := hparam x hx
    exact ⟨(τ, T x), ⟨hτ, abs_le.1 habs⟩, hx'⟩
  -- the polygonal arc in the image of the trapezoid
  have hOY : Disjoint O Y := disjoint_left.2 fun x hx => hiY x (hOi hx)
  have hline : ∀ τ ∈ Ioo (0 : ℝ) 1, lineMap p q τ ∈ O := fun τ hτ => by
    rw [← hΦ0]
    show -ε' < T _ ∧ _
    simp only [Φ, (hST _ _).1, (hST _ _).2]
    refine ⟨by linarith, hε', by simp [hτ.1], by simp [hτ.2]⟩
  have hnearp := exists_lineMap_mem_image hgY hO hQ hOQ hOY hfrp
  have hnearq := exists_lineMap_mem_image hgY hO hQ hOQ hOY hfrq
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff_ball.1
    (((Continuous.tendsto' (by fun_prop : Continuous fun r : ℝ => lineMap p q r) 0 p
      (lineMap_apply_zero p q)).eventually hnearp).and
      ((Continuous.tendsto' (by fun_prop : Continuous fun r : ℝ => lineMap p q (1 - r)) 0 q
        (by simp)).eventually hnearq))
  set μ := min (η / 2) (1 / 4)
  have hμ0 : 0 < μ := lt_min (by linarith) (by norm_num)
  have hμ4 : μ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨hnp, hnq⟩ := hηball μ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hμ0]
    linarith [min_le_left (η / 2) (1 / 4)])
  set x₀ := lineMap p q μ
  set y₀ := lineMap p q (1 - μ)
  have hx₀ : x₀ ∈ O := hline μ ⟨hμ0, by linarith⟩
  have hy₀ : y₀ ∈ O := hline (1 - μ) ⟨by linarith, by linarith⟩
  have hxy : x₀ ≠ y₀ := fun h => by
    have := (lineMap_injective ℝ hpq) h
    linarith
  obtain ⟨A, X, hA, hAW, hX, hAX⟩ := exists_polygonal_arc (g.isOpenMap _ hO)
    (hOconv.isPreconnected.image g g.continuous.continuousOn)
    (mem_image_of_mem g hx₀) (mem_image_of_mem g hy₀) (g.injective.ne hxy)
  have hnot : ∀ o ∈ Y, ∀ y ∈ O, g o ≠ g y := fun o ho y hy h =>
    hOY.notMem_of_mem_left hy (g.injective h ▸ ho)
  have hside : ∀ o ∈ Y, ∀ y ∈ O, (y ∈ O → ∀ s ∈ Ioc (0 : ℝ) 1,
      lineMap (g o) (g y) s ∈ g '' O) → segment ℝ (g o) (g y) ⊆ g '' O ∪ {g o} := by
    intro o _ y hy h x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact Or.inr (lineMap_apply_zero _ _)
    · exact Or.inl (h hy s ⟨hs0, hs.2⟩)
  obtain ⟨B, hB, hBarc⟩ := (isArc_segment (hnot p hp x₀ hx₀)).exists_subset_union hA
    (hnot p hp y₀ hy₀)
  obtain ⟨C, hC, hCarc⟩ := hBarc.exists_subset_union (isArc_segment (hnot q hq y₀ hy₀)).symm
    (g.injective.ne hpq)
  have hCseg : C ⊆ g '' O ∪ {g p, g q} := by
    refine hC.trans (union_subset (hB.trans (union_subset ?_ (hAW.trans subset_union_left))) ?_)
    · exact (hside p hp x₀ hx₀ hnp).trans (union_subset_union_right _ (by simp))
    · exact (hside q hq y₀ hy₀ hnq).trans (union_subset_union_right _ (by simp))
  have hXsub : C ⊆ segment ℝ (g p) (g x₀) ∪ X ∪ segment ℝ (g y₀) (g q) := by
    rw [segment_symm ℝ (g y₀)]
    exact hC.trans (union_subset_union (hB.trans (union_subset_union subset_rfl hAX)) subset_rfl)
  obtain ⟨γ, hγ, hγinj, hγC, hγ0, hγ1⟩ := hCarc
  obtain ⟨v, n, hsimple, hv0, hvn, hvC, hbend⟩ := exists_reduced_polyline
    ((IsSegmentUnion.union ⟨{(g p, g x₀)}, by simp⟩ hX).union ⟨{(g y₀, g q)}, by simp⟩)
    hγ hγinj fun s hs => hXsub (hγC ▸ mem_image_of_mem γ hs)
  rw [hγ0] at hv0
  rw [hγ1] at hvn
  rw [hγC] at hvC
  have hCarc : IsArc C (g p) (g q) := ⟨γ, hγ, hγinj, hγC, hγ0, hγ1⟩
  have hL' : g.symm '' C ⊆ interior Q ∪ {p, q} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hCseg hz with ⟨x, hx, rfl⟩ | rfl | rfl
    · exact Or.inl (by rw [g.symm_apply_apply]; exact hOi hx)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
  have hL : segment ℝ p q ⊆ interior Q ∪ {p, q} := by
    intro x hx
    rw [← insert_endpoints_openSegment, openSegment_eq_image_lineMap] at hx
    rcases hx with rfl | rfl | ⟨τ, hτ, rfl⟩
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (hOi (hline τ hτ))
  have harc := hCarc.image g.symm.continuous.continuousOn g.symm.injective.injOn
  rw [g.symm_apply_apply, g.symm_apply_apply] at harc
  obtain ⟨Ψ, hΨ, hΨL⟩ := exists_homeomorph_crosscut_prod hQconv hQc (isArc_segment hpq) harc
    hpF hqF hL hL'
  refine ⟨Ψ.trans g, v, n, fun x hx => ?_, fun x hx => ?_, hsimple, hv0, hvn, ?_, hbend⟩
  · rw [Homeomorph.trans_apply, hΨ x fun h => hiY x h hx]
  · rw [Homeomorph.trans_apply, hΨ x fun h => hx (hQU (interior_subset h))]
  · calc Ψ.trans g '' segment ℝ p q = g '' (Ψ '' segment ℝ p q) := by
          rw [image_image]; rfl
      _ = polyline v n := by rw [hΨL, hvC, image_image]; simp

end FloerLinks.SameLink

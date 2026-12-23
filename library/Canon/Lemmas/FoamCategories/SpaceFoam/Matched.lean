/-
The strands of a foam and those of the foam seen through a motion.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Decorated

/-!
# The strands of a foam and those of the foam seen through a motion

## Main definitions

* `FoamCat.SpaceFoam.matched`: two strands that are seen at the same point.

## Main results

* `FoamCat.SpaceFoam.IsScan.exists_matched`: every strand is matched.
* `FoamCat.SpaceFoam.getD_eq_of_matched`: matched strands have one colour.
* `FoamCat.SpaceFoam.view_eq_of_matched`: matched strands have the same sides.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy

namespace FoamCat.SpaceFoam

variable {K : Type*} {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {φ : ℂ ≃ₜ ℂ}
  {x x' : List ℕ} {D D' : List Layer} {z z' : ℕ → ℂ} {a b a' b' : ℕ → ℕ} {n n' : ℕ} {q : ℂ}
  {p p' : ℕ × ℕ}

/-- The strand `p` of the foam `F` is seen at the point `φ q`, and the strand `p'` of the foam `F`
seen through `φ` at the point `q`. -/
def matched (F : SpaceFoam ι) (φ : ℂ ≃ₜ ℂ) (z z' : ℕ → ℂ) (n n' : ℕ) (p p' : ℕ × ℕ) : Prop :=
  ∃ q ∈ (F.comp φ).trace, |q.im| < 1 ∧ |(φ q).im| < 1 ∧ (∀ k < n, (z k).im ≠ (φ q).im) ∧
    (∀ k < n', (z' k).im ≠ q.im) ∧ p = (storey z n (φ q).im, leftCount F.trace (φ q)) ∧
    p' = (storey z' n' q.im, leftCount (F.comp φ).trace q)

/-- The seams and dots of a foam seen through a motion. -/
theorem mem_trace_comp : q ∈ (F.comp φ).trace ↔ φ q ∈ F.trace :=
  or_congr Iff.rfl (exists_congr fun _ => φ.symm_apply_eq)

/-- Strands are also matched by the inverse motion. -/
theorem flip_matched :
    _root_.flip (matched F φ z z' n n') = matched (F.comp φ) φ.symm z' z n' n := by
  have hF : (F.comp φ).comp φ.symm = F := by rw [comp_comp, φ.symm_trans_self, comp_refl]
  funext p' p
  refine propext ⟨?_, ?_⟩
  · rintro ⟨q, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨φ q, ?_, h₂, ?_⟩
    · rwa [hF, ← mem_trace_comp]
    · rw [hF, φ.symm_apply_apply]
      exact ⟨h₁, h₄, h₃, h₆, h₅⟩
  · rintro ⟨q, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
    obtain ⟨q, rfl⟩ := φ.surjective q
    rw [φ.symm_apply_apply] at h₂ h₃ h₅
    rw [hF] at h₀ h₆
    exact ⟨q, mem_trace_comp.2 h₀, h₂, h₁, h₄, h₃, h₆, h₅⟩

/-- The strands of a foam lie over the strip `|re| < 1`. -/
theorem IsLeftDirected.abs_re_lt (hF : F.IsLeftDirected κ N) (hq : q ∈ F.trace) : |q.re| < 1 := by
  rcases hq with ⟨k, hk⟩ | ⟨i, rfl⟩
  · exact not_le.1 fun h => hF.side k q h hk
  · exact (hF.dot i _ _ _ rfl).2.2.1

/-- Every storey has infinitely many heights. -/
theorem IsScan.infinite_storey (hs : F.IsScan κ x D z a b) {k : ℕ} (hk : k ≤ D.length) :
    {y | |y| < 1 ∧ (∀ i < D.length, (z i).im ≠ y) ∧ storey z D.length y = k}.Infinite := by
  have hz := hs.isScanned.im_lt
  obtain ⟨y₀, h₀, h₁, rfl⟩ : ∃ y, |y| < 1 ∧ (∀ i < D.length, (z i).im ≠ y) ∧
      storey z D.length y = k := by
    cases k with
    | zero =>
      have h₁ : ∀ᶠ y in 𝓝[>] (-1 : ℝ), ∀ i ∈ {i | i < D.length}, y < (z i).im := by
        rw [eventually_all_finite (finite_lt_nat _)]
        exact fun i hi => nhdsWithin_le_nhds (gt_mem_nhds (abs_lt.1 (hs.abs_im_lt i hi)).1)
      obtain ⟨y, hy, hy'⟩ := (h₁.and (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))).exists
      exact ⟨y, abs_lt.2 hy', fun i hi => (hy i hi).ne', storey_eq hz (Nat.zero_le _) fun i hi =>
        iff_of_false (hy i hi).not_gt (Nat.not_lt_zero i)⟩
    | succ k =>
      have h₁ := abs_lt.1 (hs.abs_im_lt k hk)
      obtain ⟨y, hy, hy'⟩ := (((eventually_storey_near hz hk).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT h₁.2)).exists
      exact ⟨y, abs_lt.2 ⟨h₁.1.trans hy'.1, hy'.2⟩, hy.2 hy'.1⟩
  refine infinite_of_mem_nhds y₀ ?_
  filter_upwards [eventually_storey_of_ne hz h₁, continuous_abs.continuousAt.eventually
    (gt_mem_nhds h₀)] with y hy hy'
  exact ⟨hy', hy⟩

/-- Every strand is matched. -/
theorem IsScan.exists_matched (hF : F.IsLeftDirected κ N) (hφ : IsPlaneMotion φ)
    (hs : F.IsScan κ x D z a b) (hs' : (F.comp φ).IsScan κ x' D' z' a' b') {k' t' : ℕ}
    (hk : k' ≤ D'.length) (ht : t' < (level x' D' k').length) :
    ∃ k ≤ D.length, ∃ t < (level x D k).length,
      matched F φ z z' D.length D'.length (k, t) (k', t') := by
  have hE : {q ∈ (F.comp φ).trace | ∃ k < D.length, (z k).im = (φ q).im}.Finite := by
    refine ((finite_lt_nat D.length).biUnion fun k _ => (hs.isScanned.finite_row (z k).im).image
      fun a => φ.symm ⟨a, (z k).im⟩).subset ?_
    rintro q ⟨hq, k, hk, hkq⟩
    have h₁ : (⟨(φ q).re, (z k).im⟩ : ℂ) = φ q := Complex.ext rfl hkq
    exact mem_biUnion hk ⟨(φ q).re, h₁ ▸ mem_trace_comp.1 hq, φ.symm_apply_eq.2 h₁⟩
  obtain ⟨y, ⟨h₀, h₁, rfl⟩, h₂⟩ :=
    ((hs'.infinite_storey hk).sdiff (hE.image Complex.im)).nonempty
  rw [← (hs'.isSlice y (abs_le.1 h₀.le) h₁).ncard_row] at ht
  obtain ⟨u, hu, rfl⟩ := exists_mem_ncard_eq (hs'.isScanned.finite_row y) ht
  have hq : (⟨u, y⟩ : ℂ) ∈ (F.comp φ).trace := hu
  have h₃ := (hφ.abs_lt ⟨(hF.comp hφ).abs_re_lt hq, h₀⟩).2
  have h₄ : ∀ k < D.length, (z k).im ≠ (φ ⟨u, y⟩).im := fun k hk h => h₂ ⟨_, ⟨hq, k, hk, h⟩, rfl⟩
  refine ⟨_, storey_le, _, ?_, ⟨u, y⟩, hq, h₀, h₃, h₄, h₁, rfl,
    Prod.ext rfl (FurtherNotions.PlanarIsotopy.leftCount_eq _ ⟨u, y⟩).symm⟩
  rw [← (hs.isSlice _ (abs_le.1 h₃.le) h₄).ncard_row]
  exact leftCount_lt_ncard (hs.isScanned.finite_row _) (mem_trace_comp.1 hq)

/-- Matched strands have one colour. -/
theorem getD_eq_of_matched (hs : F.IsScan κ x D z a b) (hs' : (F.comp φ).IsScan κ x' D' z' a' b')
    (h : matched F φ z z' D.length D'.length p p') :
    (level x' D' p'.1).getD p'.2 0 = (level x D p.1).getD p.2 0 := by
  obtain ⟨q, hq, h₁, h₂, h₃, h₄, rfl, rfl⟩ := h
  have h₅ := hs.isSlice _ (abs_le.1 h₂.le) h₃
  obtain ⟨k, hk, hk'⟩ := h₅.exists_colour (mem_trace_comp.1 hq)
  obtain ⟨l, hl, hl'⟩ := (hs'.isSlice _ (abs_le.1 h₁.le) h₄).exists_colour hq
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hk, hl,
    h₅.eq_of_gap_eq_zero (mem_univ _) hk' hl']

/-- Matched strands have the same sides. -/
theorem view_eq_of_matched (hs : F.IsScan κ x D z a b) (hs' : (F.comp φ).IsScan κ x' D' z' a' b')
    {h : ℂ → K} {c c' : ℕ → Prop → K} {Φ Φ' : ℕ → ℕ → Prop → K}
    (hΦ : ∀ y, (∀ k < D.length, (z k).im ≠ y) → IsRowAt F.trace h c y (Φ (storey z D.length y)))
    (hΦ' : ∀ y, (∀ k < D'.length, (z' k).im ≠ y) →
      IsRowAt (F.comp φ).trace (fun q => h (φ q)) c' y (Φ' (storey z' D'.length y)))
    (hp : matched F φ z z' D.length D'.length p p') : view Φ' p' = view Φ p := by
  obtain ⟨q, hq, -, -, h₁, h₂, rfl, rfl⟩ := hp
  have hq' := mem_trace_comp.1 hq
  have h₃ : Φ _ (leftCount F.trace (φ q)) (φ q ∈ F.trace) = h (φ q) := (hΦ _ h₁).eq (φ q).re
  have h₄ : Φ' _ (leftCount (F.comp φ).trace q) (q ∈ (F.comp φ).trace) = h (φ q) :=
    (hΦ' _ h₂).eq q.re
  rw [eq_true hq'] at h₃
  rw [eq_true hq] at h₄
  refine Prod.ext (h₄.trans h₃.symm) ((hs'.isScanned.sideValues_eq hq h₂ hΦ').symm.trans
    (Eq.trans ?_ (hs.isScanned.sideValues_eq hq' h₁ hΦ)))
  ext c
  rw [mem_ofPred_eq, mem_ofPred_eq, ← φ.map_nhds_eq, frequently_map]
  simp only [mem_trace_comp]

end FoamCat.SpaceFoam

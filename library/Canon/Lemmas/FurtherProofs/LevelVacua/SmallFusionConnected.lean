/-
The small fusion matrices connect all labels.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusion
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallWeights
import Canon.Lemmas.RootSystem.MarkTwoThree
import Canon.Lemmas.Verlinde.Numbers

/-!
# The graph of the small fusion matrices

Let `C` be the Cartan datum of a simple Lie algebra and `k` a level.  Two labels of level `k` are
neighbours when a small fusion matrix has an entry different from zero at them.  Every label is
joined to every other by a path of neighbours
(`FurtherProofs.LevelVacua.reflTransGen_smallFusion`): from a label that is neither zero nor
minuscule a positive short root can be subtracted, and a minuscule label is a neighbour of zero.
-/

open QuantumGroup QuantumGroup.CartanDatum Verlinde

namespace FurtherProofs.LevelVacua

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- Two labels are neighbours when an entry of a small fusion matrix at them is not zero. -/
private def Adj (x y : Label C k) : Prop :=
  ∃ A ∈ smallFusion C k, A x y ≠ 0

omit [DecidableEq I] in
/-- The labels of level `k` of a simple Lie algebra. -/
theorem mem_levelWeights_iff (hC : C.IsSimple) (x : I → ℤ) : x ∈ Verlinde.levelWeights C k ↔
    C.IsDominant x ∧ C.corootPairing C.highestRoot x ≤ k := by
  rw [← Finset.mem_coe, LevelWeights.coe_eq]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.2⟩, fun h =>
    ⟨hC.1, hC.2.1, h.1, C.corootPairing_highestRoot_nonneg h.1, h.2⟩⟩

omit [DecidableEq I] in
/-- The weight zero is a label of every level. -/
theorem zero_mem_levelWeights (hC : C.IsSimple) (k : ℕ) : 0 ∈ Verlinde.levelWeights C k :=
  (mem_levelWeights_iff hC 0).2 ⟨fun _ => le_rfl, by simp [corootPairing, form]⟩

/-- The entries of the fusion matrix of the highest short root at labels that differ by a short
root. -/
theorem shortRootFusion_eq_one {x y : Label C k} {β : I → ℤ} (hC : C.IsSimple)
    (hβ : β ∈ C.shortRoots) (h : y.1 - x.1 = C.toWeight β) : shortRootFusion C k x y = 1 := by
  rw [shortRootFusion, if_neg fun hyx => ?_, if_pos ⟨β, hβ, h⟩]
  rw [hyx, sub_self] at h
  exact ne_zero_of_mem_roots hβ.1 (hC.1.toWeight_injective (h.symm.trans C.toWeight_zero.symm))

/-- The weight of a positive root has nonnegative pairing with the coroot of the highest root. -/
theorem corootPairing_highestRoot_toWeight_nonneg (hC : C.IsSimple) {β : I → ℤ} (hβ : 0 ≤ β) :
    0 ≤ C.corootPairing C.highestRoot (C.toWeight β) := by
  have hθ := (hC.1.isGreatest_highestRoot hC.2.1).1
  have h1 := C.corootPairing_mul_rootNorm hθ (C.toWeight β)
  have h2 := C.form_nonneg hβ (hC.1.toWeight_highestRoot_nonneg C hC.2.1)
  rw [form_toWeight_comm] at h1
  exact nonneg_of_mul_nonneg_left (h1 ▸ mul_nonneg zero_le_two h2) (C.rootNorm_pos_of_mem_roots hθ)

/-- The pairing of a dominant weight different from zero with the coroot of the highest root is
positive. -/
theorem one_le_corootPairing_highestRoot (hC : C.IsSimple) {x : I → ℤ} (hx : C.IsDominant x)
    (h0 : x ≠ 0) : 1 ≤ C.corootPairing C.highestRoot x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  rw [corootPairing_highestRoot_eq_sum_comark]
  have h1 := C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1) i
  have h2 := hx i
  have h3 : 0 < (C.comark i : ℤ) * x i := mul_pos (by omega) (lt_of_le_of_ne h2 (Ne.symm hi))
  exact h3.trans_le (Finset.single_le_sum (f := fun i => (C.comark i : ℤ) * x i)
    (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hx j)) (Finset.mem_univ i))

/-- A label above the minuscule weights has a lower neighbour. -/
private theorem exists_adj_lt (hC : C.IsSimple) (x : Label C k)
    (h2 : 2 ≤ C.corootPairing C.highestShortRoot x.1) :
    ∃ y : Label C k, Adj x y ∧ Adj y x ∧ C.form C.twoRho y.1 < C.form C.twoRho x.1 := by
  obtain ⟨hx, hxk⟩ := (mem_levelWeights_iff hC _).1 x.2
  obtain ⟨β, hβ, hβ0, hd⟩ := hC.exists_isDominant_sub_toWeight hx h2
  have hθ := (hC.1.isGreatest_highestRoot hC.2.1).1
  have hφ := (hC.1.isGreatest_highestShortRoot hC.2.1).1
  have hφk : C.toWeight C.highestShortRoot ∈ Verlinde.levelWeights C k := by
    refine (mem_levelWeights_iff hC _).2
      ⟨hC.1.toWeight_highestShortRoot_nonneg C hC.2.1, le_trans ?_ hxk⟩
    by_cases h : C.highestShortRoot = C.highestRoot
    · rw [h, corootPairing_toWeight_self hθ]
      rwa [h] at h2
    · have h1 := neg_one_le_corootPairing_toWeight hC.1 hφ (neg_mem_roots hθ) (by rwa [neg_neg])
      rw [C.corootPairing_neg_of_mem_roots hθ] at h1
      have h3 := one_le_corootPairing_highestRoot hC hx fun h => by
        rw [h] at h2
        simp [corootPairing, form] at h2
      omega
  have hyk : x.1 - C.toWeight β ∈ Verlinde.levelWeights C k := by
    refine (mem_levelWeights_iff hC _).2 ⟨hd, ?_⟩
    have := corootPairing_highestRoot_toWeight_nonneg hC hβ0
    rw [C.corootPairing_sub_of_mem_roots hθ]
    omega
  refine ⟨⟨_, hyk⟩, ⟨_, Or.inr ⟨hφk, rfl⟩, ?_⟩, ⟨_, Or.inr ⟨hφk, rfl⟩, ?_⟩, ?_⟩
  · rw [shortRootFusion_eq_one hC (neg_mem_shortRoots.2 hβ) (by rw [toWeight_neg]; simp)]
    exact one_ne_zero
  · rw [shortRootFusion_eq_one hC hβ (by simp)]
    exact one_ne_zero
  · have h : 0 < C.form C.twoRho (C.toWeight β) := by
      rw [form_toWeight_comm]
      exact C.form_pos hβ0 (ne_zero_of_mem_roots hβ.1) fun i => by
        rw [hC.1.toWeight_twoRho_apply]
        exact two_pos
    rw [form_sub_right]
    omega

/-- A dominant weight `x` different from zero with `⟨x, φ^∨⟩ ≤ 1`, for the highest short root `φ`,
is a minuscule fundamental weight. -/
theorem exists_eq_single_of_corootPairing_le_one (hC : C.IsSimple) {x : I → ℤ}
    (hx : C.IsDominant x) (h0 : x ≠ 0) (h1 : C.corootPairing C.highestShortRoot x ≤ 1) :
    ∃ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = 1 ∧ x = Pi.single i 1 := by
  have hm := hC.1.one_le_corootPairing_highestShortRoot_single C hC.2.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi1 : 1 ≤ x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
  have hterm (j : I) : 0 ≤ x j * C.corootPairing C.highestShortRoot (Pi.single j 1) :=
    mul_nonneg (hx j) (zero_le_one.trans (hm j))
  rw [C.corootPairing_eq_sum_of_mem_roots (hC.1.isGreatest_highestShortRoot hC.2.1).1.1,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
  have hrest := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) => hterm j
  have hmi := hm i
  have hj (j : I) (hj : j ≠ i) : x j = 0 := by
    have h2 := Finset.single_le_sum (fun j _ => hterm j)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    have h3 := hm j
    have h4 := hx j
    nlinarith
  have hxi : x i = 1 := by nlinarith
  refine ⟨i, by nlinarith, funext fun j => ?_⟩
  by_cases hji : j = i
  · rw [hji, hxi, Pi.single_eq_same]
  · rw [hj j hji, Pi.single_eq_of_ne hji]

/-- The transpose of a small fusion matrix is one. -/
theorem transpose_mem_smallFusion (hC : C.IsSimple) {A : Matrix (Label C k) (Label C k) ℤ}
    (hA : A ∈ smallFusion C k) : A.transpose ∈ smallFusion C k := by
  classical
  rcases hA with ⟨i, hi, hik, rfl⟩ | ⟨hk, rfl⟩
  · obtain ⟨hx, hxk⟩ := (mem_levelWeights_iff hC _).1 hik
    obtain ⟨w, hw, hd⟩ := hC.1.exists_weylGroup_apply_nonneg (-Pi.single i 1)
    have hle {β : I → ℤ} (hβ : β ∈ C.roots) : C.corootPairing β (w (-Pi.single i 1)) ≤ 1 := by
      have h := hC.corootPairing_apply_le_highestShortRoot hx hw (neg_mem_roots hβ)
      rw [C.corootPairing_neg_of_mem_roots hβ, hi] at h
      rw [map_neg, ← neg_one_zsmul, C.corootPairing_smul_of_mem_roots hβ]
      omega
    obtain ⟨j, hj, hwj⟩ := exists_eq_single_of_corootPairing_le_one hC hd (by simp)
      (hle (hC.1.isGreatest_highestShortRoot hC.2.1).1.1)
    refine Or.inl ⟨j, hj, (mem_levelWeights_iff hC _).2 ⟨hwj ▸ hd, hwj ▸ (hle
      (hC.1.isGreatest_highestRoot hC.2.1).1).trans
        ((one_le_corootPairing_highestRoot hC hx (by simp)).trans hxk)⟩, ?_⟩
    ext x y
    refine if_congr ⟨fun ⟨v, hv, h⟩ => ⟨v * w⁻¹, mul_mem hv (inv_mem hw), ?_⟩,
      fun ⟨v, hv, h⟩ => ⟨v * w, mul_mem hv hw, ?_⟩⟩ rfl rfl
    · rw [← hwj, LinearEquiv.mul_apply, show w⁻¹ (w (-Pi.single i 1)) = -Pi.single i 1 from
        w.symm_apply_apply _, map_neg, ← h, neg_sub]
    · rw [LinearEquiv.mul_apply, ← neg_inj, ← map_neg, ← map_neg, hwj, ← h, neg_sub]
  · refine Or.inr ⟨hk, ?_⟩
    ext x y
    rw [Matrix.transpose_apply, shortRootFusion, shortRootFusion]
    refine if_ctx_congr eq_comm (fun h => by rw [h]) fun _ => if_congr ?_ rfl rfl
    constructor <;>
    · rintro ⟨β, hβ, h⟩
      exact ⟨-β, neg_mem_shortRoots.2 hβ, by rw [toWeight_neg, ← h, neg_sub]⟩

/-- A minuscule label and the label zero are neighbours, in both orders. -/
private theorem adj_zero (hC : C.IsSimple) (x : Label C k) (h0 : x.1 ≠ 0)
    (h1 : C.corootPairing C.highestShortRoot x.1 ≤ 1) :
    Adj x ⟨0, zero_mem_levelWeights hC k⟩ ∧ Adj ⟨0, zero_mem_levelWeights hC k⟩ x := by
  obtain ⟨i, hi, hxi⟩ := exists_eq_single_of_corootPairing_le_one hC
    ((mem_levelWeights_iff hC _).1 x.2).1 h0 h1
  have hA : minusculeFusion C k (Pi.single i 1) ∈ smallFusion C k := Or.inl ⟨i, hi, hxi ▸ x.2, rfl⟩
  have h : minusculeFusion C k (Pi.single i 1) ⟨0, zero_mem_levelWeights hC k⟩ x ≠ 0 := by
    rw [minusculeFusion, if_pos ⟨1, one_mem _, by rw [sub_zero, hxi]; rfl⟩]
    exact one_ne_zero
  exact ⟨⟨_, transpose_mem_smallFusion hC hA, h⟩, ⟨_, hA, h⟩⟩

/-- **The small fusion matrices connect all labels.** -/
theorem reflTransGen_smallFusion (hC : C.IsSimple) (x y : Label C k) :
    Relation.ReflTransGen (fun x y => ∃ A ∈ smallFusion C k, A x y ≠ 0) x y := by
  change Relation.ReflTransGen Adj x y
  let o : Label C k := ⟨0, zero_mem_levelWeights hC k⟩
  suffices h : ∀ x, Relation.ReflTransGen Adj x o ∧ Relation.ReflTransGen Adj o x from
    (h x).1.trans (h y).2
  by_contra! h
  obtain ⟨x, hx⟩ := h
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image
    {x : Label C k | ¬(Relation.ReflTransGen Adj x o ∧ Relation.ReflTransGen Adj o x)}
    (fun x => C.form C.twoRho x.1) (Set.toFinite _) ⟨x, fun h => hx h.1 h.2⟩
  have h0 : x.1 ≠ 0 := fun h => hx (by rw [show x = o from Subtype.ext h]; exact ⟨.refl, .refl⟩)
  by_cases h2 : C.corootPairing C.highestShortRoot x.1 ≤ 1
  · exact hx ⟨.single (adj_zero hC x h0 h2).1, .single (adj_zero hC x h0 h2).2⟩
  · obtain ⟨y, h3, h4, hlt⟩ := exists_adj_lt hC x (by omega)
    have hy : Relation.ReflTransGen Adj y o ∧ Relation.ReflTransGen Adj o y := by
      by_contra hy
      exact (hmin y hy).not_gt hlt
    exact hx ⟨.head h3 hy.1, hy.2.tail h4⟩

end FurtherProofs.LevelVacua

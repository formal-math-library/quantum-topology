/-
Counts of empty rectangles by their marks, weighted by cells.
-/
import Canon.Lemmas.Grid.Torsion.CellWeight
import Canon.Lemmas.Grid.Torsion.MarkedCount

/-!
# Weighted counts by marks

The counts `Grid.Diagram.markedOp` with every rectangle weighted by the sum of a function on the
cells over it.  As the weight of a juxtaposition is the sum of the weights, the composites of a
weighted and an unweighted count with a given total of marks add up to the weights of the rows
and columns with this total.

## Main results

* `Grid.Diagram.markedCellOp`: the weighted counts.
* `Grid.Diagram.markedCellOp_comm_cell`: the weighted count without marks anticommutes with the
  count through the cell `z` up to its weighted form.
* `Grid.Diagram.cellOp_eq_markedCellOp_add`: the weighted count of a diagram by these parts.
* `Grid.Diagram.markedCellOp_comm_mark`: with the count of one mark, up to its weighted form and
  the weights of the row and of the column of the mark.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} (H : Diagram n) (σ : Equiv.Perm (Fin n)) (z : Fin n × Fin n) (p : Fin n)
  (f : Fin n × Fin n → ZMod 2)

/-- The count of the rectangles with the marks `α`, each weighted by the sum of `f` over its
cells. -/
noncomputable def markedCellOp (α : (Fin n → ℤ) × ℤ) : Gens n →ₗ[ZMod 2] Gens n :=
  H.weightedChainOp (ZMod 2) ∅ (fun r => chainWeight f r.rect.chain)
    (fun r => markKind σ z r.chain = α) (fun r => Function.update r.chain (p, H.O p) 0)

/-- The weighted counts commute with the variables. -/
theorem mulVar_comp_markedCellOp (α : (Fin n → ℤ) × ℤ) (l : Fin n) :
    mulVar (ZMod 2) (Equiv.Perm (Fin n)) l ∘ₗ H.markedCellOp σ z p f α =
      H.markedCellOp σ z p f α ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) l :=
  H.mulVar_comp_weightedChainOp ∅ _ _ _ l

/-- The composites of a weighted and an unweighted count with the totals of marks in a set `S`
are the rows and the columns with these totals, times their weights. -/
theorem markedCellOp_comp_sum (hn : 2 ≤ n) (S L : Finset ((Fin n → ℤ) × ℤ))
    (hL : ∀ r₁ r₂ : RectB n, markKind σ z r₁.chain + markKind σ z r₂.chain ∈ S →
      markKind σ z r₁.chain ∈ L) :
    ∑ T ∈ S, ∑ β ∈ L, (H.markedOp σ z p (T - β) ∘ₗ H.markedCellOp σ z p f β +
        H.markedCellOp σ z p f (T - β) ∘ₗ H.markedOp σ z p β) =
      (∑ i, if (Pi.single (σ.symm i) (1 : ℤ), if z.2 = i then (1 : ℤ) else 0) ∈ S then
          (∑ a, f (a, i)) • dropVar p (H.O.symm i) else 0) +
        ∑ i, if (Pi.single i (1 : ℤ), if z.1 = i then (1 : ℤ) else 0) ∈ S then
          (∑ b, f (i, b)) • dropVar p i else 0 := by
  refine lhom_ext_single_one fun x m => ?_
  have key := sum_juxt_of_add_self (fun u : Gens n => gens_add_self u)
    (fun ch y => if markKind σ z ch ∈ S then chainWeight f ch •
      Finsupp.single (y, m + H.chainExponent (Function.update ch (p, H.O p) 0)) (1 : ZMod 2)
      else 0) x
  have hnn : ∀ r : RectB n, ∀ c, 0 ≤ Function.update r.chain (p, H.O p) 0 c := fun r c => by
    by_cases h : c = (p, H.O p)
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact r.chain_nonneg c
  have hd : ∀ l, dropVar p l (Finsupp.single (x, m) 1) =
      Finsupp.single (x, m + if l = p then 0 else Pi.single l 1) 1 := fun l => by
    unfold dropVar
    split_ifs
    · simp
    · rw [mulVar_single]
  have hterm : ∀ C₁ C₂ : Fin n × Fin n → ℤ, ∀ y,
      H.chainTermOn (ZMod 2) ∅ m
          (Function.update C₁ (p, H.O p) 0 + Function.update C₂ (p, H.O p) 0) y =
        Finsupp.single (y, m + H.chainExponent (Function.update (C₁ + C₂) (p, H.O p) 0)) 1 :=
    fun C₁ C₂ y => by
      rw [chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c), update_add_zero]
  simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply, markedOp,
    markedCellOp, H.weightedChainOp_weightedChainOp_single ∅ _ _ _ _ _ _
      (fun r _ => hnn r) (fun r _ => hnn r), hterm, one_mul, mul_one]
  refine Eq.trans ?_ (key.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    Finset.sum_add_distrib))
  · simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun T _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_congr rfl fun T _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hj : markKind σ z (juxt r₁ r₂) =
        markKind σ z r₁.rect.chain + markKind σ z r₂.rect.chain := markKind_add σ z _ _
    by_cases h : markKind σ z (juxt r₁ r₂) ∈ S
    · rw [if_pos h, Finset.sum_eq_single_of_mem _ h fun T _ hT => Finset.sum_eq_zero fun b _ => by
          rw [if_neg, if_neg, add_zero] <;> exact fun h' => hT (by
            rw [hj, h'.1, h'.2, add_sub_cancel]),
        Finset.sum_eq_single_of_mem _ (hL r₁.rect r₂.rect (by rwa [← hj])) fun b _ hb => by
          rw [if_neg, if_neg, add_zero] <;> exact fun h' => hb h'.1.symm]
      rw [if_pos ⟨rfl, by rw [hj, add_sub_cancel_left]⟩,
        if_pos ⟨rfl, by rw [hj, add_sub_cancel_left]⟩, ← add_smul, juxt, chainWeight_add]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg, if_neg, add_zero] <;> exact fun h' => h (by
        rwa [hj, h'.1, h'.2, add_sub_cancel])
  · rw [markKind_hAnnulus σ z hn, markKind_vAnnulus σ z hn, H.chainExponent_update_hAnnulus hn,
      H.chainExponent_update_vAnnulus hn, apply_ite (DFunLike.coe), ite_apply,
      apply_ite (DFunLike.coe), ite_apply]
    simp only [LinearMap.smul_apply, hd, LinearMap.zero_apply, Equiv.symm_apply_eq, chainWeight,
      hAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hn, Fintype.sum_prod_type,
      Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp

/-- **The weighted count without marks and the count through the cell `z`.** -/
theorem markedCellOp_comm_cell (hn : 2 ≤ n) :
    (H.markedCellOp σ z p f (0, 0) + H.markedCellOp σ z p f (0, 1)) ∘ₗ H.markedOp σ z p (0, 1) +
        H.markedOp σ z p (0, 1) ∘ₗ
          (H.markedCellOp σ z p f (0, 0) + H.markedCellOp σ z p f (0, 1)) =
      (H.markedOp σ z p (0, 0) + H.markedOp σ z p (0, 1)) ∘ₗ H.markedCellOp σ z p f (0, 1) +
        H.markedCellOp σ z p f (0, 1) ∘ₗ
          (H.markedOp σ z p (0, 0) + H.markedOp σ z p (0, 1)) := by
  have hne : ∀ (i : Fin n) (b : ℤ), ((Pi.single i (1 : ℤ) : Fin n → ℤ), b) ≠ (0, 1) :=
    fun i b h => by simpa using congrFun (congrArg Prod.fst h) i
  have h := H.markedCellOp_comp_sum σ z p f hn {(0, 1)} {(0, 0), (0, 1)} fun r₁ r₂ hr => by
    rw [mem_singleton] at hr
    have h2 : r₁.chain z + r₂.chain z = 1 := congrArg Prod.snd hr
    have hv : (markKind σ z r₁.chain).1 = 0 := funext fun i => by
      have := markKind_fst_apply σ z r₁ r₂ hr i
      simp only [Pi.zero_apply] at this ⊢
      omega
    rcases r₁.chain_eq_zero_or_eq_one z with h1 | h1
    · exact mem_insert.2 (Or.inl (Prod.ext hv h1))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext hv h1)))
  simp only [sum_singleton, sum_pair (show ((0 : Fin n → ℤ), (0 : ℤ)) ≠ (0, 1) by simp),
    mem_singleton, hne, if_false, sum_const_zero, add_zero, Prod.mk_sub_mk, sub_zero,
    sub_self] at h
  refine LinearMap.ext fun u => ?_
  have hu := LinearMap.congr_fun h u
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    Prod.mk_zero_zero] at hu
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, Prod.mk_zero_zero]
  rw [← sub_eq_zero, ZModModule.sub_eq_add, ← hu]
  abel_nf
  simp [two_zsmul, ZModModule.add_self]

/-- **The weighted count without marks and the count of one mark.** -/
theorem markedCellOp_comm_mark (hn : 2 ≤ n) (k : Fin n) :
    ((H.markedCellOp σ z p f (0, 0) + H.markedCellOp σ z p f (0, 1)) ∘ₗ
          (H.markedOp σ z p (Pi.single k 1, 0) + H.markedOp σ z p (Pi.single k 1, 1)) +
        (H.markedOp σ z p (Pi.single k 1, 0) + H.markedOp σ z p (Pi.single k 1, 1)) ∘ₗ
          (H.markedCellOp σ z p f (0, 0) + H.markedCellOp σ z p f (0, 1))) +
      ((H.markedOp σ z p (0, 0) + H.markedOp σ z p (0, 1)) ∘ₗ
          (H.markedCellOp σ z p f (Pi.single k 1, 0) + H.markedCellOp σ z p f (Pi.single k 1, 1)) +
        (H.markedCellOp σ z p f (Pi.single k 1, 0) + H.markedCellOp σ z p f (Pi.single k 1, 1)) ∘ₗ
          (H.markedOp σ z p (0, 0) + H.markedOp σ z p (0, 1))) =
      (∑ a, f (a, σ k)) • dropVar p (H.O.symm (σ k)) + (∑ b, f (k, b)) • dropVar p k := by
  have hkey : ∀ (v : Fin n → ℤ) (T : Finset ℤ) (i : Fin n) (b : ℤ), b ∈ T →
      (((Pi.single i (1 : ℤ) : Fin n → ℤ), b) ∈ T.image (fun o => (v, o)) ↔
        (Pi.single i (1 : ℤ) : Fin n → ℤ) = v) := fun v T i b hb => by
    simp only [mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, h, _⟩ => h.symm, fun h => ⟨b, hb, h.symm, rfl⟩⟩
  have hsg : ∀ i j : Fin n, ((Pi.single i (1 : ℤ) : Fin n → ℤ) = Pi.single j 1 ↔ i = j) :=
    fun i j => ⟨fun h => by_contra fun hij => by simpa [Pi.single_apply, hij] using congrFun h i,
      fun h => h ▸ rfl⟩
  have hb : ∀ P : Prop, ∀ [Decidable P], (if P then (1 : ℤ) else 0) ∈ ({0, 1, 2} : Finset ℤ) :=
    fun P _ => by split_ifs <;> simp
  have h := H.markedCellOp_comp_sum σ z p f hn
    (({0, 1, 2} : Finset ℤ).image fun o => ((Pi.single k (1 : ℤ) : Fin n → ℤ), o))
    (({0, Pi.single k 1} : Finset (Fin n → ℤ)) ×ˢ ({0, 1} : Finset ℤ)) fun r₁ r₂ hr => by
      obtain ⟨o, -, ho⟩ := mem_image.1 hr
      exact mem_product.2 ⟨markKind_fst_mem_single σ z k o r₁ r₂ ho.symm,
        by rcases r₁.chain_eq_zero_or_eq_one z with h1 | h1 <;> simp [markKind, h1]⟩
  simp only [hkey _ _ _ _ (hb _), hsg, sum_ite_eq', mem_univ, if_true, sum_image
    (fun a _ b _ (hab : ((Pi.single k (1 : ℤ) : Fin n → ℤ), a) = (_, b)) => congrArg Prod.snd hab),
    sum_product, sum_pair (show (0 : Fin n → ℤ) ≠ Pi.single k 1 from fun h => by
      simpa using congrFun h k)] at h
  simp only [Equiv.symm_apply_eq, sum_ite_eq', mem_univ, if_true] at h
  rw [← h]
  have hz : ∀ (v : Fin n → ℤ) (o : ℤ), o ≠ 0 → o ≠ 1 →
      H.markedOp σ z p (v, o) = 0 ∧ H.markedCellOp σ z p f (v, o) = 0 := by
    intro v o h0 h1
    constructor <;>
    · refine lhom_ext_single_one fun x m => ?_
      simp only [markedOp, markedCellOp, weightedChainOp_single, LinearMap.zero_apply]
      refine sum_eq_zero fun r _ => if_neg fun hr => ?_
      have := congrArg Prod.snd hr
      rcases r.rect.chain_eq_zero_or_eq_one z with e | e <;>
        simp only [markKind, e] at this <;> omega
  simp only [sum_insert (show (0 : ℤ) ∉ ({1, 2} : Finset ℤ) by simp),
    sum_pair (show (1 : ℤ) ≠ 2 by simp), sum_pair (show (0 : ℤ) ≠ 1 by simp),
    Prod.mk_sub_mk, sub_zero, sub_self, show (2 : ℤ) - 1 = 1 from rfl,
    (hz _ (2 : ℤ) (by simp) (by simp)).1, (hz _ (2 : ℤ) (by simp) (by simp)).2,
    (hz _ ((0 : ℤ) - 1) (by simp) (by simp)).1, (hz _ ((0 : ℤ) - 1) (by simp) (by simp)).2,
    LinearMap.zero_comp, add_zero, LinearMap.comp_add, LinearMap.add_comp]
  abel

/-- The weighted count of a diagram by its parts without and with the variable of `p`. -/
theorem cellOp_eq_markedCellOp_add :
    H.cellOp ∅ f = H.markedCellOp H.X (p, H.O p) p f (0, 0) +
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) p ∘ₗ H.markedCellOp H.X (p, H.O p) p f (0, 1) := by
  refine lhom_ext_single_one fun x m => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, cellOp, markOp_single, markedCellOp, markedCellOp,
    weightedChainOp_single, weightedChainOp_single, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [if_true, markTerm_eq_ite, chainTermOn,
    if_pos (show ∀ c : Fin n, c ∈ (∅ : Finset (Fin n)) →
      Function.update r.rect.chain (p, H.O p) 0 (c, H.X c) = 0 from
      fun c hc => absurd hc (Finset.notMem_empty c))]
  by_cases hv : (fun i => r.rect.chain (i, H.X i)) = 0
  · rw [if_pos (show H.ChainCond ∅ 0 r.rect.chain from
      ⟨hv, fun i hi => absurd hi (Finset.notMem_empty i)⟩)]
    rcases r.rect.chain_eq_zero_or_eq_one (p, H.O p) with h | h
    · rw [if_pos (show markKind H.X (p, H.O p) r.rect.chain = (0, 0) from Prod.ext hv h),
        if_neg (fun h' => zero_ne_one (h.symm.trans (congrArg Prod.snd h'))), map_zero, add_zero,
        Function.update_eq_self_iff.2 h.symm]
    · rw [if_neg (fun h' => one_ne_zero (h.symm.trans (congrArg Prod.snd h'))),
        if_pos (show markKind H.X (p, H.O p) r.rect.chain = (0, 1) from Prod.ext hv h), zero_add,
        map_smul, mulVar_single, add_assoc]
      congr 4
      funext i
      simp only [chainExponent, Pi.add_apply]
      rcases eq_or_ne i p with rfl | hi
      · simp [h]
      · rw [Function.update_of_ne (fun e => hi (congrArg Prod.fst e)), Pi.single_eq_of_ne hi,
          add_zero]
  · rw [if_neg (fun h => hv h.1), if_neg (fun h => hv (congrArg Prod.fst h)),
      if_neg (fun h => hv (congrArg Prod.fst h)), smul_zero, map_zero, add_zero]

end Diagram

end Grid

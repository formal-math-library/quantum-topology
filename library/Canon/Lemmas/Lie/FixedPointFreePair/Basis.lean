/-
A simple Lie algebra with commuting automorphisms without a common fixed vector is special linear.
-/
import Mathlib.Algebra.Lie.Basis.Basic
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieAlgebra.Classification.OrthogonalTransport
import Canon.Lemmas.Lie.FixedPointFreePair.CycleForm
import Canon.Lemmas.Lie.FixedPointFreePair.Top

/-!
# Simple algebras with a pair of automorphisms without common fixed vectors

An element of the fixed subalgebra separates one simple weight from the others.  Its top
eigenspace is a line, so the chain that is left on removing that weight from the cycle generates
the algebra, which is then special linear.

## Main definitions

* `LieAlgebra.FixedPointFreePair.Cycle`: the cycle of simple weights, as data.

## Main results

* `LieAlgebra.exists_equiv_sl_of_forall_eq_zero`: a simple algebra with two commuting
  automorphisms without common nonzero fixed vector is special linear.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

namespace FixedPointFreePair

/-- An enumeration of the simple weights along their cycle. -/
structure Cycle (P : FixedPointFreePair g) where
  /-- The number of simple weights, less two. -/
  N : ℕ
  /-- The simple weights in cyclic order. -/
  v : ZMod (N + 2) → g × ℤ
  isSimpleWeight : ∀ i, P.IsSimpleWeight (v i)
  mem_range : ∀ q, P.IsSimpleWeight q → q ∈ Set.range v
  pairing : ∀ i k, 2 * killingForm ℂ g (v i).1 (v k).1 = cycleMatrix i k * killingForm ℂ g (v 0).1
      (v 0).1

variable [FiniteDimensional ℂ g] [IsSimple ℂ g]

theorem nonempty_cycle (P : FixedPointFreePair g) : Nonempty P.Cycle := by
  obtain ⟨N, v, -, h2, h3, h4⟩ := P.exists_cycle
  exact ⟨⟨N, v, h2, h3, h4⟩⟩

namespace Cycle

variable {P : FixedPointFreePair g} (C : P.Cycle)

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
theorem mem_fixed (i : ZMod (C.N + 2)) : (C.v i).1 ∈ P.fixed := (C.isSimpleWeight i).2.1.1.1

theorem norm_ne_zero : killingForm ℂ g (C.v 0).1 (C.v 0).1 ≠ 0 :=
  P.killingForm_self_ne_zero (C.isSimpleWeight 0).2.1.1 (C.isSimpleWeight 0).1

theorem norm_eq (i : ZMod (C.N + 2)) : killingForm ℂ g (C.v i).1 (C.v i).1 =
    killingForm ℂ g (C.v 0).1 (C.v 0).1 :=
  P.killingForm_self_eq (C.isSimpleWeight 0) (C.isSimpleWeight i)

/-- An element of the fixed subalgebra orthogonal to the simple weights is zero. -/
theorem eq_zero_of_forall {t : g} (ht : t ∈ P.fixed) (h : ∀ i, killingForm ℂ g t (C.v i).1 = 0) : t
    = 0 := by
  let N : LieSubalgebra ℂ g :=
    { LinearMap.ker (ad ℂ g t) with
      lie_mem' := fun {a b} (ha : ⁅t, a⁆ = 0) (hb : ⁅t, b⁆ = 0) =>
        show ⁅t, ⁅a, b⁆⁆ = 0 by rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero] }
  have hN : N = ⊤ := P.eq_top_of_simple_le fun q hq u hu => by
    obtain ⟨i, rfl⟩ := C.mem_range q hq
    change ⁅t, u⁆ = 0
    rw [(P.mem_space.1 hu).2 t ht, LieModule.traceForm_comm, h i, zero_smul]
  refine eq_of_forall_lie_eq fun y => ?_
  rw [zero_lie]
  exact (hN ▸ LieSubalgebra.mem_top y : y ∈ N)

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- The pairing of a combination of simple weights with a simple weight. -/
theorem killingForm_sum (c : ZMod (C.N + 2) → ℂ) (k : ZMod (C.N + 2)) :
    2 * killingForm ℂ g (∑ i, c i • (C.v i).1) (C.v k).1 =
      (∑ i, (cycleMatrix i k : ℂ) * c i) * killingForm ℂ g (C.v 0).1 (C.v 0).1 := by
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, C.pairing]
  ring

theorem sum_eq_zero : ∑ i, (C.v i).1 = 0 := by
  refine C.eq_zero_of_forall (sum_mem fun i _ => C.mem_fixed i) fun k => ?_
  have h := C.killingForm_sum (fun _ => 1) k
  rw [sum_cycleMatrix_mul] at h
  norm_num at h
  rw [map_sum, LinearMap.sum_apply]
  exact h

/-- The simple weights other than the first are independent. -/
theorem linearIndependent_node :
    LinearIndependent ℂ fun k : Fin (C.N + 1) => (C.v (node k)).1 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set c' : ZMod (C.N + 2) → ℂ := fun i => ∑ k, if node k = i then c k else 0 with hc'
  have h0 : c' 0 = 0 := Finset.sum_eq_zero fun k _ => if_neg (node_ne_zero k)
  have hsum : ∑ i, c' i • (C.v i).1 = 0 := by
    simp only [hc', Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simpa using hc
  have hker := cycle_kernel h0 fun k _ => by
    have h := C.killingForm_sum c' k
    rw [hsum, map_zero, LinearMap.zero_apply, mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right C.norm_ne_zero
  intro k
  have := congrFun hker (node k)
  simpa [hc', node_injective.eq_iff] using this

/-- An element of the fixed subalgebra separating the first simple weight from the others. -/
theorem exists_separating : ∃ x ∈ P.fixed,
    ∀ i, killingForm ℂ g (C.v i).1 x = (if i = 0 then (C.N + 2 : ℂ) else 0) - 1 := by
  set q : Fin (C.N + 1) → P.fixed.toSubmodule := fun k => ⟨(C.v (node k)).1, C.mem_fixed _⟩
  have hq : LinearIndependent ℂ q :=
    LinearIndependent.of_comp P.fixed.toSubmodule.subtype C.linearIndependent_node
  obtain ⟨l, hl⟩ := LinearMap.exists_extend
    ((Basis.span hq).constr ℂ fun _ => (-1 : ℂ))
  have hnd : (LinearMap.BilinForm.restrict (killingForm ℂ g) P.fixed.toSubmodule).Nondegenerate :=
      by
    refine ⟨fun x h => Subtype.ext (P.eq_zero_of_forall_killingForm x.2 fun y hy => h ⟨y, hy⟩),
      fun x h => Subtype.ext (P.eq_zero_of_forall_killingForm x.2 fun y hy => ?_)⟩
    rw [LieModule.traceForm_comm]
    exact h ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective l
  have hk : ∀ k, killingForm ℂ g (C.v (node k)).1 (x : g) = -1 := fun k => by
    rw [LieModule.traceForm_comm, show killingForm ℂ g (x : g) (C.v (node k)).1 = l (q k) from
      LinearMap.congr_fun hx (q k)]
    have := LinearMap.congr_fun hl ((Basis.span hq) k)
    rw [LinearMap.comp_apply, Basis.constr_basis] at this
    simpa [Basis.span_apply] using this
  refine ⟨x, x.2, fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rw [if_pos rfl]
    have h : ∑ j, killingForm ℂ g (C.v j).1 (x : g) = 0 := by
      rw [← LinearMap.sum_apply, ← map_sum, C.sum_eq_zero, map_zero, LinearMap.zero_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (C.N + 2))),
      Finset.sum_congr rfl fun j hj => show killingForm ℂ g (C.v j).1 (x : g) = -1 by
        obtain ⟨k, rfl⟩ := exists_node_eq (Finset.ne_of_mem_erase hj)
        exact hk k,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card] at h
    simp at h
    linear_combination h
  · obtain ⟨k, rfl⟩ := exists_node_eq hi
    rw [hk, if_neg hi]
    ring

/-- A nonzero weight is an integral combination of the simple ones, of the same norm. -/
theorem exists_eq_sum {t : g} {j : ℤ} (h : P.IsWeight t j) (h0 : t ≠ 0) :
    ∃ n : ZMod (C.N + 2) → ℤ, t = ∑ i, n i • (C.v i).1 ∧ killingForm ℂ g t t =
        killingForm ℂ g (C.v 0).1 (C.v 0).1 := by
  classical
  obtain ⟨i, -, hpos⟩ := P.exists_isPositive h
  refine P.induction_positive (a := (t, i)) (p := fun a => ∃ n : ZMod (C.N + 2) → ℤ,
    a.1 = ∑ i, n i • (C.v i).1 ∧ killingForm ℂ g a.1 a.1 = killingForm ℂ g (C.v 0).1 (C.v 0).1) ?_
        ?_ hpos h0
  · intro q hq
    obtain ⟨k, rfl⟩ := C.mem_range q hq
    exact ⟨fun l => if l = k then 1 else 0, by simp [ite_smul], C.norm_eq k⟩
  · rintro a q m - hq - hnorm ⟨n, hn, hn'⟩
    obtain ⟨k, rfl⟩ := C.mem_range q hq
    refine ⟨fun l => n l + if l = k then (m : ℤ) else 0, ?_, by rw [← hn', ← hnorm]⟩
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← hn, sub_add_cancel]

/-- The separating element takes integral values on the weights, zero only on the zero weight. -/
theorem exists_value {x : g}
    (hx : ∀ i, killingForm ℂ g (C.v i).1 x = (if i = 0 then (C.N + 2 : ℂ) else 0) - 1) {t : g}
        {j : ℤ}
    (h : P.IsWeight t j) : ∃ m : ℤ, killingForm ℂ g t x = m ∧ m ≤ C.N + 1 ∧ (m = 0 → t = 0) := by
  by_cases h0 : t = 0
  · exact ⟨0, by simp [h0], by positivity, fun _ => h0⟩
  obtain ⟨n, rfl, hn⟩ := C.exists_eq_sum h h0
  have hform : ∑ i, (n i - n (i + 1)) ^ 2 = 2 := by
    rw [← sum_sum_cycleMatrix_mul]
    apply Int.cast_injective (α := ℂ)
    refine mul_right_cancel₀ C.norm_ne_zero ?_
    calc ((∑ i, ∑ k, n i * n k * cycleMatrix i k : ℤ) : ℂ) * killingForm ℂ g (C.v 0).1 (C.v 0).1
        = ∑ i, ∑ k, (n i : ℂ) * n k * (2 * killingForm ℂ g (C.v i).1 (C.v k).1) := by
          push_cast
          simp only [Finset.sum_mul, C.pairing, mul_assoc]
      _ = 2 * killingForm ℂ g (∑ i, n i • (C.v i).1) (∑ k, n k • (C.v k).1) := by
          simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ((2 : ℤ) : ℂ) * killingForm ℂ g (C.v 0).1 (C.v 0).1 := by rw [hn, Int.cast_ofNat]
  obtain ⟨hne, hle⟩ := cycle_bound hform
  refine ⟨-∑ i, (n i - n 0), ?_, by omega, fun e => absurd (neg_eq_zero.1 e) hne⟩
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hx, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, ZMod.card]
  push_cast
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- The spectrum of the separating element. -/
theorem iSup_eigenspace {x : g} (hx' : x ∈ P.fixed)
    (hx : ∀ i, killingForm ℂ g (C.v i).1 x = (if i = 0 then (C.N + 2 : ℂ) else 0) - 1) :
    ⨆ (n : ℤ) (_ : n ≤ C.N + 1), eigenspace (ad ℂ g x) (n : ℂ) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  induction v using P.induction_space with
  | h0 => exact zero_mem _
  | hadd u w h1 h2 => exact add_mem h1 h2
  | h t ht j u hu =>
    rcases eq_or_ne u 0 with rfl | hu0
    · exact zero_mem _
    obtain ⟨m, hm, hle, -⟩ := C.exists_value hx (P.isWeight_of_mem ht hu hu0)
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hle (mem_eigenspace_iff.2 ?_))
    rw [ad_apply, (P.mem_space.1 hu).2 x hx', hm]

/-- What commutes with the separating element commutes with the fixed subalgebra. -/
theorem lie_eq_zero_of_mem_eigenspace {x : g} (hx' : x ∈ P.fixed)
    (hx : ∀ i, killingForm ℂ g (C.v i).1 x = (if i = 0 then (C.N + 2 : ℂ) else 0) - 1) {y v : g}
    (hy : y ∈ P.fixed) (hv : v ∈ eigenspace (ad ℂ g x) 0) : ⁅y, v⁆ = 0 := by
  classical
  set F : ℂ → Submodule ℂ g := fun a =>
    ⨆ (t : P.fixed) (j : ℤ) (_ : killingForm ℂ g (t : g) x = a), P.space t j with hF
  have hle : ∀ a, F a ≤ eigenspace (ad ℂ g x) a := fun a =>
    iSup_le fun t => iSup_le fun j => iSup_le fun e u hu => mem_eigenspace_iff.2 (by
      rw [ad_apply, (P.mem_space.1 hu).2 x hx', e])
  have htop : ⨆ a, F a = ⊤ := eq_top_iff.2 (P.iSup_space.ge.trans (iSup_le fun t => iSup_le fun j =>
    le_iSup_of_le (killingForm ℂ g (t : g) x) (le_iSup_of_le t
        (le_iSup_of_le j (le_iSup_of_le rfl le_rfl)))))
  rw [← Submodule.eq_of_le_of_iSupIndep hle htop (eigenspaces_iSupIndep _) 0] at hv
  induction hv using Submodule.iSup_induction' with
  | mem t u hu =>
    induction hu using Submodule.iSup_induction' with
    | mem j w hw =>
      by_cases e : killingForm ℂ g (t : g) x = 0
      · rw [iSup_pos e] at hw
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        obtain ⟨m, hm, -, hm'⟩ := C.exists_value hx (P.isWeight_of_mem t.2 hw hw0)
        rw [hm' (by rw [e] at hm; exact_mod_cast hm.symm)] at hw
        rw [(P.mem_space.1 hw).2 y hy]
        simp
      · rw [iSup_neg e, Submodule.mem_bot] at hw
        simp [hw]
    | zero => simp
    | add u w _ _ h1 h2 => simp [lie_add, h1, h2]
  | zero => simp
  | add u w _ _ h1 h2 => simp [lie_add, h1, h2]

/-- The centraliser of the separating element is solvable. -/
theorem isSolvable_centralizer {x : g} (hx' : x ∈ P.fixed)
    (hx : ∀ i, killingForm ℂ g (C.v i).1 x = (if i = 0 then (C.N + 2 : ℂ) else 0) - 1)
    (K : LieSubalgebra ℂ g) (hK : K.toSubmodule = eigenspace (ad ℂ g x) 0) : IsSolvable K := by
  have hmem : ∀ u, u ∈ K ↔ ⁅x, u⁆ = 0 := fun u => by
    rw [← LieSubalgebra.mem_toSubmodule, hK, mem_eigenspace_iff, ad_apply, zero_smul]
  have hA : ∀ u ∈ K, P.A u ∈ K := fun u hu => by
    rw [hmem] at hu ⊢
    rw [← P.mem_fixed.1 hx', ← LieEquiv.coe_toLieHom, ← LieHom.map_lie, hu, map_zero]
  let φ : K →ₗ⁅ℂ⁆ K :=
    { toFun := fun u => ⟨P.A u, hA u u.2⟩
      map_add' := fun u w => Subtype.ext (by simp)
      map_smul' := fun c u => Subtype.ext (by simp)
      map_lie' := fun {u w} => Subtype.ext (P.A.toLieHom.map_lie (u : g) w) }
  refine isSolvable_of_forall_apply_eq_self φ
    (fun u w e => Subtype.ext (P.A.injective (congrArg Subtype.val e))) fun z hz hφ => ?_
  have hz' : z ∈ Submodule.span ℂ {⁅u, w⁆ | (u : K) (w : K)} := by
    rw [← coe_derivedSeries_one_eq]; exact hz
  refine Subtype.ext (P.eq_zero_of_forall_killingForm (P.mem_fixed.2 (congrArg Subtype.val hφ))
    fun y hy => ?_)
  clear hφ hz
  induction hz' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, b, rfl⟩ := hw
    rw [LieSubalgebra.coe_bracket, LieModule.traceForm_apply_lie_apply, ← lie_skew (b : g) y,
      C.lie_eq_zero_of_mem_eigenspace hx' hx hy (hK ▸ b.2), neg_zero, map_zero]
  | zero => simp
  | add u w _ _ h1 h2 => simp [map_add, h1, h2]
  | smul c u _ h1 => simp [map_smul, h1]

/-- The chain of the lowering operators reaches the space of the remaining simple weight. -/
theorem exists_top {x : g} (hx' : x ∈ P.fixed)
    (hx : ∀ i, killingForm ℂ g (C.v i).1 x = (if i = 0 then (C.N + 2 : ℂ) else 0) - 1)
    {e f : Fin (C.N + 1) → g}
    (hf : ∀ k, f k ∈ P.space (-(C.v (node k)).1) (-(C.v (node k)).2))
    (hsl : ∀ k, IsSl2Triple (coroot (C.v (node k)).1) (e k) (f k)) :
    ∃ z ∈ LieSubalgebra.lieSpan ℂ g (Set.range f), z ≠ 0 ∧
      z ∈ eigenspace (ad ℂ g x) ((C.N + 1 : ℤ) : ℂ) := by
  set K := LieSubalgebra.lieSpan ℂ g (Set.range f)
  suffices h : ∀ j ≤ C.N, ∃ z ∈ K, z ≠ 0 ∧ ∃ t d, t ∈ P.fixed ∧ z ∈ P.space t d ∧
      killingForm ℂ g t x = j + 1 ∧ ∀ k : Fin (C.N + 1), k.val < C.N - j →
        2 * killingForm ℂ g t (C.v (node k)).1 =
          (if k.val + 1 = C.N - j then 1 else 0) * killingForm ℂ g (C.v 0).1 (C.v 0).1 by
    obtain ⟨z, hzK, hz0, t, d, -, hz, htx, -⟩ := h C.N le_rfl
    refine ⟨z, hzK, hz0, mem_eigenspace_iff.2 ?_⟩
    rw [ad_apply, (P.mem_space.1 hz).2 x hx', htx]
    push_cast
    rfl
  have hnode : ∀ k, killingForm ℂ g (C.v (node k)).1 x = -1 := fun k => by
    rw [hx, if_neg (node_ne_zero k)]; ring
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨f (Fin.last C.N), LieSubalgebra.subset_lieSpan ⟨_, rfl⟩, (hsl _).f_ne_zero, _, _,
      neg_mem (C.mem_fixed _), hf _, ?_, fun k hk => ?_⟩
    · rw [map_neg, LinearMap.neg_apply, hnode]; simp
    · rw [map_neg, LinearMap.neg_apply, mul_neg, C.pairing, ← neg_mul, ← Int.cast_neg,
        cycleMatrix_succ]
      congr 1
      simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Nat.sub_zero] at hk ⊢
      split_ifs <;> first | omega | norm_num
  | succ j ih =>
    intro hj
    obtain ⟨z, hzK, hz0, t, d, ht, hz, htx, hpair⟩ := ih (by omega)
    set a : Fin (C.N + 1) := ⟨C.N - j - 1, by omega⟩ with ha
    have hc : 2 * killingForm ℂ g t (C.v (node a)).1 = (1 : ℕ) * killingForm ℂ g (C.v (node a)).1
        (C.v (node a)).1 := by
      rw [hpair a (by simp only [ha]; omega), if_pos (by simp only [ha]; omega), C.norm_eq (node a),
        Nat.cast_one]
    have hs := C.isSimpleWeight (node a)
    have hm := P.pow_ad_mem_space_sub (hf a) hz 1
    have hne := P.pow_ad_ne_zero hs.2.1.1 hs.1 (hsl a) hz hz0 hc le_rfl
    rw [pow_one, ad_apply] at hm hne
    refine ⟨⁅f a, z⁆, K.lie_mem (LieSubalgebra.subset_lieSpan ⟨a, rfl⟩) hzK, hne, _, _,
      sub_mem ht (zsmul_mem (C.mem_fixed _) _), hm, ?_, fun k hk => ?_⟩
    · rw [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, htx, hnode]
      push_cast
      simp
    · rw [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, Nat.cast_one, one_smul,
        mul_sub, hpair k (by omega), C.pairing, ← sub_mul, cycleMatrix_succ]
      congr 1
      simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, ha]
      split_ifs <;> first | omega | norm_num

/-- The algebra is special linear. -/
theorem nonempty_equiv_sl :
    Nonempty (g ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin (C.N + 1 + 1)) ℂ) := by
  classical
  have hex : ∀ k : Fin (C.N + 1), ∃ e f, e ∈ P.space (C.v (node k)).1 (C.v (node k)).2 ∧
      f ∈ P.space (-(C.v (node k)).1) (-(C.v (node k)).2) ∧
      IsSl2Triple (coroot (C.v (node k)).1) e f := fun k => by
    have hs := C.isSimpleWeight (node k)
    obtain ⟨e, he, he0⟩ := hs.2.1.1.exists_mem
    obtain ⟨f, hf, hsl⟩ := P.exists_isSl2Triple hs.2.1.1 hs.1 he he0
    exact ⟨e, f, he, hf, hsl⟩
  choose e f he hf hsl using hex
  have hlie : ∀ i k, ⁅coroot (C.v (node k)).1, e i⁆ = (CartanMatrix.A (C.N + 1) i k) • e i :=
    fun i k => by
      rw [P.lie_coroot (C.mem_fixed _) (he i), C.pairing, C.norm_eq (node k), mul_div_assoc,
        div_self C.norm_ne_zero, mul_one, cycleMatrix_succ, Int.cast_smul_eq_zsmul]
  have hlief : ∀ i k, ⁅coroot (C.v (node k)).1, f i⁆ = -(CartanMatrix.A (C.N + 1) i k) • f i :=
    fun i k => by
      rw [P.lie_coroot (C.mem_fixed _) (hf i), map_neg, LinearMap.neg_apply, mul_neg, C.pairing,
        C.norm_eq (node k), neg_div, mul_div_assoc, div_self C.norm_ne_zero, mul_one,
        cycleMatrix_succ, ← Int.cast_neg, Int.cast_smul_eq_zsmul]
  obtain ⟨x, hx', hx⟩ := C.exists_separating
  obtain ⟨z, hzK, hz0, hz⟩ := C.exists_top hx' hx hf hsl
  have hspan : LieSubalgebra.lieSpan ℂ g (Set.range e ∪ Set.range f) = ⊤ :=
    P.eq_top_of_simple_le fun q hq w hw => by
      obtain ⟨i, rfl⟩ := C.mem_range q hq
      rcases eq_or_ne i 0 with rfl | hi
      · have hw' : w ∈ eigenspace (ad ℂ g x) ((C.N + 1 : ℤ) : ℂ) := mem_eigenspace_iff.2 (by
          rw [ad_apply, (P.mem_space.1 hw).2 x hx', hx, if_pos rfl]
          congr 1
          push_cast
          ring)
        obtain ⟨c, rfl⟩ := exists_eq_smul_of_top_eigenspace x
          (C.iSup_eigenspace hx' hx) (C.isSolvable_centralizer hx' hx) hz hz0 hw'
        exact Submodule.smul_mem _ c (LieSubalgebra.lieSpan_mono Set.subset_union_right hzK)
      · obtain ⟨k, rfl⟩ := exists_node_eq hi
        obtain ⟨c, rfl⟩ := P.exists_eq_smul_of_simple (C.isSimpleWeight _) (he k)
          (hsl k).e_ne_zero hw
        exact Submodule.smul_mem _ c (LieSubalgebra.subset_lieSpan (Or.inl ⟨k, rfl⟩))
  have hdet : (CartanMatrix.A (C.N + 1)).Nondegenerate := by
    rw [Matrix.nondegenerate_iff_det_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨c, hc0, hc⟩
    set c' : ZMod (C.N + 2) → ℂ := fun i => ∑ k, if node k = i then (c k : ℂ) else 0 with hc'
    have h0 : c' 0 = 0 := Finset.sum_eq_zero fun k _ => if_neg (node_ne_zero k)
    have hker := cycle_kernel h0 fun l hl => by
      obtain ⟨i, rfl⟩ := exists_node_eq hl
      simp only [hc', Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, cycleMatrix_succ]
      have := congrArg (Int.cast (R := ℂ)) (congrFun hc i)
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Pi.zero_apply,
        Int.cast_zero] at this
      refine (Finset.sum_congr rfl fun k _ => ?_).trans this
      rw [show CartanMatrix.A (C.N + 1) k i = CartanMatrix.A (C.N + 1) i k from
        (CartanMatrix.A_isSymm (C.N + 1)).apply i k]
    refine hc0 (funext fun k => ?_)
    have := congrFun hker (node k)
    simpa [hc', node_injective.eq_iff] using this
  let b : LieAlgebra.Basis (Fin (C.N + 1))
      (LieSubalgebra.lieSpan ℂ g (Set.range fun k => coroot (C.v (node k)).1)) :=
    { A := CartanMatrix.A (C.N + 1)
      h := fun k => coroot (C.v (node k)).1
      e := e
      f := f
      cartan_eq_lieSpan := rfl
      span_ef := hspan
      linInd := by
        have h := C.linearIndependent_node.units_smul fun k =>
          Units.mk0 (2 / killingForm ℂ g (C.v (node k)).1 (C.v (node k)).1)
            (div_ne_zero two_ne_zero (by rw [C.norm_eq]; exact C.norm_ne_zero))
        exact h
      nondegen := hdet
      sl2 := hsl
      lie_h_h := fun i k =>
        P.lie_eq_zero (P.coroot_mem_fixed (C.mem_fixed _)) (P.coroot_mem_fixed (C.mem_fixed _))
      lie_h_e := hlie
      lie_h_f := hlief
      lie_e_f_ne := fun i k hik => by
        by_contra h
        have hm := P.lie_mem_space (he i) (hf k)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hm
        refine (C.isSimpleWeight (node k)).not_isWeight_sub (C.isSimpleWeight (node i))
          (fun e => ?_) (P.isWeight_of_mem (sub_mem (C.mem_fixed _) (C.mem_fixed _)) hm h)
        have := C.pairing (node i) (node k)
        have h1 := congrArg Prod.fst e
        rw [h1, C.norm_eq, cycleMatrix_succ] at this
        have h2 : (2 : ℂ) = (CartanMatrix.A (C.N + 1) i k : ℂ) :=
          mul_right_cancel₀ C.norm_ne_zero this
        have h3 := CartanMatrix.A_apply_le_zero_of_ne (C.N + 1) i k hik
        have h4 : (2 : ℤ) = CartanMatrix.A (C.N + 1) i k := by exact_mod_cast h2
        omega }
  obtain ⟨H₂, b₂, hb₂⟩ := SpecialLinear.exists_basis_cartanMatrix_A ℂ (C.N + 1)
  exact b.nonempty_lieEquiv_sl (Equiv.refl _) (by simp [b]) (by omega) b₂ hb₂

end Cycle

end FixedPointFreePair

/-- A finite dimensional simple complex Lie algebra with two commuting automorphisms without a
common nonzero fixed vector is a special linear algebra. -/
theorem exists_equiv_sl_of_forall_eq_zero [FiniteDimensional ℂ g] [IsSimple ℂ g]
    (A B : g ≃ₗ⁅ℂ⁆ g) (hcomm : ∀ x, A (B x) = B (A x))
    (hfree : ∀ x, A x = x → B x = x → x = 0) :
    ∃ n : ℕ, 2 ≤ n ∧ Nonempty (g ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n) ℂ) := by
  obtain ⟨S, m, hm, hSm, hSB, hSfree⟩ := A.exists_pow_eq_one_of_forall_eq_zero B hcomm hfree
  obtain ⟨C⟩ := FixedPointFreePair.nonempty_cycle ⟨S, B, m, hm, hSm, hSB, hSfree⟩
  exact ⟨C.N + 1 + 1, by omega, C.nonempty_equiv_sl⟩

end LieAlgebra

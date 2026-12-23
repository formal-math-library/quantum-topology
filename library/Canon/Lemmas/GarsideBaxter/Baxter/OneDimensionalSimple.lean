import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Borel.Exchange
import Canon.Lemmas.GarsideBaxter.Borel.Existence
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Borel.TriangularProduct

/-!
# The simple modules of constant ℓ-weight

In the simple module of a constant highest ℓ-weight the modes `x^-_{i,r}`, `r ≥ 1`, give the top
vector images that every `x^+_{l,s}` kills, and longer products of lowering generators land below
the simple roots. So by induction on the depth every weight space below the top is zero: the module
is one-dimensional. As such simple modules exist, `[ω]` exists for every weight `ω`.

## Main statements

* `GarsideBaxter.Baxter.finrank_eq_one_of_constant`
* `GarsideBaxter.Baxter.exists_constant_finrank_one`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open QuantumAffine.Borel (IsSimpleOfLWeight IsCategoryO constantLWeight weightSpace)
open Borel (act xPlus phiPlus rootWeight strictBelow loweringPart)
open _root_.QuantumAffine (adWeight mem_adWeight mul_mem_adWeight)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A product of lowering generators has the weight `-n` for an `n` at least as deep as the
product is long. -/
theorem exists_weight_of_prod (l : List (QuantumLoop C q))
    (hl : ∀ y ∈ l, y ∈ Borel.loweringGenerators C q) :
    ∃ n : I → ℕ, l.length ≤ ∑ i, n i ∧
      l.prod ∈ adWeight C (qPow C q) (Borel.loopK C q) (fun a => -(n a : ℤ)) := by
  induction l with
  | nil => exact ⟨0, by simp, mem_adWeight.2 fun i => by simp [C.toWeight_apply]⟩
  | cons y l ih =>
    obtain ⟨n, hn, hw⟩ := Borel.loweringGenerators_weight (hl y List.mem_cons_self)
    obtain ⟨m, hm, hw'⟩ := ih fun z hz => hl z (List.mem_cons_of_mem y hz)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hn
    refine ⟨n + m, ?_, ?_⟩
    · have : n a ≤ ∑ i, n i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
      simp only [Pi.add_apply, Finset.sum_add_distrib, List.length_cons]
      simp only [Pi.zero_apply] at ha
      omega
    · rw [List.prod_cons, show (fun i => -(((n + m) i : ℕ) : ℤ)) =
        (fun i => -(n i : ℤ)) + fun i => -(m i : ℤ) by funext i; simp [add_comm]]
      exact mul_mem_adWeight hw hw'

/-- A weight `-n` of depth at least two moved up by a simple root is not zero. -/
theorem mul_rootWeight_ne (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (ω : I → ℂˣ)
    {n : I → ℕ} (hn : 2 ≤ ∑ i, n i) (l : I) :
    ω * rootWeight C q (fun a => -(n a : ℤ)) * rootWeight C q (Pi.single l 1) ≠ ω := by
  intro h
  rw [mul_assoc, mul_eq_left, ← Borel.rootWeight_add, ← Borel.rootWeight_zero (C := C) (q := q)]
    at h
  have h' := congrArg (fun f : I → ℤ => ∑ i, f i) (Borel.rootWeight_injective hfin hq h)
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, Pi.zero_apply,
    Finset.sum_const_zero, Finset.sum_pi_single', Finset.mem_univ, if_true, ← Nat.cast_sum] at h'
  omega

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hfin hind hq

/-- **The simple module of a constant highest ℓ-weight is one-dimensional.** -/
theorem finrank_eq_one_of_constant {ω : I → ℂˣ}
    (hV : IsSimpleOfLWeight C q V (constantLWeight ω)) : finrank ℂ V = 1 := by
  have := hV.1
  have := IsSimpleModule.nontrivial (borel C q) V
  have hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => Borel.phi_mem_borel hfin hind hq i m
  obtain ⟨ω', v, hv, hspan, hω', hω, hxv, hphi, htop⟩ :=
    Borel.exists_highestVector hfin hind hq hV.2
  obtain rfl : ω = ω' := funext fun i => Units.ext (by simp [hω' i, constantLWeight])
  have hsucc : ∀ i (m : ℕ), phiPlus C q V i (m + 1) v = 0 := fun i m => by
    rw [hphi]
    simp [constantLWeight]
  have horb : ∀ u : V, ∃ g ∈ loweringPart C q, u = act C q V g v := fun u => by
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : u ∈ Submodule.span (borel C q) {v})
    obtain ⟨g, hg, h⟩ := Borel.exists_act_eq_act_loweringPart hfin hind hq (fun i => hxv i 0)
      (fun i m => ⟨_, hphi i m⟩) b.2
    exact ⟨g, hg, by rw [← h, Borel.act_apply b.2]⟩
  have hout : ∀ μ, μ ≠ ω → (∀ n : I → ℕ, n ≠ 0 →
      μ ≠ ω * rootWeight C q (-fun i => (n i : ℤ))) → weightSpace C q V μ = ⊥ := by
    intro μ h1 h2
    by_contra h
    obtain ⟨n, hn⟩ := Borel.below_of_weightSpace_ne_bot hω htop h
    refine h2 n ?_ (by rw [hn, Borel.rootWeight_neg, mul_inv_cancel_right])
    rintro rfl
    exact h1 (by rw [hn, show (fun i => ((0 : I → ℕ) i : ℤ)) = 0 from rfl, Borel.rootWeight_zero,
      mul_one])
  set T : Submodule ℂ V := ⨆ μ, ⨆ _ : μ ≠ ω, weightSpace C q V μ
  have hxmem : ∀ (l : I) (r : ℕ) {μ : I → ℂˣ} {u : V}, u ∈ weightSpace C q V μ →
      xPlus C q V l r u ∈ weightSpace C q V (μ * rootWeight C q (Pi.single l 1)) :=
    fun l r _ _ => Borel.xPlus_apply_mem_weightSpace
      (Borel.xPlus_mem_borel hfin hind hq l (Int.natCast_nonneg r))
  have hT : ∀ g ∈ loweringPart C q, ∀ (l : I) (r : ℕ), xPlus C q V l r (act C q V g v) ∈ T := by
    intro g hg
    have hG := Borel.loweringPart_le_borel hfin hind hq
    rw [loweringPart, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hg
    suffices g ∈ borel C q ∧ ∀ (l : I) (r : ℕ), xPlus C q V l r (act C q V g v) ∈ T from this.2
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
      have hmem : L.prod ∈ borel C q :=
        hG (list_prod_mem fun y hy => Algebra.subset_adjoin (hL y hy))
      refine ⟨hmem, fun l r => ?_⟩
      have deep : ∀ (n : I → ℕ), 2 ≤ ∑ i, n i →
          L.prod ∈ adWeight C (qPow C q) (Borel.loopK C q) (fun a => -(n a : ℤ)) →
          xPlus C q V l r (act C q V L.prod v) ∈ T := fun n hn hw =>
        Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (mul_rootWeight_ne hfin hq ω hn l)
          (hxmem l r (Borel.act_mem_weightSpace_of_mem_adWeight hmem hw hω)))
      have single : ∀ (j : I) (s : ℕ),
          xPlus C q V l r (act C q V (toLoop C q (x C q (-1) j (s + 1 : ℕ))) v) = 0 := by
        intro j s
        change (xPlus C q V l r * Borel.xMinus C q V j (s + 1 : ℕ)) v = 0
        rw [Borel.xPlus_mul_xMinus (fun i m => Borel.xPlus_mem_borel hfin hind hq i (by omega))
          (fun i m => Borel.xMinus_mem_borel hfin hind hq i (by omega)) hφ, LinearMap.add_apply,
          End.mul_apply, hxv, map_zero, zero_add]
        split_ifs
        · rw [LinearMap.smul_apply, ← add_assoc, hsucc, smul_zero]
        · rfl
      match L, hL with
      | [], _ => simp [hxv]
      | [y], hL =>
        rcases hL y List.mem_cons_self with ⟨j, s, hs, rfl⟩ | ⟨w, j, rfl⟩
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = ((m + 1 : ℕ) : ℤ) := ⟨s.toNat - 1, by omega⟩
          rw [List.prod_singleton, single]
          exact zero_mem T
        · rcases w with _ | ⟨b, w⟩
          · rw [List.prod_singleton, Borel.lowerWord_nil]
            have h0 : xPlus C q V l r (act C q V (toLoop C q (x C q (-1) j 1)) v) = 0 :=
              single j 0
            rw [h0]
            exact zero_mem T
          · refine deep (fun a => (b :: w).count a + if a = j then 1 else 0) ?_ ?_
            · have hb := Finset.single_le_sum (f := fun a => (b :: w).count a)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
              simp only [List.count_cons_self] at hb
              omega
            · rw [List.prod_singleton]
              convert Borel.lowerWord_mem_adWeight (C := C) (q := q) (b :: w) j using 2
              funext a
              simp [pathSum]
      | y :: z :: L', hL =>
        obtain ⟨n, hn, hw⟩ := exists_weight_of_prod _ hL
        exact deep n (le_trans (by simp) hn) hw
    | zero => exact ⟨zero_mem _, fun l r => by simp⟩
    | add a b _ _ ha hb =>
      exact ⟨add_mem ha.1 hb.1, fun l r => by
        rw [Borel.act_add ha.1 hb.1, LinearMap.add_apply, map_add]
        exact add_mem (ha.2 l r) (hb.2 l r)⟩
    | smul c a _ ha =>
      exact ⟨Subalgebra.smul_mem _ ha.1 c, fun l r => by
        rw [Borel.act_smul c ha.1, LinearMap.smul_apply, map_smul]
        exact T.smul_mem c (ha.2 l r)⟩
  have hbot : ∀ N, ∀ n : I → ℕ, n ≠ 0 → ∑ i, n i = N →
      weightSpace C q V (ω * rootWeight C q (-fun i => (n i : ℤ))) = ⊥ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro n hn hN
      refine eq_bot_iff.2 fun w hw => Borel.eq_zero_of_forall_xPlus hfin hind hq hv hω htop
        (fun h => hn ?_) hw fun l r => ?_
      · rw [mul_eq_left, ← Borel.rootWeight_zero (C := C) (q := q)] at h
        exact funext fun i => by simpa using congrFun (Borel.rootWeight_injective hfin hq h) i
      obtain ⟨g, hg, rfl⟩ := horb w
      have h1 := hxmem l r hw
      rw [mul_assoc, ← Borel.rootWeight_add] at h1
      by_cases hn' : ω * rootWeight C q ((-fun i => (n i : ℤ)) + Pi.single l 1) = ω
      · rw [hn'] at h1
        exact Submodule.disjoint_def.1 (Borel.iSupIndep_weightSpace C q V ω) _ h1 (hT g hg l r)
      refine (Submodule.eq_bot_iff _).1 ?_ _ h1
      by_cases hnl : n l = 0
      · refine hout _ hn' fun m _ h => ?_
        rw [mul_right_inj] at h
        have := congrFun (Borel.rootWeight_injective hfin hq h) l
        simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, hnl] at this
        omega
      set m := n - Pi.single l 1
      have hm : (-fun i => (n i : ℤ)) + Pi.single l 1 = -fun i => (m i : ℤ) := by
        funext i
        simp only [m, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      rw [hm] at hn' ⊢
      refine ih (∑ i, m i) ?_ m (fun h => hn' ?_) rfl
      · rw [← hN]
        exact Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _)
          ⟨l, Finset.mem_univ l, by simp [m]; omega⟩
      · simp [show (fun i => (m i : ℤ)) = 0 from funext fun i => by simp [h]]
  refine (finrank_eq_one_iff_of_nonzero' v hv).2 fun u => ?_
  refine Submodule.mem_span_singleton.1 ((htop.trans_le (sup_le le_rfl
    (iSup₂_le fun n hn => ?_)) : ⊤ ≤ ℂ ∙ v) Submodule.mem_top)
  rw [hbot _ n hn rfl]
  exact bot_le

omit [IsScalarTower ℂ (borel C q) V] in
/-- **The one-dimensional modules `[ω]` exist.** -/
theorem exists_constant_finrank_one (ω : I → ℂˣ) :
    ∃ M : ModuleCat.{0} (borel C q), IsCategoryO C q M ∧ finrank ℂ M = 1 ∧
      IsSimpleOfLWeight C q M (constantLWeight ω) := by
  obtain ⟨M, hM⟩ := Borel.exists_isSimpleOfLWeight (Borel.not_isOfFinOrder_qPow hq)
    (fun i m => Borel.phi_mem_borel hfin hind hq i m) (constantLWeight ω)
    fun i => by simp [constantLWeight]
  have h1 := finrank_eq_one_of_constant hfin hind hq hM
  exact ⟨M, isCategoryO_of_finrank_eq_one h1 (weightSpace_ne_bot_of_constant hM), h1, hM⟩

end GarsideBaxter.Baxter

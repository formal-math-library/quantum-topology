/-
The gap forms at the two punctures are independent, and the parameters form a cell.
-/
import Canon.Lemmas.FockGoncharov.PositiveTriples
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Pattern
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The cell of parameters

The vertex functions of the first face, the edge functions of the first diagonal, which joins the
puncture of the even vertices to itself, and those of the first pair of glued sides, which joins
the two punctures, already make the gaps at both punctures arbitrary.  So the coordinates with
equal positive gaps, together with a twist, are a Euclidean space.

## Main statements

* `GarsideBaxter.HigherTeichmuller.surjective_gapPair`
* `GarsideBaxter.HigherTeichmuller.nonempty_cellParam_homeomorph`
-/

open FockGoncharov

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The difference of the gaps, read with opposite orientations of the two boundary loops, and
the gaps at the puncture of the odd vertices. -/
def gapPair : CellCoord r m →ₗ[ℝ] (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ) :=
  (LinearMap.pi fun k => gapForm 0 k - gapForm 1 k.rev).prod (LinearMap.pi fun k => gapForm 1 k)

/-- The value of the two gaps. -/
theorem gapPair_apply (x : CellCoord r m) :
    gapPair x = (fun k => gapForm 0 k x - gapForm 1 k.rev x, fun k => gapForm 1 k x) :=
  rfl

/-- The coordinates that are zero except at one edge. -/
def edgeVector (e : CellEdge r) (y : Fin (m - 1) → ℝ) : CellCoord r m :=
  Sum.elim (fun _ => 0) fun i => if i.1 = e then y i.2 else 0

/-- The coordinate vector of one vertex function. -/
def vertexVector (f : CellFace r) (w : TripleIndex m) : CellCoord r m :=
  Sum.elim (fun i => if i = (f, w) then 1 else 0) fun _ => 0

/-- The gaps of an edge vector. -/
theorem gapForm_edgeVector (p : ℕ) (k : Fin (m - 1)) (e : CellEdge r) (y : Fin (m - 1) → ℝ) :
    gapForm p k (edgeVector e y) =
      (if cornerVertex (edgeSide (e, false)) % 2 = p then y k else 0) +
        if cornerVertex (edgeSide (e, true)) % 2 = p then y k.rev else 0 := by
  have hk := k.2
  have hside : ∀ q : CellFace r × Fin 3, sideLog q ((k : ℕ) + 1) (edgeVector e y) =
      if (sideEdge q).1 = e then (if (sideEdge q).2 then y k.rev else y k) else 0 := fun q => by
    rw [sideLog, dif_pos ⟨Nat.succ_pos _, by omega⟩, LinearMap.proj_apply]
    simp only [edgeVector, Sum.elim_inr]
    refine if_congr Iff.rfl ?_ rfl
    cases (sideEdge q).2 <;> simp only [if_true, if_false, Bool.false_eq_true]
    · rfl
    · refine congrArg y (Fin.ext ?_)
      simp only [Fin.val_rev]
      omega
  have hzero : ∀ q : CellFace r × Fin 3,
      ∑ w ∈ Finset.univ.filter (fun w : TripleIndex m => w.1 q.2 = (k : ℕ) + 1),
        edgeVector e y (.inl (q.1, w)) = 0 := fun q => Finset.sum_eq_zero fun w _ => rfl
  rw [gapForm, LinearMap.sum_apply]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.proj_apply, hside, hzero,
    add_zero]
  rw [cornersOfParity, Finset.sum_filter, ← Equiv.sum_comp (sideEquiv r).symm]
  simp only [sideEquiv, Equiv.coe_fn_symm_mk, sideEdge_edgeSide, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rw [Finset.sum_eq_single e (fun e' _ he' => by simp [he']) (by simp), add_comm]
  simp only [if_true, Bool.false_eq_true, if_false]

/-- The gaps of a vertex vector. -/
theorem gapForm_vertexVector (p : ℕ) (k : Fin (m - 1)) (f : CellFace r) (w : TripleIndex m) :
    gapForm p k (vertexVector f w) =
      ∑ j : Fin 3, if cornerVertex (f, j) % 2 = p then
        (if w.1 j = (k : ℕ) + 1 then 1 else 0) else 0 := by
  have hk := k.2
  have hside : ∀ q : CellFace r × Fin 3, sideLog q ((k : ℕ) + 1) (vertexVector f w) = 0 :=
    fun q => by rw [sideLog, dif_pos ⟨Nat.succ_pos _, by omega⟩]; rfl
  rw [gapForm, LinearMap.sum_apply]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.proj_apply, hside, zero_add]
  simp only [cornersOfParity, vertexVector, Sum.elim_inl,
    Prod.mk.injEq, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single f (fun f' _ hf' => by simp [hf']) (by simp)]
  refine Finset.sum_congr rfl fun j _ => if_congr Iff.rfl ?_ rfl
  simp only [true_and]
  rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [hw']) (by simp)]
  simp

/-- The first pair of glued sides joins the two punctures. -/
theorem cornerVertex_glued (r : ℕ) :
    cornerVertex (edgeSide ((.inr 0 : CellEdge r), false)) % 2 = 0 ∧
      cornerVertex (edgeSide ((.inr 0 : CellEdge r), true)) % 2 = 1 := by
  refine ⟨by simp [edgeSide, cornerVertex], ?_⟩
  rw [edgeSide, dif_neg (show ((0 : Fin (2 * r + 3)) : ℕ) ≠ 2 * r + 2 by simp),
    cornerVertex, if_neg (show (1 : Fin 3) ≠ 0 by decide), if_pos rfl]
  show (0 + (2 * r + 2) + 1) % 2 = 1
  omega

/-- The first diagonal returns to the puncture of the even vertices. -/
theorem cornerVertex_diagonal (r : ℕ) (b : Bool) :
    cornerVertex (edgeSide ((.inl ⟨0, by omega⟩ : CellEdge r), b)) % 2 = 0 := by
  cases b <;> simp [edgeSide, cornerVertex]

/-- **The gaps at the two punctures are arbitrary.** -/
theorem surjective_gapPair : Function.Surjective (gapPair : CellCoord r m →ₗ[ℝ] _) := by
  rw [← LinearMap.range_eq_top]
  set R := LinearMap.range (gapPair : CellCoord r m →ₗ[ℝ] _) with hR
  have hrad : ∀ y, ((0, y) : (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)) ∈ R := fun y =>
    ⟨edgeVector (.inr 0) fun k => y k.rev, Prod.ext (funext fun k => by
      simp [gapPair_apply, gapForm_edgeVector, cornerVertex_glued]) (funext fun k => by
      simp [gapPair_apply, gapForm_edgeVector, cornerVertex_glued])⟩
  set D : Submodule ℝ (Fin (m - 1) → ℝ) :=
    R.comap (LinearMap.inl ℝ (Fin (m - 1) → ℝ) (Fin (m - 1) → ℝ)) with hD
  have hfst : ∀ x : CellCoord r m, (gapPair x).1 ∈ D := fun x => by
    have h1 := R.sub_mem (LinearMap.mem_range_self gapPair x) (hrad (gapPair x).2)
    rwa [show gapPair x - (0, (gapPair x).2) = ((gapPair x).1, 0) by ext <;> simp] at h1
  suffices htop : D = ⊤ by
    refine eq_top_iff.2 fun z _ => ?_
    have h1 : z.1 ∈ D := htop ▸ Submodule.mem_top
    have h2 := R.add_mem h1 (hrad z.2)
    rwa [show LinearMap.inl ℝ _ _ z.1 + (0, z.2) = z by ext <;> simp] at h2
  let e : ℕ → Fin (m - 1) → ℝ := fun n k => if n = (k : ℕ) + 1 then 1 else 0
  have hvert : ∀ a b, 0 < a → 0 < b → a + b < m → e a + e b - e (a + b) ∈ D := by
    intro a b ha hb hab
    have hmem : ![a, m - a - b, b] ∈
        (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      refine ⟨by simp; omega, fun i => ?_⟩
      fin_cases i <;> simp <;> omega
    convert hfst (vertexVector 0 ⟨_, hmem⟩) using 1
    funext k
    have hk := k.2
    simp only [gapPair_apply, gapForm_vertexVector, Fin.sum_univ_three, cornerVertex,
      Fin.val_zero, e, Pi.add_apply, Pi.sub_apply]
    simp
    exact congrArg₂ _ rfl (if_congr (by omega) rfl rfl)
  have hmul : ∀ n, n < m → 0 < n → e n - (n : ℝ) • e 1 ∈ D := by
    intro n
    induction n with
    | zero => intro _ hn; omega
    | succ n ih =>
      intro hn _
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      have h1 := D.sub_mem (ih (by omega) hpos) (hvert n 1 hpos one_pos (by omega))
      convert h1 using 1
      push_cast
      module
  have h1 : ∀ n, 0 < n → n < m → e n ∈ D := by
    intro n hn hnm
    have hsym : e 1 + e (m - 1) ∈ D := by
      convert hfst (edgeVector (.inl ⟨0, by omega⟩) (e 1)) using 1
      funext k
      have := k.2
      simp only [gapPair_apply, gapForm_edgeVector, cornerVertex_diagonal, if_true,
        zero_ne_one, if_false, add_zero, sub_zero, e, Pi.add_apply, Fin.val_rev]
      congr 1
      exact if_congr (by omega) rfl rfl
    have hone : e 1 ∈ D := by
      have h2 := D.sub_mem hsym (hmul (m - 1) (by omega) (by omega))
      have h3 : e 1 + e (m - 1) - (e (m - 1) - ((m - 1 : ℕ) : ℝ) • e 1) =
          ((m : ℕ) : ℝ) • e 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; module
      rw [h3] at h2
      exact (D.smul_mem_iff (by exact_mod_cast (by omega : m ≠ 0))).1 h2
    have h2 := D.add_mem (hmul n hnm hn) (D.smul_mem (n : ℝ) hone)
    rwa [sub_add_cancel] at h2
  refine eq_top_iff.2 fun y _ => ?_
  rw [show y = ∑ k : Fin (m - 1), y k • e ((k : ℕ) + 1) from funext fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg (by
      intro h0; exact hk (Fin.ext (by omega))), mul_zero]) (by simp), if_pos rfl, mul_one]]
  exact D.sum_mem fun k _ => D.smul_mem _ (h1 _ (by omega) (by have := k.2; omega))

/-- A point is a gap point exactly when the difference of the gaps is zero and the gaps at the
second puncture are positive. -/
theorem isGapPoint_iff (x : CellCoord r m) :
    IsGapPoint x ↔ (gapPair x).1 = 0 ∧ ∀ k, 0 < (gapPair x).2 k := by
  simp only [IsGapPoint, gapPair_apply, funext_iff, sub_eq_zero, Pi.zero_apply, forall_and]
  exact and_congr_right fun h => ⟨fun h' k => by have := h' k.rev; rwa [h, Fin.rev_rev] at this,
    fun h' k => by rw [h]; exact h' _⟩

/-- **The parameters form a cell** of dimension `(m² - 1) (2 g - 2)`, for the genus `g = r + 2`. -/
theorem nonempty_cellParam_homeomorph (hm : 2 ≤ m) :
    Nonempty (CellParam r m ≃ₜ EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * r + 2)))) := by
  let T : CellCoord r m →ₗ[ℝ] _ := gapPair
  obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 surjective_gapPair)
  have hTs : ∀ z, gapPair (s z : CellCoord r m) = z := fun z => LinearMap.congr_fun hs z
  have hc : Continuous (gapPair : CellCoord r m →ₗ[ℝ] _) :=
    LinearMap.continuous_of_finiteDimensional _
  have hsc : Continuous s := LinearMap.continuous_of_finiteDimensional s
  let Φ : CellParam r m ≃ₜ LinearMap.ker T × (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ) :=
    { toFun := fun x => (⟨x.1.1 - s (gapPair x.1.1), by simp [T, hTs]⟩,
        fun k => Real.log ((gapPair x.1.1).2 k), x.2)
      invFun := fun z => (⟨z.1.1 + s (0, fun k => Real.exp (z.2.1 k)), by
          have hk : gapPair z.1.1 = 0 := z.1.2
          rw [isGapPoint_iff, map_add, hTs, hk, zero_add]
          exact ⟨rfl, fun k => Real.exp_pos _⟩⟩, z.2.2)
      left_inv := fun x => by
        obtain ⟨h1, h2⟩ := (isGapPoint_iff x.1.1).1 x.1.2
        refine Prod.ext (Subtype.ext ?_) rfl
        have h3 : ((0, fun k => Real.exp (Real.log ((gapPair x.1.1).2 k))) :
            (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)) = gapPair x.1.1 :=
          Prod.ext h1.symm (funext fun k => Real.exp_log (h2 k))
        simp [h3]
      right_inv := fun z => by
        have hk : gapPair z.1.1 = 0 := z.1.2
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (funext fun k => ?_) rfl) <;>
          simp [map_add, hTs, hk]
      continuous_toFun := by
        have h1 : Continuous fun x : CellParam r m => x.1.1 :=
          continuous_subtype_val.comp continuous_fst
        refine ((h1.sub (hsc.comp (hc.comp h1))).subtype_mk _).prodMk
          ((continuous_pi fun k => ?_).prodMk continuous_snd)
        exact ((continuous_apply k).comp (continuous_snd.comp (hc.comp h1))).log fun x =>
          (((isGapPoint_iff x.1.1).1 x.1.2).2 k).ne'
      continuous_invFun := by
        refine (((continuous_subtype_val.comp continuous_fst).add (hsc.comp ?_)).subtype_mk
          _).prodMk (continuous_snd.comp continuous_snd)
        exact continuous_const.prodMk (continuous_pi fun k => Real.continuous_exp.comp
          ((continuous_apply k).comp (continuous_fst.comp continuous_snd))) }
  have h1 : Module.finrank ℝ ((Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)) +
      Module.finrank ℝ (LinearMap.ker T) = Module.finrank ℝ (CellCoord r m) := by
    rw [← T.finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.2 surjective_gapPair, finrank_top]
  have hcard : Fintype.card (TripleIndex m) = (m - 1) * (m - 2) / 2 := by
    rw [Fintype.card_coe, card_positiveTriples]
  have hdim : Module.finrank ℝ (LinearMap.ker T × (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * r + 2)))) := by
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
    simp only [Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, hcard, Fintype.card_sum, Fintype.card_prod, finrank_euclideanSpace,
      show q + 2 - 1 = q + 1 from rfl, show q + 2 - 2 = q from rfl] at h1 ⊢
    obtain ⟨c, hc⟩ : 2 ∣ (q + 1) * q := by
      rw [mul_comm]; exact (Nat.even_mul_succ_self q).two_dvd
    rw [hc, Nat.mul_div_cancel_left _ two_pos] at h1
    rw [show (q + 2) ^ 2 - 1 = (q + 1) * (q + 3) by
      rw [show (q + 2) ^ 2 = (q + 1) * (q + 3) + 1 by ring]; omega]
    nlinarith
  exact ⟨Φ.trans (ContinuousLinearEquiv.ofFinrankEq hdim).toHomeomorph⟩

end GarsideBaxter.HigherTeichmuller

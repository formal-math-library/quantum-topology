/-
Every configuration near a collision lies in the sector of a tree.
-/
import Canon.Lemmas.Jacobi.PointClusters.Tree

/-!
# The sectors cover the configurations

Given distinct points grouped into clusters of diameter at most one, the origin in one of them,
a closest pair order gives a tree whose roots are the clusters and admissible parameters with
these points.

## Main results

* `Jacobi.PointClusters.exists_tree`: the tree and its parameters.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.PointClusters

variable {m : ℕ}

/-- The distance used for the order: two across clusters, the usual one within. -/
def clusterDist {ι : Type*} [DecidableEq ι] (w : Fin m → E3) (cl : Option (Fin m) → ι)
    (a b : Option (Fin m)) : ℝ :=
  if cl a = cl b then ‖a.elim 0 w - b.elim 0 w‖ else 2

theorem clusterDist_comm {ι : Type*} [DecidableEq ι] (w : Fin m → E3) (cl : Option (Fin m) → ι)
    (a b : Option (Fin m)) : clusterDist w cl a b = clusterDist w cl b a := by
  unfold clusterDist
  rw [norm_sub_rev]
  exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

/-- The coordinate of a vector of largest absolute value. -/
theorem exists_max_coord (d : E3) : ∃ f : Fin 3, (∀ i, |d i| ≤ |d f|) ∧ ‖d‖ ≤ 2 * |d f| := by
  obtain ⟨f, -, hf⟩ := Finset.univ.exists_max_image (fun i : Fin 3 => |d i|) Finset.univ_nonempty
  refine ⟨f, fun i => hf i (Finset.mem_univ i), ?_⟩
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h : ∀ i, |d i| ≤ |d f| := fun i => hf i (Finset.mem_univ i)
  nlinarith [sq_abs (d 0), sq_abs (d 1), sq_abs (d 2), sq_abs (d f), h 0, h 1, h 2, abs_nonneg (d 0),
    abs_nonneg (d 1), abs_nonneg (d 2)]

/-- **Every configuration lies in the sector of a tree.** -/
theorem exists_tree {ι : Type*} [DecidableEq ι] (w : Fin m → E3) (cl : Option (Fin m) → ι)
    (hw : ∀ a b : Option (Fin m), a ≠ b → cl a = cl b →
      a.elim 0 w ≠ b.elim 0 w ∧ ‖a.elim 0 w - b.elim 0 w‖ ≤ 1) :
    ∃ S : Tree m, S.Valid ∧ (∀ a b, S.root a = S.root b ↔ cl a = cl b) ∧
      ∃ p, S.Admissible p ∧ ∀ a, S.point p a = a.elim 0 w := by
  classical
  obtain ⟨e, par, h0, hpar⟩ := Convergence.exists_closestPair_order (clusterDist w cl)
    (fun a => a = none) (clusterDist_comm w cl) ⟨none, rfl⟩
    (n := m + 1) (by simp [Fintype.card_option])
  have he0 : e 0 = none := h0 0 rfl
  let h' : Option (Fin m) ≃ Option (Fin m) := e.symm.trans (finSuccEquiv m)
  have hh' : h' none = none := by simp [h', ← he0]
  let rk : Equiv.Perm (Fin m) := Equiv.removeNone h'
  have hsym : ∀ v : Fin m, e.symm (some v) = Fin.succ (rk v) := by
    intro v
    have h1 : h' (some v) ≠ none := fun h => by
      simpa using h'.injective (h.trans hh'.symm)
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h1
    have h2 : some (rk v) = h' (some v) := Equiv.removeNone_some h' ⟨x, hx⟩
    have h3 : (finSuccEquiv m) (e.symm (some v)) = some (rk v) := h2.symm
    rw [← finSuccEquiv_symm_some, ← h3, Equiv.symm_apply_apply]
  let sup : Fin m → Option (Fin m) := fun v => e (par (e.symm (some v)))
  let pa : Fin m → Option (Option (Fin m)) := fun v =>
    if cl (sup v) = cl (some v) then some (sup v) else none
  let W : Option (Fin m) → E3 := fun a => a.elim 0 w
  let df : Fin m → E3 := fun v => W (some v) - W (sup v)
  let fc : Fin m → Fin 3 := fun v => (exists_max_coord (df v)).choose
  let S : Tree m := ⟨rk, pa, fc, fun v => decide (0 ≤ df v (fc v))⟩
  have hlvl : ∀ a, S.lvl a = (e.symm a : ℕ) := by
    rintro (_ | v)
    · have h : e.symm none = 0 := by rw [← he0, e.symm_apply_apply]
      simp [h]
    · rw [Tree.lvl_some, hsym, Fin.val_succ]
  have hord : ∀ v : Fin m, par (e.symm (some v)) < e.symm (some v) ∧
      ∀ i j, i < j → j ≤ e.symm (some v) →
        clusterDist w cl (some v) (sup v) ≤ clusterDist w cl (e i) (e j) := by
    intro v
    obtain ⟨h1, -, h2⟩ := hpar (e.symm (some v)) (by rw [hsym]; simp)
    exact ⟨h1, fun i j hij hj => by simpa [sup] using h2 i j hij hj⟩
  have hsup : ∀ v, S.lvl (sup v) < S.lvl (some v) := fun v => by
    rw [hlvl, hlvl, show e.symm (sup v) = par (e.symm (some v)) from e.symm_apply_apply _]
    exact (hord v).1
  have hmin : ∀ (v : Fin m) a b, a ≠ b → cl a = cl b → S.lvl a ≤ S.lvl (some v) →
      S.lvl b ≤ S.lvl (some v) → clusterDist w cl (some v) (sup v) ≤ ‖W a - W b‖ := by
    intro v a b hab hc ha hb
    rw [hlvl, hlvl, Fin.val_fin_le] at ha hb
    rcases lt_or_gt_of_ne (fun h => hab (e.symm.injective h)) with h | h
    · simpa [clusterDist, hc, W] using (hord v).2 _ _ h hb
    · rw [norm_sub_rev]
      simpa [clusterDist, hc, W] using (hord v).2 _ _ h ha
  have hhang : ∀ v a, S.parent v = some a → a = sup v ∧ cl a = cl (some v) := by
    intro v a h
    by_cases hc : cl (sup v) = cl (some v)
    · simp only [S, pa, if_pos hc, Option.some.injEq] at h
      exact ⟨h.symm, h ▸ hc⟩
    · simp [S, pa, hc] at h
  have hS : S.Valid := fun v a h => (hhang v a h).1 ▸ hsup v
  -- a point with an earlier one in its cluster hangs
  have hfree : ∀ v, S.parent v = none → ∀ a, cl a = cl (some v) →
      ¬ S.lvl a < S.lvl (some v) := by
    intro v hv a hc hlt
    have hc' : cl (sup v) ≠ cl (some v) := fun hc' => by simp [S, pa, hc'] at hv
    have hne : a ≠ some v := fun h => lt_irrefl _ (h ▸ hlt)
    have := (hmin v a (some v) hne hc hlt.le le_rfl).trans (hw a (some v) hne hc).2
    rw [clusterDist, if_neg (Ne.symm hc')] at this
    norm_num at this
  have hclroot : ∀ a, cl (S.root a) = cl a := by
    intro a
    induction hn : S.lvl a using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      rcases a with _ | v
      · rw [S.root_none]
      · rcases hp : S.parent v with _ | b
        · rw [S.root_free hp]
        · rw [S.root_hanging hS hp, ih _ (hn ▸ hS v b hp) b rfl, (hhang v b hp).2]
  have hrootfree : ∀ a, S.root a = none ∨ ∃ v, S.root a = some v ∧ S.parent v = none := by
    intro a
    induction hn : S.lvl a using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      rcases a with _ | v
      · exact Or.inl S.root_none
      · rcases hp : S.parent v with _ | b
        · exact Or.inr ⟨v, S.root_free hp, hp⟩
        · rw [S.root_hanging hS hp]
          exact ih _ (hn ▸ hS v b hp) b rfl
  have hrootle : ∀ a b, cl a = cl b → ¬ S.lvl (S.root a) < S.lvl (S.root b) := by
    intro a b hc
    rcases hrootfree b with h | ⟨v, h, hv⟩
    · simp [h]
    · rw [h]
      exact hfree v hv _ (by rw [hclroot, hc, ← hclroot b, h])
  have hiff : ∀ a b, S.root a = S.root b ↔ cl a = cl b := fun a b =>
    ⟨fun h => by rw [← hclroot a, h, hclroot], fun h => S.lvl_injective
      (le_antisymm (not_lt.1 (hrootle b a h.symm)) (not_lt.1 (hrootle a b h)))⟩
  -- the widths
  let wd : Fin m → ℝ := fun v => |df v (fc v)|
  have hfc : ∀ v, (∀ i, |df v i| ≤ wd v) ∧ ‖df v‖ ≤ 2 * wd v := fun v =>
    (exists_max_coord (df v)).choose_spec
  have hwd : ∀ v, S.parent v ≠ none → 0 < wd v ∧ wd v ≤ ‖df v‖ ∧
      ‖df v‖ = clusterDist w cl (some v) (sup v) := by
    intro v hv
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hv
    obtain ⟨rfl, hc⟩ := hhang v a ha
    have hne : some v ≠ sup v := fun h => lt_irrefl _ (h.symm ▸ hsup v : S.lvl (some v) < _)
    have hd : df v ≠ 0 := sub_ne_zero.2 (hw _ _ hne hc.symm).1
    refine ⟨?_, ?_, by simp [clusterDist, hc, df, W]⟩
    · have := (hfc v).2
      have := norm_pos_iff.2 hd
      linarith
    · simpa [wd, Real.norm_eq_abs] using PiLp.norm_apply_le (df v) (fc v)
  let before : Fin m → Finset (Fin m) := fun v =>
    Finset.univ.filter fun l => S.parent l ≠ none ∧ S.rank l < S.rank v
  obtain ⟨lastBefore, hlast⟩ : ∃ f : Fin m → Fin m, ∀ v, (before v).Nonempty →
      f v ∈ before v ∧ ∀ l ∈ before v, S.rank l ≤ S.rank (f v) :=
    ⟨fun v => if h : (before v).Nonempty then ((before v).exists_max_image S.rank h).choose else v,
      fun v h => by
        simp only [dif_pos h]
        exact ((before v).exists_max_image S.rank h).choose_spec⟩
  let prev : Fin m → ℝ := fun v => if (before v).Nonempty then wd (lastBefore v) else 1
  let p : Fin m → E3 := fun v =>
    if S.parent v = none then w v else
      (wd v)⁻¹ • df v + (wd v / prev v - S.sgn v) • EuclideanSpace.single (fc v) (1 : ℝ)
  have hprev : ∀ v, S.parent v ≠ none → 0 < prev v ∧ wd v ≤ 2 * prev v := by
    intro v hv
    by_cases h : (before v).Nonempty
    · simp only [prev, if_pos h]
      obtain ⟨hu, -⟩ := hlast v h
      generalize lastBefore v = u at hu ⊢
      obtain ⟨hu', hlt⟩ := (Finset.mem_filter.1 hu).2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hu'
      obtain ⟨rfl, hc⟩ := hhang u a ha
      refine ⟨(hwd u hu').1, ?_⟩
      have hle : S.lvl (some u) ≤ S.lvl (some v) := by
        simp only [Tree.lvl_some, add_le_add_iff_right, Fin.val_fin_le]
        exact hlt.le
      have hne : some u ≠ sup u := fun h => lt_irrefl _ (h.symm ▸ hsup u : S.lvl (some u) < _)
      calc wd v ≤ ‖df v‖ := (hwd v hv).2.1
        _ ≤ ‖df u‖ := by
          rw [(hwd v hv).2.2]
          exact hmin v _ _ hne hc.symm hle ((hsup u).le.trans hle)
        _ ≤ 2 * wd u := (hfc u).2
    · simp only [prev, if_neg h, zero_lt_one, true_and]
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hv
      obtain ⟨rfl, hc⟩ := hhang v a ha
      have hne : some v ≠ sup v := fun h => lt_irrefl _ (h.symm ▸ hsup v : S.lvl (some v) < _)
      have := (hwd v hv).2.1.trans ((hw _ _ hne hc.symm).2)
      linarith
  have hface : ∀ v, S.parent v ≠ none → df v (fc v) = S.sgn v * wd v := by
    intro v _
    simp only [Tree.sgn, S, wd]
    split_ifs with h
    · rw [abs_of_nonneg (by simpa using h), one_mul]
    · rw [abs_of_neg (by simpa using h)]
      ring
  have hpface : ∀ v, S.parent v ≠ none → p v (S.face v) = wd v / prev v := by
    intro v hv
    have h1 : p v = (wd v)⁻¹ • df v +
        (wd v / prev v - S.sgn v) • EuclideanSpace.single (fc v) (1 : ℝ) := if_neg hv
    show p v (fc v) = wd v / prev v
    rw [h1, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hface v hv, PiLp.single_apply,
      if_pos rfl, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ (S.sgn v), mul_assoc,
      inv_mul_cancel₀ (hwd v hv).1.ne']
    ring
  have hdir : ∀ v, S.parent v ≠ none → S.dir p v = (wd v)⁻¹ • df v := by
    intro v hv
    rw [Tree.dir, hpface v hv]
    simp only [p, if_neg hv, show S.face v = fc v from rfl]
    module
  have hpos : S.Pos p := fun v hv => by
    rw [hpface v hv]
    exact div_pos (hwd v hv).1 (hprev v hv).1
  have hscale : ∀ v, S.parent v ≠ none → S.scale p v = wd v := by
    intro v
    induction hn : (S.rank v : ℕ) using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      intro hv
      have hps : S.prevScale p v = prev v := by
        by_cases h : (before v).Nonempty
        · simp only [prev, if_pos h]
          obtain ⟨hu, hmax⟩ := hlast v h
          generalize lastBefore v = u at hu hmax ⊢
          obtain ⟨hu', hlt⟩ := (Finset.mem_filter.1 hu).2
          rw [← ih _ (hn ▸ hlt) u rfl hu']
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hl => ⟨fun h2 => hmax l ?_, fun h2 => h2.trans_lt hlt⟩
          simp [before, hl, h2]
        · simp only [prev, if_neg h]
          exact Finset.prod_eq_one fun l hl => absurd ⟨l, hl⟩ h
      rw [S.scale_eq_ratio_mul p hv, hps, hpface v hv, div_mul_cancel₀ _ (hprev v hv).1.ne']
  have hpoint : ∀ a, S.point p a = W a := by
    intro a
    induction hn : S.lvl a using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      rcases a with _ | v
      · rw [S.point_none]
        rfl
      · rcases hp : S.parent v with _ | b
        · rw [S.point_free _ hp]
          simp [p, hp, W]
        · have hv : S.parent v ≠ none := by simp [hp]
          rw [S.point_hanging hS p hp, ih _ (hn ▸ hS v b hp) b rfl, hscale v hv, hdir v hv,
            smul_inv_smul₀ (hwd v hv).1.ne', (hhang v b hp).1]
          simp [df]
  refine ⟨S, hS, hiff, p, ⟨hpos, fun v hv => ⟨?_, fun i => ?_⟩, fun v hv a b hab hr ha hb => ?_⟩,
    hpoint⟩
  · rw [hpface v hv, div_le_iff₀ (hprev v hv).1]
    exact (hprev v hv).2
  · rw [hdir v hv, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos (hwd v hv).1, ← div_eq_inv_mul, div_le_one (hwd v hv).1]
    exact (hfc v).1 i
  · rw [hscale v hv, hpoint, hpoint, norm_sub_rev]
    refine (hwd v hv).2.1.trans ?_
    rw [(hwd v hv).2.2]
    exact hmin v a b hab ((hiff a b).1 hr) ha hb

end Jacobi.PointClusters

end

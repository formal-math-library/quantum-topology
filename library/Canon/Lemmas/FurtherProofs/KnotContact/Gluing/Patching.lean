/-
Patching the inverses of operators with added unknowns and equations on different spaces.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.AugmentedOperator

/-!
# Patching operators with parameters

Each piece of a glued configuration carries an operator `d i` made square by finitely many added
unknowns `P i` and equations `G i`; the pieces live on spaces of their own.  When insertions and
restrictions are partitions of unity that almost commute with the operators and almost respect the
added unknowns and equations, the glued operator with all unknowns and equations is invertible, with
a bound that does not depend on the gluing.

## Main results

* `KnotContact.Gluing.exists_inverse_of_bordered_patching`
-/

noncomputable section

namespace KnotContact.Gluing

open ContinuousLinearMap FloerAnalysis

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {X Z P G : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, CompleteSpace (P i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

/-- **Patched inverse with parameters.** -/
theorem exists_inverse_of_bordered_patching (D : W →L[ℝ] Y) (S : ∀ i, P i →L[ℝ] Y)
    (L : ∀ i, W →L[ℝ] G i) (d : ∀ i, X i →L[ℝ] Z i) (s : ∀ i, P i →L[ℝ] Z i)
    (l : ∀ i, X i →L[ℝ] G i) (a : ∀ i, (X i × P i) ≃L[ℝ] Z i × G i)
    (ha : ∀ i x, a i x = (d i x.1 + s i x.2, l i x.1))
    (insW : ∀ i, X i →L[ℝ] W) (resW : ∀ i, W →L[ℝ] X i)
    (insY : ∀ i, Z i →L[ℝ] Y) (resY : ∀ i, Y →L[ℝ] Z i) {c M ε : ℝ} (hc : 1 ≤ c)
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ w, ∑ i, insW i (resW i w) = w) (hY : ∀ y, ∑ i, insY i (resY i y) = y)
    (haM : ∀ i, ‖((a i).symm : Z i × G i →L[ℝ] X i × P i)‖ ≤ M)
    (hiW : ∀ i, ‖insW i‖ ≤ c) (hrY : ∀ i, ‖resY i‖ ≤ c)
    (hins : ∀ i x, ‖D (insW i x) - insY i (d i x)‖ ≤ ε * ‖x‖)
    (hres : ∀ i w, ‖resY i (D w) - d i (resW i w)‖ ≤ ε * ‖w‖)
    (hSins : ∀ i q, ‖insY i (s i q) - S i q‖ ≤ ε * ‖q‖)
    (hSres : ∀ i q, ‖resY i (S i q) - s i q‖ ≤ ε * ‖q‖)
    (hSne : ∀ i j q, i ≠ j → ‖resY j (S i q)‖ ≤ ε * ‖q‖)
    (hLins : ∀ i x, ‖L i (insW i x) - l i x‖ ≤ ε * ‖x‖)
    (hLne : ∀ i j x, i ≠ j → ‖L j (insW i x)‖ ≤ ε * ‖x‖)
    (hLres : ∀ i w, ‖L i w - l i (resW i w)‖ ≤ ε * ‖w‖)
    (hsmall : Fintype.card ι * c * M * ((Fintype.card ι + 2) * ε) ≤ 1 / 2) :
    ∃ e : (W × ∀ i, P i) ≃L[ℝ] Y × (∀ i, G i),
      (∀ x, e x = (D x.1 + ∑ i, S i (x.2 i), fun i => L i x.1)) ∧
        ‖(e.symm : Y × (∀ i, G i) →L[ℝ] W × ∀ i, P i)‖ ≤ 2 * Fintype.card ι * c * c * M := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  let A : (W × ∀ i, P i) →L[ℝ] Y × (∀ i, G i) :=
    (D.comp (ContinuousLinearMap.fst ℝ W (∀ i, P i)) +
      ∑ i, (S i).comp ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ W (∀ i, P i)))).prod
      ((ContinuousLinearMap.pi L).comp (ContinuousLinearMap.fst ℝ W (∀ i, P i)))
  have hA : ∀ x, A x = (D x.1 + ∑ i, S i (x.2 i), fun i => L i x.1) := fun x => by
    simp only [A, ContinuousLinearMap.prod_apply, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_pi']
  let iW : ∀ i, X i × P i →L[ℝ] W × ∀ i, P i := fun i =>
    (insW i).prodMap (ContinuousLinearMap.single ℝ P i)
  let rW : ∀ i, (W × ∀ i, P i) →L[ℝ] X i × P i := fun i =>
    (resW i).prodMap (ContinuousLinearMap.proj i)
  let iY : ∀ i, Z i × G i →L[ℝ] Y × (∀ i, G i) := fun i =>
    (insY i).prodMap (ContinuousLinearMap.single ℝ G i)
  let rY : ∀ i, Y × (∀ i, G i) →L[ℝ] Z i × G i := fun i =>
    (resY i).prodMap (ContinuousLinearMap.proj i)
  have hsum : ∀ w, ∑ i, iW i (rW i w) = w := fun w => by
    simp only [iW, rW, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.ext_iff,
      Prod.fst_sum, Prod.snd_sum]
    exact ⟨hW _, Finset.univ_sum_single w.2⟩
  have hsumY : ∀ y, ∑ i, iY i (rY i y) = y := fun y => by
    simp only [iY, rY, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.ext_iff,
      Prod.fst_sum, Prod.snd_sum]
    exact ⟨hY _, Finset.univ_sum_single y.2⟩
  have hbW : ∀ i, ‖iW i‖ ≤ c := fun i => by
    refine opNorm_le_bound _ hc0 fun x => ?_
    simp only [iW, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.norm_def,
      ContinuousLinearMap.single_apply, sup_le_iff]
    refine ⟨((insW i).le_of_opNorm_le (hiW i) _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0), ?_⟩
    rw [Pi.norm_single]
    exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hc)
  have hbY : ∀ i, ‖rY i‖ ≤ c := fun i => by
    refine opNorm_le_bound _ hc0 fun y => ?_
    simp only [rY, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.norm_def,
      ContinuousLinearMap.proj_apply, sup_le_iff]
    exact ⟨((resY i).le_of_opNorm_le (hrY i) _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0),
      (norm_le_pi_norm y.2 i).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_left (by positivity) hc))⟩
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hI : ∀ i x, ‖A (iW i x) - iY i (a i x)‖ ≤ (Fintype.card ι + 2) * ε * ‖x‖ := fun i x => by
    have h1 : ∑ j, S j ((Pi.single i x.2 : ∀ j, P j) j) = S i x.2 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    have h3 : A (iW i x) - iY i (a i x) =
        ((D (insW i x.1) - insY i (d i x.1)) - (insY i (s i x.2) - S i x.2),
          (fun j => L j (insW i x.1)) - Pi.single i (l i x.1)) := by
      rw [hA, ha]
      simp only [iW, iY, ContinuousLinearMap.coe_prodMap', Prod.map,
        ContinuousLinearMap.single_apply, h1, map_add, Prod.mk_sub_mk]
      congr 1
      abel
    have hx1 : ε * ‖x.1‖ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (norm_fst_le x) hε
    have hx2 : ε * ‖x.2‖ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (norm_snd_le x) hε
    have hx : 0 ≤ ε * ‖x‖ := mul_nonneg hε (norm_nonneg x)
    rw [h3, Prod.norm_mk]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    · refine (norm_sub_le _ _).trans ((add_le_add (hins i x.1) (hSins i x.2)).trans ?_)
      nlinarith [mul_nonneg hcard hx]
    · have hj : ‖L j (insW i x.1) - (Pi.single i (l i x.1) : ∀ j, G j) j‖ ≤ ε * ‖x.1‖ := by
        rcases eq_or_ne i j with rfl | h
        · rw [Pi.single_eq_same]
          exact hLins i x.1
        · rw [Pi.single_eq_of_ne h.symm, sub_zero]
          exact hLne i j x.1 h
      exact hj.trans (by nlinarith [mul_nonneg hcard hx])
  have hR : ∀ i w, ‖rY i (A w) - a i (rW i w)‖ ≤ (Fintype.card ι + 2) * ε * ‖w‖ := fun i w => by
    have h3 : rY i (A w) - a i (rW i w) =
        ((resY i (D w.1) - d i (resW i w.1)) +
          ∑ j, (resY i (S j (w.2 j)) - if j = i then s i (w.2 i) else 0),
            L i w.1 - l i (resW i w.1)) := by
      rw [hA, ha]
      simp only [rW, rY, ContinuousLinearMap.coe_prodMap', Prod.map,
        ContinuousLinearMap.proj_apply, map_add, map_sum, Prod.mk_sub_mk, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      congr 1
      abel
    have hw1 : ε * ‖w.1‖ ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left (norm_fst_le w) hε
    have hw : 0 ≤ ε * ‖w‖ := mul_nonneg hε (norm_nonneg w)
    have hj : ∀ j, ‖resY i (S j (w.2 j)) - if j = i then s i (w.2 i) else 0‖ ≤ ε * ‖w‖ :=
      fun j => by
        have h2 : ε * ‖w.2 j‖ ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm w.2 j).trans (norm_snd_le w)) hε
        split
        · next h => subst h; exact (hSres j _).trans h2
        · next h => rw [sub_zero]; exact (hSne j i _ h).trans h2
    rw [h3, Prod.norm_mk]
    refine max_le ((norm_add_le _ _).trans ?_) ((hLres i w.1).trans ?_)
    · refine (add_le_add (hres i w.1) (norm_sum_le_of_le Finset.univ fun j _ => hj j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith
    · nlinarith [mul_nonneg hcard hw]
  obtain ⟨e, he, heb⟩ := GLUB.exists_inverse_of_patching A a iW rW iY rY hc0 hM (by positivity)
    hsum hsumY haM hbW hbY hI hR hsmall
  exact ⟨e, fun x => (congrArg (fun f => f x) he).trans (hA x), heb⟩

end KnotContact.Gluing

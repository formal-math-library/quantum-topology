/-
Equations that frame the linearised equation of a disc with further unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace

/-!
# Framings tell solutions apart

The linearised equation of a disc, oriented by solutions, is taken with further unknowns.  Equations
that frame it tell apart these solutions and unknowns: their determinant is not zero.

## Main result

* `KnotContact.FramedTarget.HasSign.det_ne_zero`
-/

open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

variable {T : FramedTarget} {k n m : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {r : Vec}
  {top : EndOperator} {E : Fin k → EndOperator} {v : Fin n → ℂ → Vec} {σ : ℤˣ}

/-- **Framings tell solutions apart.**  Equations `Q` that vanish on the variations `ζ` at the
punctures, and frame the linearised equation with the further unknowns `η`, are independent on the
solutions `v` and these unknowns. -/
theorem HasSign.det_ne_zero (hσ : T.HasSign x u r v top E σ)
    (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hv : ∀ i, T.IsSolution x u r (v i)) {ζ : Fin (k * 2) → ℂ → Vec}
    (hζ : ∀ j, ζ j - T.endVariation x u j ∈ (T.problem x u r).sections) {η : Fin m → ℂ → Vec}
    (hη : ∀ l, ∃ c : Fin (k * 2) → ℝ,
      η l - ∑ j, c j • T.endVariation x u j ∈ (T.problem x u r).sections)
    {Q : Fin (n + m) → (ℂ → Vec) → ℝ} (hQ : ∀ i j, Q i (ζ j) = 0) :
    let P : DiscProblem :=
      { T.problem x u r with
        unknowns := k * 2 + m
        image := fun j => dbarOperator x (T.potential u) (Fin.append ζ η j) }
    P.IsFramedBy Q → (Matrix.of fun i j => Q i (Fin.append v η j)).det ≠ 0 := by
  intro P h h0
  obtain ⟨a, ha, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine ha ?_
  let S := discSectionSpace x (T.boundaryFrame u) r
  let q (i : Fin (n + m)) : (ℂ → Vec) →ₗ[ℝ] ℝ := (isLinearMap_discForm (h.2.1 i)).mk'
  have hηs (l) : ContDiffOn ℝ ∞ (η l) (puncturedHalf x) := by
    obtain ⟨c, hc⟩ := hη l
    exact (hc.2.1.add (dbarOperator_sum (B := T.potential u) (s := Finset.univ) hs c).1).congr
      fun z _ => by simp
  have hζs (j) : ContDiffOn ℝ ∞ (ζ j) (puncturedHalf x) :=
    ((hζ j).2.1.add (hs j)).congr fun z _ => by simp
  set t : ℂ → Vec := ∑ i, a (Fin.castAdd m i) • v i with ht
  have hts : T.IsSolution x u r t := IsSolution.sum hs hv _
  obtain ⟨c, hc⟩ := hts.2
  choose c' hc' using hη
  set p : Fin (k * 2) → ℝ := fun j => c j + ∑ l, a (Fin.natAdd n l) * c' l j with hp
  set w : ℂ → Vec := t - ∑ j, p j • ζ j + ∑ l, a (Fin.natAdd n l) • η l with hw
  have hwS : w ∈ S := by
    have h2 : w = (t - ∑ j, c j • T.endVariation x u j) -
        ∑ j, p j • (ζ j - T.endVariation x u j) +
          ∑ l, a (Fin.natAdd n l) • (η l - ∑ j, c' l j • T.endVariation x u j) := by
      have h3 : ∑ l, a (Fin.natAdd n l) • ∑ j, c' l j • T.endVariation x u j =
          ∑ j, (∑ l, a (Fin.natAdd n l) * c' l j) • T.endVariation x u j := by
        simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
        exact Finset.sum_comm
      simp only [hw, hp, smul_sub, Finset.sum_sub_distrib, h3, add_smul, Finset.sum_add_distrib]
      abel
    rw [h2]
    exact S.add_mem (S.sub_mem hc (S.sum_mem fun j _ => S.smul_mem _ (hζ j)))
      (S.sum_mem fun l _ => S.smul_mem _ (hc' l))
  have key : (w, Fin.append p fun l => -a (Fin.natAdd n l)) =
      ((0 : ℂ → Vec), (0 : Fin (k * 2 + m) → ℝ)) := by
    refine (h.2.2.2.2 0 (discTargetSpace x).zero_mem 0).unique
      ⟨hwS, Prod.ext ?_ (funext fun i => ?_)⟩ ⟨S.zero_mem, Prod.ext ?_ (funext fun i => ?_)⟩
    · change dbarOperator x (T.potential u) w + ∑ j, Fin.append p (fun l => -a (Fin.natAdd n l)) j •
        dbarOperator x (T.potential u) (Fin.append ζ η j) = 0
      have h2 := dbarOperator_sum (B := T.potential u) (s := Finset.univ) hζs p
      have h3 := dbarOperator_sum (B := T.potential u) (s := Finset.univ) hηs
        fun l => a (Fin.natAdd n l)
      have h4 : dbarOperator x (T.potential u) w = dbarOperator x (T.potential u) t -
          ∑ j, p j • dbarOperator x (T.potential u) (ζ j) +
            ∑ l, a (Fin.natAdd n l) • dbarOperator x (T.potential u) (η l) := by
        have h4 : ContDiffOn ℝ ∞ (t - ∑ j, p j • ζ j) (puncturedHalf x) :=
          (hts.contDiffOn hs).sub h2.1
        rw [hw, dbarOperator_add h4 h3.1, dbarOperator_sub (hts.contDiffOn hs) h2.1, h2.2, h3.2]
      simp only [h4, hts.1, Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_smul,
        Finset.sum_neg_distrib]
      abel
    · change Q i w + (0 : Matrix (Fin (n + m)) (Fin (k * 2 + m)) ℝ).mulVec _ i = 0
      have h2 : Q i w = ∑ j, a j * Q i (Fin.append v η j) := by
        change q i w = ∑ j, a j * q i (Fin.append v η j)
        have h3 (j) : q i (ζ j) = 0 := hQ i j
        simp only [hw, ht, map_add, map_sub, map_sum, map_smul, h3, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, sub_zero, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      have h3 := congrFun h1 i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm _ (a _)] at h3
      rw [Matrix.zero_mulVec, h2, h3]
      simp
    · change dbarOperator x (T.potential u) 0 + ∑ j, (0 : Fin (k * 2 + m) → ℝ) j •
        dbarOperator x (T.potential u) (Fin.append ζ η j) = 0
      simpa using (dbarOperator_sum (B := T.potential u) (s := ∅) hs c).2
    · change q i 0 + (0 : Matrix (Fin (n + m)) (Fin (k * 2 + m)) ℝ).mulVec 0 i = 0
      simp
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 key
  have h4 (j) : p j = 0 := by simpa using congrFun h3 (Fin.castAdd m j)
  have h5 (l) : a (Fin.natAdd n l) = 0 := by simpa using congrFun h3 (Fin.natAdd (k * 2) l)
  have h6 : t = 0 := by simpa [hw, h4, h5] using h2
  refine funext fun j => Fin.addCases (fun i => ?_) h5 j
  obtain ⟨Q', hQ'⟩ := hσ.1
  exact Fintype.linearIndependent_iff.1 hQ'.linearIndependent _ (ht ▸ h6) i

end KnotContact.FramedTarget

end

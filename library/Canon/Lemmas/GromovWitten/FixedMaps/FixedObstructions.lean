/-
The virtual class of the fixed maps with boundary near one graph.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Scalars
import Canon.Lemmas.GromovWitten.FixedMaps.LocusAlgebra
import Canon.Lemmas.GromovWitten.FixedMaps.RealFixed

/-!
# The virtual class of the fixed maps with boundary

In the localisation formula the virtual class of the space of the fixed maps with boundary is that
of their closed parts.  We show that it is the Euler class of every bundle whose fibres are the
obstructions of the maps with boundary that the circle fixes, as real vector spaces.

## Main results

* `GromovWitten.FixedMaps.virtualClass_braneWeights_eq_zero_or`: the circle fixes no obstruction of
  the closed part, or the virtual class is `0`.
* `GromovWitten.FixedMaps.virtualClass_eq_eulerClass`: the virtual class.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e P Q : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The virtual class of the closed part is `0`, or the circle fixes none of its obstructions. -/
theorem virtualClass_braneWeights_eq_zero_or (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0) :
    virtualClass Γ m (-(P + Q) * u) (braneWeights P Q u) = 0 ∨
      ∀ i, (conifoldObstructions Γ m (-(P + Q) * u) (braneWeights P Q u)).weight i ≠ 0 := by
  refine or_iff_not_imp_right.2 fun hi => ?_
  push Not at hi
  obtain ⟨i, hi⟩ := hi
  have hw (v : Fin a ⊕ Fin b) (j : Fin 3) : frameWeight (-(P + Q) * u) (braneWeights P Q u j)
      (lineDegree j) v.isRight ≠ 0 := conifoldWeight_braneWeights_ne_zero hP hQ hu v j
  have hd (k : Fin e) : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  obtain ⟨_ | _, i⟩ := i
  · exact (hw i.1.1 0 hi).elim
  · obtain ⟨_ | _, i⟩ := i
    · obtain ⟨_ | _, i⟩ := i
      · exact (hw i.1.1 1 hi).elim
      · obtain ⟨_ | _, i⟩ := i
        · exact (hw i.1.1 1 hi).elim
        · obtain ⟨k, r, _⟩ := i
          have hr := mem_Ioo.1 r.2
          exact virtualClass_eq_zero Γ m hr.1 (by simpa using hr.2) hi
    · obtain ⟨_ | _, i⟩ := i
      · exact (hw i.1.1 2 hi).elim
      · obtain ⟨_ | _, i⟩ := i
        · exact (hw i.1.1 2 hi).elim
        · obtain ⟨k, r, _⟩ := i
          have hr := mem_Ioo.1 r.2
          refine virtualClass_eq_zero Γ m (k := k) (r := Γ.degree k - r) (by linarith [hr.2])
            (by linarith [hr.1]) ?_
          replace hi : (Q : ℂ) * u + (r : ℤ) * (-(P + Q) * u / (Γ.degree k : ℕ)) = 0 := hi
          change (P : ℂ) * u + ((Γ.degree k - r : ℤ) : ℂ) * _ = 0
          have h1 := hd k
          push_cast
          field_simp at hi ⊢
          linear_combination -hi

/-- **The virtual class** of the fixed maps with boundary near those with the graph `Γ`. -/
theorem virtualClass_eq_eulerClass [Nonempty (AssembledMap Γ m)] {μ : Fin h → ℕ} (hP : 0 < P)
    (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
    {W B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    {E : NaturalRealRepresentation Γ m}
    (hW : W.fixed.eulerClass (two_lt_numPoints Γ m) =
      (conifoldObstructions Γ m (-(P + Q)) (braneWeights P Q 1)).fixed.eulerClass
        (two_lt_numPoints Γ m))
    (hE : (W.sum (discObstructionLines Γ m μ P Q)).HasRealFibres E) (hB : B.HasRealFibres E.fixed) :
    virtualClass Γ m (-(P + Q)) (braneWeights P Q 1) = B.eulerClass (two_lt_numPoints Γ m) := by
  have hg := two_lt_numPoints Γ m
  obtain hs | hs := subsingleton_or_nontrivial
    (evenRing (∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ m v)))
  · exact Subsingleton.elim _ _
  have h0 := virtualClass_braneWeights_eq_zero_or (Γ := Γ) (m := m) hP hQ one_ne_zero
  rw [mul_one] at h0
  obtain h0 | h0 := h0
  · have h1 : (W.sum (discObstructionLines Γ m μ P Q)).fixed.eulerClass hg = 0 := by
      rw [TorusBundle.eulerClass_fixed_sum, hW]
      exact mul_eq_zero_of_left h0 _
    rw [h0]
    obtain h2 | h2 := hE.fixed.eulerClass_eq_or hg hB
    · rw [h2, h1]
    · rw [h2, h1, neg_zero]
  classical
  have h1 : virtualClass Γ m (-(P + Q)) (braneWeights P Q 1) = 1 :=
    (TorusBundle.eulerClass_restrict (conifoldObstructions Γ m _ _) hg _).trans
      (prod_eq_one fun i _ => if_neg (h0 i))
  have h2 : W.fixed.rank = 0 := by
    by_contra h
    have h3 := W.fixed.isNilpotent_eulerClass hg (fun i => i.2) h
    rw [hW.trans h1] at h3
    exact not_isNilpotent_one h3
  rw [h1, hB.eulerClass_eq_one hg fun A => ?_]
  obtain ⟨-, ε, -⟩ := hE.fixed
  refine @Equiv.subsingleton _ _ (ε A).toEquiv (@Pi.instSubsingleton _ _ fun i => ?_)
  obtain ⟨⟨_ | _, i⟩, hi⟩ := i
  · obtain ⟨φ, -⟩ := (W.bundle i).exists_frame (A.part (W.vertex i))
    have : IsEmpty (W.coord i) :=
      Fintype.card_eq_zero_iff.1 (sum_eq_zero_iff.1 h2 ⟨i, hi⟩ (mem_univ _))
    exact φ.toEquiv.subsingleton
  · exact absurd hi (weight_discObstructionLines_ne_zero hμ i)

end GromovWitten.FixedMaps

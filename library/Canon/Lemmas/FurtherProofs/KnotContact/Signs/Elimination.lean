/-
The sign of the linearised equation of a disc with further unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Solutions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RelativeSigns

/-!
# Elimination of unknowns

The linearised equation of a disc is oriented by solutions.  It keeps its sign with other cut-offs
of the variations at the punctures, and with further unknowns that follow the solutions.

## Main results

* `KnotContact.FramedTarget.HasSign.addUnknowns`
-/

open Set SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

variable {T : FramedTarget} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {r : Vec} {top : EndOperator}
  {E : Fin k → EndOperator} {s : Fin k → Vec} {n : ℕ} {v : Fin n → ℂ → Vec} {σ τ : ℤˣ}

/-- **Elimination.**  The linearised equation of a disc oriented by the solutions `v` is taken with
other cut-offs `ζ` of the variations at the punctures, with the further unknowns `η`, and with
equations `Q` that are zero on `ζ`.  Its sign changes by that of the determinant of `Q` on `v` and
`η`. -/
theorem HasSign.addUnknowns (hP : (T.problem x u r).HasIndex n) (htop : top.IsCap r)
    (hE : ∀ i, (E i).IsCap (s i)) (hends : (T.problem x u r).HasEnds top E)
    (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hv : ∀ i, T.IsSolution x u r (v i)) (h : T.HasSign x u r v top E σ)
    {ζ : Fin (k * 2) → ℂ → Vec} (hζ : ∀ j, ζ j - T.endVariation x u j ∈ (T.problem x u r).sections)
    {m : ℕ} {η : Fin (m * 2) → ℂ → Vec} (hη : ∀ l, ∃ c : Fin (k * 2) → ℝ,
      η l - ∑ j, c j • T.endVariation x u j ∈ (T.problem x u r).sections)
    {Q : Fin (n + m * 2) → (ℂ → Vec) → ℝ} (hQ : ∀ i j, Q i (ζ j) = 0) :
    let P : DiscProblem :=
      { T.problem x u r with
        unknowns := k * 2 + m * 2
        image := fun j => dbarOperator x (T.potential u) (Fin.append ζ η j) }
    P.HasEnds top E → P.IsFramedBy Q →
      0 < ((τ : ℤ) : ℝ) * (Matrix.of fun i j => Q i (Fin.append v η j)).det →
        P.HasSign top E Q (σ * τ) := by
  intro P hPe hPQ hτ
  obtain ⟨⟨Q', hQe, hQ', hdet⟩, h⟩ := h
  rw [mul_comm σ τ]
  refine DiscProblem.HasSign.mul_relSign (P := T.problem x u r) (C := E) (r := s) hP htop hE hends
    hQ' (even_two.mul_left k) ((even_two.mul_left k).add (even_two.mul_left m))
    (h Q' ⟨hQe, hQ', hdet⟩) hPe hPQ ?_
  have hlin {q} (hq : q ∈ discForms x) : IsLinearMap ℝ q := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨z, -, ℓ, rfl⟩
      exact ⟨fun _ _ => map_add ℓ _ _, fun _ _ => map_smul ℓ _ _⟩
    · exact (0 : (ℂ → Vec) →ₗ[ℝ] ℝ).isLinear
    · exact fun a b _ _ ha hb => (ha.mk' a + hb.mk' b).isLinear
    · exact fun c a _ ha => (c • ha.mk' a).isLinear
  have hpi {m : ℕ} {q : Fin m → (ℂ → Vec) → ℝ} (hq : ∀ i, q i ∈ discForms x) :
      IsLinearMap ℝ fun ξ i => q i ξ :=
    ⟨fun a b => funext fun i => (hlin (hq i)).map_add a b,
      fun c a => funext fun i => (hlin (hq i)).map_smul c a⟩
  let U1 : Submodule ℝ (ℂ → Vec) :=
    { carrier := {ξ | ContDiffOn ℝ ∞ ξ (puncturedHalf x)}
      add_mem' := ContDiffOn.add
      zero_mem' := contDiffOn_const
      smul_mem' := fun c _ h => contDiffOn_const.smul h }
  have hD : IsLinearMap ℝ fun ξ : U1 => dbarOperator x (T.potential u) ξ :=
    ⟨fun ξ η => dbarOperator_add ξ.2 η.2, fun c ξ => dbarOperator_smul ξ.2 c⟩
  choose C hC using hη
  choose hv B hB using hv
  have key := relSign_addUnknowns (U0 := discSectionSpace x (T.boundaryFrame u) r)
    (T0 := discTargetSpace x) (Q0 := discForms x) (U1 := U1) (fun ξ h => h.2.1) hD
    (Submodule.zero_mem _) hs hζ (C := Matrix.of fun j l => C l j) hC
    (B := Matrix.of fun j l => B l j) hB hv (hpi (q := Q) hPQ.2.1)
    (fun j => funext fun i => hQ i j) (hpi (q := Q') hQ'.2.1) (fun j => funext fun i => hQe i j)
    hPQ hQ'
  rw [(even_two.mul_left m).neg_one_pow, one_mul, sign_pos hdet, SignType.coe_one, mul_one] at key
  refine key.trans ?_
  rcases Int.units_eq_one_or τ with rfl | rfl
  · rw [sign_pos (by simpa using hτ)]
    rfl
  · rw [sign_neg (by simpa using hτ)]
    rfl

end KnotContact.FramedTarget

end

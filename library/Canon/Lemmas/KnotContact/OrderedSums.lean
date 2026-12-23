/-
Sums of Cauchy-Riemann operators in another order.
-/
import Canon.Lemmas.FloerApplications.Signs.Product.Order
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ProblemLists

/-!
# Sums in another order

A problem on the closed disc is glued from operators, whose unknowns and equations are listed one
after the other.  Another order multiplies its sign by those of two permutations.

## Main results

* `FarFloer.Signs.isReordered_append_equations`: two blocks of equations exchanged.
* `SingularInstanton.TransportSign.of_isReordered`: unknowns and equations in another order.
* `KnotContact.EndProblem.HasClosedSign.swap`: two parts of a problem on the closed disc exchanged.
-/

open FarFloer.Signs FloerAnalysis.Orientation Filter Set SingularInstanton

noncomputable section

/-- Two blocks of equations exchanged. -/
theorem FarFloer.Signs.isReordered_append_equations {U T : Type*} {k m n : ℕ} (ψ : Fin k → T)
    (Q : U → Fin m → ℝ) (Q' : U → Fin n → ℝ) (v : Fin m → ℝ) (v' : Fin n → ℝ) :
    IsReordered ⟨k, m + n, ψ, fun ξ => Fin.append (Q ξ) (Q' ξ), .of fun i _ => Fin.append v v' i⟩
      ⟨k, n + m, ψ, fun ξ => Fin.append (Q' ξ) (Q ξ), .of fun i _ => Fin.append v' v i⟩
      ((-1) ^ (m * n)) := by
  have h {f : Fin m → ℝ} {f' : Fin n → ℝ} (i : Fin (m + n)) :
      Fin.append f f' i = Fin.append f' f (finAddFlip i) := by
    induction i using Fin.addCases <;> simp
  refine ⟨Equiv.refl _, (finAddFlip : Fin (m + n) ≃ Fin (n + m)), fun _ => rfl, fun _ => h,
    fun i _ => h i, ?_⟩
  exact (congrArg₂ (· * ·) (placeSign_finAddFlip m n) (placeSign_finCongr rfl)).trans (mul_one _)

namespace SingularInstanton

/-- The unknowns and equations at the start of a path of operators in another order. -/
theorem TransportSign.of_isReordered {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {f g h : Border U T}
    {s ε : ℤ} (hs : TransportSign D U0 T0 Q0 f g s) (h0 : s ≠ 0) (hf : IsReordered h f ε) :
    TransportSign D U0 T0 Q0 h g (ε * s) := by
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := hs.1 0 ⟨le_rfl, zero_le_one⟩
  have hl := (hs.1 0 ⟨le_rfl, zero_le_one⟩).isLinearMap
  have hb := (hs.isFraming h0).1
  obtain ⟨h1, h2⟩ := hf.relSign_eq hl hb
  rw [← h2]
  exact transportSign_change_left hl h1 hb hs

end SingularInstanton

namespace KnotContact

/-- Two lists joined in the other order. -/
private theorem exists_equiv_append_swap {α : Type*} (l l' : List α) :
    ∃ σ : Fin (l ++ l').length ≃ Fin (l' ++ l).length,
      (∀ j, (l ++ l').get j = (l' ++ l).get (σ j)) ∧
        placeSign σ = (-1) ^ (l.length * l'.length) := by
  refine ⟨(finCongr List.length_append).trans
    (finAddFlip.trans (finCongr List.length_append.symm)), fun j => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := (finCongr (List.length_append (as := l) (bs := l')).symm).surjective j
    induction j using Fin.addCases <;> simp
  · rw [placeSign_trans, placeSign_trans, placeSign_finCongr, placeSign_finCongr,
      placeSign_finAddFlip, one_mul, mul_one]

/-- **Two parts of a problem on the closed disc exchanged.** -/
theorem EndProblem.HasClosedSign.swap {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {l l' : List (ℂ → Vec)} {L L' : List ((ℂ → Vec) → ℝ)} {σ : ℤˣ}
    (h : (ofLists F B (l ++ l') (L ++ L')).HasClosedSign σ) :
    (ofLists F B (l' ++ l) (L' ++ L)).HasClosedSign
      ((-1) ^ (l.length * l'.length + L.length * L'.length) * σ) := by
  refine ⟨h.1, fun Φ hΦ => ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_equiv_append_swap l' l
  obtain ⟨e, he, he'⟩ := exists_equiv_append_swap L' L
  have h1 := TransportSign.of_isReordered (h.2 Φ hΦ) σ.ne_zero
    (h := (ofLists F B (l' ++ l) (L' ++ L)).gaugedBorder Φ)
    (ε := (-1) ^ (l.length * l'.length + L.length * L'.length))
    ⟨u, e, fun j => funext fun z => congrArg (fun φ : ℂ → Vec => (Φ z).inverse (φ z)) (hu j),
      fun ξ i => congrArg (fun q : (ℂ → Vec) → ℝ => q fun z => Φ z (ξ z)) (he i), fun _ _ => rfl,
      (congrArg₂ (· * ·) he' hu').trans
        (by rw [← pow_add, add_comm, mul_comm l'.length, mul_comm L'.length])⟩
  push_cast
  exact h1

end KnotContact

end

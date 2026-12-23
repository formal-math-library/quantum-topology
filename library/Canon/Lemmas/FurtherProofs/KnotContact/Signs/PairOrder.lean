/-
The order of added unknowns that come in pairs.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndProblem

/-!
# Unknowns in pairs

Added unknowns that come in pairs may stand in any order: pairs in another order are an even
permutation, so the signs of framed problems are the same.

## Main results

* `KnotContact.sign_eq_one_of_pairs`: pairs in another order.
* `KnotContact.DiscProblem.HasSign.of_pairs`: signs do not depend on the order of the pairs.
-/

noncomputable section

namespace KnotContact

open FloerAnalysis.Orientation SingularInstanton

/-- Pairs in another order are an even permutation. -/
theorem sign_eq_one_of_pairs {ι : Type*} [Fintype ι] {n : ℕ} {e e' : ι × Fin 2 ≃ Fin n}
    (h : ∀ i, Even (e (i, 0) : ℕ) ∧ (e (i, 1) : ℕ) = e (i, 0) + 1)
    (h' : ∀ i, Even (e' (i, 0) : ℕ) ∧ (e' (i, 1) : ℕ) = e' (i, 0) + 1) :
    Equiv.Perm.sign (e.symm.trans e') = 1 := by
  classical
  have key (i : ι) : ∃ j, e' (i, 0) = e (j, 0) := by
    obtain ⟨⟨j, l⟩, hj⟩ := e.surjective (e' (i, 0))
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · exact ⟨j, hj.symm⟩
    · have := h' i
      rw [← hj, (h j).2, Nat.even_add_one] at this
      exact absurd (h j).1 this.1
  choose σ hσ using key
  have hσ' (x : ι × Fin 2) : e' x = e (σ x.1, x.2) := by
    obtain ⟨i, l⟩ := x
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · exact hσ i
    · exact Fin.ext (by rw [(h' i).2, hσ, (h _).2])
  have hinj : Function.Injective σ := fun i j hij =>
    congrArg Prod.fst (e'.injective (show e' (i, 0) = e' (j, 0) by rw [hσ, hσ, hij]))
  have : e.symm.trans e' = e.permCongr
      (Equiv.prodCongrLeft fun _ => Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)) :=
    Equiv.ext fun j => hσ' _
  rw [this, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two,
    Int.units_mul_self]

/-- An even change of the order of the unknowns of the first framing does not change the transported
sign. -/
private theorem transportSign_of_reorder {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {m n : ℕ}
    {ψ ψ' : Fin m → T} {Q : U → Fin n → ℝ} {f : Border U T} {s : ℤ} (hs : s ≠ 0)
    {σ : Equiv.Perm (Fin m)} (hσ : Equiv.Perm.sign σ = 1) (hψ : ∀ j, ψ' j = ψ (σ j))
    (h : TransportSign D U0 T0 Q0 ⟨m, n, ψ, Q, 0⟩ f s) :
    TransportSign D U0 T0 Q0 ⟨m, n, ψ', Q, 0⟩ f s := by
  obtain ⟨⟨E, rfl, hlin⟩, F, rfl⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hl, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := h
  refine ⟨hl, N, r, g, h0, h1, hm, hfr, hc, ?_⟩
  obtain ⟨hA, hB, -⟩ := isFraming_of_relSign_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
  have hA' := isFraming_reindex (f := ⟨m, n, ψ', Q, 0⟩) (g := ⟨m, n, ψ, Q, 0⟩) σ (Equiv.refl _) hψ
    (fun _ _ => rfl) (fun _ _ => rfl) hA
  rw [← relSign_trans hlin hA' hA hB, relSign_reindex hlin (f := ⟨m, n, ψ', Q, 0⟩)
    (g := ⟨m, n, ψ, Q, 0⟩) rfl rfl σ 1 hψ (fun _ _ => rfl) (fun _ _ => rfl) hA, hσ]
  simp

/-- Signs do not depend on the order of the added unknowns when these come in pairs. -/
theorem DiscProblem.HasSign.of_pairs {P : DiscProblem} {top : EndOperator}
    {C : Fin P.arity → EndOperator} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : P.IsFramedBy Q)
    {σ : ℤˣ} (h : P.HasSign top C Q σ)
    {ι : Type*} [Fintype ι] {m : ℕ} {e : ι × Fin 2 ≃ Fin P.unknowns} {e' : ι × Fin 2 ≃ Fin m}
    (he : ∀ i, Even (e (i, 0) : ℕ) ∧ (e (i, 1) : ℕ) = e (i, 0) + 1)
    (he' : ∀ i, Even (e' (i, 0) : ℕ) ∧ (e' (i, 1) : ℕ) = e' (i, 0) + 1)
    {ψ : Fin m → ℂ → Vec} (hψ : ∀ x, ψ (e' x) = P.image (e x)) :
    let P' : DiscProblem := { P with unknowns := m, image := ψ }
    P'.IsFramedBy Q ∧ P'.HasSign top C Q σ := by
  obtain rfl : m = P.unknowns := Fin.equiv_iff_eq.1 ⟨e'.symm.trans e⟩
  have hψ' (j : Fin P.unknowns) : ψ j = P.image (e'.symm.trans e j) := by
    simpa using hψ (e'.symm j)
  refine ⟨isFraming_reindex (f := ⟨P.unknowns, n, ψ, _, 0⟩) (g := ⟨P.unknowns, n, P.image, _, 0⟩)
    (U0 := discSectionSpace P.puncture P.frame P.radial) (T0 := discTargetSpace P.puncture)
    (e'.symm.trans e) (Equiv.refl _) hψ' (fun _ _ => rfl) (fun _ _ => rfl) hQ, ?_⟩
  obtain ⟨ε₀, h0, h⟩ := h
  exact ⟨ε₀, h0, fun ε hε => ⟨(h ε hε).1, fun Φ hΦ => transportSign_of_reorder σ.ne_zero
    (sign_eq_one_of_pairs he' he) (fun j => by simp only [hψ']) ((h ε hε).2 Φ hΦ)⟩⟩

end KnotContact

end

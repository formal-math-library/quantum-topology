/-
Two distant caps exchange as two distant cups do.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection

/-!
# Two distant caps

A product of two caps is the reflection of the product of their cups in the other order, and the
first cap is projective as a right module when its cup is as a left one. So two distant caps
exchange as soon as two distant cups do and cups are projective at the top.

## Main results

* `FloerLinks.Webster.hasCapCapExchange_of_hasCupCupExchange`
-/

noncomputable section

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- No higher `Tor` from a cast right module that is projective. -/
theorem isTorAcyclic_cast_of_projective {l₁ l₂ l₃ : ℕ} {a a' : Fin l₁ → I → ℕ}
    {b b' : Fin l₂ → I → ℕ} {α α' β β' : Multiset I} {c : Fin l₃ → I → ℕ} {γ : Multiset I}
    (ha : a = a') (hα : α = α') (hb : b = b') (hβ : β = β')
    (G : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D b β) ℤ)
    (hG : Module.Projective (TensorProductAlgebra Q b β)ᵐᵒᵖ G.carrier)
    (H : RightGradedModuleCat.GradedBimodule (grading C Q D b' β') (grading C Q D c γ) ℤ) :
    IsTorAcyclic (TensorProductAlgebra Q b' β') (castBimodule ha hα hb hβ G).carrier H.carrier := by
  subst ha hα hb hβ
  have : Module.Projective (TensorProductAlgebra Q b β)ᵐᵒᵖ
      (castBimodule rfl rfl rfl rfl G).carrier := hG
  exact isTorAcyclic_of_projective_left

omit [Fintype I] [NeZero D] in
/-- A cap is projective as a right module when its cup is at the top. -/
theorem projective_capBimodule {w : List I} {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ)
    (j : Fin (l + 1)) (ν : Multiset I)
    [Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      (cupBimodule C Q D w lamPlus j ν).carrier] :
    Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)ᵐᵒᵖ
      (capBimodule C Q D w lamPlus j ν).carrier :=
  (isReflection_cup_cap w lamPlus j ν).projective (TensorProductAlgebra.flip_flip Q _)
    (TensorProductAlgebra.flip_mul Q _) (map_add _)

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Products of reflections in the other order agree when the products do and the new pairs have
no higher `Tor`. -/
theorem productsAgree_reflection {l₁ l₂ l₂' l₃ : ℕ} {a a' : Fin l₁ → I → ℕ}
    {b : Fin l₂ → I → ℕ} {b' : Fin l₂' → I → ℕ} {c : Fin l₃ → I → ℕ} {α β β' γ γ' : Multiset I}
    (ea : a = a') (eγ : γ = γ')
    {G₁ : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D b β) ℤ}
    {H₁ : RightGradedModuleCat.GradedBimodule (grading C Q D b β) (grading C Q D c γ) ℤ}
    {G₂ : RightGradedModuleCat.GradedBimodule (grading C Q D a' α) (grading C Q D b' β') ℤ}
    {H₂ : RightGradedModuleCat.GradedBimodule (grading C Q D b' β') (grading C Q D c γ') ℤ}
    {G₁' : RightGradedModuleCat.GradedBimodule (grading C Q D b β) (grading C Q D a α) ℤ}
    {H₁' : RightGradedModuleCat.GradedBimodule (grading C Q D c γ) (grading C Q D b β) ℤ}
    {G₂' : RightGradedModuleCat.GradedBimodule (grading C Q D b' β') (grading C Q D a' α) ℤ}
    {H₂' : RightGradedModuleCat.GradedBimodule (grading C Q D c γ') (grading C Q D b' β') ℤ}
    (hG₁ : IsReflection (TensorProductAlgebra.flip Q a) (TensorProductAlgebra.flip Q b) G₁ G₁')
    (hH₁ : IsReflection (TensorProductAlgebra.flip Q b) (TensorProductAlgebra.flip Q c) H₁ H₁')
    (hG₂ : IsReflection (TensorProductAlgebra.flip Q a') (TensorProductAlgebra.flip Q b') G₂ G₂')
    (hH₂ : IsReflection (TensorProductAlgebra.flip Q b') (TensorProductAlgebra.flip Q c) H₂ H₂')
    (t : IsTorAcyclic (TensorProductAlgebra Q b' β') H₂'.carrier G₂'.carrier)
    (t' : IsTorAcyclic (TensorProductAlgebra Q b β) (castBimodule rfl eγ rfl rfl H₁').carrier
      (castBimodule rfl rfl ea rfl G₁').carrier)
    (h : ProductsAgree G₁ H₁ (castBimodule ea.symm rfl rfl rfl G₂)
      (castBimodule rfl rfl rfl eγ.symm H₂)) :
    ProductsAgree H₂' G₂' (castBimodule rfl eγ rfl rfl H₁') (castBimodule rfl rfl ea rfl G₁') := by
  refine ⟨t, t', ?_⟩
  subst ea eγ
  have iA : ∀ x : TensorProductAlgebra Q a α,
      TensorProductAlgebra.flip Q a (TensorProductAlgebra.flip Q a x) = x :=
    TensorProductAlgebra.flip_flip Q a
  have iB : ∀ x : TensorProductAlgebra Q b β,
      TensorProductAlgebra.flip Q b (TensorProductAlgebra.flip Q b x) = x :=
    TensorProductAlgebra.flip_flip Q b
  have iB' : ∀ x : TensorProductAlgebra Q b' β',
      TensorProductAlgebra.flip Q b' (TensorProductAlgebra.flip Q b' x) = x :=
    TensorProductAlgebra.flip_flip Q b'
  have iC : ∀ x : TensorProductAlgebra Q c γ,
      TensorProductAlgebra.flip Q c (TensorProductAlgebra.flip Q c x) = x :=
    TensorProductAlgebra.flip_flip Q c
  obtain ⟨i⟩ := (hG₁.prod hH₁ iA iB iC).nonempty_iso (hG₂.prod hH₂ iA iB' iC) iA iC h.2.2
  exact ⟨i.symm⟩

omit [Fintype I] [NeZero D] in
/-- **Two distant caps exchange** when two distant cups do and cups are projective at the top. -/
theorem hasCapCapExchange_of_hasCupCupExchange {w : List I} (hproj : HasCupProjective C Q D w)
    (hcup : HasCupCupExchange C Q D w) : HasCapCapExchange C Q D w := by
  intro l lam i j i₀ j₀ ν hi hj hij hi₀ hj₀ e eν
  refine productsAgree_reflection e eν ?_ ?_ ?_ ?_ ?_ ?_
    (hcup lam i j i₀ j₀ ν hi hj hij hi₀ hj₀ e.symm eν.symm)
  · exact isReflection_cup_cap w _ _ _
  · exact isReflection_cup_cap (l := l + 2) w _ _ _
  · exact isReflection_cup_cap w _ _ _
  · exact isReflection_cup_cap (l := l + 2) w _ _ _
  · have := hproj (l := l + 2) lam j (ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀) hj
    have := projective_capBimodule (l := l + 2) (C := C) (Q := Q) (D := D) (w := w) lam j
      (ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀)
    exact isTorAcyclic_of_projective_left
  · have := hproj (l := l + 2) lam i (ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀) hi
    exact isTorAcyclic_cast_of_projective rfl eν rfl rfl _
      (projective_capBimodule (l := l + 2) (C := C) (Q := Q) (D := D) (w := w) lam i
        (ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀)) _

end FloerLinks.Webster

end

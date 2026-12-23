/-
Complex borders side by side.
-/
import Canon.InstantonFloer.Orientation

/-!
# Complex borders side by side

Two complex borders, one after the other, are a complex border.

## Main result

* `SingularInstanton.Border.append_ofComplex`.
-/

namespace SingularInstanton.Border

variable {U T : Type*}

/-- Borders of one level with the same parts. -/
theorem mk_eq_mk {m n m' n' : ℕ} (hm : m = m') (hn : n = n') {ψ : Fin m → T} {ψ' : Fin m' → T}
    {Q : U → Fin n → ℝ} {Q' : U → Fin n' → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {M' : Matrix (Fin n') (Fin m') ℝ} (hψ : ∀ j, ψ j = ψ' (Fin.cast hm j))
    (hQ : ∀ u i, Q u i = Q' u (Fin.cast hn i))
    (hM : ∀ i j, M i j = M' (Fin.cast hn i) (Fin.cast hm j)) :
    (⟨m, n, ψ, Q, M⟩ : Border U T) = ⟨m', n', ψ', Q', M'⟩ := by
  subst hm hn
  obtain rfl : ψ = ψ' := funext hψ
  obtain rfl : Q = Q' := funext fun u => funext (hQ u)
  obtain rfl : M = M' := Matrix.ext hM
  rfl

/-- The real coordinates of two complex levels side by side. -/
theorem divNat_modNat_append {k k' : ℕ} (h : k * 2 + k' * 2 = (k + k') * 2) :
    (∀ j : Fin (k * 2), (Fin.cast h (Fin.castAdd (k' * 2) j)).divNat =
        Fin.castAdd k' j.divNat ∧
      ((Fin.cast h (Fin.castAdd (k' * 2) j)).modNat : ℕ) = j.modNat) ∧
    ∀ j : Fin (k' * 2), (Fin.cast h (Fin.natAdd (k * 2) j)).divNat = Fin.natAdd k j.divNat ∧
      ((Fin.cast h (Fin.natAdd (k * 2) j)).modNat : ℕ) = j.modNat := by
  refine ⟨fun j => ⟨Fin.ext ?_, ?_⟩, fun j => ⟨Fin.ext ?_, ?_⟩⟩
  · simp [Fin.coe_divNat]
  · simp [Fin.coe_modNat]
  · simp [Fin.coe_divNat]
    omega
  · simp [Fin.coe_modNat]

/-- **Complex borders side by side** are a complex border. -/
theorem append_ofComplex (JT : T → T) {k l k' l' : ℕ} (ψ : Fin k → T) (Q : U → Fin l → ℂ)
    (N : Matrix (Fin l) (Fin k) ℂ) (ψ' : Fin k' → T) (Q' : U → Fin l' → ℂ)
    (N' : Matrix (Fin l') (Fin k') ℂ) :
    (ofComplex JT k l ψ Q N).append (ofComplex JT k' l' ψ' Q' N') =
      ofComplex JT (k + k') (l + l') (Fin.append ψ ψ') (fun u => Fin.append (Q u) (Q' u))
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (N i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (N' i₂) j) i) := by
  have hk : k * 2 + k' * 2 = (k + k') * 2 := (add_mul _ _ _).symm
  have hl : l * 2 + l' * 2 = (l + l') * 2 := (add_mul _ _ _).symm
  obtain ⟨k₁, k₂⟩ := divNat_modNat_append hk
  obtain ⟨l₁, l₂⟩ := divNat_modNat_append hl
  simp only [ofComplex, append]
  refine mk_eq_mk hk hl (fun j => ?_) (fun u i => ?_) fun i j => ?_
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [(k₁ j).1]
      split_ifs <;> simp_all
    · simp [(k₂ j).1]
      split_ifs <;> simp_all
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [(l₁ i).1]
      rfl
    · simp [(l₂ i).1]
      rfl
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [(k₁ _).1, (k₂ _).1, (l₁ _).1, (l₂ _).1] <;> rfl

/-- A complex border carried along a complex linear map is complex. -/
theorem transport_ofComplex {JT : T → T} {e : T → T} (he : ∀ x, e (JT x) = JT (e x)) (e' : U → U)
    {k l : ℕ} (ψ : Fin k → T) (Q : U → Fin l → ℂ) (N : Matrix (Fin l) (Fin k) ℂ) :
    (ofComplex JT k l ψ Q N).transport e e' =
      ofComplex JT k l (fun j => e (ψ j)) (fun u => Q (e' u)) N := by
  refine mk_eq_mk rfl rfl (fun j => ?_) (fun _ _ => rfl) fun _ _ => rfl
  simp only [Fin.cast_refl, id_eq]
  split_ifs <;> simp [he]

end SingularInstanton.Border

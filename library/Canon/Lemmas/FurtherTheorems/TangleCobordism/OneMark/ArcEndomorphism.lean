import Canon.Lemmas.KhovanovRozansky.EquivalenceUnique

/-!
# Endomorphisms inside a disc that contains one arc

If all that a disc contains of a marked diagram is one arc, the morphisms of degree zero of its
complex to itself inside the disc are the rational multiples of the identity.  The two end marks of
the arc may be the same.

## Main results

* `FurtherTheorems.TangleCobordism.exists_eq_smul_id`.
-/

noncomputable section

open KhovanovRozansky KhovanovRozansky.ArcsInside MatrixFactorization
open MvPolynomial hiding X

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m : LinkMarking X}

/-- The polynomial of an arc is not zero. -/
theorem arcPoly_ne_zero {ι : Type} (x y : ι) :
    arcPoly n (MvPolynomial.X x : MvPolynomial ι ℚ) (MvPolynomial.X y) ≠ 0 := fun h => by
  have := congrArg (eval fun _ => (1 : ℚ)) h
  simp only [arcPoly, map_sum, map_mul, map_pow, eval_X, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_zero] at this
  norm_cast at this

/-- The odd generator of an arc has a nonzero coefficient in the differential of `1`. -/
theorem factorDifferential_flipArc_ne_zero (γ : m.Index n) {a : Fin m.linkArcs.length}
    (ha : γ (.inr (.inl a)) = (0 : Fin 2)) :
    m.factorDifferential n (Finsupp.single γ 1) (flipArc γ a) ≠ 0 := by
  classical
  have h1 : flipArc γ a (.inr (.inl a)) = (1 : Fin 2) := by rw [flipArc_same, ha]; rfl
  rw [m.factorDifferential_apply, Fintype.sum_eq_single (.inr (.inl a)) fun r hr => ?_,
    sum_genFinset_arc a _ (1 : Fin 2)]
  · rw [smul_ne_zero_iff]
    refine ⟨paritySign_ne_zero _, ?_⟩
    have e : Function.update (flipArc γ a) (.inr (.inl a)) ((1 - 1 : Fin 2) : Fin 2) = γ := by
      rw [flipArc, Function.update_idem]
      exact (congrArg _ ha.symm).trans (Function.update_eq_self _ _)
    rw [h1, e, Finsupp.single_eq_same, mul_one]
    exact arcPoly_ne_zero _ _
  · rw [h1, dEntry_self, zero_mul]
  · refine (congrArg _ (Finset.sum_eq_zero fun g _ => ?_)).trans (smul_zero _)
    rw [Finsupp.single_eq_of_ne fun e => ?_, mul_zero]
    have := congrFun e (.inr (.inl a))
    rw [Function.update_of_ne hr.symm, h1, ha] at this
    exact absurd this (show (1 : Fin 2) ≠ 0 by decide)

/-- **Endomorphisms of an arc**: the morphisms of degree zero inside a disc that contains one arc
and no crossing or mark are the multiples of the identity. -/
theorem exists_eq_smul_id {Q : m.Position ≃. m.Position} {N : m.MarkVar ≃. m.MarkVar}
    {a : Fin m.linkArcs.length} (hN : ∀ x, x ∈ N x) (hQ : ∀ r, r ≠ .inr (.inl a) → r ∈ Q r)
    {T : m.Chain n →ₗ[ℚ] m.Chain n}
    (hT : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 T) :
    ∃ c : ℚ, T = c • LinearMap.id := by
  classical
  obtain ⟨hTl, hh, hd, -⟩ := DiscMatching.isInsideMap_zero_iff.1 hT
  have hpoly : ∀ (q : MvPolynomial m.MarkVar ℚ) (v : m.Chain n), T (q • v) = q • T v := fun q => by
    induction q using MvPolynomial.induction_on with
    | C r =>
      intro v
      rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
    | add q q' hq hq' => intro v; rw [add_smul, add_smul, map_add, hq, hq']
    | mul_X q x hq =>
      intro v
      rw [mul_smul, mul_smul, hq]
      exact congrArg (q • ·) (hTl.1 x x (hN x) v)
  -- the matrix is diagonal, with numbers on the diagonal
  have hoff : ∀ γ δ : m.Index n, δ ≠ γ → T (Finsupp.single γ 1) δ = 0 := fun γ δ hne => by
    by_cases h : ∃ r, r ≠ .inr (.inl a) ∧ δ r ≠ γ r
    · obtain ⟨r, hr, h⟩ := h
      exact apply_eq_zero hTl (hQ r hr) h
    · push Not at h
      obtain rfl : δ = flipArc γ a := funext fun r => by
        by_cases hr : r = .inr (.inl a)
        · subst hr
          rw [flipArc_same]
          exact (show ∀ x y : Fin 2, x ≠ y → x = 1 - y by decide) _ _ fun e =>
            hne (funext fun s => by
              by_cases hs : s = .inr (.inl a)
              · subst hs; exact e
              · exact h s hs)
        · rw [flipArc_of_ne _ _ hr, h r hr]
      refine apply_eq_zero_of_parity hh ?_
      rw [sum_flipArc (fun r g => LinkMarking.genParity n (m.kind r) g), add_zero, ne_eq,
        add_eq_left]
      exact (show ∀ x : Fin 2, (((1 - x : Fin 2) : ℕ) : ZMod 2) - ((x : ℕ) : ZMod 2) ≠ 0 by
        decide) _
  set c : m.Index n → ℚ := fun γ => constantCoeff (T (Finsupp.single γ 1) γ) with hc
  have happly : ∀ (v : m.Chain n) δ, T v δ = C (c δ) * v δ := fun v δ => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, mul_add]
    | single γ q =>
      rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single, hpoly, Finsupp.smul_apply,
        Finsupp.smul_apply]
      by_cases h : δ = γ
      · subst h
        rw [eq_C_of_genDeg_le hh le_rfl, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
          mul_comm]
      · rw [hoff γ δ h, Finsupp.single_eq_of_ne h, smul_zero, mul_zero]
  have hflip₀ : ∀ γ : m.Index n, γ (.inr (.inl a)) = (0 : Fin 2) → c (flipArc γ a) = c γ :=
    fun γ hγ => by
      have e := DFunLike.congr_fun (hd (Finsupp.single γ 1)) (flipArc γ a)
      have hs : T (Finsupp.single γ 1) =
          (C (c γ) : MvPolynomial m.MarkVar ℚ) • Finsupp.single γ 1 := Finsupp.ext fun δ => by
        rw [happly, Finsupp.smul_apply, smul_eq_mul]
        by_cases h : δ = γ
        · rw [h]
        · rw [Finsupp.single_eq_of_ne h, mul_zero, mul_zero]
      rw [hs, map_smul, show paritySign (0 : ZMod 2) = 1 from rfl, one_smul, happly,
        Finsupp.smul_apply, smul_eq_mul] at e
      exact (C_injective _ _ (mul_right_cancel₀ (factorDifferential_flipArc_ne_zero γ hγ) e)).symm
  have hflip : ∀ γ : m.Index n, c (flipArc γ a) = c γ := fun γ => by
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (γ (.inr (.inl a))) with h | h
    · exact hflip₀ γ h
    · have e := hflip₀ (flipArc γ a) (by rw [flipArc_same, h]; rfl)
      rw [flipArc_flipArc] at e
      exact e.symm
  rcases isEmpty_or_nonempty (m.Index n) with h | ⟨⟨γ₀⟩⟩
  · exact ⟨0, LinearMap.ext fun v => Subsingleton.elim _ _⟩
  suffices H : ∀ (S : Finset m.Position) (γ : m.Index n), (∀ r ∉ S, γ r = γ₀ r) → c γ = c γ₀ from
    ⟨c γ₀, LinearMap.ext fun v => Finsupp.ext fun δ => by
      rw [happly, H Finset.univ δ fun r hr => absurd (Finset.mem_univ r) hr]
      exact (smul_eq_C_mul _ _).symm⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun γ h => congrArg c (funext fun r => h r (Finset.notMem_empty r))
  | insert r S hrS ih =>
    intro γ h
    have h' : ∀ r' ∉ S, Function.update γ r (γ₀ r) r' = γ₀ r' := fun r' hr' => by
      by_cases e : r' = r
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne e, h r' (by simp [hr', e])]
    rw [← ih _ h']
    by_cases hr : r = .inr (.inl a)
    · subst hr
      by_cases hg : γ (.inr (.inl a)) = γ₀ (.inr (.inl a))
      · rw [← hg, Function.update_eq_self]
      · rw [← hflip γ, flipArc, (show ∀ x y : Fin 2, x ≠ y → 1 - x = y by decide) _ _ hg]
    · exact (congrArg constantCoeff (apply_self_update hTl γ (hQ r hr) _)).symm

end FurtherTheorems.TangleCobordism

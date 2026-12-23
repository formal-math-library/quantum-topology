/-
Framings of a linear map: the relative sign and the transported sign change when an equation of
the first framing is reversed.
-/
import Canon.Lemmas.InstantonFloer.Framing

/-!
# Reversing an equation of the first of two framings

Reversing one equation of a framing `f` of a map `D` reverses the orientation that it gives to
the determinant line of `D`.  Here this is shown against an arbitrary second framing `g`: the
relative sign of `f` with the equation reversed and `g` is minus that of `f` and `g`, when the
admitted right-hand sides are closed under subtraction and the admitted forms under change of
sign.  So the sign by which a framing at the start of a family of maps differs from a framing
at its end, after transport along the family, changes as well.  A non-zero transported sign
also shows that the two borders are framings of the maps at the two ends.
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}

namespace Border

/-- A framing stays uniquely solvable when it is brought to a level with the same number of
added unknowns and equations. -/
theorem IsFraming.existsUnique_pad_of_eq {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    {μ ν : ℕ} (r : ℕ) (hμ : μ = b.m + r) (hν : ν = b.n + r) {f : T} (hf : f ∈ T0)
    (y : Fin ν → ℝ) :
    ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧
      extend D (b.padψ μ) (b.padQ ν) (b.padM μ ν) x = (f, y) := by
  subst hμ hν
  exact hb.existsUnique_pad r hf y

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- Reversing an equation twice gives the border back. -/
theorem negRow_negRow (b : Border U T) (i : Fin b.n) : (b.negRow i).negRow i = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  change Fin n at i
  have hQ : (fun u => Function.update (Function.update (Q u) i (-Q u i)) i
      (-Function.update (Q u) i (-Q u i) i)) = Q := by
    funext u
    rw [Function.update_idem, Function.update_self, neg_neg, Function.update_eq_self]
  have hM : (M.updateRow i (-M i)).updateRow i (-(M.updateRow i (-M i)) i) = M := by
    ext k j
    by_cases hk : k = i
    · rw [hk]
      simp
    · simp [Matrix.updateRow_ne hk]
  change (⟨m, n, ψ, fun u => Function.update (Function.update (Q u) i (-Q u i)) i
      (-Function.update (Q u) i (-Q u i) i),
    (M.updateRow i (-M i)).updateRow i (-(M.updateRow i (-M i)) i)⟩ : Border U T) = _
  rw [hQ, hM]

/-- A border is a framing exactly when it is one with an equation reversed. -/
theorem isFraming_negRow_iff (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (b : Border U T)
    (i : Fin b.n) : (b.negRow i).IsFraming D U0 T0 Q0 ↔ b.IsFraming D U0 T0 Q0 := by
  refine ⟨fun h => ?_, fun h => h.negRow hQ i⟩
  have h2 := h.negRow hQ i
  rwa [negRow_negRow] at h2

omit [Module ℝ U] in
/-- Reversing the equation `i` of the first of two borders reverses the row `i` of the matrix
that compares them, when the equations of the second border that enter the matrix are solved
by `Border.solve` in their component `i`. -/
theorem compMatrix_updateRow {μ ν : ℕ} (ψ ψ' : Fin μ → T) (Q Q' : U → Fin ν → ℝ)
    (M M' : Matrix (Fin ν) (Fin μ) ℝ) (i : Fin ν)
    (hs : ∀ k : Fin μ ⊕ Fin ν,
      (extend D ψ' Q' M' (solve D U0 ψ' Q' M'
        (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
          (fun i => ((0 : T), Pi.single i (1 : ℝ))) k))).2 i =
      (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
          (fun i => ((0 : T), Pi.single i (1 : ℝ))) k).2 i) :
    compMatrix D U0 ψ ψ' (fun u => Function.update (Q u) i (-Q u i)) Q' (M.updateRow i (-M i)) M' =
      (compMatrix D U0 ψ ψ' Q Q' M M').updateRow (Sum.inr i)
        (-(compMatrix D U0 ψ ψ' Q Q' M M' (Sum.inr i))) := by
  ext l k
  rcases l with j | i'
  · rw [Matrix.updateRow_ne (by simp)]
    simp [compMatrix]
  · by_cases hi : i' = i
    · subst hi
      rw [Matrix.updateRow_self]
      have h := hs k
      have h1 : (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) (Sum.inr i') k =
          (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
            (fun i => ((0 : T), Pi.single i (1 : ℝ))) k).2 i' := by
        rcases k with j | i''
        · simp
        · simp [Matrix.one_apply, Pi.single_apply]
      simp only [extend, Pi.add_apply] at h
      simp only [compMatrix, Matrix.of_apply, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
        Function.update_self, Matrix.sub_mulVec, Pi.neg_apply, h1]
      have h2 : (M.updateRow i' (-M i')).mulVec
          (solve D U0 ψ' Q' M' (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
            (fun i => ((0 : T), Pi.single i (1 : ℝ))) k)).2 i' =
          -M.mulVec (solve D U0 ψ' Q' M' (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
            (fun i => ((0 : T), Pi.single i (1 : ℝ))) k)).2 i' := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [h2]
      linarith
    · rw [Matrix.updateRow_ne (by simpa using hi)]
      simp [compMatrix, Function.update_of_ne hi, Matrix.sub_mulVec, Matrix.mulVec,
        Matrix.updateRow_ne hi]

/-- The vectors of a framing brought to another number of unknowns are admitted right-hand
sides, when zero is one. -/
theorem IsFraming.padψ_mem {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    (hT0 : (0 : T) ∈ T0) (μ : ℕ) (j : Fin μ) : b.padψ μ j ∈ T0 := by
  rw [Border.padψ]
  split_ifs with h
  · exact hb.1 _
  · exact hT0

end Border

/-- Reversing an equation of the first of two borders changes the sign of their relative sign,
when the admitted right-hand sides are closed under subtraction and the admitted forms under
change of sign. -/
theorem relSign_negRow_left {f g : Border U T} (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (hT0 : (0 : T) ∈ T0) (hsub : ∀ a ∈ T0, ∀ b ∈ T0, a - b ∈ T0) (i : Fin f.n) :
    relSign D U0 T0 Q0 (f.negRow i) g = -relSign D U0 T0 Q0 f g := by
  by_cases hC : f.IsFraming D U0 T0 Q0 ∧ g.IsFraming D U0 T0 Q0 ∧ f.n + g.m = g.n + f.m
  · obtain ⟨hf, hg, hidx⟩ := hC
    rw [relSign, if_pos ⟨hf.negRow hQ i, hg, hidx⟩, relSign, if_pos ⟨hf, hg, hidx⟩]
    have hpad : Border.compMatrix D U0 (f.padψ (f.m + g.m))
        (g.padψ (f.m + g.m)) ((f.negRow i).padQ (f.n + g.m))
        (g.padQ (f.n + g.m)) ((f.negRow i).padM (f.m + g.m) (f.n + g.m))
        (g.padM (f.m + g.m) (f.n + g.m)) =
        Border.compMatrix D U0 (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m))
          (fun u => Function.update (f.padQ (f.n + g.m) u) (Fin.castAdd g.m i)
            (-f.padQ (f.n + g.m) u (Fin.castAdd g.m i)))
          (g.padQ (f.n + g.m))
          ((f.padM (f.m + g.m) (f.n + g.m)).updateRow (Fin.castAdd g.m i)
            (-f.padM (f.m + g.m) (f.n + g.m) (Fin.castAdd g.m i)))
          (g.padM (f.m + g.m) (f.n + g.m)) := by
      have h1 := Border.padM_negRow f i g.m
      have h2 : (f.negRow i).padQ (f.n + g.m) = fun u =>
          Function.update (f.padQ (f.n + g.m) u) (Fin.castAdd g.m i)
            (-f.padQ (f.n + g.m) u (Fin.castAdd g.m i)) :=
        funext fun u => Border.padQ_negRow f i g.m u
      exact congrArg₂ (fun q m => Border.compMatrix D U0 (f.padψ (f.m + g.m))
        (g.padψ (f.m + g.m)) q (g.padQ (f.n + g.m)) m (g.padM (f.m + g.m) (f.n + g.m))) h2 h1
    have hs : ∀ k : Fin (f.m + g.m) ⊕ Fin (f.n + g.m),
        (Border.extend D (g.padψ (f.m + g.m)) (g.padQ (f.n + g.m))
          (g.padM (f.m + g.m) (f.n + g.m))
          (Border.solve D U0 (g.padψ (f.m + g.m)) (g.padQ (f.n + g.m))
            (g.padM (f.m + g.m) (f.n + g.m))
            (Sum.elim (fun j => (f.padψ (f.m + g.m) j - g.padψ (f.m + g.m) j,
                (0 : Fin (f.n + g.m) → ℝ)))
              (fun i => ((0 : T), Pi.single i (1 : ℝ))) k))).2 (Fin.castAdd g.m i) =
          (Sum.elim (fun j => (f.padψ (f.m + g.m) j - g.padψ (f.m + g.m) j,
                (0 : Fin (f.n + g.m) → ℝ)))
              (fun i => ((0 : T), Pi.single i (1 : ℝ))) k).2 (Fin.castAdd g.m i) := fun k => by
      have hmem : (Sum.elim (fun j => (f.padψ (f.m + g.m) j - g.padψ (f.m + g.m) j,
          (0 : Fin (f.n + g.m) → ℝ))) (fun i => ((0 : T), Pi.single i (1 : ℝ))) k).1 ∈ T0 := by
        rcases k with j | i'
        · exact hsub _ (hf.padψ_mem hT0 _ j) _ (hg.padψ_mem hT0 _ j)
        · exact hT0
      exact congrArg (fun p => p.2 (Fin.castAdd g.m i))
        (Border.solve_spec (hg.existsUnique_pad_of_eq f.m (add_comm _ _) hidx hmem _).exists).2
    have hdet : ∀ (A : Matrix (Fin (f.m + g.m) ⊕ Fin (f.n + g.m))
        (Fin (f.m + g.m) ⊕ Fin (f.n + g.m)) ℝ) (r : Fin (f.m + g.m) ⊕ Fin (f.n + g.m)),
        (A.updateRow r (-A r)).det = -A.det := fun A r => by
      have h := Matrix.det_updateRow_smul A r (-1 : ℝ) (A r)
      rw [Matrix.updateRow_eq_self] at h
      simpa using h
    have key : ((SignType.sign (Border.compMatrix D U0 (f.padψ (f.m + g.m))
        (g.padψ (f.m + g.m)) ((f.negRow i).padQ (f.n + g.m))
        (g.padQ (f.n + g.m)) ((f.negRow i).padM (f.m + g.m) (f.n + g.m))
        (g.padM (f.m + g.m) (f.n + g.m))).det : SignType) : ℤ) =
        -((SignType.sign (Border.compMatrix D U0 (f.padψ (f.m + g.m))
          (g.padψ (f.m + g.m)) (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m))
          (f.padM (f.m + g.m) (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m))).det :
            SignType) : ℤ) := by
      rw [hpad, Border.compMatrix_updateRow _ _ _ _ _ _ _ hs, hdet, Left.sign_neg]
      simp
    exact key
  · have hC' : ¬((f.negRow i).IsFraming D U0 T0 Q0 ∧ g.IsFraming D U0 T0 Q0 ∧
        (f.negRow i).n + g.m = g.n + (f.negRow i).m) := fun h =>
      hC ⟨(Border.isFraming_negRow_iff hQ f i).mp h.1, h.2.1, h.2.2⟩
    rw [relSign, if_neg hC', relSign, if_neg hC, neg_zero]

variable {D : ℝ → U → T}

/-- Two framings that differ by a non-zero sign after transport are framings of the maps at the
two ends of the family. -/
theorem TransportSign.isFraming {f0 f1 : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 f0 f1 s) (hs : s ≠ 0) :
    f0.IsFraming (D 0) U0 T0 Q0 ∧ f1.IsFraming (D 1) U0 T0 Q0 := by
  obtain ⟨-, N, r, g, -, -, -, -, -, h6⟩ := h
  constructor
  · by_contra hf
    rw [relSign, if_neg fun h => hf h.1, zero_mul, zero_mul] at h6
    exact hs h6.symm
  · by_contra hf
    have hz : relSign (D 1) U0 T0 Q0 (g (Fin.last N)) f1 = 0 := by
      rw [relSign, if_neg fun h => hf h.2.1]
    rw [hz, mul_zero] at h6
    exact hs h6.symm

/-- Reversing an equation of the framing at the start of a family of maps changes the sign by
which it differs from the framing at the end. -/
theorem TransportSign.negRow_left {f0 f1 : Border U T} {s : ℤ}
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (hT0 : (0 : T) ∈ T0)
    (hsub : ∀ a ∈ T0, ∀ b ∈ T0, a - b ∈ T0) (h : TransportSign D U0 T0 Q0 f0 f1 s)
    (i : Fin f0.n) : TransportSign D U0 T0 Q0 (f0.negRow i) f1 (-s) := by
  obtain ⟨hl, N, r, g, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hl, N, r, g, h1, h2, h3, h4, h5, ?_⟩
  rw [relSign_negRow_left hQ hT0 hsub, ← h6]
  ring

end SingularInstanton

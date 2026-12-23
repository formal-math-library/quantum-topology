/-
Framings with further unknowns that are cancelled by further equations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Dual pairs

A framing of a linear map `D` stays one when vectors `D (η j)` are added on which the old forms
vanish, together with forms that are dual to the `η j`.  The relative sign of the two is `(-1) ^ a`
for `a` such pairs.

## Main results

* `KnotContact.isFraming_append_dual`: the framing.
* `KnotContact.relSign_append_dual`: its relative sign.
-/

open FloerAnalysis.Orientation SingularInstanton

noncomputable section

namespace KnotContact

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {c : Border U T} {a : ℕ}
  {η : Fin a → U} {q : U → Fin a → ℝ}

/-- **Dual pairs** added to a framing. -/
theorem isFraming_append_dual (hD : IsLinearMap ℝ fun u : U0 => D u) (hc : c.IsFraming D U0 T0 Q0)
    (hη : ∀ j, η j ∈ U0) (hDη : ∀ j, D (η j) ∈ T0) (hq : ∀ i, (fun u => q u i) ∈ Q0)
    (hql : IsLinearMap ℝ fun u : U0 => q u) (h0 : ∀ j, c.Q (η j) = 0)
    (h1 : ∀ j, q (η j) = Pi.single j 1) :
    (c.append ⟨a, a, fun j => D (η j), q, 0⟩).IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := c
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := hc
  change ∀ j, Q (η j) = 0 at h0
  change ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v at hadd
  change ∀ c : ℝ, ∀ u ∈ U0, Q (c • u) = c • Q u at hsmul
  change ∀ f ∈ T0, ∀ y, ∃! x : U × (Fin m → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (f, y) at hsol
  let DL := IsLinearMap.mk' _ hD
  let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
    ⟨⟨fun u => Q u, fun u v => hadd _ u.2 _ v.2⟩, fun c u => hsmul c _ u.2⟩
  let qL := IsLinearMap.mk' _ hql
  let ηU : Fin a → U0 := fun j => ⟨η j, hη j⟩
  have key (u : U0) (p : Fin m → ℝ) (c : Fin a → ℝ) (f : T) (y : Fin n → ℝ) (y' : Fin a → ℝ) :
      Border.extend D (Fin.append ψ fun j => D (η j)) (fun u => Fin.append (Q u) (q u))
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
          (fun i₂ => Fin.addCases 0 ((0 : Matrix (Fin a) (Fin a) ℝ) i₂) j) i)
        ((u : U), Fin.append p c) = (f, Fin.append y y') ↔
        Border.extend D ψ Q M (((u + ∑ j, c j • ηU j : U0) : U), p) = (f, y) ∧
          c = q (u + ∑ j, c j • ηU j : U0) - y' := by
    have e1 : D (u + ∑ j, c j • ηU j : U0) = D u + ∑ j, c j • D (η j) := by
      have := DL.map_add u (∑ j, c j • ηU j)
      simp only [map_sum, map_smul] at this
      exact this
    have e2 : Q (u + ∑ j, c j • ηU j : U0) = Q u := by
      have := QL.map_add u (∑ j, c j • ηU j)
      simp only [map_sum, map_smul] at this
      refine this.trans ?_
      have h (j : Fin a) : QL (ηU j) = 0 := h0 j
      simp only [h, smul_zero, Finset.sum_const_zero, add_zero]
      rfl
    have e3 : q (u + ∑ j, c j • ηU j : U0) = q u + c := by
      have := qL.map_add u (∑ j, c j • ηU j)
      simp only [map_sum, map_smul] at this
      refine this.trans ?_
      have h (j : Fin a) : qL (ηU j) = Pi.single j 1 := h1 j
      simp only [h]
      exact congrArg (q u + ·) (pi_eq_sum_univ' c).symm
    have e4 : (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
        (fun i₂ => Fin.addCases 0 ((0 : Matrix (Fin a) (Fin a) ℝ) i₂) j) i :
          Matrix (Fin (n + a)) (Fin (m + a)) ℝ).mulVec (Fin.append p c) =
        Fin.append (M.mulVec p) 0 := by
      funext i
      induction i using Fin.addCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [Border.extend, Prod.mk.injEq, e1, e2, e3, e4, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
    have e5 : Fin.append (Q u) (q u) + Fin.append (M.mulVec p) 0 = Fin.append y y' ↔
        Q u + M.mulVec p = y ∧ q u = y' := by
      refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · simpa using congrFun h (Fin.castAdd a i)
      · simpa using congrFun h (Fin.natAdd n i)
      · rintro ⟨rfl, rfl⟩
        funext i
        induction i using Fin.addCases <;> simp
    rw [e5, add_comm (∑ i, p i • ψ i), ← add_assoc, and_assoc, eq_comm (a := c), add_sub_right_comm,
      add_eq_right, sub_eq_zero]
  have happ (p : Fin (m + a) → ℝ) :
      p = Fin.append (fun i => p (Fin.castAdd a i)) fun j => p (Fin.natAdd m j) :=
    Fin.append_castAdd_natAdd.symm
  refine ⟨fun j => ?_, fun i => ?_, fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · change Fin (m + a) at j
    change Fin.append ψ (fun j => D (η j)) j ∈ T0
    induction j using Fin.addCases with
    | left i => exact (Fin.append_left _ _ i).symm ▸ hψ i
    | right j => exact (Fin.append_right _ _ j).symm ▸ hDη j
  · change Fin (n + a) at i
    change (fun u => Fin.append (Q u) (q u) i) ∈ Q0
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using! hQ i
    | right j => simpa only [Fin.append_right] using! hq j
  · change Fin.append (Q (u + v)) (q (u + v)) = Fin.append (Q u) (q u) + Fin.append (Q v) (q v)
    rw [hadd u hu v hv, show q (u + v) = q u + q v from hql.map_add ⟨u, hu⟩ ⟨v, hv⟩]
    funext i
    induction i using Fin.addCases <;> simp
  · change Fin.append (Q (c • u)) (q (c • u)) = c • Fin.append (Q u) (q u)
    rw [hsmul c u hu, show q (c • u) = c • q u from hql.map_smul c ⟨u, hu⟩]
    funext i
    induction i using Fin.addCases <;> simp
  · change Fin (n + a) → ℝ at y
    obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Fin.append y₁ y₂ :=
      ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨⟨v, p⟩, ⟨hv, hvp⟩, huniq⟩ := hsol f hf y₁
    let v' : U0 := ⟨v, hv⟩
    refine ⟨((v' - ∑ j, (q v - y₂) j • ηU j : U0), Fin.append p (q v - y₂)),
      ⟨SetLike.coe_mem (v' - ∑ j, (q v - y₂) j • ηU j), (key _ _ _ _ _ _).2 ?_⟩, ?_⟩
    · rw [sub_add_cancel]
      exact ⟨hvp, rfl⟩
    · rintro ⟨u, r⟩ ⟨hu, hur⟩
      change Fin (m + a) → ℝ at r
      change u ∈ U0 at hu
      obtain ⟨p', c', rfl⟩ : ∃ p' c', r = Fin.append p' c' := ⟨_, _, happ r⟩
      obtain ⟨h2, h3⟩ := (key ⟨u, hu⟩ p' c' f y₁ y₂).1 hur
      obtain ⟨h4, rfl⟩ := Prod.mk.inj (huniq (_, p')
        ⟨SetLike.coe_mem (⟨u, hu⟩ + ∑ j, c' j • ηU j), h2⟩)
      replace h3 : c' = q v - y₂ := h3.trans (congrArg (fun w => q w - y₂) h4)
      have h5 : (⟨u, hu⟩ : U0) = v' - ∑ j, (q v - y₂) j • ηU j := by
        rw [eq_sub_iff_add_eq, ← h3]
        exact Subtype.ext h4
      exact Prod.ext (congrArg Subtype.val h5) (by rw [h3])

/-- The relative sign of a framing with `a` dual pairs added and the framing. -/
theorem relSign_append_dual (hD : IsLinearMap ℝ fun u : U0 => D u) (hc : c.IsFraming D U0 T0 Q0)
    (hQ0 : (fun _ => (0 : ℝ)) ∈ Q0) (hη : ∀ j, η j ∈ U0) (hDη : ∀ j, D (η j) ∈ T0)
    (hq : ∀ i, (fun u => q u i) ∈ Q0) (hql : IsLinearMap ℝ fun u : U0 => q u)
    (h0 : ∀ j, c.Q (η j) = 0) (h1 : ∀ j, q (η j) = Pi.single j 1) :
    relSign D (U0 : Set U) T0 Q0 (c.append ⟨a, a, fun j => D (η j), q, 0⟩) c = (-1) ^ a := by
  have hf := isFraming_append_dual hD hc hη hDη hq hql h0 h1
  have hg := isFraming_stabilise hQ0 hc a
  rw [← relSign_trans hD hf hg hc, relSign_stabilise hD hQ0 hc, mul_one, stabilise,
    relSign_append_left_eq_minor hD hQ0 hf hg (μ := a) (ν := a) (a := 0) (b := 0) rfl rfl rfl rfl]
  have hpad (ψ : Fin a → T) (Q : U → Fin a → ℝ) (M : Matrix (Fin a) (Fin a) ℝ) :
      Border.padψ (⟨a, a, ψ, Q, M⟩ : Border U T) a = ψ ∧
        Border.padQ (⟨a, a, ψ, Q, M⟩ : Border U T) a = Q ∧
        Border.padM (⟨a, a, ψ, Q, M⟩ : Border U T) a a = M :=
    ⟨funext fun j => dif_pos j.isLt, funext fun u => funext fun i => dif_pos i.isLt,
      Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)⟩
  rw [(hpad _ _ _).1, (hpad _ _ _).2.1, (hpad _ _ _).2.2, (hpad _ _ _).1, (hpad _ _ _).2.1,
    (hpad _ _ _).2.2]
  have hg' := (relSign_append_comm hD hg).1
  obtain ⟨m, n, ψ, Q, M⟩ := c
  change ∀ j, Q (η j) = 0 at h0
  have hQ : Q 0 = 0 := hc.Q_zero U0.zero_mem
  have hD0 : D 0 = 0 := hD.map_zero
  let g : Border U T := Border.append ⟨a, a, 0, fun _ => 0, 1⟩ ⟨m, n, ψ, Q, M⟩
  have hsol1 (j : Fin a) : Border.solve D U0 g.ψ g.Q g.M (D (η j), 0) = (η j, 0) := by
    refine Border.solve_eq (hg'.2.2.2.2 _ (hDη j) 0) ⟨hη j, Prod.ext ?_ ?_⟩
    · simp [Border.extend]
    · have h : Fin.append (0 : Fin a → ℝ) (Q (η j)) = 0 := by
        rw [h0]
        funext i
        induction i using Fin.addCases <;> simp
      exact (congrArg (g.Q (η j) + ·) (Matrix.mulVec_zero g.M)).trans ((add_zero _).trans h)
  have hsol2 (i : Fin a) : Border.solve D U0 g.ψ g.Q g.M
      (0, (Fin.append (Pi.single i 1) 0 : Fin (a + n) → ℝ)) =
        (0, (Fin.append (Pi.single i 1) 0 : Fin (a + m) → ℝ)) := by
    refine Border.solve_eq (hg'.2.2.2.2 _ T0.zero_mem _) ⟨U0.zero_mem, Prod.ext ?_ ?_⟩
    · change D 0 + ∑ j : Fin (a + m), (Fin.append (Pi.single i 1) 0 : Fin (a + m) → ℝ) j •
        (Fin.append 0 ψ : Fin (a + m) → T) j = 0
      simp [hD0, Fin.sum_univ_add]
    · change Fin.append (0 : Fin a → ℝ) (Q 0) + (Matrix.of fun i j =>
        Fin.addCases (fun i₁ => Fin.addCases ((1 : Matrix (Fin a) (Fin a) ℝ) i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (M i₂) j) i : Matrix (Fin (a + n)) (Fin (a + m)) ℝ).mulVec
            (Fin.append (Pi.single i 1) 0) = _
      rw [hQ]
      funext k
      induction k using Fin.addCases <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply, Pi.single_apply]
  have hmat : appendMinor D (U0 : Set U) (fun j => D (η j)) 0 q (fun _ => 0) 0 1 ⟨m, n, ψ, Q, M⟩ =
      Matrix.fromBlocks 1 1 1 0 := by
    have hx (j : Fin a) : Border.solve D U0 g.ψ g.Q g.M (D (η j) - (0 : Fin a → T) j, 0) =
        (η j, 0) := by
      rw [Pi.zero_apply, sub_zero, hsol1]
    ext l k
    rcases k with j | i
    · refine (congrArg (fun x : U × (Fin (a + m) → ℝ) =>
        (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) l (Sum.inl j) +
          Sum.elim (fun j => x.2 (Fin.castAdd m j)) (q x.1 - 0 + (0 - 1 : Matrix _ _ ℝ).mulVec
            fun j => x.2 (Fin.castAdd m j)) l) (hx j)).trans ?_
      rcases l with l | l
      · change (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) (Sum.inl l) (Sum.inl j) + (0 : ℝ) = _
        simp [Matrix.one_apply]
      · change (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) (Sum.inr l) (Sum.inl j) +
          ((q (η j) - 0 + (0 - 1 : Matrix (Fin a) (Fin a) ℝ).mulVec 0 : Fin a → ℝ) l) = _
        simp [h1, Matrix.one_apply, Pi.single_apply]
    · refine (congrArg (fun x : U × (Fin (a + m) → ℝ) =>
        (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) l (Sum.inr i) +
          Sum.elim (fun j => x.2 (Fin.castAdd m j)) (q x.1 - 0 + (0 - 1 : Matrix _ _ ℝ).mulVec
            fun j => x.2 (Fin.castAdd m j)) l) (hsol2 i)).trans ?_
      have hq0 : q 0 = 0 := hql.map_zero
      rcases l with l | l <;>
        simp [hq0, Matrix.one_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
  rw [hmat, Matrix.det_fromBlocks_one₁₁]
  rcases Nat.even_or_odd a with h | h <;> simp [Matrix.det_neg, h.neg_one_pow]

end KnotContact

end

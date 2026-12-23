/-
Operators with an unknown which is determined by an equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms

/-!
# Removing an unknown

Let an operator have one further unknown and some further equations.  If the unknown is positive on
the solutions for which the first equation is positive and the others are zero, then the unknown and
the first equation can be removed.

## Main result

* `FurtherProofs.InstantonKnot.Orients.withForms_eq`: the sign without them.
-/


noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- An injective operator which is comparable with an invertible one is invertible. -/
private theorem isInvertible_of_injective {S S' : E →L[ℝ] F} (hS : S.IsInvertible)
    (h : S' - S ∈ approximable E F) (h' : ∀ x, S' x = 0 → x = 0) : S'.IsInvertible := by
  have h1 := isInvertible_id_add_of_injective (comp_mem_approximable S.inverse h)
    fun x hx => h' x ?_
  · rw [id_add_inverse_comp hS] at h1
    have h2 := hS.comp h1
    rwa [← ContinuousLinearMap.comp_assoc, hS.self_comp_inverse,
      ContinuousLinearMap.id_comp] at h2
  · have h2 : S.inverse (S' x) = 0 :=
      (DFunLike.congr_fun (id_add_inverse_comp hS S') x).symm.trans hx
    rw [← hS.self_apply_inverse (S' x), h2, map_zero]

/-- The last components do not matter. -/
private theorem sub_mem_of_fst_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    {S S' : G →L[ℝ] F × (Fin n → ℝ)} (h : ∀ x, (S' x).1 = (S x).1) :
    S' - S ∈ approximable G (F × (Fin n → ℝ)) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  convert zero_mem (approximable G F)
  exact ContinuousLinearMap.ext fun x => sub_eq_zero.2 (h x)

section Last

variable {S : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin (k + 1) → ℝ)}

/-- The first equation of `S` is replaced by the unknown, which becomes the last equation. -/
private def exchanged (S : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin (k + 1) → ℝ)) :
    E × (Fin 1 → ℝ) →L[ℝ] F × (Fin (k + 1) → ℝ) :=
  (.fst ℝ F _ ∘L S).prod (.pi fun i => i.lastCases (.proj 0 ∘L .snd ℝ E _) fun i =>
    .proj i.succ ∘L .snd ℝ F _ ∘L S)

omit [CompleteSpace E] in
private theorem exchanged_castSucc (z : E × (Fin 1 → ℝ)) (i : Fin k) :
    (exchanged S z).2 i.castSucc = (S z).2 i.succ := by
  simp [exchanged]

omit [CompleteSpace E] in
private theorem exchanged_last (z : E × (Fin 1 → ℝ)) : (exchanged S z).2 (.last k) = z.2 0 := by
  simp [exchanged]

variable (hS : S.IsInvertible) {z : E × (Fin 1 → ℝ)} (hz : S z = (0, Pi.single 0 1))
  (hp : 0 < z.2 0)

include hS hz hp

private theorem isInvertible_exchanged : (exchanged S).IsInvertible := by
  refine isInvertible_of_injective hS (sub_mem_of_fst_eq fun _ => rfl) fun y hy => ?_
  have h1 : S y = (S y).2 0 • S z := by
    rw [hz]
    refine Prod.ext ((congrArg Prod.fst hy).trans (smul_zero _).symm) (funext fun i => ?_)
    refine i.cases (by simp) fun i => ?_
    rw [← exchanged_castSucc, hy]
    simp
  have h2 : y = (S y).2 0 • z := hS.injective (h1.trans (map_smul S _ z).symm)
  have h3 : (S y).2 0 * z.2 0 = 0 := by
    have h4 := exchanged_last (S := S) y
    rw [hy] at h4
    exact (congrArg (fun y : E × (Fin 1 → ℝ) => y.2 0) h2).symm.trans h4.symm
  rw [h2, (mul_eq_zero.1 h3).resolve_right hp.ne', zero_smul]

private theorem relSign_exchanged : relSign S (exchanged S) = (-1) ^ k := by
  let C : (Fin (k + 1) → ℝ) →L[ℝ] Fin (k + 1) → ℝ :=
    .snd ℝ F _ ∘L exchanged S ∘L S.inverse ∘L .inr ℝ F _
  have hC (y : E × (Fin 1 → ℝ)) (x : Fin (k + 1) → ℝ) (hy : S y = (0, x)) :
      (exchanged S y).2 = C x := by
    show _ = (exchanged S (S.inverse (0, x))).2
    rw [← hy, hS.inverse_apply_self]
  rw [WeakSpaces.relSign_eq_sign_det hS (isInvertible_exchanged hS hz hp) (fun _ => rfl) hC]
  have h1 (i : Fin k) (x : Fin (k + 1) → ℝ) : C x i.castSucc = x i.succ := by
    show (exchanged S (S.inverse (0, x))).2 i.castSucc = _
    rw [exchanged_castSucc, hS.self_apply_inverse]
  have h2 : C (Pi.single 0 1) (.last k) = z.2 0 := by
    rw [← hC z _ hz, exchanged_last]
  have h3 : C.det = (-1) ^ k * z.2 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_succ_column_zero,
      Finset.sum_eq_single (.last k)]
    · have h4 : (LinearMap.toMatrix' C.toLinearMap).submatrix (Fin.last k).succAbove Fin.succ =
          1 := by
        ext i j
        rw [Matrix.submatrix_apply, Fin.succAbove_last, LinearMap.toMatrix'_apply]
        refine (h1 i _).trans ?_
        simp [Pi.single_apply, Matrix.one_apply]
      rw [h4, Matrix.det_one, mul_one, LinearMap.toMatrix'_apply]
      exact congrArg _ h2
    · refine Fin.lastCases (fun _ h => (h rfl).elim) fun i _ _ => ?_
      rw [LinearMap.toMatrix'_apply, show C.toLinearMap (Pi.single 0 1) i.castSucc = 0 from
        (h1 i _).trans (by simp), mul_zero, zero_mul]
    · simp
  rw [h3]
  rcases k.even_or_odd with h | h
  · simp [h.neg_one_pow, hp]
  · simp [h.neg_one_pow, hp]

/-- The further unknown does not matter if it has to be zero. -/
private theorem relSign_exchanged_level [CompleteSpace F]
    {L : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)}
    (hL : ∀ x, L (x, 0) = ((S (x, 0)).1, fun i => (S (x, 0)).2 i.succ)) : L.IsInvertible ∧
      level L 1 - exchanged S ∈ approximable (E × (Fin 1 → ℝ)) (F × (Fin (k + 1) → ℝ)) ∧
      relSign (exchanged S) (level L 1) = 1 := by
  have h0 := isInvertible_exchanged hS hz hp
  obtain ⟨M, hM⟩ : ∃ M : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin (k + 1) → ℝ), M = level L 1 := ⟨_, rfl⟩
  have h1 (z : E × (Fin 1 → ℝ)) : M z = ((L (z.1, 0)).1, Fin.append (L (z.1, 0)).2 z.2) := by
    rw [hM]
    refine (level_apply L 1 z.1 z.2).trans ?_
    rw [Subsingleton.elim (fun i => z.2 (Fin.castAdd 1 i) : Fin 0 → ℝ) 0]
    exact congrArg (fun p => (_, Fin.append _ p))
      (funext fun i => congrArg z.2 (Fin.ext (zero_add _)))
  have h2 (z : E × (Fin 1 → ℝ)) : (M z).2 (.last k) = z.2 0 := by
    rw [h1]
    exact Fin.append_right _ _ (0 : Fin 1)
  have h3 (x : E) : M (x, 0) = exchanged S (x, 0) := by
    refine Prod.ext ?_ (funext fun i => i.lastCases ?_ fun i => ?_)
    · rw [h1, hL]
      rfl
    · rw [h2, exchanged_last]
    · rw [exchanged_castSucc, h1, hL]
      exact Fin.append_left _ _ i
  have h4 : M - exchanged S ∈ approximable (E × (Fin 1 → ℝ)) (F × (Fin (k + 1) → ℝ)) := by
    refine mem_approximable_coprod ?_
      (mem_approximable_of_finiteDimensional _ (.inl inferInstance))
    convert zero_mem (approximable E (F × (Fin (k + 1) → ℝ)))
    exact ContinuousLinearMap.ext fun x => sub_eq_zero.2 (h3 x)
  have h5 (r : ℝ) : (exchanged S + r • (M - exchanged S)).IsInvertible := by
    refine isInvertible_of_injective h0 ?_ fun y hy => ?_
    · rw [add_sub_cancel_left]
      exact Submodule.smul_mem _ _ h4
    · have h6 : y.2 = 0 := by
        have h7 := congrArg (fun y : F × (Fin (k + 1) → ℝ) => y.2 (.last k)) hy
        funext i
        rw [Subsingleton.elim i 0]
        simpa [h2, exchanged_last] using h7
      obtain ⟨x, p⟩ := y
      obtain rfl : p = 0 := h6
      refine h0.injective (Eq.trans ?_ (map_zero _).symm)
      simpa [h3] using hy
  have h6 : M.IsInvertible := by simpa using h5 1
  have h7 (x : E × (Fin 0 → ℝ)) : L x = L (x.1, 0) := by rw [← Subsingleton.elim x.2 0]
  refine ⟨⟨.ofBijective L (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩,
    hM ▸ h4, ?_⟩
  · have h8 : M (x.1, 0) = 0 := by
      rw [h1, ← h7, show L x = 0 from hx]
      exact congrArg (Prod.mk 0) (funext fun i => i.lastCases (Fin.append_right _ _ 0)
        fun i => Fin.append_left _ _ i)
    have h9 : x.1 = 0 := congrArg Prod.fst (h6.injective (h8.trans (map_zero M).symm))
    exact Prod.ext h9 (Subsingleton.elim _ _)
  · obtain ⟨x, hx⟩ := h6.surjective (y.1, Fin.append y.2 0)
    rw [h1] at hx
    obtain ⟨h8, h9⟩ := Prod.mk.inj hx
    exact ⟨(x.1, 0), Prod.ext h8 (funext fun i => by simpa using congrFun h9 (i.castAdd 1))⟩
  · have h7 := relSign_eq_one_of_path (T := fun r => exchanged S + r • (M - exchanged S))
      (by fun_prop) (fun r _ => h5 r) fun r _ => ?_
    · simpa [← hM] using h7
    · simpa using Submodule.smul_mem _ r h4

end Last

/-- **An unknown can be removed** together with the first equation, if it is positive on the vector
for which the first equation has the value one and the others have the value zero. -/
theorem Orients.withForms_eq [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
    (hσ : Orients 𝒟 σ) {m n : ℕ} (hm : m = 1) (hn : n = k + 1)
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hc : corner S ∈ 𝒟) (hS : S.IsInvertible)
    {z : E × (Fin m → ℝ)} (hz : S z = (0, Pi.single (Fin.cast hn.symm 0) 1))
    (hp : 0 < z.2 (Fin.cast hm.symm 0)) {ℓ : E →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ x i, ℓ x i = (S (x, 0)).2 (Fin.cast hn.symm i.succ)) :
    (withForms (corner S) ℓ).IsInvertible ∧ σ (withForms (corner S) ℓ) = (-1) ^ k * σ S := by
  subst hm hn
  obtain ⟨h1, h2, h3⟩ := relSign_exchanged_level hS hz hp (L := withForms (corner S) ℓ)
    fun x => Prod.ext rfl (funext (hℓ x))
  refine ⟨h1, ?_⟩
  have h4 : exchanged S - S ∈ approximable (E × (Fin 1 → ℝ)) (F × (Fin (k + 1) → ℝ)) :=
    sub_mem_of_fst_eq fun _ => rfl
  have h5 : sign S (withForms (corner S) ℓ) = (-1) ^ k := by
    rw [sign, ← padded_level (withForms (corner S) ℓ) 1, ← sign,
      sign_eq_relSign hS (isInvertible_level h1 1)]
    · rw [← relSign_mul_relSign hS (isInvertible_exchanged hS hz hp) (isInvertible_level h1 1) h4
        h2, relSign_exchanged hS hz hp, h3, mul_one]
    · simpa using add_mem h2 h4
  rw [hσ.eq_mul_sign (S' := withForms (corner S) ℓ) hc hc hS h1, h5, mul_comm]

end FurtherProofs.InstantonKnot

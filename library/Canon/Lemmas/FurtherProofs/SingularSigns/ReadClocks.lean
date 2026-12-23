/-
Borders with one equation which are read by operators with a clock.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders

/-!
# Operators with a clock

An operator is onto and has a kernel of dimension one.  A border without vectors and with one
equation, and a bounded linear form, are positive on the same element of the kernel.  Then the
operator with this form reads the border.

## Main result

* `FloerAnalysis.Orientation.Realisation.HasReadSign.eq_of_pos`: **the sign of the operator** with
  the form.
-/

open SingularInstanton
open FurtherProofs.InstantonKnot (BorderFunction Orients)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q₁ : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace W] [CompleteSpace E] {R : Realisation U0 T0 Q0 W E} {D : U → T} {L : W →L[ℝ] E}
  {b : Border U T} {σ : BorderFunction W E} {s : ℤ} {𝒟 : Set (W →L[ℝ] E)}

/-- **The sign of an operator with a clock** is that of a border without vectors and with one
equation, if the clock and the equation are positive on the same solution. -/
theorem HasReadSign.eq_of_pos (hs : R.HasReadSign L σ b s) (hD : R.Realises D L)
    (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u)
    (hb : ∀ i, (fun u => b.Q u i) ∈ Q₁) (hm : b.m = 0) (hn : b.n = 1) {u : U0} (hu : D u = 0)
    (hbu : ∀ i, 0 < b.Q u i) {ℓ : W →L[ℝ] Fin 1 → ℝ} (hℓ : 0 < ℓ (R.emb u) 0) :
    ((L.prod ℓ) ∘L .fst ℝ W (Fin 0 → ℝ)).IsInvertible ∧
      σ ((L.prod ℓ) ∘L .fst ℝ W (Fin 0 → ℝ)) = s := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain rfl : m = 0 := hm
  obtain rfl : n = 1 := hn
  obtain ⟨S, hS, -⟩ := id hs
  obtain ⟨A, -, hA⟩ := hS.exists_lastMap
  have hS1 (w : W) (p : Fin 0 → ℝ) : (S (w, p)).1 = L w := by
    rw [hS.fst_eq]
    exact add_zero (L w)
  have hu0 : L (R.emb u) = 0 := by
    rw [← hS1 _ 0]
    refine ((hS.fst_eq_iff hD u 0 0).2 ?_).trans (map_zero _)
    rw [hu]
    exact add_zero (0 : T)
  -- the kernel is the line of the solution
  have hc : (S (R.emb u, 0)).2 0 ≠ 0 := fun h => by
    have h1 := hA u 0 0 (Prod.ext ((hS1 _ _).trans hu0) (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact h))
    rw [map_zero, Matrix.mulVec_zero, add_zero] at h1
    exact (hbu 0).ne' (congrFun h1 0)
  have hker (w : W) (hw : L w = 0) : ∃ t : ℝ, w = t • R.emb u := by
    refine ⟨(S (w, 0)).2 0 / (S (R.emb u, 0)).2 0, ?_⟩
    have h1 : S (w, 0) = S (((S (w, 0)).2 0 / (S (R.emb u, 0)).2 0) • (R.emb u, 0)) := by
      rw [map_smul]
      refine Prod.ext ?_ (funext fun i => ?_)
      · rw [Prod.smul_fst, hS1, hS1, hw, hu0, smul_zero]
      · rw [Subsingleton.elim i 0]
        exact (div_mul_cancel₀ _ hc).symm
    exact congrArg Prod.fst (hS.isInvertible.injective h1)
  have hinv : ((L.prod ℓ) ∘L .fst ℝ W (Fin 0 → ℝ)).IsInvertible := by
    refine ⟨.ofBijective ((L.prod ℓ) ∘L .fst ℝ W (Fin 0 → ℝ))
      (LinearMap.ker_eq_bot'.2 fun x hx => ?_) (LinearMap.range_eq_top.2 fun y => ?_),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    · obtain ⟨t, ht⟩ := hker x.1 (congrArg Prod.fst hx)
      have h1 : t * ℓ (R.emb u) 0 = 0 := by
        have h2 : ℓ x.1 0 = 0 := congrFun (congrArg Prod.snd hx) 0
        rwa [ht, map_smul] at h2
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [ht, (mul_eq_zero.1 h1).resolve_right hℓ.ne', zero_smul]
      rfl
    · obtain ⟨⟨w, p⟩, hx⟩ := hS.isInvertible.surjective (y.1, 0)
      have h1 : L w = y.1 := (hS1 w p).symm.trans (congrArg Prod.fst hx :)
      refine ⟨(w + ((y.2 0 - ℓ w 0) / ℓ (R.emb u) 0) • R.emb u, 0), Prod.ext ?_
        (funext fun i => ?_)⟩
      · change L (w + _) = _
        rw [map_add, map_smul, hu0, smul_zero, add_zero, h1]
      · rw [Subsingleton.elim i 0]
        change ℓ (w + _) 0 = _
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hℓ.ne', add_sub_cancel]
  have hv : R.HasVectors L ψ ((L.prod ℓ) ∘L .fst ℝ W (Fin 0 → ℝ)) :=
    ⟨fun j => j.elim0, fun w p => (add_zero (L w)).symm⟩
  obtain ⟨A', hA'⟩ := hv.exists_lastMap hD hinv (Q := Q)
    ⟨fun x y => funext fun i => (hQ₁ _ (hb i)).map_add x y,
      fun c x => funext fun i => (hQ₁ _ (hb i)).map_smul c x⟩ M
  refine ⟨hinv, (HasReadSign.eq hs ⟨_, ⟨hv, hinv, A', ?_, hA'⟩, rfl⟩ hD hσ hL hQ₁ hb).symm⟩
  have h1 := congrFun (hA' u 0 (ℓ (R.emb u)) (Prod.ext hu0 rfl)) 0
  rw [Matrix.mulVec_zero, add_zero] at h1
  have h2 : A' (ℓ (R.emb u)) 0 = ℓ (R.emb u) 0 * A'.det := by
    have h3 : ℓ (R.emb u) = ℓ (R.emb u) 0 • Pi.single 0 1 := funext fun i => by
      rw [Subsingleton.elim i 0]
      simp
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_unique]
    nth_rw 1 [h3]
    rw [map_smul]
    simp [LinearMap.toMatrix'_apply]
  exact pos_of_mul_pos_right ((h1.trans h2).symm ▸ hbu 0 : 0 < ℓ (R.emb u) 0 * A'.det) hℓ.le

end FloerAnalysis.Orientation.Realisation

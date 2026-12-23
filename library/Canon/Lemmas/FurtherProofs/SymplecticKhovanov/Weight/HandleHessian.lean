/-
The index of a function near the critical points of a handle.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MorseFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Critical points over the pole of a sphere

Let `f` be a function with a critical point `p`, and `ν` a field of unit vectors. The handle over a
submanifold consists of points `(p, v, s, t)` with a unit vector `v`. Near a point with `v = ν p` or
`v = - ν p` a function on it is the sum of `f p`, a function of the distance of `v` from the pole
and functions of `s` and `t`. Here the index of such a sum is computed.

## Main results

* `SymplecticKhovanov.fderiv_fderiv_crossModel`: the Hessian.
* `SymplecticKhovanov.hasIndex_crossModel`: the index.
-/

open Set Filter Function Module Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

section Hessian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {α : ℝ → ℝ}

/-- The second derivative of a function of one coordinate at a critical point. -/
theorem fderiv_fderiv_comp_clm (hα : ContDiff ℝ ∞ α) (ℓ : E →L[ℝ] ℝ) {x : E}
    (hx : deriv α (ℓ x) = 0) :
    fderiv ℝ (fun y => α (ℓ y)) x = 0 ∧ ∀ v w, fderiv ℝ (fderiv ℝ fun y => α (ℓ y)) x v w =
      deriv (deriv α) (ℓ x) * ℓ v * ℓ w := by
  have h1 : fderiv ℝ (fun y => α (ℓ y)) = fun y => deriv α (ℓ y) • ℓ := funext fun y =>
    ((hα.differentiable (by simp) (ℓ y)).hasDerivAt.comp_hasFDerivAt y ℓ.hasFDerivAt).fderiv
  have h2 := (((contDiff_infty_iff_deriv.1 hα).2.differentiable (by simp)
    (ℓ x)).hasDerivAt.comp_hasFDerivAt x ℓ.hasFDerivAt).smul_const ℓ
  refine ⟨by simp [h1, hx], fun v w => ?_⟩
  rw [h1]
  exact (DFunLike.congr_fun (DFunLike.congr_fun h2.fderiv v) w).trans (by simp)

/-- The second derivative of a function of a distance at a point where the distance is zero. -/
theorem fderiv_fderiv_comp_norm_sq (hα : ContDiff ℝ ∞ α) {q : E → H} (hq : ContDiff ℝ ∞ q) {x : E}
    (hx : q x = 0) :
    fderiv ℝ (fun y => α (‖q y‖ ^ 2)) x = 0 ∧ ∀ v w,
      fderiv ℝ (fderiv ℝ fun y => α (‖q y‖ ^ 2)) x v w =
        2 * deriv α 0 * ⟪fderiv ℝ q x v, fderiv ℝ q x w⟫_ℝ := by
  have hqd : ∀ y, HasFDerivAt q (fderiv ℝ q y) y := fun y =>
    (hq.differentiable (by simp) y).hasFDerivAt
  have h1 : fderiv ℝ (fun y => α (‖q y‖ ^ 2)) = fun y => deriv α (‖q y‖ ^ 2) •
      (2 • (innerSL ℝ (q y)).comp (fderiv ℝ q y)) := funext fun y =>
    ((hα.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y (hqd y).norm_sq).fderiv
  have h2 : HasFDerivAt (fun y => deriv α (‖q y‖ ^ 2)) _ x :=
    ((contDiff_infty_iff_deriv.1 hα).2.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hqd x).norm_sq
  have h3 := ((innerSL ℝ (E := H)).hasFDerivAt.comp x (hqd x)).clm_comp
    ((hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h4 := h2.smul (h3.const_smul (2 : ℕ))
  refine ⟨by simp [h1, hx], fun v w => ?_⟩
  rw [h1]
  refine (DFunLike.congr_fun (DFunLike.congr_fun h4.fderiv v) w).trans ?_
  simp [hx]
  exact (fun a b => by ring : ∀ a b : ℝ, a * (2 * b) = 2 * a * b) _ _

end Hessian

section Cross

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : F → EuclideanSpace ℝ (Fin 3)}
  {f : F → ℝ} {α β κ : ℝ → ℝ} {σ : ℝ}

/-- A function near a critical point of the handle. -/
def crossModel (f : F → ℝ) (ν : F → EuclideanSpace ℝ (Fin 3)) (σ : ℝ) (α β κ : ℝ → ℝ)
    (y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : ℝ :=
  f y.1 + κ (‖y.2.1 - σ • ν y.1‖ ^ 2) + α y.2.2.1 + β y.2.2.2

theorem contDiff_crossModel (hf : ContDiff ℝ ∞ f) (hν : ContDiff ℝ ∞ ν) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (crossModel f ν σ α β κ) :=
  (((hf.comp contDiff_fst).add (hκ.comp ((contDiff_snd.fst.sub ((hν.comp
    contDiff_fst).const_smul σ)).norm_sq ℝ))).add (hα.comp contDiff_snd.snd.fst)).add
      (hβ.comp contDiff_snd.snd.snd)

/-- The Hessian of this function. -/
theorem fderiv_fderiv_crossModel (hf : ContDiff ℝ ∞ f) (hν : ContDiff ℝ ∞ ν) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hκ : ContDiff ℝ ∞ κ) {p : F} {s t : ℝ} (hp : fderiv ℝ f p = 0)
    (hs : deriv α s = 0) (ht : deriv β t = 0) :
    fderiv ℝ (crossModel f ν σ α β κ) (p, σ • ν p, s, t) = 0 ∧ ∀ w,
      fderiv ℝ (fderiv ℝ (crossModel f ν σ α β κ)) (p, σ • ν p, s, t) w w =
        fderiv ℝ (fderiv ℝ f) p w.1 w.1 + 2 * deriv κ 0 * ‖w.2.1 - σ • fderiv ℝ ν p w.1‖ ^ 2 +
          deriv (deriv α) s * w.2.2.1 ^ 2 + deriv (deriv β) t * w.2.2.2 ^ 2 := by
  let G := F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ
  let ℓ₁ : G →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let ℓ₂ : G →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let q : G → EuclideanSpace ℝ (Fin 3) := fun y => y.2.1 - σ • ν y.1
  have hq : ContDiff ℝ ∞ q := contDiff_snd.fst.sub ((hν.comp contDiff_fst).const_smul σ)
  let x : G := (p, σ • ν p, s, t)
  have hqx : q x = 0 := sub_self _
  have hqd : ∀ w : G, fderiv ℝ q x w = w.2.1 - σ • fderiv ℝ ν p w.1 := fun w => by
    have h1 : HasFDerivAt (fun y : G => ν y.1) ((fderiv ℝ ν p).comp (.fst ℝ _ _)) x :=
      HasFDerivAt.comp x (hν.differentiable (by simp) p).hasFDerivAt hasFDerivAt_fst
    exact DFunLike.congr_fun (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst.sub
      (h1.const_smul σ)).fderiv) w
  let a₁ : G → ℝ := fun y => f y.1
  let a₂ : G → ℝ := fun y => κ (‖q y‖ ^ 2)
  let a₃ : G → ℝ := fun y => α (ℓ₁ y)
  let a₄ : G → ℝ := fun y => β (ℓ₂ y)
  have h₁ : ContDiff ℝ ∞ a₁ := hf.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ a₂ := hκ.comp (hq.norm_sq ℝ)
  have h₃ : ContDiff ℝ ∞ a₃ := hα.comp ℓ₁.contDiff
  have h₄ : ContDiff ℝ ∞ a₄ := hβ.comp ℓ₂.contDiff
  have hd : ∀ {a : G → ℝ}, ContDiff ℝ ∞ a → ∀ y, HasFDerivAt a (fderiv ℝ a y) y := fun h y =>
    (h.differentiable (by simp) y).hasFDerivAt
  have hdd : ∀ {a : G → ℝ}, ContDiff ℝ ∞ a → HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) x) x :=
    fun h => ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have e1 : fderiv ℝ (crossModel f ν σ α β κ) = fun y =>
      fderiv ℝ a₁ y + fderiv ℝ a₂ y + fderiv ℝ a₃ y + fderiv ℝ a₄ y := funext fun y =>
    ((((hd h₁ y).add (hd h₂ y)).add (hd h₃ y)).add (hd h₄ y)).fderiv
  have e2 := ((((hdd h₁).add (hdd h₂)).add (hdd h₃)).add (hdd h₄)).fderiv
  have h5 : ∀ y : G, fderiv ℝ a₁ y = (fderiv ℝ f y.1).comp (.fst ℝ _ _) := fun y =>
    (HasFDerivAt.comp y (hf.differentiable (by simp) y.1).hasFDerivAt hasFDerivAt_fst).fderiv
  have h6 : ∀ w, fderiv ℝ (fderiv ℝ a₁) x w w = fderiv ℝ (fderiv ℝ f) p w.1 w.1 := fun w => by
    have h7 : HasFDerivAt (fun y : G => fderiv ℝ f y.1) ((fderiv ℝ (fderiv ℝ f) p).comp
        (.fst ℝ _ _)) x := HasFDerivAt.comp x ((hf.fderiv_right (m := ∞) (by simp)).differentiable
          (by simp) p).hasFDerivAt hasFDerivAt_fst
    have h8 := h7.clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst ℝ F
      (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ)) x)
    rw [funext h5, h8.fderiv]
    simp
    rfl
  obtain ⟨i₂, j₂⟩ := fderiv_fderiv_comp_norm_sq hκ hq hqx
  obtain ⟨i₃, j₃⟩ := fderiv_fderiv_comp_clm hα ℓ₁ (x := x) hs
  obtain ⟨i₄, j₄⟩ := fderiv_fderiv_comp_clm hβ ℓ₂ (x := x) ht
  refine ⟨?_, fun w => ?_⟩
  · rw [e1]
    change fderiv ℝ a₁ x + fderiv ℝ a₂ x + fderiv ℝ a₃ x + fderiv ℝ a₄ x = 0
    rw [i₂, i₃, i₄, h5, hp]
    simp
  · rw [e1]
    refine (DFunLike.congr_fun (DFunLike.congr_fun e2 w) w).trans ?_
    change fderiv ℝ (fderiv ℝ a₁) x w w + fderiv ℝ (fderiv ℝ a₂) x w w +
      fderiv ℝ (fderiv ℝ a₃) x w w +
      fderiv ℝ (fderiv ℝ a₄) x w w = _
    rw [h6, j₂, j₃, j₄, hqd, real_inner_self_eq_norm_sq, mul_assoc (deriv _ _),
      mul_assoc (deriv _ _),
      ← sq, ← sq]
    rfl

variable {V P : Set F} {i : F → ℕ}

/-- A unit vector changes in normal directions. -/
theorem inner_fderiv_eq_zero (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) {p : F} (hp : p ∈ V) :
    ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ V p), ⟪ν p, fderiv ℝ ν p w⟫_ℝ = 0 := by
  have h1 := ((hν.differentiable (by simp) p).hasFDerivAt.norm_sq).hasFDerivWithinAt (s := V)
  have h2 := h1.unique_on ((hasFDerivWithinAt_const (1 : ℝ) p V).congr (fun y hy => by
    rw [hν1 y hy, one_pow]) (by rw [hν1 p hp, one_pow]))
  intro w hw
  have h3 := LinearMap.eqOn_span'
    (f := ((2 : ℕ) • (innerSL ℝ (ν p)).comp (fderiv ℝ ν p) : F →ₗ[ℝ] ℝ))
    (g := 0) h2 hw
  simpa using h3

/-- The index of the model. -/
theorem hasIndex_crossModel [FiniteDimensional ℝ F] (hf : ContDiff ℝ ∞ f) (hν : ContDiff ℝ ∞ ν)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hκ : ContDiff ℝ ∞ κ) {p : F} {s t : ℝ}
    (hp : fderiv ℝ f p = 0) (hs : deriv α s = 0) (ht : deriv β t = 0) (hκ0 : deriv κ 0 ≠ 0)
    (hνp : ‖ν p‖ = 1) {T : Submodule ℝ F} {k : ℕ}
    (hi : HasIndex (fun v => fderiv ℝ (fderiv ℝ f) p v v) T k)
    {e₁ e₂ : ℝ} (he : 0 < deriv (deriv α) s * e₁ ^ 2 + deriv (deriv β) t * e₂ ^ 2)
    {T' : Submodule ℝ (F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ)}
    (hT : ∀ w, w ∈ T' ↔ w.1 ∈ T ∧ ⟪ν p, w.2.1 - σ • fderiv ℝ ν p w.1⟫_ℝ = 0 ∧
      ∃ r, w.2.2 = (r * e₁, r * e₂)) :
    HasIndex (fun v => fderiv ℝ (fderiv ℝ (crossModel f ν σ α β κ)) (p, σ • ν p, s, t) v v) T'
      (k + if 0 < deriv κ 0 then 0 else 2) := by
  set δ := deriv (deriv α) s * e₁ ^ 2 + deriv (deriv β) t * e₂ ^ 2 with hδ
  have hν0 : ν p ≠ 0 := fun h => by simp [h] at hνp
  have h1 : HasIndex (fun z : EuclideanSpace ℝ (Fin 3) => 2 * deriv κ 0 * ‖z‖ ^ 2) (ℝ ∙ ν p)ᗮ
      (if 0 < deriv κ 0 then 0 else 2) := by
    split_ifs with h
    · exact hasIndex_zero fun v _ hv => by positivity
    · have h2 : finrank ℝ (ℝ ∙ ν p)ᗮ = 2 :=
        have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
        Submodule.finrank_orthogonal_span_singleton hν0
      have h3 : deriv κ 0 < 0 := lt_of_le_of_ne (not_lt.1 h) hκ0
      exact h2 ▸ hasIndex_finrank fun v _ hv => mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have h2 : HasIndex (fun r : ℝ => δ * r ^ 2) ⊤ 0 := hasIndex_zero fun r _ hr => by positivity
  have h3 := h1.map_prod h2 (by simp) (by simp) (τ := LinearMap.id) injective_id
    (C := fun z => 2 * deriv κ 0 * ‖z.1‖ ^ 2 + δ * z.2 ^ 2) fun _ _ _ _ => rfl
  rw [Submodule.map_id, add_zero] at h3
  let D : F →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := σ • (fderiv ℝ ν p : F →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  let τ : F × EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
    (LinearMap.fst ℝ _ _).prod
      ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ + D ∘ₗ LinearMap.fst ℝ _ _).prod
      ((LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _).smulRight (e₁, e₂)))
  have hτ : ∀ v z r, τ (v, z, r) = (v, z + σ • fderiv ℝ ν p v, r * e₁, r * e₂) := fun _ _ _ => rfl
  have hT' : T' = (T.prod ((ℝ ∙ ν p)ᗮ.prod ⊤)).map τ := by
    ext w
    rw [hT]
    refine ⟨fun ⟨h1, h2, r, h3⟩ => ⟨(w.1, w.2.1 - σ • fderiv ℝ ν p w.1, r), ⟨h1,
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 h2, trivial⟩, ?_⟩, ?_⟩
    · rw [hτ, sub_add_cancel, ← h3]
    · rintro ⟨⟨v, z, r⟩, ⟨h1, h2, -⟩, rfl⟩
      rw [hτ]
      refine ⟨h1, ?_, r, rfl⟩
      rw [add_sub_cancel_right]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2
  rw [hT']
  refine hi.map_prod h3 (by simp) (by simp) ((injective_iff_map_eq_zero τ).2 ?_) ?_
  · rintro ⟨v, z, r⟩ h4
    simp only [hτ, Prod.mk_eq_zero] at h4
    obtain ⟨rfl, h5, h6, h7⟩ := h4
    have hr : r = 0 := by
      by_contra hr
      have h8 := (mul_eq_zero.1 h6).resolve_left hr
      have h9 := (mul_eq_zero.1 h7).resolve_left hr
      exact he.ne' (by rw [hδ, h8, h9]; simp)
    rw [map_zero, smul_zero, add_zero] at h5
    rw [h5, hr]
    rfl
  · rintro v - ⟨z, r⟩ -
    rw [hτ, (fderiv_fderiv_crossModel hf hν hα hβ hκ hp hs ht).2]
    simp only [add_sub_cancel_right]
    rw [hδ]
    ring

end Cross

end SymplecticKhovanov

/-
The kernel of the switch towards the lowered square.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchWeights

/-!
# Step weights and reflection

The square weight of a step does not tell its two ends apart and is kept by the reflection of the
bricks.  So the kernel of the switch towards the raised square gives that towards the lowered one.

* `GlFoam.Brick.legCount_sub_comm`, `GlFoam.Brick.stepSquare_comm`, `GlFoam.Brick.stepPower_comm`:
  the symmetries.
* `GlFoam.Brick.legCount_mirror`, `GlFoam.Brick.stepSquare_mirror`: the reflection.
* `GlFoam.Brick.IsSwitchWindow.eq_zero_of_weights_lowered`: the reflected kernel.
-/

namespace GlFoam

namespace Brick

variable {N : ℕ}

/-- The legs of a difference do not see its order. -/
theorem legCount_sub_comm (g g' : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) :
    legCount (g - g') p = legCount (g' - g) p := by
  simp only [legCount, jump_sub, ne_eq, sub_eq_zero]
  congr 1
  exact Finset.filter_congr fun k _ => not_congr eq_comm

/-- Two families that differ only at the brick have the same step data at it in either order. -/
theorem stepEuler_comm {p : ℤ × ℤ} {b a : Fin N → ℤ × ℤ →₀ ℤ}
    (e : ∀ x q, q ≠ p → a x q = b x q) (i j : Fin N) :
    stepEuler p a b i j = stepEuler p b a i j := by
  have hleg : legCount (a i - a j) p = legCount (b i - b j) p :=
    legCount_congr fun q hq => by simp [e _ q hq]
  simp only [stepEuler, hleg, eq_comm (a := b i p), eq_comm (a := b j p)]

/-- The square weight does not see the direction of a step. -/
theorem stepSquare_comm {p : ℤ × ℤ} {b a : Fin N → ℤ × ℤ →₀ ℤ}
    (e : ∀ x q, q ≠ p → a x q = b x q) : stepSquare p a b = stepSquare p b a := by
  simp only [stepSquare, stepEuler_comm e]

/-- The moved variables do not see the direction of a step. -/
theorem stepPower_comm (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (t : ℕ) :
    stepPower p a b t = stepPower p b a t := by
  simp only [stepPower, ne_comm]

/-- Reflection keeps the legs. -/
theorem legCount_mirror (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) :
    legCount (mirror g) (mirrorBrick p) = legCount g p := by
  have hk : ∀ k, mirrorBrick (hexNeighbour (mirrorBrick p) k) = hexNeighbour p (-k) := fun k => by
    obtain ⟨i, j⟩ := p
    fin_cases k <;> simp [hexNeighbour, mirrorBrick] <;> omega
  simp only [legCount_eq, mirror_apply, hk, ne_eq, neg_inj]
  rw [← Equiv.sum_comp ((Equiv.addLeft (-1 : Fin 6)).trans (Equiv.neg (Fin 6)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply]
  rw [show -(-(-1 + k) - 1) = k by abel, show -(-(-1 + k)) = k - 1 by abel]
  exact if_congr (not_congr eq_comm) rfl rfl

/-- Reflection keeps the square weight. -/
theorem stepSquare_mirror (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) :
    stepSquare (mirrorBrick p) (fun x => mirror (b x)) (fun x => mirror (a x)) =
      stepSquare p b a := by
  have hleg : ∀ i j, legCount (mirror (b i) - mirror (b j)) (mirrorBrick p) =
      legCount (b i - b j) p := fun i j => by
    rw [← legCount_mirror (b i - b j) p]
    congr 1
    ext q
    simp
    ring
  simp only [stepSquare, stepEuler, hleg, mirror_apply, neg_inj,
    show mirrorBrick (mirrorBrick p) = p from mirrorBrick.left_inv p]

/-- Reflection keeps the moved variables. -/
theorem stepPower_mirror (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (t : ℕ) :
    stepPower (mirrorBrick p) (fun x => mirror (b x)) (fun x => mirror (a x)) t =
      stepPower p b a t := by
  simp only [stepPower, mirror_apply, neg_inj, ne_eq,
    show mirrorBrick (mirrorBrick p) = p from mirrorBrick.left_inv p]

/-- Reflection reverses steps. -/
theorem isStep_mirror {p : ℤ × ℤ} {b a : Fin N → ℤ × ℤ →₀ ℤ} :
    IsStep (mirrorBrick p) (fun x => mirror (b x)) (fun x => mirror (a x)) ↔ IsStep p a b := by
  refine forall_congr' fun x => and_congr ⟨fun h q hq => ?_, fun h q hq => ?_⟩ ?_
  · have h' := h (mirrorBrick q) fun e => hq (mirrorBrick.injective e)
    simp only [mirror_apply, neg_inj,
      show mirrorBrick (mirrorBrick q) = q from mirrorBrick.left_inv q] at h'
    exact h'.symm
  · simp only [mirror_apply, neg_inj]
    exact (h _ fun e => hq (e ▸ (mirrorBrick.left_inv q).symm)).symm
  · simp only [mirror_apply, show mirrorBrick (mirrorBrick p) = p from mirrorBrick.left_inv p]
    omega

namespace IsSwitchWindow

variable {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {k L : Type*} [CommRing k] [IsDomain k] [Field L]

/-- **The kernel of the switch towards the lowered square.** -/
theorem eq_zero_of_weights_lowered (hw : IsSwitchWindow N H p) (hl : H (lowerRight p) < H p)
    (hk : H (lowerLeft p) - H p < N) (φ : MvPolynomial (Fin N) k →+* L)
    (hφ : Function.Injective φ) {m : ℕ}
    (hm : (m : ℤ) = (H p - H (lowerRight p)) - (H (lowerLeft p) - H p))
    (ζm : HeightFamily (H + Finsupp.single p (-1)) N → L)
    (ζ : HeightFamily H N → L)
    (ζp : HeightFamily (H + Finsupp.single p 1) N → L)
    (hζm : ∀ b, ζm b ≠ 0) (hζ : ∀ γ, ζ γ ≠ 0) (hζp : ∀ a, ζp a ≠ 0)
    (WB : HeightFamily (H + Finsupp.single p (-1)) N → HeightFamily (H + Finsupp.single p 1) N →
      L)
    (WC : HeightFamily H N → HeightFamily (H + Finsupp.single p 1) N →
      L)
    (WD : HeightFamily (H + Finsupp.single p (-1)) N → HeightFamily H N →
      L)
    (hB₀ : ∀ b a, ¬ IsStep p b.1 a.1 → WB b a = 0)
    (hD₀ : ∀ b γ, ¬ IsStep p b.1 γ.1 → WD b γ = 0)
    (hB : ∀ b a, IsStep p b.1 a.1 → WB b a ^ 2 * ζm b =
      specialValue (coefficientHom φ) (stepSquare p b.1 a.1) * ζp a)
    (hC : ∀ γ a, IsStep p γ.1 a.1 → WC γ a ^ 2 * ζ γ =
      specialValue (coefficientHom φ) (stepSquare p γ.1 a.1) * ζp a)
    (hD : ∀ b γ, IsStep p b.1 γ.1 → WD b γ ^ 2 * ζm b =
      specialValue (coefficientHom φ) (stepSquare p b.1 γ.1) * ζ γ)
    (w : HeightFamily (H + Finsupp.single p (-1)) N → L)
    (h₁ : ∀ a, ∑ b, WB b a * w b = 0)
    (h₂ : ∀ (t : Fin m) γ,
      ∑ b, WD b γ * specialValue (coefficientHom φ) (stepPower p b.1 γ.1 t) * w b = 0) :
    w = 0 := by
  have eu : Brick.mirror (H + Finsupp.single p 1) =
      Brick.mirror H + Finsupp.single (mirrorBrick p) (-1) := by rw [mirror_add, mirror_single]
  have ed : Brick.mirror (H + Finsupp.single p (-1)) =
      Brick.mirror H + Finsupp.single (mirrorBrick p) 1 := by
    rw [mirror_add, mirror_single, neg_neg]
  set Eu := mirrorEquiv (N := N) eu
  set Ed := mirrorEquiv (N := N) ed
  set E₀ := mirrorEquiv (N := N) (rfl : Brick.mirror H = Brick.mirror H)
  have hinv : ∀ (v z z' : L) (s : _),
      z ≠ 0 → z' ≠ 0 → v ^ 2 * z = s * z' → v ^ 2 * z'⁻¹ = s * z⁻¹ := fun v z z' s hz hz' h => by
    field_simp
    linear_combination h
  have hout : ∀ {b a : Fin N → ℤ × ℤ →₀ ℤ}, IsStep p b a → ∀ x q, q ≠ p → a x q = b x q :=
    fun h x q hq => (h x).1 q hq
  suffices h : (fun a => w (Ed.symm a)) = 0 by
    funext b
    simpa using congrFun h (Ed b)
  refine (hw.mirror hl hk).eq_zero_of_weights φ hφ (n := m) ?_
    (fun b => (ζp (Eu.symm b))⁻¹) (fun γ => (ζ (E₀.symm γ))⁻¹) (fun a => (ζm (Ed.symm a))⁻¹)
    (fun b => inv_ne_zero (hζp _)) (fun γ => inv_ne_zero (hζ _)) (fun a => inv_ne_zero (hζm _))
    (fun b a => WB (Ed.symm a) (Eu.symm b)) (fun γ a => WD (Ed.symm a) (E₀.symm γ))
    (fun b γ => WC (E₀.symm γ) (Eu.symm b)) ?_ ?_ ?_ ?_ ?_ _ ?_ ?_
  · simp only [mirror_apply, lowerLeft, lowerRight, mirrorBrick, Equiv.coe_fn_mk] at hm ⊢
    ring_nf at hm ⊢
    omega
  · intro u v
    obtain ⟨u, rfl⟩ := Eu.surjective u
    obtain ⟨v, rfl⟩ := Ed.surjective v
    simp only [Equiv.symm_apply_apply]
    exact fun h => hB₀ v u fun hs => h (isStep_mirror.2 hs)
  · intro u v
    obtain ⟨u, rfl⟩ := E₀.surjective u
    obtain ⟨v, rfl⟩ := Ed.surjective v
    simp only [Equiv.symm_apply_apply]
    exact fun h => hD₀ v u fun hs => h (isStep_mirror.2 hs)
  · intro u v
    obtain ⟨u, rfl⟩ := Eu.surjective u
    obtain ⟨v, rfl⟩ := Ed.surjective v
    simp only [Equiv.symm_apply_apply]
    intro hs
    have hs' : IsStep p v.1 u.1 := isStep_mirror.1 hs
    exact (hinv _ _ _ _ (hζm v) (hζp u) (hB v u hs')).trans
      (by rw [← stepSquare_comm (hout hs'), ← stepSquare_mirror p u.1 v.1]; rfl)
  · intro u v
    obtain ⟨u, rfl⟩ := E₀.surjective u
    obtain ⟨v, rfl⟩ := Ed.surjective v
    simp only [Equiv.symm_apply_apply]
    intro hs
    have hs' : IsStep p v.1 u.1 := isStep_mirror.1 hs
    exact (hinv _ _ _ _ (hζm v) (hζ u) (hD v u hs')).trans
      (by rw [← stepSquare_comm (hout hs'), ← stepSquare_mirror p u.1 v.1]; rfl)
  · intro u v
    obtain ⟨u, rfl⟩ := Eu.surjective u
    obtain ⟨v, rfl⟩ := E₀.surjective v
    simp only [Equiv.symm_apply_apply]
    intro hs
    have hs' : IsStep p v.1 u.1 := isStep_mirror.1 hs
    exact (hinv _ _ _ _ (hζ v) (hζp u) (hC v u hs')).trans
      (by rw [← stepSquare_comm (hout hs'), ← stepSquare_mirror p u.1 v.1]; rfl)
  · intro u
    rw [← h₁ (Eu.symm u)]
    exact Ed.symm.sum_comp fun b => WB b (Eu.symm u) * w b
  · intro u v
    rw [← h₂ u (E₀.symm v)]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      (Ed.symm.sum_comp fun b => WD b (E₀.symm v) *
        specialValue (coefficientHom φ) (stepPower p b.1 (E₀.symm v).1 u) * w b)
    obtain ⟨a, rfl⟩ := Ed.surjective a
    obtain ⟨v, rfl⟩ := E₀.surjective v
    simp only [Equiv.symm_apply_apply]
    rw [← stepPower_comm p a.1 v.1, ← stepPower_mirror p v.1 a.1]
    rfl

end IsSwitchWindow

end Brick

end GlFoam

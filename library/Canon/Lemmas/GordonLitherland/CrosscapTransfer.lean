/-
The transfer linking numbers of the surface with a crosscap.
-/
import Canon.Lemmas.GordonLitherland.CrosscapLocal
import Canon.Lemmas.GordonLitherland.CrosscapSelf

/-!
# Transfer linking numbers on the surface with a crosscap

The components of the kinked link have the old numbers, the one from the box changed by four times
that of the core with itself.

## Main results

* `Knot.GordonLitherland.EdgeBox.exists_transfer_arcLink`.
-/

open AddCircle Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}

namespace EdgeBox

variable (B : EdgeBox L F j)

/-- **The numbers of the kinked link.**  Every column sum stays, but the one of the component with
the kink changes by four times the number of the core with itself. -/
theorem exists_transfer_arcLink (hF : L.IsSpanningSurface F) {m : Fin n → Fin n → ℤ}
    (hm : ∀ i k, IsTransferLinkingNumber F (L i) (L k) (m i k)) {e : ℤ}
    (he : Real.sign (fderiv ℝ B.map 0).det = -(e : ℝ)) :
    ∃ m₂ : Fin n → Fin n → ℤ,
      (∀ i k, IsTransferLinkingNumber B.surface (B.arcLink kink isModelArc_kink i)
        (B.arcLink kink isModelArc_kink k) (m₂ i k)) ∧
      ∀ k, ∑ i, m₂ i k = ∑ i, m i k + if k = j then 4 * e else 0 := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  have hS := B.isSpanningSurface_surface hF
  set L₂ := B.arcLink kink isModelArc_kink
  set S := B.surface
  obtain ⟨m₂, hm₂, -⟩ := hS.exists_transferLinkingNumber
  have hL : ∀ i, IsLoopIn S (L₂ i) := fun i =>
    ⟨L₂.contDiff i, L₂.periodic i, hS.apply_mem i⟩
  have hL0 : ∀ i, IsLoopIn F (L i) := fun i => ⟨L.contDiff i, L.periodic i, hF.apply_mem i⟩
  have hP : ∀ i, IsLoopIn S fun t => B.push 1 (L i t) := fun i => B.isLoopIn_push (hL0 i)
  have hC : IsLoopIn S B.coreLoop := B.isLoopIn_coreLoop
  choose T hT using fun (a : {a // IsLoopIn S a}) (b : {b // IsLoopIn S b}) =>
    exists_isTransferLinkingNumber hS.1 hS.2.2.1 hS.2.2.2 a.2.contDiff a.2.periodic a.2.mem
      b.2.contDiff b.2.periodic b.2.mem
  have hTe : ∀ a b k, IsTransferLinkingNumber S a.1 b.1 k → T a b = k := fun a b k h =>
    IsTransferLinkingNumber.unique hS.2.2.1 hS.2.2.2 b.2.mem h (hT a b)
  have left : ∀ (i : Fin n) y, T ⟨_, hL i⟩ y =
      T ⟨_, hP i⟩ y - if i = j then 2 * T ⟨_, hC⟩ y else 0 := by
    intro i y
    obtain ⟨Φ, hΦ, hinc⟩ := exists_continuousOn_transfer_right hS.2.2.1 hS.2.2.2 hS.1 y.2
    have h := B.liftIncrease_arcLink hF hΦ i
    rw [hinc _ _ (hL i) (hT ⟨_, hL i⟩ y), hinc _ _ (hP i) (hT ⟨_, hP i⟩ y),
      hinc _ _ hC (hT ⟨_, hC⟩ y)] at h
    have h' : 8 * Real.pi * (T ⟨_, hL i⟩ y : ℝ) =
        8 * Real.pi * ((T ⟨_, hP i⟩ y - if i = j then 2 * T ⟨_, hC⟩ y else 0 : ℤ) : ℝ) := by
      rw [h]
      split_ifs <;> push_cast <;> ring
    exact_mod_cast mul_left_cancel₀ (by positivity : (8 * Real.pi) ≠ 0) h'
  have right : ∀ a (k : Fin n), T a ⟨_, hL k⟩ =
      T a ⟨_, hP k⟩ - if k = j then 2 * T a ⟨_, hC⟩ else 0 := by
    intro a k
    obtain ⟨Φ, hΦ, hinc⟩ := exists_continuousOn_transfer_left hS.2.2.1 hS.2.2.2 hS.1 a.2
    have h := B.liftIncrease_arcLink hF hΦ k
    rw [hinc _ _ (hL k) (hT a ⟨_, hL k⟩), hinc _ _ (hP k) (hT a ⟨_, hP k⟩),
      hinc _ _ hC (hT a ⟨_, hC⟩)] at h
    have h' : 4 * Real.pi * (T a ⟨_, hL k⟩ : ℝ) =
        4 * Real.pi * ((T a ⟨_, hP k⟩ - if k = j then 2 * T a ⟨_, hC⟩ else 0 : ℤ) : ℝ) := by
      rw [h]
      split_ifs <;> push_cast <;> ring
    exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) h'
  have form : ∀ i k, m₂ i k = m i k + if i = j ∧ k = j then 4 * e else 0 := fun i k => by
    rw [← hTe ⟨_, hL i⟩ ⟨_, hL k⟩ _ (hm₂ i k), left, right, right,
      hTe ⟨_, hP i⟩ ⟨_, hP k⟩ _ (B.isTransferLinkingNumber_push hF (hL0 i) (hL0 k) (hm i k)),
      hTe ⟨_, hP i⟩ ⟨_, hC⟩ 0 (B.isTransferLinkingNumber_push_coreLoop hF (hL0 i)),
      hTe ⟨_, hC⟩ ⟨_, hP k⟩ 0 (B.isTransferLinkingNumber_coreLoop_push hF (hL0 k)),
      hTe ⟨_, hC⟩ ⟨_, hC⟩ e (B.isTransferLinkingNumber_coreLoop hF he)]
    by_cases hi : i = j <;> by_cases hk : k = j <;> simp [hi, hk]; ring
  refine ⟨m₂, hm₂, fun k => ?_⟩
  simp only [form, Finset.sum_add_distrib]
  congr 1
  by_cases hk : k = j <;> simp [hk]

end EdgeBox

end Knot.GordonLitherland

/-
The sign of an operator whose kernel is oriented.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EqualBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms

/-!
# Signs of operators with oriented kernels

Let signs be given for the invertible operators which extend an operator by finitely many unknowns
and equations.  If further vectors are fixed which complete the image, and if the kernel is
oriented, then the operator itself has a sign: the one of all its extensions by these vectors and by
equations which are positive on the kernel.

## Main definition

* `FurtherProofs.InstantonKnot.HasKernelSign σ L ψ w s`: the operator `L` has the sign `s`, for
  the further vectors `ψ` and the vectors `w` of its kernel.

## Main results

* `FurtherProofs.InstantonKnot.HasKernelSign.apply_eq`: all extensions have this sign.
* `FurtherProofs.InstantonKnot.HasKernelSign.comp_matrix`: other bases of the kernel.
* `FurtherProofs.InstantonKnot.HasKernelSign.carried`: isomorphisms which keep signs.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.hasKernelSign`: the signs of borders.
-/

open Set
open MonopoleFloer (IsPositiveOn)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m k : ℕ}

/-- The operator `L` has the sign `s`: extended by the vectors `ψ`, and by equations which are
positive on the vectors `w`, it is invertible and has this sign. -/
def HasKernelSign (σ : BorderFunction E F) (L : E →L[ℝ] F) (ψ : Fin m → F) (w : Fin k → E)
    (s : ℤ) : Prop :=
  ∃ R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ), R.IsInvertible ∧
    (∀ x p, (R (x, p)).1 = L x + ∑ j, p j • ψ j) ∧
    0 < (Matrix.of fun i j => (R (w j, 0)).2 i).det ∧ σ R = s

variable {σ : BorderFunction E F} {L : E →L[ℝ] F} {ψ : Fin m → F} {w : Fin k → E} {s : ℤ}

private theorem corner_eq {R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ)}
    (h : ∀ x p, (R (x, p)).1 = L x + ∑ j, p j • ψ j) : corner R = L :=
  ContinuousLinearMap.ext fun x => (h x 0).trans (by simp)

private theorem apply_sum_smul (R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ)) (c : Fin k → ℝ)
    (w : Fin k → E) (i : Fin k) :
    (R (∑ j, c j • w j, 0)).2 i = ∑ j, (R (w j, 0)).2 i * c j := by
  have h1 : ((∑ j, c j • w j, 0) : E × (Fin m → ℝ)) = ∑ j, c j • (w j, 0) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  have h2 : R (∑ j, c j • w j, 0) = ∑ j, c j • R (w j, 0) := by
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul R _ _
  rw [h2, Prod.snd_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The equations are independent on the kernel, so the vectors `ψ` are independent modulo the
image. -/
private theorem eq_zero_of_add_sum_eq_zero {R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ)}
    (hR : R.IsInvertible) (h : ∀ x p, (R (x, p)).1 = L x + ∑ j, p j • ψ j)
    (hw : ∀ j, L (w j) = 0) (hd : 0 < (Matrix.of fun i j => (R (w j, 0)).2 i).det) {x : E}
    {p : Fin m → ℝ} (hx : L x + ∑ j, p j • ψ j = 0) : p = 0 := by
  set A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (R (w j, 0)).2 i
  set c := A⁻¹.mulVec (R (x, p)).2
  have hc : A.mulVec c = (R (x, p)).2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd.ne'.isUnit, Matrix.one_mulVec]
  have h1 : R (x, p) = R (∑ j, c j • w j, 0) := by
    refine Prod.ext ?_ ?_
    · rw [h, h, hx, map_sum]
      simp [hw]
    · exact hc.symm.trans (funext fun i => (apply_sum_smul R c w i).symm)
  exact congrArg Prod.snd (hR.injective h1)

namespace HasKernelSign

variable [CompleteSpace E] {𝒟 : Set (E →L[ℝ] F)}

/-- **All extensions have the same sign.** -/
theorem apply_eq (h : HasKernelSign σ L ψ w s) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟)
    (hw : ∀ j, L (w j) = 0) {R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hR : R.IsInvertible)
    (hψ : ∀ x p, (R (x, p)).1 = L x + ∑ j, p j • ψ j)
    (hd : 0 < (Matrix.of fun i j => (R (w j, 0)).2 i).det) : σ R = s := by
  obtain ⟨S, hS, hSψ, hSd, rfl⟩ := h
  have h1 := corner_eq hSψ
  refine hσ.eq_of_corner_eq hS hR ((corner_eq hψ).trans h1.symm) (h1.symm ▸ hL) (x := w)
    (fun s _ x p hx => ?_) (fun j => by rw [h1, hw]) hSd hd
  have h2 : (1 - s) • (S (0, p)).1 + s • (R (0, p)).1 = ∑ j, p j • ψ j := by
    rw [hSψ, hψ, map_zero, zero_add]
    module
  rw [h1, h2] at hx
  exact eq_zero_of_add_sum_eq_zero hS hSψ hw hSd hx

/-- **The sign is unique.** -/
theorem eq (h : HasKernelSign σ L ψ w s) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) (hw : ∀ j, L (w j) = 0)
    {s' : ℤ} (h' : HasKernelSign σ L ψ w s') : s' = s := by
  obtain ⟨R, hR, hψ, hd, rfl⟩ := h'
  exact h.apply_eq hσ hL hw hR hψ hd

omit [CompleteSpace E] in
/-- The sign for an operator with conditions. -/
theorem of_withForms {ℓ : E →L[ℝ] Fin k → ℝ} (hi : (withForms L ℓ).IsInvertible)
    (hd : 0 < (Matrix.of fun i j => ℓ (w j) i).det) :
    HasKernelSign σ L (![] : Fin 0 → F) w (σ (withForms L ℓ)) :=
  ⟨_, hi, fun x p => by simp [withForms], hd, rfl⟩

omit [CompleteSpace E] in
/-- **Other bases of the kernel** with the same orientation. -/
theorem comp_matrix (h : HasKernelSign σ L ψ w s) {B : Matrix (Fin k) (Fin k) ℝ} (hB : 0 < B.det) :
    HasKernelSign σ L ψ (fun j => ∑ i, B i j • w i) s := by
  obtain ⟨R, hR, hψ, hd, hs⟩ := h
  refine ⟨R, hR, hψ, ?_, hs⟩
  have h1 : (Matrix.of fun i j => (R (∑ l, B l j • w l, 0)).2 i) =
      (Matrix.of fun i j => (R (w j, 0)).2 i) * B := by
    ext i j
    exact apply_sum_smul R (fun l => B l j) w i
  rw [h1, Matrix.det_mul]
  exact mul_pos hd hB

omit [CompleteSpace E] in
/-- **Isomorphisms which keep signs.** -/
theorem carried {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {σ' : BorderFunction E' F'} {L' : E' →L[ℝ] F'} {a : E ≃L[ℝ] E'}
    {b : F ≃L[ℝ] F'} (h : HasKernelSign σ L ψ w s) (hL : ∀ x, L' (a x) = b (L x))
    (hσ : ∀ R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ), corner R = L → R.IsInvertible →
      σ' (InstantonKnot.carried a b R) = σ R) :
    HasKernelSign σ' L' (fun j => b (ψ j)) (fun j => a (w j)) s := by
  obtain ⟨R, hR, hψ, hd, hs⟩ := h
  refine ⟨InstantonKnot.carried a b R, isInvertible_carried hR, fun x p => ?_, ?_,
    (hσ R (corner_eq hψ) hR).trans hs⟩
  · show b (R (a.symm x, p)).1 = _
    rw [hψ, map_add, ← hL, a.apply_symm_apply, map_sum]
    simp only [map_smul]
  · have h1 (j : Fin k) : (InstantonKnot.carried a b R (a (w j), 0)).2 = (R (w j, 0)).2 := by
      show (R (a.symm (a (w j)), 0)).2 = _
      rw [a.symm_apply_apply]
    simpa only [h1] using hd

end HasKernelSign

/-- **The signs of borders** are signs of operators with oriented kernels. -/
theorem WeakSpaces.HasSign.hasKernelSign {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {W : WeakSpaces U E F} {β : Border X X} (h : W.HasSign L σ β s)
    (hm : β.m = m) {ψ : Fin m → F}
    (hψ : ∀ j, ∃ v : U, (v : X) = β.ψ (Fin.cast hm.symm j) ∧ W.value v = ψ j) {w : Fin k → E}
    {u : Fin k → U} (hw : ∀ j, W.incl (w j) = W.value (u j)) (hw0 : ∀ j, L (w j) = 0)
    (hpos : IsPositiveOn β fun j => (u j : X)) : HasKernelSign σ L ψ w s := by
  obtain ⟨m', n', ψ', Q, M⟩ := β
  obtain rfl : m' = m := hm
  obtain ⟨hk, hd⟩ := hpos
  obtain rfl : n' = k := hk
  obtain ⟨R, hR, hs⟩ := h
  refine ⟨R, hR.isInvertible, fun x p => ?_, det_pos_of_reads hR hw hw0 hd, hs⟩
  rw [hR.fst_eq]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  obtain ⟨v, hv, hv'⟩ := hψ j
  rw [← hv']
  exact congrArg (fun u => p j • W.value u) (Subtype.ext hv.symm)

end FurtherProofs.InstantonKnot

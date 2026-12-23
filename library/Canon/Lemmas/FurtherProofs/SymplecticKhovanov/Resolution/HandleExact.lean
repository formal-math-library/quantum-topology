/-
A handle over an exact submanifold is exact.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleTrace

/-!
# Exact handles

The one-form of the potential of the matrices is, along a handle, the sum of the Liouville form
below and of a form in the height and the coordinates of the plane.  So a handle over an exact
submanifold is exact.

## Main results

* `SymplecticKhovanov.IsHandleChart.potentialForm_handlePoint`: the one-form along the handle.
* `SymplecticKhovanov.IsHandle.isExactFor_handleSet`
-/

open Set Metric EmbeddedKahler SeidelSmith Filter Topology Function Module
open FurtherProofs.SeidelSmith
open scoped ContDiff ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N : ℕ} {ε : Bool} {η : ℝ} {H : Handle}
  {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ} {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E}
  {V : Set (PlaneSpace E₀ N)} (h : IsHandleChart ε η H P Ψ V)
  {x w : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ}
include h

/-- The one-form of the potential of the matrices along the handle. -/
theorem IsHandleChart.potentialForm_handlePoint {F₀ : Set E₀} (hVF : V ⊆ overPlanes F₀ N)
    (hP : ContDiff ℂ ω P) (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0)
    (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x))
    {D : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ →L[ℝ] ℝ}
    (hD : HasFDerivAt (handleHeight P) D x) :
    potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) (handlePoint ε η H P x)
        (fderiv ℝ (handlePoint ε η H P) x w) = liouvilleForm x.1.fst w.1.fst +
      2 * (conj (H.entry (handleHeight P x, x.2.2.2)) *
        fderiv ℝ H.entry (handleHeight P x, x.2.2.2) (D w, w.2.2.2)).im +
      2 * (conj (H.entry (handleHeight P x, x.2.2.2) ^ 2 - η ^ 2) *
        (2 * H.entry (handleHeight P x, x.2.2.2) *
          fderiv ℝ H.entry (handleHeight P x, x.2.2.2) (D w, w.2.2.2))).im +
      4 * (1 - handleHeight P x ^ 2) * (conj (H.block (handleHeight P x, x.2.2.2)) *
        fderiv ℝ H.block (handleHeight P x, x.2.2.2) (D w, w.2.2.2)).im := by
  have hH := h.isHandle
  have hQ : HasFDerivAt (fun y : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => y.1.fst)
      ((WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).comp (.fst ℝ _ _)) x :=
    (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp x hasFDerivAt_fst
  -- the height and the time
  obtain ⟨U, hU⟩ : ∃ U : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → ℝ × ℝ,
    U = fun y => (splitEntry (P y.1.fst) y.2.1, y.2.2.2) := ⟨_, rfl⟩
  have hUx : ∀ y ∈ crossSpace H.cap H.rise (handlePole P) V,
      U y = (handleHeight P y, y.2.2.2) := fun y hy => by rw [hU, ← h.splitEntry_eq hy]
  have hUd : DifferentiableAt ℝ U x := by
    have h1 := (contDiff_splitEntry.differentiable (by simp) _).comp x
      (((h.contDiff_projection.differentiable (by simp) _).comp x hQ.differentiableAt).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst.differentiableAt)
    rw [hU]
    exact h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.snd.differentiableAt
  have hUw : fderiv ℝ U x w = (D w, w.2.2.2) := by
    have h1 := hD.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.snd
    rw [fderiv_apply_eq_of_eqOn_span hx hw hUd h1.differentiableAt hUx, h1.fderiv]
    rfl
  have hE := (hH.contDiff_entry.differentiable (by simp) (U x)).hasFDerivAt.comp x hUd.hasFDerivAt
  have hB := (hH.contDiff_block.differentiable (by simp) (U x)).hasFDerivAt.comp x hUd.hasFDerivAt
  have ha := hE.const_mul (if ε then 1 else -1)
  have he := (hE.pow 2).sub_const (η ^ 2 : ℂ)
  have hq := hB.const_mul (if ε then 1 else Complex.I)
  have hq0 : (if ε then 1 else Complex.I) * H.block (U x) ≠ 0 := by
    rw [hUx x hx]
    exact h.block_ne_zero hx
  have h1 := potentialForm_crossMatrix hx hw hP hF hQ.differentiableAt
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst.differentiableAt ha.differentiableAt
    he.differentiableAt hq.differentiableAt (fun y hy => hVF hy.1) (fun y hy => hy.2.1) hq0
    (m := fun y => (handlePoint ε η H P y).2) (by rw [hU]; rfl)
  have hM := (hH.contDiff_handlePoint (ε := ε) (N := N) h.contDiff_projection).differentiable
    (by simp) x
  rw [show fderiv ℝ (handlePoint ε η H P) x w = _ from
    DFunLike.congr_fun (hM.fst.fderiv_prodMk hM.snd) w]
  refine h1.trans ?_
  rw [hQ.fderiv, ha.fderiv, he.fderiv, hq.fderiv, h.splitEntry_eq hx]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, hUw, hUx x hx, comp_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  cases ε <;> simp

omit h

/-- The Liouville form on the product with one more plane. -/
theorem liouvilleForm_snocPoint (x y : E × EuclideanSpace ℂ (Fin N) × ℂ) :
    liouvilleForm (snocPoint x).snd (snocPoint y).snd =
      liouvilleForm x.2.1 y.2.1 + (conj x.2.2 * y.2.2).im / 2 := by
  simp only [liouvilleForm, symplecticForm, PiLp.inner_apply, Fin.sum_univ_castSucc,
    snocPoint_snd_castSucc, snocPoint_snd_last, RCLike.inner_apply, Complex.add_im, mul_comm y.2.2]
  ring

/-- **The handle over an exact submanifold is exact.** -/
theorem IsHandle.isExactFor_handleSet [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E] {d : ℕ}
    {K : Set E₀} {L : (Fin N → Bool) → Set E₀} {r : ℝ} {F₀ : Set E₀}
    {T : Set (E₀ × Matrix (Fin 2) (Fin 2) ℂ)} (h : IsHandle η H) (hV : IsTrace d K L V r)
    (hVF : V ⊆ overPlanes F₀ N) (he : IsExactFor (fun p => ‖p‖ ^ 2 / 4) V) (hP : ContDiff ℂ ω P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (hΨ : Differentiable ℂ Ψ)
    (hΨ' : ContDiff ℝ ∞ Ψ) (hi : InjOn Ψ T) (hd : ∀ z ∈ T, Injective (fderiv ℂ Ψ z))
    (hT : ∀ p ∈ V, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t,
      H.cap (splitEntry (P p.fst) v) ≤ t ^ 2 + 1 → (p.fst, handleMatrix ε η H (P p.fst) v t) ∈ T)
    {Φ : E → ℝ} {N₁ : ℝ} (hΦ' : Differentiable ℝ Φ)
    (hΦ : ∀ p ∈ V, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t,
      H.cap (splitEntry (P p.fst) v) ≤ t ^ 2 + 1 → ∀ w,
        potentialForm Φ (Ψ (p.fst, handleMatrix ε η H (P p.fst) v t))
          (fderiv ℂ Ψ (p.fst, handleMatrix ε η H (P p.fst) v t) w) =
        N₁ * potentialForm (matrixPotential fun z => splitMetric 1 (P z.1))
          (p.fst, handleMatrix ε η H (P p.fst) v t) w) :
    IsExactFor (fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4)) (handleSet ε η H P Ψ V) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  have hP' : ContDiff ℝ ∞ P := (hP.restrict_scalars ℝ).of_le (by simp)
  have hΨd (z) : fderiv ℝ Ψ z = (fderiv ℂ Ψ z).restrictScalars ℝ :=
    ((hΨ z).hasFDerivAt.restrictScalars ℝ).fderiv
  have hc := h.isHandleChart hVF hP' hF hΨ' hi (fun z hz => by
    rw [hΨd]
    exact hd z hz) hT
  obtain ⟨-, -, ht, g, hg, hg'⟩ :=
    hc.isSubmanifold_handleSet hV.isSubmanifold hV.isClosed hV.isBounded
  obtain ⟨k₁, hk₁, he⟩ := he
  obtain ⟨k₂, hk₂, hx⟩ := h.exact
  have hu : ContDiff ℝ ∞ fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
      handleHeight P x :=
    ((contDiff_handlePole hP').comp contDiff_fst).inner ℝ contDiff_snd.fst
  have hk : ContDiff ℝ ∞ fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
      N₁ * (k₁ x.1 + k₂ (handleHeight P x, x.2.2)) :=
    contDiff_const.mul ((hk₁.comp contDiff_fst).add (hk₂.comp (hu.prodMk contDiff_snd.snd)))
  rw [← hc.image_handleMap] at ht ⊢
  refine isExactFor_image (h.contDiff_handleMap hP' hΨ') hg hg' ht hk fun x hX w hw => ?_
  have h1 := hΦ x.1 hX.1 x.2.1 (mem_sphere_zero_iff_norm.2 hX.2.1) x.2.2.2
    (hc.splitEntry_eq hX ▸ hc.cap_le hX) (fderiv ℝ (handlePoint ε η H P) x w)
  obtain ⟨D, hD, hDw⟩ := hasFDerivAt_handleHeight hP' x
  obtain ⟨h2, -, h3⟩ := ((isSubmanifold_crossSpace h.toIsCross hV.isSubmanifold
    (contDiff_handlePole hP') fun p => hc.norm_handlePole).2 x hX w).1 hw
  have h4 := hc.potentialForm_handlePoint hVF hP hF hX hw hD
  have h5 := hx _ (hc.mem_surface hX) (D w, w.2.2) (by
    rw [hDw]
    exact h3)
  have h6 : liouvilleForm x.1.fst w.1.fst + liouvilleForm x.1.snd w.1.snd =
      fderiv ℝ k₁ x.1 w.1 := by
    have h6 := potentialForm_flat 1 x.1 w.1
    simp only [one_mul] at h6
    rw [← he _ hX.1 _ h2, h6]
    exact (add_div _ _ _).symm
  -- the derivative of the function
  have h7 := (((hk₁.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst).add
    ((hk₂.differentiable (by simp) (handleHeight P x, x.2.2)).hasFDerivAt.comp x
      (hD.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd))).const_mul N₁
  refine Eq.trans ?_ (DFunLike.congr_fun h7.fderiv w).symm
  refine (potentialForm_planes (hΦ' _) _ _).trans ?_
  rw [h.fderiv_handleMap hP' hΨ', hΨd]
  refine (congrArg₂ (· + N₁ * ·) h1 (liouvilleForm_snocPoint (Ψ (handlePoint ε η H P x), x.1.snd,
    H.plane x.2.2.1 x.2.2.2) (fderiv ℂ Ψ (handlePoint ε η H P x)
      (fderiv ℝ (handlePoint ε η H P) x w), w.1.snd,
        fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) x.2.2 w.2.2))).trans ?_
  refine (congrArg (N₁ * · + _) h4).trans ?_
  change _ = N₁ * (fderiv ℝ k₁ x.1 w.1 + fderiv ℝ k₂ (handleHeight P x, x.2.2) (D w, w.2.2))
  rw [← h6, ← h5]
  ring

end SymplecticKhovanov

/-
A handle over a submanifold is embedded in the product with one more plane.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossMatrix
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossShape
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.CrossSpace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ProperImage

/-!
# The embedding of a handle

The handle over a subset `V` of a product with planes is the image of the shape `crossSpace` over
`V`.  The map takes the matrix of a point, in coordinates, and one more plane.  It is injective,
immersive and proper, since the matrix gives back the point of the sphere.

## Main definitions

* `SymplecticKhovanov.snocPoint`: the points of the product with one more plane.
* `SymplecticKhovanov.handlePole P`, `SymplecticKhovanov.handleHeight P`: the direction in which the
  sphere over a point has its height, and the height.
* `SymplecticKhovanov.handlePoint ε η H P`, `SymplecticKhovanov.handleMap ε η H P Ψ`: the embedding.
* `SymplecticKhovanov.IsHandleChart ε η H P Ψ V`: the hypotheses.

## Main results

* `SymplecticKhovanov.IsHandleChart.injOn_handleMap`
* `SymplecticKhovanov.IsHandleChart.eq_zero_of_fderiv_handleMap`
* `SymplecticKhovanov.IsHandleChart.isCompact_inter_preimage`
-/

open Set Metric EmbeddedKahler SeidelSmith Filter Topology Function Module
open FurtherProofs.SeidelSmith
open scoped ContDiff ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-- Maps that agree on a set have the same derivatives along it. -/
theorem fderiv_eq_of_eqOn_of_mem_span {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Set F} {f g : F → G} {y v : F}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (h : EqOn f g A) (hy : y ∈ A)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A y)) : fderiv ℝ f y v = fderiv ℝ g y v :=
  LinearMap.eqOn_span (f := (fderiv ℝ f y : F →ₗ[ℝ] G)) (g := fderiv ℝ g y)
    (hf.hasFDerivAt.hasFDerivWithinAt.unique_on
      (hg.hasFDerivAt.hasFDerivWithinAt.congr h (h hy))) hv

/-- The function `rise` is not negative. -/
theorem IsCross.rise_nonneg {cap rise : ℝ → ℝ} (h : IsCross cap rise) (s : ℝ) : 0 ≤ rise s :=
  h.isEvenProfile.nonneg s

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {d N : ℕ}

/-- The point over `y` with the coordinates `ζ` and `z` in the planes. -/
def snocPoint : E × EuclideanSpace ℂ (Fin N) × ℂ →L[ℝ] PlaneSpace E (N + 1) where
  toFun x := planePoint x.1 (Fin.snoc (α := fun _ => ℂ) x.2.1 x.2.2)
  map_add' x y := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun k => ?_)))
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [planePoint]
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun k => ?_)))
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [planePoint]
  cont := by
    have : Continuous fun x : E × EuclideanSpace ℂ (Fin N) × ℂ =>
        Fin.snoc (α := fun _ => ℂ) x.2.1 x.2.2 := by
      refine Continuous.finSnoc ?_ ?_ <;> fun_prop
    unfold planePoint
    fun_prop

/-- The first component. -/
theorem snocPoint_fst (x : E × EuclideanSpace ℂ (Fin N) × ℂ) : (snocPoint x).fst = x.1 := rfl

/-- The first coordinates. -/
theorem snocPoint_snd_castSucc (x : E × EuclideanSpace ℂ (Fin N) × ℂ) (k : Fin N) :
    (snocPoint x).snd k.castSucc = x.2.1 k :=
  Fin.snoc_castSucc (α := fun _ => ℂ) ..

/-- The last coordinate. -/
theorem snocPoint_snd_last (x : E × EuclideanSpace ℂ (Fin N) × ℂ) :
    (snocPoint x).snd (Fin.last N) = x.2.2 :=
  Fin.snoc_last (α := fun _ => ℂ) ..

/-- The point determines all of them. -/
theorem snocPoint_injective : Injective (snocPoint : E × EuclideanSpace ℂ (Fin N) × ℂ → _) :=
  fun x y h => Prod.ext (by rw [← snocPoint_fst x, h, snocPoint_fst]) (Prod.ext
    (WithLp.ofLp_injective 2 (funext fun k => by
      rw [← snocPoint_snd_castSucc x, h, snocPoint_snd_castSucc]))
    (by rw [← snocPoint_snd_last x, h, snocPoint_snd_last]))

/-- The coordinates are bounded by the point. -/
theorem norm_le_norm_snocPoint (x : E × EuclideanSpace ℂ (Fin N) × ℂ) :
    ‖x.2.1‖ ≤ ‖snocPoint x‖ ∧ ‖x.2.2‖ ≤ ‖snocPoint x‖ := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (snocPoint x)
  rw [EuclideanSpace.norm_sq_eq (snocPoint x).snd, Fin.sum_univ_castSucc] at h1
  simp only [snocPoint_snd_castSucc, snocPoint_snd_last] at h1
  rw [← EuclideanSpace.norm_sq_eq] at h1
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
    nlinarith [sq_nonneg ‖(snocPoint x).fst‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]

/-- The pole of the sphere over a point. -/
def handlePole (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaneSpace E₀ N) :
    EuclideanSpace ℝ (Fin 3) :=
  poleVector 1 (P p.fst)

/-- The matrix of the handle at a point. -/
def handlePoint (ε : Bool) (η : ℝ) (H : Handle) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : E₀ × Matrix (Fin 2) (Fin 2) ℂ :=
  (x.1.fst, handleMatrix ε η H (P x.1.fst) x.2.1 x.2.2.2)

/-- The embedding of the handle. -/
def handleMap (ε : Bool) (η : ℝ) (H : Handle) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E)
    (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : PlaneSpace E (N + 1) :=
  snocPoint (Ψ (handlePoint ε η H P x), x.1.snd, H.plane x.2.2.1 x.2.2.2)

variable {ε : Bool} {η : ℝ} {H : Handle} {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ}
  {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E}

/-- The pole is a smooth function. -/
theorem contDiff_handlePole (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (handlePole P : PlaneSpace E₀ N → _) :=
  (contDiff_poleVector 1).comp (hP.comp (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).contDiff)

/-- The coordinate `s` is bounded by the point of the plane. -/
theorem Handle.abs_le_norm_plane (H : Handle) (s t : ℝ) : |s| ≤ ‖H.plane s t‖ := by
  have h1 : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    norm_num
  have h2 : 1 ≤ ‖(1 + Complex.I : ℂ)‖ := by nlinarith [norm_nonneg (1 + Complex.I : ℂ)]
  have h3 := Complex.abs_re_le_norm (s + H.side t * H.spread s * Complex.I)
  rw [Handle.plane, norm_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, sub_self] at h3
  exact h3.trans (le_mul_of_one_le_left (norm_nonneg _) h2)

/-- The plane is a smooth function. -/
theorem IsHandle.contDiff_plane (h : IsHandle η H) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => H.plane z.1 z.2 := by
  have h1 := h.contDiff_side.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have h2 := h.contDiff_spread.comp (contDiff_fst (E := ℝ) (F := ℝ))
  have h3 : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul ((h3.comp contDiff_fst).add
    (((h3.comp h1).mul (h3.comp h2)).mul contDiff_const))

/-- The matrix is a smooth function. -/
theorem IsHandle.contDiff_handlePoint (h : IsHandle η H) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (handlePoint ε η H P :
      PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → _) := by
  have h1 : ContDiff ℝ ∞ fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => x.1.fst :=
    (WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ =>
      (splitEntry (P x.1.fst) x.2.1, x.2.2.2) :=
    (contDiff_splitEntry.comp ((hP.comp h1).prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd.snd
  have h3 := h.contDiff_entry.comp h2
  have h4 := h.contDiff_block.comp h2
  exact h1.prodMk (contDiff_crossMatrix.comp ((hP.comp h1).prodMk (contDiff_snd.fst.prodMk
    ((contDiff_const.mul h3).prodMk (((h3.pow 2).sub contDiff_const).prodMk
      (contDiff_const.mul h4))))))

/-- The map is smooth. -/
theorem IsHandle.contDiff_handleMap (h : IsHandle η H) (hP : ContDiff ℝ ∞ P)
    (hΨ : ContDiff ℝ ∞ Ψ) : ContDiff ℝ ∞ (handleMap ε η H P Ψ :
      PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → _) :=
  (snocPoint (E := E) (N := N)).contDiff.comp ((hΨ.comp (h.contDiff_handlePoint hP)).prodMk
    (((WithLp.sndL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).contDiff.comp contDiff_fst).prodMk
      (h.contDiff_plane.comp contDiff_snd.snd)))

/-- Its derivative. -/
theorem IsHandle.fderiv_handleMap (h : IsHandle η H) (hP : ContDiff ℝ ∞ P) (hΨ : ContDiff ℝ ∞ Ψ)
    (x w : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    fderiv ℝ (handleMap ε η H P Ψ) x w =
      snocPoint (fderiv ℝ Ψ (handlePoint ε η H P x) (fderiv ℝ (handlePoint ε η H P) x w), w.1.snd,
        fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) x.2.2 w.2.2) := by
  have h1 := (hΨ.differentiable (by simp) (handlePoint ε η H P x)).hasFDerivAt.comp x
    ((h.contDiff_handlePoint hP).differentiable (by simp) x).hasFDerivAt
  have h2 := (WithLp.sndL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h3 := (h.contDiff_plane.differentiable (by simp) x.2.2).hasFDerivAt.comp x
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd
  exact DFunLike.congr_fun (snocPoint.hasFDerivAt.comp x (h1.prodMk (h2.prodMk h3))).fderiv w

/-- The height of a point of the sphere. -/
def handleHeight (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : ℝ :=
  ⟪handlePole P x.1, x.2.1⟫_ℝ

/-- The derivative of the height. -/
theorem hasFDerivAt_handleHeight (hP : ContDiff ℝ ∞ P)
    (x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    ∃ D : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (handleHeight P) D x ∧ ∀ w, D w =
        ⟪fderiv ℝ (handlePole P) x.1 w.1, x.2.1⟫_ℝ + ⟪handlePole P x.1, w.2.1⟫_ℝ := by
  have h1 := ((contDiff_handlePole (N := N) hP).differentiable (by simp) x.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  exact ⟨_, h1.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst, fun w => by simp [add_comm]⟩

/-- Coordinates in which the handle over `V` is embedded. -/
structure IsHandleChart (ε : Bool) (η : ℝ) (H : Handle) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E) (V : Set (PlaneSpace E₀ N)) : Prop where
  isHandle : IsHandle η H
  contDiff_projection : ContDiff ℝ ∞ P
  projection : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0
  contDiff_chart : ContDiff ℝ ∞ Ψ
  injOn : InjOn Ψ (handlePoint ε η H P '' crossSpace H.cap H.rise (handlePole P) V)
  immersive : ∀ x ∈ crossSpace H.cap H.rise (handlePole P) V,
    Injective (fderiv ℝ Ψ (handlePoint ε η H P x))

namespace IsHandleChart

variable {V : Set (PlaneSpace E₀ N)} (h : IsHandleChart ε η H P Ψ V)
  {x y w : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ}
include h

/-- The pole is a unit vector. -/
theorem norm_handlePole {p : PlaneSpace E₀ N} (hp : p ∈ V) : ‖handlePole P p‖ = 1 :=
  norm_poleVector (h.projection p hp).1 (h.projection p hp).2 (.inl rfl)

/-- The entry of the matrix of a point along the kernel is the height. -/
theorem splitEntry_eq (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    splitEntry (P x.1.fst) x.2.1 = handleHeight P x :=
  splitEntry_eq_inner (h.projection _ hx.1).1 (h.projection _ hx.1).2 _

/-- The heights and the coordinates in the plane. -/
theorem mem_surface (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    (handleHeight P x, x.2.2) ∈ H.surface :=
  ⟨abs_le.1 ((abs_real_inner_le_norm _ _).trans_eq (by
    rw [h.norm_handlePole hx.1, hx.2.1, one_mul])), hx.2.2⟩

/-- The times at which the matrix is defined. -/
theorem cap_le (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    H.cap (handleHeight P x) ≤ x.2.2.2 ^ 2 + 1 := by
  have h1 := (h.mem_surface hx).2
  dsimp only at h1
  rw [h1]
  exact le_add_of_nonneg_right (h.isHandle.rise_nonneg _)

/-- The entry of the matrix. -/
theorem trace_handlePoint (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    ((1 - P x.1.fst) * (handlePoint ε η H P x).2).trace =
      (if ε then 1 else -1) * H.entry (handleHeight P x, x.2.2.2) := by
  rw [← h.splitEntry_eq hx]
  exact (trace_mul_crossMatrix (h.projection _ hx.1).1 (h.projection _ hx.1).2).1

/-- The factor of the mixed blocks. -/
theorem block_ne_zero (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    (if ε then 1 else Complex.I) * H.block (handleHeight P x, x.2.2.2) ≠ 0 :=
  mul_ne_zero (by cases ε <;> simp)
    (h.isHandle.sq_block _ (h.mem_surface hx).1 _ (h.cap_le hx)).1

/-- The point of the sphere. -/
theorem crossVector_handlePoint (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    crossVector (P x.1.fst) (handlePoint ε η H P x).2 (handleHeight P x)
      ((if ε then 1 else Complex.I) * H.block (handleHeight P x, x.2.2.2)) = x.2.1 := by
  have h1 := h.block_ne_zero hx
  rw [← h.splitEntry_eq hx] at h1 ⊢
  exact crossVector_crossMatrix (h.projection _ hx.1).1 (h.projection _ hx.1).2 h1 _

/-- The embedding is injective. -/
theorem injOn_handleMap :
    InjOn (handleMap ε η H P Ψ) (crossSpace H.cap H.rise (handlePole P) V) := by
  intro x hx y hy hxy
  obtain ⟨h1, h2, h3⟩ : Ψ (handlePoint ε η H P x) = Ψ (handlePoint ε η H P y) ∧
      x.1.snd = y.1.snd ∧ H.plane x.2.2.1 x.2.2.2 = H.plane y.2.2.1 y.2.2.2 := by
    simpa using snocPoint_injective hxy
  have h4 := h.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1
  have h5 : (handlePoint ε η H P x).1 = (handlePoint ε η H P y).1 := by rw [h4]
  replace h5 : x.1 = y.1 := WithLp.ofLp_injective 2 (Prod.ext h5 h2)
  have h6 := h.trace_handlePoint hx
  rw [h4, h5, h.trace_handlePoint hy] at h6
  have h7 := h.isHandle.injOn (h.mem_surface hy) (h.mem_surface hx)
    (Prod.ext (mul_left_cancel₀ (by cases ε <;> simp) h6) h3.symm)
  rw [Prod.mk.injEq] at h7
  refine Prod.ext h5 (Prod.ext ?_ h7.2.symm)
  rw [← h.crossVector_handlePoint hx, ← h.crossVector_handlePoint hy, h4, h5, h7.1, h7.2]

/-- The embedding is an immersion. -/
theorem eq_zero_of_fderiv_handleMap [FiniteDimensional ℂ E₀] {m : ℕ}
    (hV : HigherBord.IsSubmanifold m V) (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x))
    (hxw : fderiv ℝ (handleMap ε η H P Ψ) x w = 0) : w = 0 := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  have hH := h.isHandle
  have hP := h.contDiff_projection
  have hM := (hH.contDiff_handlePoint (ε := ε) (N := N) hP).differentiable (by simp) x
  have hν := contDiff_handlePole (N := N) hP
  rw [hH.fderiv_handleMap hP h.contDiff_chart] at hxw
  obtain ⟨h1, h2, h3⟩ : fderiv ℝ Ψ (handlePoint ε η H P x)
      (fderiv ℝ (handlePoint ε η H P) x w) = 0 ∧ w.1.snd = 0 ∧
        fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) x.2.2 w.2.2 = 0 := by
    simpa using snocPoint_injective (hxw.trans (map_zero _).symm)
  replace h1 : fderiv ℝ (handlePoint ε η H P) x w = 0 :=
    h.immersive x hx (h1.trans (map_zero _).symm)
  -- the point below stays
  have h4 : w.1.fst = 0 := by
    have h4 : (fderiv ℝ (handlePoint ε η H P) x w).1 = w.1.fst :=
      DFunLike.congr_fun (hM.hasFDerivAt.fst.unique
        ((WithLp.fstL 2 ℝ E₀ (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp x
          (hasFDerivAt_fst (𝕜 := ℝ) (p := x)))) w
    exact h4.symm.trans (congrArg Prod.fst h1)
  have h5 : w.1 = 0 := WithLp.ofLp_injective 2 (Prod.ext h4 h2)
  obtain ⟨-, -, h6⟩ := ((isSubmanifold_crossSpace hH.toIsCross hV hν
    fun p => h.norm_handlePole).2 x hx w).1 hw
  obtain ⟨D, hD, hDw⟩ := hasFDerivAt_handleHeight hP x
  have hu := hD.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.snd
  rw [← hDw] at h6
  -- the height and the coordinates in the plane stay
  have h7 : fderiv ℝ H.entry (handleHeight P x, x.2.2.2) (D w, w.2.2.2) = 0 := by
    let F : E₀ × Matrix (Fin 2) (Fin 2) ℂ → ℂ := fun z => ((1 - P z.1) * z.2).trace
    have hF : ContDiff ℝ ∞ F :=
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp
        ((contDiff_const.sub (hP.comp contDiff_fst)).mul contDiff_snd)
    have h7 := (hF.differentiable (by simp) (handlePoint ε η H P x)).hasFDerivAt.comp x
      hM.hasFDerivAt
    have h8 := ((hH.contDiff_entry.differentiable (by simp)
      (handleHeight P x, x.2.2.2)).hasFDerivAt.comp x hu).const_mul (if ε then 1 else -1)
    have h9 := fderiv_eq_of_eqOn_of_mem_span h7.differentiableAt h8.differentiableAt
      (fun y hy => h.trace_handlePoint hy) hx hw
    rw [h7.fderiv, h8.fderiv] at h9
    have h10 : (if ε then 1 else -1 : ℂ) ≠ 0 := by cases ε <;> simp
    refine (smul_eq_zero_iff_right h10).1 (h9.symm.trans ?_)
    exact (congrArg (fderiv ℝ F (handlePoint ε η H P x)) h1).trans (map_zero _)
  have h8 := hH.immersive _ (h.mem_surface hx) (D w, w.2.2) h6 h7 h3
  rw [Prod.mk_eq_zero] at h8
  -- so the point of the sphere stays
  have h9 : w.2.1 = 0 := by
    let F : (E₀ × Matrix (Fin 2) (Fin 2) ℂ) × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z =>
      crossVector (P z.1.1) z.1.2 z.2.1 ((if ε then 1 else Complex.I) * H.block z.2)
    have hF : DifferentiableAt ℝ F (handlePoint ε η H P x, handleHeight P x, x.2.2.2) := by
      have h9 := (contDiffAt_crossVector (x := (P x.1.fst, (handlePoint ε η H P x).2,
        handleHeight P x, (if ε then 1 else Complex.I) * H.block (handleHeight P x, x.2.2.2)))
        (h.block_ne_zero hx)).comp (handlePoint ε η H P x, handleHeight P x, x.2.2.2)
        ((hP.comp contDiff_fst.fst).prodMk (contDiff_fst.snd.prodMk (contDiff_snd.fst.prodMk
          (contDiff_const.mul (hH.contDiff_block.comp contDiff_snd))))).contDiffAt
      exact h9.differentiableAt (by simp)
    have h10 := hF.hasFDerivAt.comp x (hM.hasFDerivAt.prodMk hu)
    have h11 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst
    have h12 := fderiv_eq_of_eqOn_of_mem_span h10.differentiableAt h11.differentiableAt
      (fun y hy => h.crossVector_handlePoint hy) hx hw
    rw [h10.fderiv, h11.fderiv] at h12
    refine h12.symm.trans ((congrArg (fderiv ℝ F _) (?_ :
      (fderiv ℝ (handlePoint ε η H P) x w, D w, w.2.2.2) = 0)).trans (map_zero _))
    rw [h1, h8.1, h8.2]
    rfl
  exact Prod.ext h5 (Prod.ext h9 h8.2)

/-- The embedding is proper. -/
theorem isCompact_inter_preimage [FiniteDimensional ℂ E₀] (hV : IsClosed V)
    (hb : Bornology.IsBounded (WithLp.fst '' V)) (R : ℝ) :
    IsCompact (crossSpace H.cap H.rise (handlePole P) V ∩
      handleMap ε η H P Ψ ⁻¹' closedBall 0 R) := by
  have := FiniteDimensional.proper ℂ E₀
  have hH := h.isHandle
  have hP := h.contDiff_projection
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    hH.contDiff_cap.continuous.continuousOn
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    hH.contDiff_rise.continuous.continuousOn
  have hν := (contDiff_handlePole (N := N) hP).continuous
  have h1 : IsClosed (crossSpace H.cap H.rise (handlePole P) V) := by
    refine (hV.preimage continuous_fst).inter ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) ?_))
    exact (hH.contDiff_cap.continuous.comp ((hν.comp continuous_fst).inner
      continuous_snd.fst)).add (hH.contDiff_rise.continuous.comp continuous_snd.snd.fst)
  have h2 : IsCompact ((WithLp.toLp 2 '' (closedBall (0 : E₀) R₀ ×ˢ
      closedBall (0 : EuclideanSpace ℂ (Fin N)) R)) ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
        Icc (-R) R ×ˢ Icc (-(C + C')) (C + C')) :=
    ((((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (WithLp.prod_continuous_toLp 2 _ _)).prod ((isCompact_sphere _ _).prod
        (isCompact_Icc.prod isCompact_Icc)))
  refine h2.of_isClosed_subset (h1.inter (isClosed_closedBall.preimage
    (hH.contDiff_handleMap hP h.contDiff_chart).continuous)) ?_
  rintro x ⟨hx, hxR⟩
  rw [mem_preimage, mem_closedBall_zero_iff] at hxR
  obtain ⟨h3, h4⟩ := norm_le_norm_snocPoint
    (Ψ (handlePoint ε η H P x), x.1.snd, H.plane x.2.2.1 x.2.2.2)
  have h5 := abs_le.1 ((H.abs_le_norm_plane x.2.2.1 x.2.2.2).trans (h4.trans hxR))
  have h6 := (le_abs_self _).trans (hC _ (h.mem_surface hx).1)
  have h7 := (le_abs_self _).trans (hC' _ h5)
  have h8 := (h.mem_surface hx).2
  dsimp only at h8
  refine ⟨⟨(x.1.fst, x.1.snd), ⟨hR₀ ⟨x.1, hx.1, rfl⟩, ?_⟩, rfl⟩, mem_sphere_zero_iff_norm.2 hx.2.1,
    h5, ?_, ?_⟩
  · exact mem_closedBall_zero_iff.2 (h3.trans hxR)
  · nlinarith [sq_nonneg (x.2.2.2 + 1)]
  · nlinarith [sq_nonneg (x.2.2.2 - 1)]

end IsHandleChart

end SymplecticKhovanov

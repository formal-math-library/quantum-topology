/-
Low eigenfunctions of the operator of Dirac type of the three-sphere are polynomials.
-/
import Canon.Lemmas.FurtherNotions.PoincareGrade.Density
import Canon.Lemmas.FurtherNotions.PoincareGrade.Filtration

/-!
# The operator of Dirac type on polynomials

For `D = ∑ a, σ a (X a)` on the three-sphere `(D - 1)²` is the Laplace operator plus one, so it is
`(n + 1)²` on the part of the polynomials of degree `n` that is orthogonal to those of smaller
degree.  Hence a solution of `D u = C u`, for a constant symmetric `C` at distance less than `n + 1`
from one, is a polynomial of degree less than `n`.

## Main results

* `FurtherNotions.PoincareGrade.mem_polynomials_of_dirac_eq`: the solutions.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace FurtherNotions.PoincareGrade

section Pointwise

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A linear map of the values as an operator. -/
def onValues (L : P →L[ℝ] P) : End ℝ (SphereFields P) where
  toFun u := FrameFields.mk _ (fun x => L (u x)) (L.contMDiff.comp u.contMDiff)
  map_add' u v := FrameFields.ext' <| funext fun x => map_add L (u x) (v x)
  map_smul' c u := FrameFields.ext' <| funext fun x => map_smul L c (u x)

/-- Its values. -/
theorem onValues_apply (L : P →L[ℝ] P) (u : SphereFields P) (x : RoundThree) :
    onValues L u x = L (u x) := rfl

/-- It commutes with the derivatives. -/
theorem along_onValues (a : Fin 3) (L : P →L[ℝ] P) (u : SphereFields P) :
    along a (onValues L u) = onValues L (along a u) :=
  FrameFields.ext' <| funext fun _ => Manifold.frameDeriv_clm_apply sphereModel.toFun a L
    (u.contMDiff.mdifferentiableAt (by simp))

/-- It keeps the degree. -/
theorem onValues_mem (L : P →L[ℝ] P) {n : ℕ} {u : SphereFields P} (hu : u ∈ polynomials P n) :
    onValues L u ∈ polynomials P n := by
  induction n generalizing u with
  | zero => exact (Submodule.mem_bot ℝ).2 (by rw [(Submodule.mem_bot ℝ).1 hu, map_zero])
  | succ n ih =>
    refine polynomials_succ_le (S := (polynomials P (n + 1)).comap (onValues L)) ?_
      (fun η v hv => ?_) hu
    · rintro _ ⟨p, rfl⟩
      exact constants_le n ⟨L p, rfl⟩
    · rw [Submodule.mem_comap, show onValues L (height P η v) = height P η (onValues L v) from
        FrameFields.ext' <| funext fun x => map_smul L _ _]
      exact height_mem η (ih hv)

/-- It is symmetric or skew with the linear map. -/
theorem inner_onValues {L L' : P →L[ℝ] P} (h : ∀ p q, ⟪L p, q⟫ = ⟪p, L' q⟫)
    (u v : SphereFields P) : ⟪onValues L u, v⟫ = ⟪u, onValues L' v⟫ := by
  simp only [FrameFields.inner_def, onValues_apply, h]

/-- It is bounded as the linear map is. -/
theorem norm_onValues_le {L : P →L[ℝ] P} {c : ℝ} (hc : 0 ≤ c) (h : ∀ p, ‖L p‖ ≤ c * ‖p‖)
    (u : SphereFields P) : ‖onValues L u‖ ≤ c * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq u, FrameFields.inner_def,
    FrameFields.inner_def, ← integral_const_mul]
  refine integral_mono (FrameFields.integrable_inner _ _)
    ((FrameFields.integrable_inner u u).const_mul _) fun x => ?_
  simp only [real_inner_self_eq_norm_sq, onValues_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

/-- Derivatives are skew. -/
theorem inner_along (a : Fin 3) (u v : SphereFields P) : ⟪along a u, v⟫ = -⟪u, along a v⟫ :=
  integral_inner_frameDeriv_sphereModel a u.contMDiff v.contMDiff

end Pointwise

/-- The operator of Dirac type. -/
def dirac : End ℝ (SphereFields PairSpace) := ∑ a, onValues (hessianSymbol a) ∘ₗ along a

/-- It keeps the degree. -/
theorem dirac_mem {n : ℕ} {u : SphereFields PairSpace} (hu : u ∈ polynomials PairSpace n) :
    dirac u ∈ polynomials PairSpace n := by
  rw [dirac, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun a _ => onValues_mem _ (along_mem a hu)

/-- It is symmetric. -/
theorem isSymmetric_dirac : dirac.IsSymmetric := fun u v => by
  simp only [dirac, LinearMap.sum_apply, sum_inner, inner_sum, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ⟪onValues (hessianSymbol a) (along a u), v⟫ =
      ⟪along a u, onValues (-hessianSymbol a) v⟫ := inner_onValues (fun p q => by
        rw [inner_hessianSymbol, _root_.neg_apply, inner_neg_right]) _ _
  rw [h, inner_along, along_onValues, ← inner_neg_right]
  exact congrArg _ (FrameFields.ext' (funext fun x => neg_neg _))

/-- **Its square** is the Laplace operator plus its double. -/
theorem dirac_dirac (u : SphereFields PairSpace) :
    dirac (dirac u) = laplacian PairSpace u + (2 : ℝ) • dirac u := by
  have hsq : ∀ a v, onValues (hessianSymbol a) (onValues (hessianSymbol a) v) = -v := fun a v => by
    refine FrameFields.ext' (funext fun x => ?_)
    have h := hessianSymbol_clifford a a (v x)
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h
    exact smul_right_injective PairSpace (two_ne_zero' ℝ) h
  have hsucc : ∀ a v, onValues (hessianSymbol a) (onValues (hessianSymbol (a + 1)) v) =
      onValues (hessianSymbol (a + 2)) v := fun a v =>
    FrameFields.ext' (funext fun x => hessianSymbol_succ a (v x))
  have hswap : ∀ a v, onValues (hessianSymbol (a + 1)) (onValues (hessianSymbol a) v) =
      -onValues (hessianSymbol (a + 2)) v := fun a v =>
    FrameFields.ext' (funext fun x => hessianSymbol_succ_swap a (v x))
  have hcomm : ∀ a, onValues (hessianSymbol (a + 2)) (along a (along (a + 1) u)) -
      onValues (hessianSymbol (a + 2)) (along (a + 1) (along a u)) =
        (2 : ℝ) • onValues (hessianSymbol (a + 2)) (along (a + 2) u) := fun a => by
    rw [← map_sub, ← map_smul]
    exact congrArg _ (FrameFields.ext' (funext (frameDeriv_sphereModel_comm a u.contMDiff)))
  have c0 := hcomm 0
  have c1 := hcomm 1
  have c2 := hcomm 2
  have s01 := hsucc 0 (along 0 (along 1 u))
  have s12 := hsucc 1 (along 1 (along 2 u))
  have s20 := hsucc 2 (along 2 (along 0 u))
  have s10 := hswap 0 (along 1 (along 0 u))
  have s21 := hswap 1 (along 2 (along 1 u))
  have s02 := hswap 2 (along 0 (along 2 u))
  simp only [dirac, laplacian, Fin.sum_univ_three, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, map_add, along_onValues, hsq]
  simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at c0 c1 c2 s01 s12 s20 s10 s21 s02
  linear_combination (norm := module) c0 + c1 + c2 + s01 + s12 + s20 + s10 + s21 + s02

/-- **Solutions are polynomials** of degree less than `N`, if `C` is nearer to one than `N + 1`. -/
theorem mem_polynomials_of_dirac_eq {C : PairSpace →L[ℝ] PairSpace}
    (hC : ∀ p q, ⟪C p, q⟫ = ⟪p, C q⟫) {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hcN : c < N + 1)
    (hle : ∀ p, ‖C p - p‖ ≤ c * ‖p‖) {u : SphereFields PairSpace} (hu : dirac u = onValues C u) :
    u ∈ polynomials PairSpace N := by
  refine mem_of_apply_eq_zero (T := dirac - onValues C) monotone_polynomials
    (fun v hv => eq_zero_of_forall_polynomial hv) ?_ (fun n v hv => ?_)
    (fun n hn w hw hwo hTw => ?_) (sub_eq_zero.2 hu)
  · exact isSymmetric_dirac.sub (inner_onValues hC)
  · exact Submodule.sub_mem _ (dirac_mem hv) (onValues_mem C hv)
  have hD : dirac w = onValues C w := sub_eq_zero.1 hTw
  have h1 : ‖dirac w - w‖ ≤ c * ‖w‖ := by
    rw [hD]
    exact norm_onValues_le (L := C - ContinuousLinearMap.id ℝ PairSpace) hc hle w
  have h2 : ‖dirac w - w‖ ^ 2 = ((n : ℝ) + 1) ^ 2 * ‖w‖ ^ 2 := by
    have h3 : ⟪w, laplacian PairSpace w - ((n : ℝ) * (n + 2)) • w⟫ = 0 :=
      hwo _ (laplacian_sub_smul_mem hw)
    have h4 : ⟪dirac w, dirac w⟫ = ⟪w, laplacian PairSpace w⟫ + 2 * ⟪w, dirac w⟫ := by
      rw [isSymmetric_dirac, dirac_dirac, inner_add_right, real_inner_smul_right]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, h4,
      isSymmetric_dirac, real_inner_self_eq_norm_sq]
    linear_combination h3
  have h5 : ((n : ℝ) + 1) * ‖w‖ ≤ c * ‖w‖ := by
    refine le_trans (le_of_eq ?_) h1
    rw [← Real.sqrt_sq (norm_nonneg (dirac w - w)), h2, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  by_contra hne
  nlinarith [norm_pos_iff.2 hne]

end FurtherNotions.PoincareGrade

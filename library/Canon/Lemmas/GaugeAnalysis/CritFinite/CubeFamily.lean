/-
Bounded families on a cube from their derivatives along one coordinate.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.BoundedFamily
import Canon.Lemmas.Gauge.RemovableSingularity.AxialGauge
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bounded families on a cube

A family of smooth maps on a cube about the origin is bounded of order `k` as soon as the
derivatives along one coordinate and the restrictions to the plane where that coordinate vanishes
are.  This is what turns bounds on the curvature into bounds on a form in an axial gauge.

## Main definitions

* `GaugeAnalysis.cube`, `GaugeAnalysis.coordProj`.

## Main results

* `GaugeAnalysis.IsBoundedFamily.of_fderiv_coord`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- The open cube of half-width `r` about the origin. -/
def cube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ μ, |x μ| < r}

/-- The projection along the coordinate `μ` to the plane where it vanishes. -/
def coordProj (μ : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single μ 1)

/-- The coordinates of a projected point. -/
theorem coordProj_apply (μ ν : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordProj μ x ν = if ν = μ then 0 else x ν := by
  rcases eq_or_ne ν μ with rfl | h <;> simp [coordProj, *]

/-- A projected basis vector. -/
theorem coordProj_single (μ ν : Fin n) :
    coordProj μ (EuclideanSpace.single ν (1 : ℝ)) =
      if ν = μ then 0 else EuclideanSpace.single ν 1 := by
  ext i
  rw [coordProj_apply]
  rcases eq_or_ne ν μ with rfl | h <;> rcases eq_or_ne i ν with rfl | h' <;> simp [*]

/-- The open cube is open. -/
theorem isOpen_cube (r : ℝ) : IsOpen (cube n r) := by
  rw [cube, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun μ =>
    isOpen_lt (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.abs
      continuous_const

/-- The cube is convex. -/
theorem convex_cube (r : ℝ) : Convex ℝ (cube n r) := by
  intro x hx y hy a b ha hb hab μ
  have hmem := convex_Ioo (-r) r (abs_lt.1 (hx μ)) (abs_lt.1 (hy μ)) ha hb hab
  exact abs_lt.2 (by simpa using hmem)

/-- The cube about the origin of positive half-width contains the origin. -/
theorem zero_mem_cube {r : ℝ} (hr : 0 < r) : (0 : EuclideanSpace ℝ (Fin n)) ∈ cube n r :=
  fun μ => by simpa using hr

/-- The projections preserve the cube. -/
theorem coordProj_mem_cube {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cube n r)
    (μ : Fin n) : coordProj μ x ∈ cube n r := fun ν => by
  rw [coordProj_apply]
  rcases eq_or_ne ν μ with rfl | h
  · simpa using (abs_nonneg _).trans_lt (hx ν)
  · simpa [h] using hx ν

/-- The cube lies in a ball. -/
theorem norm_le_of_mem_cube {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cube n r) :
    ‖x‖ ≤ |r| * n := by
  have h : x = ∑ μ, x μ • EuclideanSpace.single μ (1 : ℝ) := by ext i; simp [Pi.single_apply]
  rw [h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => show _ ≤ |r| from ?_).trans_eq
    (by simp [mul_comm]))
  rw [norm_smul, PiLp.norm_single]
  simpa using (hx μ).le.trans (le_abs_self r)

variable {ι : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ} {k : ℕ}

/-- **From the derivatives along one coordinate.**  A family on the cube whose derivatives along
the coordinate `μ` and whose compositions with the projection along it are bounded of order `k`
is bounded of order `k`. -/
theorem IsBoundedFamily.of_fderiv_coord (μ : Fin n) :
    ∀ {k : ℕ} {g : ι → EuclideanSpace ℝ (Fin n) → V},
      (∀ a, ContDiffOn ℝ ∞ (g a) (cube n r)) →
      IsBoundedFamily k (fun a x => _root_.fderiv ℝ (g a) x (EuclideanSpace.single μ 1))
        (cube n r) →
      IsBoundedFamily k (fun a x => g a (coordProj μ x)) (cube n r) →
      IsBoundedFamily k g (cube n r) := by
  intro k
  induction k with
  | zero =>
    intro g hg hd hp
    obtain ⟨C, hC0, hC⟩ := hd.exists_norm_le
    obtain ⟨D, -, hD⟩ := hp.exists_norm_le
    refine .of_norm_le (isOpen_cube r) hg (C := D + C * |r|) fun a x hx => ?_
    set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single μ 1 with he
    set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ => coordProj μ x + τ • e with hγdef
    have hγx : γ (x μ) = x := by simp [hγdef, coordProj, he]
    have hmem : ∀ τ ∈ uIcc 0 (x μ), γ τ ∈ cube n r := fun τ hτ ν => by
      rcases eq_or_ne ν μ with rfl | h
      · have : |τ| ≤ |x ν| := by simpa using abs_sub_left_of_mem_uIcc hτ
        simpa [hγdef, he, coordProj_apply] using this.trans_lt (hx ν)
      · simpa [hγdef, he, coordProj_apply, h] using hx ν
    have hder : ∀ τ ∈ uIcc 0 (x μ), HasDerivWithinAt (fun τ => g a (γ τ))
        (_root_.fderiv ℝ (g a) (γ τ) e) (uIcc 0 (x μ)) τ := fun τ hτ => by
      have hγ : HasDerivAt γ e τ := by
        simpa [hγdef] using ((hasDerivAt_id τ).smul_const e).const_add (coordProj μ x)
      exact ((((hg a).differentiableOn (by simp)).differentiableAt
        ((isOpen_cube r).mem_nhds (hmem τ hτ))).hasFDerivAt.comp_hasDerivAt τ hγ).hasDerivWithinAt
    have h := (convex_uIcc 0 (x μ)).norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun τ hτ => hC a _ (hmem τ hτ)) left_mem_uIcc right_mem_uIcc
    rw [hγx, show γ 0 = coordProj μ x by simp [hγdef]] at h
    refine (norm_le_insert' _ (g a (coordProj μ x))).trans (add_le_add (hD a x hx) (h.trans ?_))
    simpa using mul_le_mul_of_nonneg_left ((hx μ).le.trans (le_abs_self r)) hC0
  | succ k ih =>
    intro g hg hd hp
    have hk := ih hg (hd.of_le k.le_succ) (hp.of_le k.le_succ)
    obtain ⟨C, -, hC⟩ := hk.exists_norm_le
    refine .of_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (isOpen_cube r) hg hC
      fun ν => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rcases eq_or_ne ν μ with rfl | hν
    · exact hd.of_le k.le_succ
    · refine ih (fun a => ((hg a).fderiv_of_isOpen (isOpen_cube r) le_rfl).clm_apply
        contDiffOn_const) ((hd.fderiv_apply (EuclideanSpace.single ν 1)).congr fun a x hx => ?_)
        ((hp.fderiv_apply (EuclideanSpace.single ν 1)).congr fun a x hx => ?_)
      · have hdd : DifferentiableAt ℝ (_root_.fderiv ℝ (g a)) x :=
          (((hg a).fderiv_of_isOpen (isOpen_cube r) (m := ∞) le_rfl).differentiableOn
            (by simp)).differentiableAt ((isOpen_cube r).mem_nhds hx)
        have hs := ((hg a).contDiffAt ((isOpen_cube r).mem_nhds hx)).isSymmSndFDerivAt
          (by simp; exact WithTop.coe_le_coe.2 le_top)
        simp [fderiv_clm_apply hdd (differentiableAt_const _),
          hs.eq (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1)]
      · beta_reduce
        have hd' : DifferentiableAt ℝ (g a) (coordProj μ x) :=
          ((hg a).differentiableOn (by simp)).differentiableAt
            ((isOpen_cube r).mem_nhds (coordProj_mem_cube hx μ))
        rw [show (fun y => g a (coordProj μ y)) = g a ∘ coordProj μ from rfl,
          fderiv_comp x hd' (coordProj μ).differentiableAt, (coordProj μ).fderiv]
        simp [coordProj_single, hν]

end GaugeAnalysis

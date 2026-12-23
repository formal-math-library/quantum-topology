/-
Covariant derivatives of families of sections over the coordinate space of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Curvature
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation

/-!
# Covariant derivatives of families of sections

Let `U y i` be the operators of a connection on the sections of a line bundle over the moduli space,
for the points `y` of the coordinate space of Teichmüller space.  The curvature of the connection is
the commutator of the covariant derivatives of families of sections.

## Main definitions and results

* `FurtherTheory.Faithful.IsSectionFamily`: smooth families of sections;
* `FurtherTheory.Faithful.familyCov`: the covariant derivative of a family;
* `FurtherTheory.Faithful.familyCov_familyCov_sub`: the curvature.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivatives of a smooth function along two vectors commute. -/
theorem deriv_deriv_comm {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {f : T → ℂ}
    (hf : ContDiff ℝ ∞ f) (u v y : T) :
    deriv (fun τ : ℝ => deriv (fun τ' : ℝ => f (y + τ • u + τ' • v)) 0) 0 =
      deriv (fun τ : ℝ => deriv (fun τ' : ℝ => f (y + τ • v + τ' • u)) 0) 0 := by
  have h1 : ∀ v y, deriv (fun τ : ℝ => f (y + τ • v)) 0 = fderiv ℝ f y v := fun v y =>
    (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
  have h2 : ∀ u v, deriv (fun τ : ℝ => fderiv ℝ f (y + τ • u) v) 0 = fderiv ℝ (fderiv ℝ f) y u v :=
    fun u v => by
      have h3 := ((hd.clm_apply (contDiff_const (c := v))).differentiable (by simp)
        y).lineDeriv_eq_fderiv (v := u)
      refine h3.trans ?_
      rw [fderiv_clm_apply (hd.differentiable (by simp) y) (differentiableAt_const v)]
      simp
  simp only [h1, h2]
  exact ((hf.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt
    (by simp)).eq u v

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {k : ℕ+}

variable (Q k) in
/-- A smooth family of smooth sections over the coordinate space. -/
structure IsSectionFamily (S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
    fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q => S q.1 q.2
  mem : ∀ y, S y ∈ Q.smoothSections k

/-- The covariant derivative of a family of sections in the direction of a coordinate. -/
def familyCov (U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) (i : Fin N)
    (S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ) (y : EuclideanSpace ℝ (Fin N))
    (p : IrrTotal Q) : ℂ :=
  deriv (fun τ : ℝ => S (y + τ • EuclideanSpace.single i 1) p) 0 - U y i (S y) p

namespace IsSectionFamily

variable {S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ} (hS : IsSectionFamily Q k S)
include hS

/-- A family along a line. -/
theorem line (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => S (y + q.1 • EuclideanSpace.single i 1) q.2 := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      fun q : ℝ × IrrTotal Q => y + q.1 • EuclideanSpace.single i (1 : ℝ) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.comp contMDiff_fst
  exact hS.contMDiff.comp (h1.prodMk contMDiff_snd)

/-- The derivative of a family in the direction of a coordinate. -/
theorem deriv (i : Fin N) : IsSectionFamily Q k fun y p =>
    deriv (fun τ : ℝ => S (y + τ • EuclideanSpace.single i 1) p) 0 where
  contMDiff := contMDiff_lineDeriv_family hS.contMDiff (EuclideanSpace.single i 1)
  mem y := deriv_mem_smoothSections (fun _ => hS.mem _) (hS.line y i) 0

end IsSectionFamily

variable {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
  (hU : IsCoordinateFamily Q C k U)
  (hUs : ∀ i S, IsSectionFamily Q k S → ContMDiff
    (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q => U q.1 i (S q.1) q.2)
  {S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ} (hS : IsSectionFamily Q k S)

include hU hUs hS

/-- The covariant derivative of a smooth family of sections is one. -/
theorem IsSectionFamily.familyCov (i : Fin N) : IsSectionFamily Q k (familyCov U i S) where
  contMDiff := (hS.deriv i).contMDiff.sub (hUs i S hS)
  mem y := (Q.smoothSections k).sub_mem ((hS.deriv i).mem y)
    (hU.mem_smoothSections y i _ (hS.mem y))

omit hUs in
/-- The derivative of the operators applied to a family of sections. -/
theorem deriv_apply_family (i j : Fin N) (y : EuclideanSpace ℝ (Fin N)) (p : IrrTotal Q) :
    HasDerivAt (fun τ : ℝ => U (y + τ • EuclideanSpace.single i 1) j
        (S (y + τ • EuclideanSpace.single i 1)) p)
      (deriv (fun τ : ℝ => U (y + τ • EuclideanSpace.single i 1) j (S y) p) 0 +
        U y j (fun q => deriv (fun τ : ℝ => S (y + τ • EuclideanSpace.single i 1) q) 0) p) 0 := by
  have hy : HasDerivAt (fun τ : ℝ => y + τ • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
  have h := hU.hasDerivAt_comp hy j (s := fun τ => S (y + τ • EuclideanSpace.single i 1))
    (fun _ => hS.mem _) (hS.line y i) p
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

omit hUs in
/-- **The curvature is the commutator of the covariant derivatives.** -/
theorem familyCov_familyCov_sub (i j : Fin N) (y : EuclideanSpace ℝ (Fin N)) (p : IrrTotal Q) :
    familyCov U i (familyCov U j S) y p - familyCov U j (familyCov U i S) y p =
      coordCurvature U y i j (S y) p := by
  have hf : ContDiff ℝ ∞ fun y => S y p :=
    contMDiff_iff_contDiff.1 (hS.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have h1 : ∀ i j, familyCov U i (familyCov U j S) y p =
      deriv (fun τ : ℝ => deriv (fun τ' : ℝ => S (y + τ • EuclideanSpace.single i 1 +
        τ' • EuclideanSpace.single j 1) p) 0) 0 -
      (deriv (fun τ : ℝ => U (y + τ • EuclideanSpace.single i 1) j (S y) p) 0 +
        U y j (fun q => deriv (fun τ : ℝ => S (y + τ • EuclideanSpace.single i 1) q) 0) p) -
      (U y i (fun q => deriv (fun τ : ℝ => S (y + τ • EuclideanSpace.single j 1) q) 0) p -
        U y i (U y j (S y)) p) := fun i j => by
    have hd : DifferentiableAt ℝ (fun τ : ℝ => deriv (fun τ' : ℝ =>
        S (y + τ • EuclideanSpace.single i 1 + τ' • EuclideanSpace.single j 1) p) 0) 0 :=
      (contDiff_family (s := fun τ p => deriv (fun τ' : ℝ =>
        S (y + τ • EuclideanSpace.single i 1 + τ' • EuclideanSpace.single j 1) p) 0)
          ((hS.deriv j).line y i) p).differentiable (by simp) 0
    have h3 := (hd.hasDerivAt.sub (deriv_apply_family hU hS i j y p)).deriv
    have h4 : U y i (familyCov U j S y) p =
        U y i (fun q => deriv (fun τ : ℝ => S (y + τ • EuclideanSpace.single j 1) q) 0) p -
          U y i (U y j (S y)) p := by
      have h5 := hU.mem_smoothSections y j _ (hS.mem y)
      have h6 := hU.map_add y i _ ((hS.deriv j).mem y) _ ((Q.smoothSections k).smul_mem (-1) h5)
      rw [hU.map_smul y i _ _ h5, neg_one_smul, neg_one_smul, ← sub_eq_add_neg,
        ← sub_eq_add_neg] at h6
      exact congrFun h6 p
    exact congrArg₂ (· - ·) h3 h4
  rw [h1 i j, h1 j i, deriv_deriv_comm hf, coordCurvature]
  ring

end FurtherTheory.Faithful

end

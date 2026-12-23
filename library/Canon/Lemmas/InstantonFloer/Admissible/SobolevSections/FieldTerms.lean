/-
Operators of order zero which belong to a unit vector field on a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairSymbol
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.OrderZero
import Canon.Lemmas.InstantonFloer.Webs.SliceMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.RestrictedPairs

/-!
# Terms of order zero of a unit vector field

A field of length one on a 3-dimensional bifold gives a complex structure of the pairs of a section
and a 1-form.  It is an operator of order zero over the cylinder, and so is the matrix by which
`∂̄_B + ∂̄_B*` differs from the complex linear part of the linearised operator.

## Main results

* `InstantonFloer.Admissible.isOrderZero_of_entries`: smooth matrices.
* `InstantonFloer.Admissible.isOrderZero_fieldI`: the complex structure.
* `InstantonFloer.Admissible.isOrderZero_sliceTerm`: the difference of the two operators.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb InstantonWeb.Dolbeault
open GaugeAnalysis (freePart freePart_mem pairForms)
open FurtherProofs.InstantonKnot.Official (isLinearMap_restrictPair restrictPair_eq_indicator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {g : BifoldMetric A} {ξ : A.Index → Coord 3 → Coord 3}
  {Z : (ℝ → FramePair A) → ℝ → FramePair A}

/-- **Smooth matrices** have order zero. -/
theorem isOrderZero_of_entries {T : A.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hT : ∀ i ρ σ, ContDiffOn ℝ ∞ (fun x => T i x ρ σ) (A.domain i))
    (hZ : ∀ φ ∈ testSections P, ∀ t, Z φ t ∈ pairForms P)
    (h : ∀ φ ∈ testSections P, ∀ t i, ∀ x ∈ A.domain i, ∀ ρ,
      entries (Z φ t) i x ρ = ∑ σ, T i x ρ σ • entries (φ t) i x σ) : IsOrderZero P Z := by
  let l (i : A.Index) (x : Coord 3) (ρ : Fin 4) : End3 × (Fin 3 → End3) →ₗ[ℝ] End3 :=
    ∑ σ, T i x ρ σ • (Fin.cons (LinearMap.fst ℝ _ _) fun k =>
      LinearMap.proj k ∘ₗ LinearMap.snd ℝ _ _ : Fin 4 → End3 × (Fin 3 → End3) →ₗ[ℝ] End3) σ
  refine isOrderZero_of_valueAt_eq (b := fun i p => LinearMap.toContinuousLinearMap
    ((l i p.2 0).prod (LinearMap.pi fun k => l i p.2 k.succ))) (fun i => ?_) hZ
      fun φ hφ i p hp => ?_
  · refine contDiffOn_clm_apply.2 fun v => ?_
    have h1 (ρ) : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => l i p.2 ρ v) (univ ×ˢ A.domain i) := by
      simp only [l, LinearMap.sum_apply, LinearMap.smul_apply]
      exact ContDiffOn.sum fun σ _ => ((hT i ρ σ).comp contDiffOn_snd fun p hp => hp.2).smul
        contDiffOn_const
    exact (h1 0).prodMk (contDiffOn_pi.2 fun k => h1 k.succ)
  · have h1 (ρ) : l i p.2 ρ (valueAt φ i p) = entries (Z φ p.1) i p.2 ρ := by
      rw [h φ hφ p.1 i p.2 hp]
      simp only [l, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun σ _ => congrArg _ (Fin.cases rfl (fun _ => rfl) σ)
    exact Prod.ext (h1 0).symm (funext fun k => (h1 k.succ).symm)

section Field

variable (hξ : ∀ i, ContDiffOn ℝ ∞ (ξ i) (A.domain i))
  (hJ : ∀ u ∈ pairForms P, fieldI g ξ u ∈ pairForms P)

include hJ

include hξ in
/-- **The complex structure of a field** has order zero. -/
theorem isOrderZero_fieldI : IsOrderZero P fun u t => fieldI g ξ (u t) :=
  isOrderZero_of_entries (T := fun i x => -(fieldStructure (g.gram i x) (ξ i x))ᵀ)
    (fun i ρ σ => (contDiffOn_fieldStructure (hξ i) σ ρ).neg) (fun _ hφ t => hJ _ (hφ.1 t))
      fun φ _ t _ x _ ρ => entries_fieldI (φ t) x ρ

/-- The map `halfNormal` keeps the pairs of forms. -/
private theorem halfNormal_mem {u : FramePair A} (hu : u ∈ pairForms P) :
    halfNormal g ξ u ∈ pairForms P := by
  have hp {v : FramePair A} (hv : v ∈ pairForms P) : ((v.1, 0) : FramePair A) ∈ pairForms P :=
    ⟨hv.1, (pairForms P).zero_mem.2⟩
  have h : halfNormal g ξ u =
      (2 : ℝ)⁻¹ • (u + (u.1, 0) + fieldI g ξ ((fieldI g ξ u).1, 0)) := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun k => ?_)
    · have h1 : (fieldI g ξ ((fieldI g ξ u).1, 0)).1 i x = 0 := by simp [fieldI]
      simp only [Prod.smul_fst, Prod.fst_add, Pi.smul_apply, Pi.add_apply, h1, halfNormal]
      module
    · have h1 : (fieldI g ξ ((fieldI g ξ u).1, 0)).2 i x k =
          -((g.gram i x).mulVec (ξ i x) k • ∑ ν, ξ i x ν • u.2 i x ν) := by
        rw [fieldI_snd]
        simp [crossForm, fieldI]
      rw [halfNormal_snd]
      simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, h1]
      simp [sub_eq_add_neg]
  rw [h]
  exact (pairForms P).smul_mem _
    ((pairForms P).add_mem ((pairForms P).add_mem hu (hp hu)) (hJ _ (hp (hJ _ hu))))

variable (ho : A.IsOriented) {B : FrameOneForm A} (hB : P.IsConnection B)
  (hf : ∀ i, ∀ x ∈ A.domain i, ∑ μ, ∑ ν, g.gram i x μ ν * ξ i x μ * ξ i x ν = 1)

include hξ ho hB hf

/-- The matrix term of the operator of a slice keeps the pairs of forms. -/
private theorem restrictPair_sliceTerm_mem {u : FramePair A} (hu : u ∈ pairForms P) :
    restrictPair (sliceTerm g ξ u) ∈ pairForms P := by
  have h1 (v : FramePair A) : restrictPair (fieldI g ξ v) = fieldI g ξ (restrictPair v) := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp [restrictPair, fieldI, starTwo, hx]
  have h2 (v : FramePair A) :
      restrictPair (halfNormal g ξ v) = halfNormal g ξ (restrictPair v) := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp [restrictPair, halfNormal, hx]
  have h3 (v : FramePair A) : restrictPair (hessian g B v) = freePart g B v :=
    restrictPair_eq_indicator _
  have h4 : restrictPair (sliceTerm g ξ u) = restrictPair (sliceOperator g ξ B u - (2 : ℝ)⁻¹ •
      (hessian g B u - fieldI g ξ (hessian g B (fieldI g ξ u)))) := by
    have h {i x} (hx : x ∈ A.domain i) := by
      have hn := (A.isOpen_domain i).mem_nhds hx
      exact sliceOperator_eq hx (((hξ i).contDiffAt hn).differentiableAt (by simp)) (hf i x hx)
        (((hu.1.1 i).contDiffAt hn).differentiableAt (by simp))
        (fun μ => ((hu.2.1 i μ).contDiffAt hn).differentiableAt (by simp)) B
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp only [restrictPair, hx, if_true, if_false]
    · exact eq_sub_of_add_eq' (h hx).1.symm
    · exact congrFun (eq_sub_of_add_eq' (h hx).2.symm) μ
  have h5 := isLinearMap_restrictPair (A := A)
  have hm {v : FramePair A} (hv : v ∈ pairForms P) := freePart_mem g ho hB hv
  rw [h4, sliceOperator, h5.map_sub, h5.map_sub, h5.map_smul, h5.map_sub, h1, h1, h2, h2, h3, h3]
  have h6 := hm (hJ u hu)
  exact (pairForms P).sub_mem ((pairForms P).sub_mem (halfNormal_mem hJ (hm hu))
    (hJ _ (halfNormal_mem hJ h6))) ((pairForms P).smul_mem _ ((pairForms P).sub_mem (hm hu)
      (hJ _ h6)))

/-- **The matrix term of the operator of a slice** has order zero. -/
theorem isOrderZero_sliceTerm : IsOrderZero P fun u t => restrictPair (sliceTerm g ξ (u t)) :=
  isOrderZero_of_entries (fun i => contDiffOn_sliceMatrix (hξ i))
    (fun _ hφ t => restrictPair_sliceTerm_mem hξ hJ ho hB hf (hφ.1 t)) fun _ _ _ _ _ hx ρ => by
      refine Fin.cases ?_ (fun k => ?_) ρ
      · exact if_pos hx
      · exact if_pos hx

end Field

end InstantonFloer.Admissible

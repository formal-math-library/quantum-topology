/-
The values of the regular differentials at given points.
-/
import Canon.Lemmas.GromovWitten.Hodge.Dimension

/-!
# Duality

On a surface glued along pairs of points, the values of the regular differentials at points `p j`
are the vectors orthogonal to the residues of the functions with simple poles there.

## Main results

* `RiemannSurface.exists_regularValues_eq_iff`: the duality.
-/

open Filter Set Topology Metric StableMappingClass.Moduli Module
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι κ : Type*}
  {node : κ → X × X} {p : ι → X}

/-- The values of a holomorphic differential do not change off the points over the nodes. -/
theorem regularValues_toRegularOneForms [CompactSpace X] [Finite κ]
    (hp : ∀ j, p j ∉ branches node) (θ : holomorphicOneForms X) :
    regularValues node p (toRegularOneForms node θ) = formValues p θ := funext fun j => by
  have h : chartAt ℂ (p j) (p j) ∈ (chartAt ℂ (p j)).symm ⁻¹' (branches node)ᶜ := by
    rw [mem_preimage, (chartAt ℂ (p j)).left_inv (mem_chart_source ℂ (p j))]
    exact hp j
  exact indicator_of_mem h _

variable [CompactSpace X] [Fintype ι]

/-- A vector orthogonal to all residues of functions with simple poles at the points consists of the
values of a holomorphic differential. -/
theorem exists_formValues_eq (hp : Function.Injective p) {v : ι → ℂ}
    (hv : ∀ F : polarFunctions (κ := Empty) Empty.elim p,
      ∑ j, residueMap Empty.elim p F j * v j = 0) : ∃ θ, formValues p θ = v := by
  classical
  by_contra hno
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range (formValues p)) (x := v) (fun ⟨θ, hθ⟩ => hno ⟨θ, hθ⟩) inferInstance
  have hsum : ∀ w : ι → ℂ, f w = ∑ j, f (Pi.single j 1) * w j := fun w => by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [mul_comm]
  obtain ⟨F, hF⟩ := (exists_residue_eq_iff hp fun j => f (Pi.single j 1)).2 fun θ => by
    rw [← hsum]
    have h1 : f (formValues p θ) ∈ (LinearMap.range (formValues p)).map f :=
      Submodule.mem_map_of_mem ⟨θ, rfl⟩
    rwa [hf] at h1
  refine hfv ?_
  rw [hsum, ← hv F, hF]

variable [Fintype κ]

/-- **Duality.**  The values of the regular differentials at the points are the vectors orthogonal
to the residues of the functions with simple poles there on the glued surface. -/
theorem exists_regularValues_eq_iff
    (hinj : Function.Injective (Sum.elim p fun s : κ × Bool =>
      if s.2 then (node s.1).2 else (node s.1).1)) (v : ι → ℂ) :
    (∃ θ, regularValues node p θ = v) ↔
      ∀ F : polarFunctions node p, ∑ j, residueMap node p F j * v j = 0 := by
  classical
  refine ⟨fun ⟨θ, hθ⟩ F => hθ ▸ sum_residueMap_mul_regularValues_eq_zero hinj F θ, fun hv => ?_⟩
  have hp : Function.Injective p := fun i j h => Sum.inl_injective (hinj (a₁ := .inl i)
    (a₂ := .inl j) h)
  have hb : Function.Injective fun s : κ × Bool => if s.2 then (node s.1).2 else (node s.1).1 :=
    fun s t h => Sum.inr_injective (hinj (a₁ := .inr s) (a₂ := .inr t) h)
  have hpb : ∀ j, p j ∉ branches node := by
    rintro j (⟨k, hk⟩ | ⟨k, hk⟩)
    · simpa using hinj (a₁ := .inl j) (a₂ := .inr (k, false)) (by simpa using hk.symm)
    · simpa using hinj (a₁ := .inl j) (a₂ := .inr (k, true)) (by simpa using hk.symm)
  -- the functional given by the vector comes from the differences at the nodes
  let L : polarFunctions (κ := Empty) Empty.elim p →ₗ[ℂ] ℂ :=
    (∑ j, v j • LinearMap.proj j).comp (residueMap Empty.elim p)
  have hL : ∀ F, L F = ∑ j, residueMap Empty.elim p F j * v j := fun F => by
    simp [L, mul_comm]
  obtain ⟨M, hM⟩ : ∃ M : (κ → ℂ) →ₗ[ℂ] ℂ, M.comp (nodeDifferences node p) = L := by
    have h1 : L ∈ (LinearMap.ker (nodeDifferences node p)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro F hF
      rw [hL]
      exact hv ⟨F, by rw [ker_nodeDifferences] at hF; exact hF⟩
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
    exact h1
  set r : κ → ℂ := fun k => -M (Pi.single k 1)
  have hLr : ∀ F : polarFunctions (κ := Empty) Empty.elim p,
      ∑ j, residueMap Empty.elim p F j * v j +
        ∑ k, r k * ((F : X → ℂ) (node k).1 - (F : X → ℂ) (node k).2) = 0 := fun F => by
    rw [← hL, ← hM, LinearMap.comp_apply]
    conv_lhs => rw [pi_eq_sum_univ' (nodeDifferences node p F)]
    simp [r, nodeDifferences, mul_comm]
  have hcomp : ∀ K : ConnectedComponents X, ∑ k with ConnectedComponents.mk (node k).1 = K, r k =
      ∑ k with ConnectedComponents.mk (node k).2 = K, r k := fun K => by
    let c : ConnectedComponents X → ℂ := fun L => if L = K then 1 else 0
    have h0 : residueMap Empty.elim p (componentFunctions p c) = 0 :=
      range_componentFunctions.le ⟨c, rfl⟩
    have hc : ∀ y ∈ branches node, (componentFunctions p c : X → ℂ) y =
        if ConnectedComponents.mk y = K then 1 else 0 := fun y hy =>
      indicator_of_mem (s := (range p)ᶜ) (fun ⟨j, hj⟩ => hpb j (hj ▸ hy)) fun y : X => c y
    have h1 := hLr (componentFunctions p c)
    simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, mul_sub,
      Finset.sum_sub_distrib] at h1
    rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero]
    refine Eq.trans (congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)) h1
    · rw [hc _ (Or.inl ⟨k, rfl⟩), mul_ite, mul_one, mul_zero]
    · rw [hc _ (Or.inr ⟨k, rfl⟩), mul_ite, mul_one, mul_zero]
  obtain ⟨η, hη⟩ := exists_regularOneForm_of_residue hb hcomp
  obtain ⟨θ, hθ⟩ := exists_formValues_eq hp (v := v - regularValues node p η) fun F => by
    have h1 := sum_residueMap_mul_regularValues_add hinj F η
    rw [hη] at h1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination hLr F - h1
  exact ⟨η + toRegularOneForms node θ, by
    rw [map_add, regularValues_toRegularOneForms hpb, hθ, add_sub_cancel]⟩

end RiemannSurface

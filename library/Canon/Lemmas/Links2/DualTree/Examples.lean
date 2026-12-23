/-
Bicollars of a point in the line and in the circle.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Covering.AddCircle

/-!
# Points of the line and of the circle

* `Published2.DualTree.linePoint`: a bicollar of the origin in the line.
* `Published2.DualTree.circlePoint`: a bicollar of the point zero in the circle `ℝ / ℤ`.
* `Published2.DualTree.mk_eq_mk`: the components of the preimage in the line of the complement of
  this point.
-/

open Set Topology

namespace Published2.DualTree

/-- A bicollar of the origin in the line. -/
def linePoint :
    ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(({0} : Set ℝ), ℝ)) where
  toFun := ⟨Prod.snd, continuous_snd⟩
  isOpenEmbedding := (Homeomorph.uniqueProd ({0} : Set ℝ) ℝ).isOpenEmbedding
  zero x := x.2.symm

/-- The inverse tangent, scaled so that it takes the line to an arc of the circle `ℝ / ℤ`. -/
theorem isOpenEmbedding_arctan :
    IsOpenEmbedding fun t : ℝ => ((Real.arctan t / Real.pi : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : IsOpenEmbedding fun t : ℝ => Real.arctan t / Real.pi :=
    (Homeomorph.mulRight₀ Real.pi⁻¹ (inv_ne_zero Real.pi_ne_zero)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  have h2 : ∀ t, Real.arctan t / Real.pi ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := fun t => by
    rw [mem_Ico, le_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan t]
    · linarith [Real.arctan_lt_pi_div_two t]
  exact IsLocalHomeomorph.isOpenEmbedding_of_injective
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.comp h1.isLocalHomeomorph)
    fun a b hab => h1.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (h2 a) (h2 b)).1 hab)

/-- A bicollar of a point of the circle `ℝ / ℤ`. -/
noncomputable def circlePoint : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ :
    C(({0} : Set (AddCircle (1 : ℝ))), AddCircle (1 : ℝ))) where
  toFun := ⟨fun q => (Real.arctan q.2 / Real.pi : ℝ),
    isOpenEmbedding_arctan.continuous.comp continuous_snd⟩
  isOpenEmbedding := isOpenEmbedding_arctan.comp
    (Homeomorph.uniqueProd ({0} : Set (AddCircle (1 : ℝ))) ℝ).isOpenEmbedding
  zero x := by
    change ((Real.arctan 0 / Real.pi : ℝ) : AddCircle (1 : ℝ)) = x
    rw [Real.arctan_zero, zero_div, AddCircle.coe_zero]
    exact x.2.symm

/-- The numbers between two consecutive integers do not lie over the point zero of the circle. -/
theorem mem_compl_of_mem_Ioo (n : ℤ) {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) :
    x ∈ ((↑) ⁻¹' ({0} : Set (AddCircle (1 : ℝ))))ᶜ := by
  intro h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  rw [zsmul_one] at hm
  rw [← hm] at hx
  have h1 : n < m := by exact_mod_cast hx.1
  have h2 : m < n + 1 := by exact_mod_cast hx.2
  omega

/-- The numbers between two consecutive integers lie in one component of the complement. -/
theorem mk_eq_mk (n : ℤ) {x y : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) (hy : y ∈ Ioo (n : ℝ) (n + 1)) :
    ConnectedComponents.mk
      (⟨x, mem_compl_of_mem_Ioo n hx⟩ : (((↑) ⁻¹' ({0} : Set (AddCircle (1 : ℝ))))ᶜ : Set ℝ)) =
    .mk ⟨y, mem_compl_of_mem_Ioo n hy⟩ := by
  have : PreconnectedSpace (Ioo (n : ℝ) (n + 1)) := Subtype.preconnectedSpace isPreconnected_Ioo
  have h : Continuous fun z : Ioo (n : ℝ) (n + 1) => (⟨z, mem_compl_of_mem_Ioo n z.2⟩ :
      (((↑) ⁻¹' ({0} : Set (AddCircle (1 : ℝ))))ᶜ : Set ℝ)) := by fun_prop
  exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range h).subset_connectedComponent
    ⟨⟨y, hy⟩, rfl⟩ ⟨⟨x, hx⟩, rfl⟩)

end Published2.DualTree

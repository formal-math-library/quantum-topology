/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsParity
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.MarkedSurface.GeneralPosition.Fan
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Legs

/-!
# Triangles in the lower half of the pair of pants

Three arcs in the lower half of the standard pair of pants which join the lowest points of the
circles pairwise are carried onto any other three such arcs by an isotopy of the lower half.

## Main definition

* `FurtherNotions.LegoGraph.IsTriangle`: the triangles.

## Main results

* `FurtherNotions.LegoGraph.isotopicThrough_of_forall_notMem`: Alexander's isotopy.
* `FurtherNotions.LegoGraph.exists_homeomorph_triangle`: any two triangles correspond.
-/

open Set Metric Jordan Surface Surface.Planar BordismPresentation
open BordismPresentation.SeamOrientation (corner)

noncomputable section

namespace FurtherNotions.LegoGraph

/-- A homeomorphism of the plane which moves only points of the open lower half is isotopic to the
identity through homeomorphisms which fix everything off the open pair of pants. -/
theorem isotopicThrough_of_forall_notMem {k : ℂ ≃ₜ ℂ} (hk : ∀ z ∉ lowerPants, k z = z) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ) k 1 := by
  obtain ⟨J, hJ, hin, -⟩ := exists_isJordanCurve_lowerPants
  obtain ⟨Ψ, hc, h0, h1, hfix⟩ := exists_isotopy_of_forall_notMem_inside hJ k (hin ▸ hk)
  have hmem : ∀ t, Ψ t ∈ Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ := fun t z hz =>
    hfix t z fun h => hz (hin ▸ h : z ∈ lowerPants).1
  exact (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hc⟩, fun z => by simp [h0], fun z => by simp [h1],
    fun t => ⟨Ψ t, hmem t, fun _ => rfl⟩⟩).symm

/-- Three arcs form a *triangle*: `A i` joins the lowest points other than `corner i`, runs in the
open lower half but for its ends, and two of the arcs meet in their common end only. -/
structure IsTriangle (A : Fin 3 → Set ℂ) : Prop where
  isArc {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    IsArc (A i) (corner j) (corner k)
  subset {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    A i ⊆ lowerPants ∪ {corner j, corner k}
  inter_eq {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : A i ∩ A j = {corner k}

/-- Two crosscuts of a Jordan curve with the same ends correspond. -/
theorem exists_homeomorph_crosscut {J L L' : Set ℂ} {p q : ℂ} (hJ : IsJordanCurve J) (hp : p ∈ J)
    (hq : q ∈ J) (hL : IsArc L p q) (hLJ : L ⊆ inside J ∪ {p, q}) (hL' : IsArc L' p q)
    (hLJ' : L' ⊆ inside J ∪ {p, q}) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z ∉ inside J, g z = z) ∧ g '' L = L' := by
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs hp hq hL.ne
  exact IsCut.exists_homeomorph_fix ⟨hJ, h₁, h₂, hun, hint, hL, hLJ⟩
    ⟨hJ, h₁, h₂, hun, hint, hL', hLJ'⟩

/-- The lowest points are not in the open lower half. -/
theorem corner_notMem (i : Fin 3) : corner i ∉ lowerPants := fun h =>
  (PantsModel.vertices_subset (PantsParity.range_corner ▸ mem_range_self i)).2
    (PantsModel.inner_eq ▸ h.1)

/-- A homeomorphism which moves only points of the open lower half carries triangles to
triangles. -/
theorem IsTriangle.image {A : Fin 3 → Set ℂ} (h : IsTriangle A) {g : ℂ ≃ₜ ℂ}
    (hg : ∀ z ∉ lowerPants, g z = z) : IsTriangle fun i => g '' A i where
  isArc {i j k} hij hjk hki := by
    have := (h.isArc hij hjk hki).image g.continuous.continuousOn g.injective.injOn
    rwa [hg _ (corner_notMem j), hg _ (corner_notMem k)] at this
  subset {i j k} hij hjk hki := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzl : z ∈ lowerPants
    · refine Or.inl (by_contra fun h' => h' ?_)
      rwa [g.injective (hg _ h')]
    · rw [hg z hzl]
      exact h.subset hij hjk hki hz
  inter_eq {i j k} hij hjk hki := by
    rw [← image_inter g.injective, h.inter_eq hij hjk hki, image_singleton,
      hg _ (corner_notMem k)]

/-- A Jordan curve is cut into two arcs between two of its points, and the first of them contains
a given third point. -/
theorem exists_isCut {J L : Set ℂ} {p q r : ℂ} (hJ : IsJordanCurve J) (hp : p ∈ J) (hq : q ∈ J)
    (hr : r ∈ J) (hL : IsArc L p q) (hLJ : L ⊆ inside J ∪ {p, q}) :
    ∃ J₁ J₂, IsCut J J₁ J₂ L p q ∧ r ∈ J₁ := by
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs hp hq hL.ne
  have h : IsCut J J₁ J₂ L p q := ⟨hJ, h₁, h₂, hun, hint, hL, hLJ⟩
  rcases hun.symm ▸ hr with hr | hr
  · exact ⟨J₁, J₂, h, hr⟩
  · exact ⟨J₂, J₁, h.symm, hr⟩

/-- A map which moves only points inside a Jordan curve fixes the subsets of the curve. -/
theorem image_eq_of_subset {J K S : Set ℂ} {g : ℂ ≃ₜ ℂ} (hg : ∀ z ∉ inside K, g z = z)
    (hKJ : inside K ⊆ inside J) (hS : S ⊆ J) : g '' S = S := by
  rw [image_congr fun z hz => hg z fun h => (disjoint_inside J).le_bot ⟨hKJ h, hS hz⟩, image_id']

/-- **Any two triangles correspond.**  A homeomorphism of the plane which moves only points of the
open lower half carries one triangle onto the other, side by side. -/
theorem exists_homeomorph_triangle {A B : Fin 3 → Set ℂ} (hA : IsTriangle A) (hB : IsTriangle B) :
    ∃ u : ℂ ≃ₜ ℂ, (∀ z ∉ lowerPants, u z = z) ∧ ∀ i, u '' A i = B i := by
  obtain ⟨J, hJ, hin, hv⟩ := exists_isJordanCurve_lowerPants
  have hc : ∀ i, corner i ∈ J := fun i => hv (PantsParity.range_corner ▸ mem_range_self i)
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  have hne : ∀ {i j : Fin 3}, i ≠ j → corner i ≠ corner j := fun h h' =>
    h (PantsParity.corner_injective h')
  -- the first side
  obtain ⟨g₁, hg₁, e₁⟩ := exists_homeomorph_crosscut hJ (hc 1) (hc 2) (hA.isArc d01 d12 d20)
    (hin.symm ▸ hA.subset d01 d12 d20) (hB.isArc d01 d12 d20) (hin.symm ▸ hB.subset d01 d12 d20)
  obtain ⟨J₁, J₂, hcut, h0⟩ := exists_isCut hJ (hc 1) (hc 2) (hc 0) (hB.isArc d01 d12 d20)
    (hin.symm ▸ hB.subset d01 d12 d20)
  have hK := hcut.isJordanCurve_left
  -- the second side
  have h₁ : ∀ {C : Fin 3 → Set ℂ}, IsTriangle C → C 0 = B 0 →
      C 1 ⊆ inside (J₁ ∪ B 0) ∪ {corner 2, corner 0} := fun hC h =>
    hcut.subset_inside_left (hC.isArc d12 d20 d01) (by
      rw [← h, inter_comm, hC.inter_eq d01 d12 d20]) h0 (hne d01) (hne d20.symm)
      (hin.symm ▸ hC.subset d12 d20 d01)
  have h₂ : ∀ {C : Fin 3 → Set ℂ}, IsTriangle C → C 0 = B 0 →
      C 2 ⊆ inside (J₁ ∪ B 0) ∪ {corner 1, corner 0} := fun hC h =>
    hcut.subset_inside_left (hC.isArc d12.symm d01.symm d20.symm) (by
      rw [← h, hC.inter_eq d20 d01 d12]) h0 (hne d01) (hne d20.symm)
      (hin.symm ▸ hC.subset d12.symm d01.symm d20.symm)
  have hA₁ := hA.image (hin ▸ hg₁)
  obtain ⟨g₂, hg₂, e₂⟩ := exists_homeomorph_crosscut hK (Or.inr (hcut.arc.right_mem)) (Or.inl h0)
    (hA₁.isArc d12 d20 d01) (h₁ hA₁ e₁) (hB.isArc d12 d20 d01) (h₁ hB rfl)
  have hg₂' : ∀ z ∉ lowerPants, g₂ z = z := fun z hz =>
    hg₂ z fun h => hz (hin ▸ hcut.inside_left_subset h)
  have hA₂ := hA₁.image hg₂'
  have e₂₀ : g₂ '' (g₁ '' A 0) = B 0 := by
    rw [e₁, image_eq_of_subset hg₂ subset_rfl subset_union_right]
  obtain ⟨K₁, K₂, hcut', h1⟩ := exists_isCut hK (Or.inr hcut.arc.right_mem) (Or.inl h0)
    (Or.inr hcut.arc.left_mem) (hB.isArc d12 d20 d01) (h₁ hB rfl)
  -- the third side
  have h₃ : ∀ {C : Fin 3 → Set ℂ}, IsTriangle C → C 0 = B 0 → C 1 = B 1 →
      C 2 ⊆ inside (K₁ ∪ B 1) ∪ {corner 0, corner 1} := fun hC h h' =>
    hcut'.subset_inside_left (hC.isArc d20 d01 d12) (by
      rw [← h', inter_comm, hC.inter_eq d12 d20 d01]) h1 (hne d12) (hne d01.symm)
      (pair_comm (corner 1) (corner 0) ▸ h₂ hC h)
  obtain ⟨g₃, hg₃, e₃⟩ := exists_homeomorph_crosscut hcut'.isJordanCurve_left
    (Or.inr hcut'.arc.right_mem) (Or.inl h1) (hA₂.isArc d20 d01 d12) (h₃ hA₂ e₂₀ e₂)
    (hB.isArc d20 d01 d12) (h₃ hB rfl rfl)
  refine ⟨(g₁.trans g₂).trans g₃, fun z hz => ?_, ?_⟩
  · have h : z ∉ inside J := hin ▸ hz
    simp [hg₁ z h, hg₂' z hz, hg₃ z fun h' => h (hcut.inside_left_subset
      (hcut'.inside_left_subset h'))]
  · intro i
    have e : ((g₁.trans g₂).trans g₃) '' A i = g₃ '' (g₂ '' (g₁ '' A i)) := by
      rw [← image_comp, ← image_comp]
      rfl
    rw [e]
    fin_cases i
    · exact (congrArg _ e₂₀).trans
        (image_eq_of_subset hg₃ hcut'.inside_left_subset subset_union_right)
    · exact (congrArg _ e₂).trans (image_eq_of_subset hg₃ subset_rfl subset_union_right)
    · exact e₃

end FurtherNotions.LegoGraph

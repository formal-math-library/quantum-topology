/-
Disjoint unions of surfaces are collar-gluings.
-/
import Canon.FactorizationHomology.SurfaceExcision
import Canon.Lemmas.FactorizationHomology.EmptyTrivialization
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates

/-!
# Disjoint unions as collar-gluings

A surface with an open and closed subset `U` is glued from `U` and its complement along the empty
collar, by the function that is `-1` on `U` and `1` on its complement.

## Main results

* `FactorizationHomology.Surface.exists_isCollarGluing_of_isClopen`
* `FactorizationHomology.Surface.exists_isCollarGluing_halfPlanes`: the plane without a line is
  glued from two connected pieces along the empty collar.
-/

universe u

open Set Topology TopologicalSpace

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- A surface is glued from an open and closed subset and its complement along the empty
collar. -/
theorem exists_isCollarGluing_of_isClopen (M : Surface.{u} s) {U : Set M} (hU : IsClopen U) :
    ∃ f : C(M, ℝ), M.IsCollarGluing f ∧ f ⁻¹' Iio 1 = U ∧ f ⁻¹' Ioi (-1) = Uᶜ ∧
      f ⁻¹' Ioo (-1) 1 = ∅ := by
  classical
  let f : C(M, ℝ) := ⟨piecewise U (fun _ => -1) fun _ => 1,
    Continuous.piecewise (fun x hx => by
      rw [hU.frontier_eq] at hx
      exact hx.elim) continuous_const continuous_const⟩
  have hf₁ : ∀ x ∈ U, f x = -1 := fun x hx => if_pos hx
  have hf₂ : ∀ x ∉ U, f x = 1 := fun x hx => if_neg hx
  have hval : ∀ x, f x = -1 ∨ f x = 1 := fun x => (em (x ∈ U)).imp (hf₁ x) (hf₂ x)
  have hI : f ⁻¹' Ioo (-1 : ℝ) 1 = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h : f x ∈ Ioo (-1 : ℝ) 1 := hx
    rcases hval x with h' | h' <;> norm_num [h'] at h
  have : IsEmpty (f ⁻¹' {(0 : ℝ)}) := ⟨fun x => by
    have h : f x = 0 := x.2
    rcases hval x with h' | h' <;> norm_num [h'] at h⟩
  have : IsEmpty (f ⁻¹' Ioo (-1 : ℝ) 1) := isEmpty_coe_sort.2 hI
  refine ⟨f, ⟨fun x => ?_, ⟨inferInstance, inferInstance, fun x => isEmptyElim x⟩, fun t => ?_⟩,
    Set.ext fun x => ?_, Set.ext fun x => ?_, hI⟩
  · rcases hval x with h' | h' <;> norm_num [h']
  · obtain ⟨e, he⟩ := exists_trivialization_of_isEmpty (F := f ⁻¹' {(0 : ℝ)})
      ((Ioo (-1 : ℝ) 1).restrictPreimage f)
    exact ⟨e, he ▸ mem_univ t⟩
  · by_cases hx : x ∈ U <;> simp [hf₁, hf₂, hx]
  · by_cases hx : x ∈ U <;> norm_num [hf₁, hf₂, hx]

/-- The plane without a line is a surface that is not connected and is glued from two connected
surfaces along the empty collar. -/
theorem exists_isCollarGluing_halfPlanes (s : Bool) :
    ∃ (M : Surface.{u} s) (f : C(M, ℝ)), M.IsCollarGluing f ∧ IsConnected (f ⁻¹' Iio 1) ∧
      IsConnected (f ⁻¹' Ioi (-1)) ∧ f ⁻¹' Ioo (-1) 1 = ∅ ∧ ¬ PreconnectedSpace M := by
  let V : Opens (Surface.plane.{u} s) := ⟨{x | (planeHomeo s x).1 ≠ 0}, by
    exact isOpen_ne_fun (by fun_prop) continuous_const⟩
  let U : Set V := {x | (planeHomeo s x.1).1 < 0}
  have hc : Continuous fun x : V => (planeHomeo s x.1).1 := by fun_prop
  have hU₀ : Uᶜ = {x : V | 0 < (planeHomeo s x.1).1} := Set.ext fun x => by
    have hx : (planeHomeo s x.1).1 ≠ 0 := x.2
    simp [U, hx.symm.le_iff_lt]
  have hU : IsClopen U :=
    ⟨isOpen_compl_iff.1 (hU₀ ▸ isOpen_lt continuous_const hc), isOpen_lt hc continuous_const⟩
  have key : ∀ (S : Set V) (T : Set ℝ), IsConnected T →
      (Subtype.val '' S = planeHomeo s ⁻¹' (T ×ˢ univ)) → IsConnected S := fun S T hT hS => by
    have h : IsConnected (Subtype.val '' S) := by
      rw [hS, Homeomorph.isConnected_preimage]
      exact hT.prod isConnected_univ
    exact ⟨h.1.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h.2⟩
  obtain ⟨f, hf, h₁, h₂, h₃⟩ := exists_isCollarGluing_of_isClopen ((plane s).restrict V) hU
  have hU₁ : IsConnected U := key U (Iio 0) isConnected_Iio <| Set.ext fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨hy, mem_univ _⟩, fun hx => ⟨⟨x, hx.1.ne⟩, hx.1, rfl⟩⟩
  have hU₂ : IsConnected Uᶜ := hU₀ ▸ key _ (Ioi 0) isConnected_Ioi (Set.ext fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨hy, mem_univ _⟩, fun hx => ⟨⟨x, hx.1.ne'⟩, hx.1, rfl⟩⟩)
  refine ⟨(plane s).restrict V, f, hf, h₁ ▸ hU₁, h₂ ▸ hU₂, h₃, fun hM => ?_⟩
  have hM' : PreconnectedSpace V := hM
  obtain ⟨x, hx⟩ := hU₂.1
  exact hx (hU.eq_univ hU₁.1 ▸ mem_univ x)

end FactorizationHomology.Surface

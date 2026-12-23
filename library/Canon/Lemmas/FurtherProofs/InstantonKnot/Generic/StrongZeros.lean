/-
Small zeros of an equation of first order are in smaller spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Restriction
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Zeros in smaller spaces

The map `Φ` is the restriction of the map `f` to smaller spaces, and so are their derivatives at
zero.  If the derivative of `f` is onto, then the small zeros of `f` are small in the smaller space.

## Main result

* `FurtherProofs.InstantonKnot.IsRegularRestriction.eventually_exists`: the theorem.
-/

open Function Set Filter
open scoped Topology

namespace FurtherProofs.InstantonKnot.IsRegularRestriction

variable {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y} {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}

/-- **Small zeros are in the smaller space** if the derivative is onto and its kernel has a
complement. -/
theorem eventually_exists [CompleteSpace X] [CompleteSpace X'] [CompleteSpace Y] [CompleteSpace Y']
    (h : IsRegularRestriction i j D D') (hD : D.ker.ClosedComplemented) (hs : Surjective D)
    {f : X → Y} {Φ : X' → Y'} (hf : HasStrictFDerivAt f D 0) (hΦ : HasStrictFDerivAt Φ D' 0)
    (hfΦ : ∀ x, j (Φ x) = f (i x)) {N : Set X'} (hN : N ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 → ∃ x' ∈ N, i x' = x ∧ Φ x' = 0 := by
  by_cases h0 : f 0 = 0
  swap
  · exact (hf.continuousAt.eventually_ne h0).mono fun x hx hx' => absurd hx' hx
  have hΦ0 : Φ 0 = 0 := h.injective_right (by rw [hfΦ, map_zero, h0, map_zero])
  obtain ⟨π, hπ⟩ := hD
  have hs' := h.surjective hs
  have hk (k : D.ker) : D k = 0 := k.2
  -- the equations together with the component in the kernel are isomorphisms
  let e := ContinuousLinearEquiv.ofBijective (D.prod π) (LinearMap.ker_eq_bot'.2 fun x hx => by
      have hx1 : D x = 0 := congrArg Prod.fst hx
      have hx2 : π x = 0 := congrArg Prod.snd hx
      have hx3 := hπ ⟨x, hx1⟩
      rw [hx2] at hx3
      exact (congrArg Subtype.val hx3).symm) (LinearMap.range_eq_top.2 fun ⟨y, k⟩ => by
      obtain ⟨x, rfl⟩ := hs y
      refine ⟨x + (k - π x : D.ker), Prod.ext ?_ ?_⟩
      · exact (map_add D _ _).trans (by rw [hk, add_zero])
      · exact (map_add π _ _).trans (by rw [hπ, add_sub_cancel]))
  let e' := ContinuousLinearEquiv.ofBijective (D'.prod (π ∘L i)) (LinearMap.ker_eq_bot'.2
      fun x hx => by
      have hx1 : D' x = 0 := congrArg Prod.fst hx
      have hx2 : π (i x) = 0 := congrArg Prod.snd hx
      have hx3 := hπ ⟨i x, (h.apply_eq x).symm.trans (by rw [hx1, map_zero])⟩
      rw [hx2] at hx3
      exact h.injective_left ((congrArg Subtype.val hx3).symm.trans (map_zero i).symm))
      (LinearMap.range_eq_top.2 fun ⟨y, k⟩ => by
      obtain ⟨x, rfl⟩ := hs' y
      obtain ⟨u, hu⟩ := h.exists_eq (x := (k - π (i x) : D.ker)) (y := 0)
        ((hk _).trans (map_zero j).symm)
      have hu' : D' u = 0 := h.injective_right <| by
        rw [h.apply_eq, hu, hk, map_zero]
      refine ⟨x + u, Prod.ext ?_ ?_⟩
      · exact (map_add D' _ _).trans (by rw [hu', add_zero])
      · exact (map_add (π ∘L i) _ _).trans (by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hu, hπ,
            add_sub_cancel]))
  have he : HasStrictFDerivAt (fun x => (f x, π x)) (e : X →L[ℝ] Y × D.ker) 0 :=
    hf.prodMk π.hasStrictFDerivAt
  have he' : HasStrictFDerivAt (fun x => (Φ x, π (i x))) (e' : X' →L[ℝ] Y' × D.ker) 0 :=
    hΦ.prodMk (π ∘L i).hasStrictFDerivAt
  -- the zero with the same component in the kernel
  set g := he'.localInverse
  have h1 : Tendsto (fun x => ((0 : Y'), π x)) (𝓝 0) (𝓝 (Φ 0, π (i 0))) := by
    have h2 : Continuous fun x => ((0 : Y'), π x) := by fun_prop
    simpa [hΦ0] using h2.tendsto 0
  have h2 : Tendsto (fun x => g (0, π x)) (𝓝 0) (𝓝 0) := by
    have h3 := he'.localInverse_continuousAt.tendsto.comp h1
    rwa [he'.localInverse_apply_image] at h3
  have h3 : Tendsto (fun x => i (g (0, π x))) (𝓝 0) (𝓝 0) := by
    have h4 := (i.continuous.tendsto 0).comp h2
    rwa [map_zero] at h4
  filter_upwards [h2.eventually_mem hN, h1.eventually he'.eventually_right_inverse,
    he.eventually_left_inverse, h3.eventually he.eventually_left_inverse] with x hx h4 h5 h6 h7
  obtain ⟨h8, h9⟩ := Prod.ext_iff.1 h4
  refine ⟨_, hx, ?_, h8⟩
  rw [← h6, ← hfΦ, show Φ _ = 0 from h8, map_zero, show π _ = π x from h9, ← h7, h5]

end FurtherProofs.InstantonKnot.IsRegularRestriction

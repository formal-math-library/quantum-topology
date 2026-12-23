/-
Edge products of forms that are invariant under translations.
-/
import Canon.Jacobi.ConfigurationIntegral
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Edge products of translation-invariant forms

A form of top degree on the configurations of `m` points of three-space that is a product of
forms each of which only sees the differences of the velocities of two points is pulled back from
a space of dimension `3 m - 3`, so it vanishes.

## Main statement

* `Jacobi.Diagram.edgeWedge_eq_zero_of_translation`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

variable {V : Type*} {m : ℕ}

/-- The pairing of the slots is an involution. -/
theorem slotPair_slotPair_apply (D : Diagram V Empty) (h : V × Fin 3) :
    D.slotPair (D.slotPair h) = h := by
  simp [slotPair]

/-- Of the two slots of an edge one is the chosen tail. -/
theorem mem_tailSlots_or_slotPair_mem (D : Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    h ∈ D.tailSlots ∨ D.slotPair h ∈ D.tailSlots := by
  have hne : D.slotPair h ≠ h := fun e => D.pair_ne (Sum.inl h) <| by
    have e' := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm e
    simpa [slotPair] using e'
  rcases lt_or_gt_of_ne (fun e => hne (toLex.injective e).symm :
      toLex h ≠ toLex (D.slotPair h)) with hlt | hlt
  · exact Or.inl (by simp [tailSlots, hlt])
  · exact Or.inr (by simp [tailSlots, slotPair_slotPair_apply, hlt])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **An edge product of translation-invariant forms vanishes.**  If at the configuration `x` each
of the forms of the edges does not change when one vector is added to both velocities of an
argument, and there is a vertex, then the wedge product over the edges is zero. -/
theorem edgeWedge_eq_zero_of_translation (D : Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (v₀ : Fin m)
    (hη : ∀ h ∈ D.tailSlots, ∀ a b a' b' c c' : EuclideanSpace ℝ (Fin 3),
      η h (x h.1, x (D.slotPair h).1) ![(a + c, b + c), (a' + c', b' + c')] =
        η h (x h.1, x (D.slotPair h).1) ![(a, b), (a', b')])
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    D.edgeWedge η x w = 0 := by
  classical
  let W := Fin m → EuclideanSpace ℝ (Fin 3)
  let L (h : Fin m × Fin 3) : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (LinearMap.proj h.1).prod (LinearMap.proj (D.slotPair h).1)
  let B (h : Fin m × Fin 3) :
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
    η h (x h.1, x (D.slotPair h).1)
  let g (u : Fin m × Fin 3 → W) (h : Fin m × Fin 3) : ℝ :=
    B h ![L h (u h), L h (u (D.slotPair h))]
  -- only the factor of the edge through a slot sees that slot
  have key : ∀ (u : Fin m × Fin 3 → W) (i : Fin m × Fin 3), ∃ A : W →ₗ[ℝ] ℝ,
      ∀ y, ∏ h ∈ D.tailSlots, g (Function.update u i y) h = A y := by
    intro u i
    obtain ⟨h₀, hh₀, hi⟩ : ∃ h₀ ∈ D.tailSlots, i = h₀ ∨ i = D.slotPair h₀ := by
      rcases D.mem_tailSlots_or_slotPair_mem i with h | h
      · exact ⟨i, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr (D.slotPair_slotPair_apply i).symm⟩
    have hne : D.slotPair h₀ ≠ h₀ := fun e => by
      simp [tailSlots, e] at hh₀
    have hrest : ∀ y, ∀ h ∈ D.tailSlots.erase h₀, g (Function.update u i y) h = g u h := by
      intro y h hh
      obtain ⟨hh', hhm⟩ := Finset.mem_erase.1 hh
      have hlt : ∀ {q}, q ∈ D.tailSlots → toLex q < toLex (D.slotPair q) := fun hq => by
        simpa [tailSlots] using hq
      have h1 : h ≠ i := by
        rintro rfl
        rcases hi with e | e
        · exact hh' e
        · have := hlt hhm
          rw [e, D.slotPair_slotPair_apply] at this
          exact lt_asymm this (hlt hh₀)
      have h2 : D.slotPair h ≠ i := by
        intro e
        rcases hi with e' | e'
        · have hp : D.slotPair h₀ = h := by rw [← e', ← e, D.slotPair_slotPair_apply]
          have := hlt hhm
          rw [← hp, D.slotPair_slotPair_apply] at this
          exact lt_asymm this (hlt hh₀)
        · exact hh' (D.slotPair.injective (e.trans e'))
      simp [g, Function.update_of_ne h1, Function.update_of_ne h2]
    rcases hi with rfl | rfl
    · refine ⟨(∏ h ∈ D.tailSlots.erase i, g u h) •
        ((B i).toMultilinearMap.toLinearMap ![0, L i (u (D.slotPair i))] 0).comp (L i),
        fun y => ?_⟩
      rw [← Finset.mul_prod_erase _ _ hh₀, Finset.prod_congr rfl (hrest y)]
      simp only [g, Function.update_self, Function.update_of_ne hne, LinearMap.smul_apply,
        LinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
      rw [mul_comm]
      congr 1
      show B i _ = B i (Function.update _ 0 _)
      congr 1
      ext j : 1
      fin_cases j <;> rfl
    · refine ⟨(∏ h ∈ D.tailSlots.erase h₀, g u h) •
        ((B h₀).toMultilinearMap.toLinearMap ![L h₀ (u h₀), 0] 1).comp (L h₀), fun y => ?_⟩
      rw [← Finset.mul_prod_erase _ _ hh₀, Finset.prod_congr rfl (hrest y)]
      simp only [g, Function.update_self, Function.update_of_ne hne.symm, LinearMap.smul_apply,
        LinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
      rw [mul_comm]
      congr 1
      show B h₀ _ = B h₀ (Function.update _ 1 _)
      congr 1
      ext j : 1
      fin_cases j <;> rfl
  let f : MultilinearMap ℝ (fun _ : Fin m × Fin 3 => W) ℝ :=
    { toFun := fun u => ∏ h ∈ D.tailSlots, g u h
      map_update_add' := fun {_} u i a b => by
        obtain ⟨A, hA⟩ := key u i
        convert A.map_add a b using 2 <;> (rw [← hA]; congr!)
      map_update_smul' := fun {_} u i c a => by
        obtain ⟨A, hA⟩ := key u i
        convert A.map_smul c a using 2 <;> (rw [← hA]; congr!) }
  -- velocities relative to the point of `v₀`
  let P : W →ₗ[ℝ] W := LinearMap.id -
    LinearMap.pi fun _ => (LinearMap.proj v₀ : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  have hP : ∀ u, f (fun a => P (u a)) = f u := fun u => by
    refine Finset.prod_congr rfl fun h hh => ?_
    have hc : ∀ y : W, L h (P y) =
        (y h.1 + -y v₀, y (D.slotPair h).1 + -y v₀) := fun y =>
      Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    show B h _ = B h _
    rw [hc, hc]
    exact hη h hh _ _ _ _ _ _
  have hdep : ¬ LinearIndependent ℝ fun a => P (w a) := by
    intro hli
    let Q : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.proj v₀
    have hsurj : Function.Surjective Q := fun y => ⟨fun _ => y, rfl⟩
    have hQ : LinearMap.range P ≤ LinearMap.ker Q := by
      rintro _ ⟨y, rfl⟩
      exact sub_self (y v₀)
    have h1 : Submodule.span ℝ (Set.range fun a => P (w a)) ≤ LinearMap.ker Q :=
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => hQ ⟨_, rfl⟩))
    have h2 := Submodule.finrank_mono h1
    rw [finrank_span_eq_card hli] at h2
    have h3 := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h3
    simp [W, Module.finrank_pi_fintype] at h2 h3
    omega
  have h0 := (MultilinearMap.alternatization f).map_linearDependent _ hdep
  rw [MultilinearMap.alternatization_apply] at h0
  unfold edgeWedge
  refine mul_eq_zero_of_right _ ?_
  rw [← h0]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show f.domDomCongr σ (fun a => P (w a)) = f (fun a => P (w (σ a))) from rfl, hP]
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end Jacobi.Diagram

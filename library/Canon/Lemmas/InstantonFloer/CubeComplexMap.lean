import Canon.AlgebraicTopology.InstantonFloer.Cube.Moduli
import Mathlib.Algebra.DirectSum.Basic

/-!
# The map of a cube complex on generators

The components of `cubeComplexMap` and of its square on the summands of the unit cube, and the
case of the unit interval, where the cube has the two corners `0` and `1`.
-/

namespace InstantonFloer

open DirectSum

section General

variable {N : ℕ} (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (f : ∀ v u, Cc v →+ Cc u)

/-- The corners of the unit cube are the points of `ℤ^N` with all coordinates `0` or `1`. -/
theorem mem_Icc_zero_one_iff (w : Fin N → ℤ) :
    w ∈ Finset.Icc (0 : Fin N → ℤ) 1 ↔ ∀ i, w i = 0 ∨ w i = 1 := by
  rw [Finset.mem_Icc]
  constructor
  · intro h i
    have h0 := h.1 i
    have h1 := h.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    omega
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> rcases h i with h | h <;> simp [h]

/-- The map of the cube complex sends the summand of the corner `v` to the summands of the
corners `u ≤ v`, by the maps `f v u`. -/
theorem cubeComplexMap_of (v : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v) :
    cubeComplexMap Cc f 1 0 (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x) =
      ∑ u ∈ Finset.univ.filter (fun u : Finset.Icc (0 : Fin N → ℤ) 1 => ∀ i, u.1 i ≤ v.1 i),
        of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) u (f v u x) := by
  simp [cubeComplexMap, toAddMonoid_of]

/-- The components of the image of a generator: the summand of the corner `v` goes into the
summand of `u` by `f v u` when `u ≤ v`, and by zero otherwise. -/
theorem cubeComplexMap_of_apply (v u : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v) :
    cubeComplexMap Cc f 1 0 (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x) u =
      if ∀ i, u.1 i ≤ v.1 i then f v u x else 0 := by
  classical
  rw [cubeComplexMap_of, DFinsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single u]
    · rw [of_eq_same]
    · intro w _ hw
      exact of_eq_of_ne _ _ _ hw.symm
    · intro hu
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) hu
  · refine Finset.sum_eq_zero fun w hw => of_eq_of_ne _ _ _ ?_
    rintro rfl
    exact h (Finset.mem_filter.1 hw).2

/-- The components of the square of the map on a generator: the summand of `v` goes into the
summand of `u` by the sum of the composites `f w u ∘ f v w` over the corners `u ≤ w ≤ v`. -/
theorem cubeComplexMap_cubeComplexMap_of_apply (v u : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v) :
    cubeComplexMap Cc f 1 0 (cubeComplexMap Cc f 1 0
        (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x)) u =
      ∑ w ∈ Finset.univ.filter (fun w : Finset.Icc (0 : Fin N → ℤ) 1 =>
          (∀ i, w.1 i ≤ v.1 i) ∧ ∀ i, u.1 i ≤ w.1 i),
        f w u (f v w x) := by
  classical
  rw [cubeComplexMap_of, map_sum, DFinsupp.finsetSum_apply, ← Finset.filter_filter,
    Finset.sum_filter (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cubeComplexMap_of_apply]

/-- The square of the map of the cube complex vanishes exactly when, for all corners `u` and `v`,
the composites `f w u ∘ f v w` over the corners `u ≤ w ≤ v` add up to zero. -/
theorem cubeComplexMap_comp_self_eq_zero_iff :
    (cubeComplexMap Cc f 1 0).comp (cubeComplexMap Cc f 1 0) = 0 ↔
      ∀ (v u : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v),
        ∑ w ∈ Finset.univ.filter (fun w : Finset.Icc (0 : Fin N → ℤ) 1 =>
            (∀ i, w.1 i ≤ v.1 i) ∧ ∀ i, u.1 i ≤ w.1 i),
          f w u (f v w x) = 0 := by
  constructor
  · intro h v u x
    rw [← cubeComplexMap_cubeComplexMap_of_apply]
    exact congrArg (fun y : CubeComplexGroup Cc 1 0 => y u)
      (DFunLike.congr_fun h (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x))
  · intro h
    refine DirectSum.addHom_ext fun v x => DFinsupp.ext fun u => ?_
    exact (cubeComplexMap_cubeComplexMap_of_apply Cc f v u x).trans (h v u x)

end General

section One

variable (Cc : (Fin 1 → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (f : ∀ v u, Cc v →+ Cc u)

/-- The corner `0` of the unit interval, the cube for `N = 1`. -/
abbrev corner0 : Finset.Icc (0 : Fin 1 → ℤ) 1 := ⟨0, by simp⟩

/-- The corner `1` of the unit interval, the cube for `N = 1`. -/
abbrev corner1 : Finset.Icc (0 : Fin 1 → ℤ) 1 := ⟨1, by simp⟩

/-- For `N = 1` the cube has the two corners `0` and `1`. -/
theorem corner_eq (w : Finset.Icc (0 : Fin 1 → ℤ) 1) : w = corner0 ∨ w = corner1 := by
  rcases (mem_Icc_zero_one_iff w.1).1 w.2 0 with h | h
  · exact Or.inl (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl))
  · exact Or.inr (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl))

/-- The two corners of the unit interval are distinct. -/
theorem corner0_ne_corner1 : corner0 ≠ corner1 := fun h => by
  have := congrArg (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => w.1 0) h
  simp at this

/-- For `N = 1` the map sends `x ∈ C₁` to `f₁₁ x ∈ C₁` plus `f₁₀ x ∈ C₀`. -/
theorem cubeComplexMap_of_corner1 (x : Cc 1) :
    cubeComplexMap Cc f 1 0 (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 x) =
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 (f 1 1 x) +
        of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 (f 1 0 x) := by
  classical
  refine DFinsupp.ext fun u => ?_
  rw [cubeComplexMap_of_apply, DirectSum.add_apply]
  rcases corner_eq u with rfl | rfl
  · rw [of_eq_of_ne _ _ _ corner0_ne_corner1, of_eq_same, zero_add, if_pos (by simp)]
  · rw [of_eq_same, of_eq_of_ne _ _ _ corner0_ne_corner1.symm, add_zero, if_pos (by simp)]

/-- For `N = 1` the map sends `x ∈ C₀` to `f₀₀ x ∈ C₀`. -/
theorem cubeComplexMap_of_corner0 (x : Cc 0) :
    cubeComplexMap Cc f 1 0 (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 x) =
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 (f 0 0 x) := by
  classical
  refine DFinsupp.ext fun u => ?_
  rw [cubeComplexMap_of_apply]
  rcases corner_eq u with rfl | rfl
  · rw [of_eq_same, if_pos (by simp)]
  · rw [of_eq_of_ne _ _ _ corner0_ne_corner1.symm, if_neg (by simp)]

/-- For `N = 1` the square of the map sends `x ∈ C₁` to `f₁₁ f₁₁ x ∈ C₁` plus
`(f₁₀ f₁₁ + f₀₀ f₁₀) x ∈ C₀`. -/
theorem cubeComplexMap_cubeComplexMap_of_corner1 (x : Cc 1) :
    cubeComplexMap Cc f 1 0 (cubeComplexMap Cc f 1 0
        (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 x)) =
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 (f 1 1 (f 1 1 x)) +
        of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0
          (f 1 0 (f 1 1 x) + f 0 0 (f 1 0 x)) := by
  rw [cubeComplexMap_of_corner1, map_add, cubeComplexMap_of_corner1, cubeComplexMap_of_corner0,
    map_add, add_assoc]

/-- For `N = 1` the square of the map sends `x ∈ C₀` to `f₀₀ f₀₀ x ∈ C₀`. -/
theorem cubeComplexMap_cubeComplexMap_of_corner0 (x : Cc 0) :
    cubeComplexMap Cc f 1 0 (cubeComplexMap Cc f 1 0
        (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 x)) =
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 (f 0 0 (f 0 0 x)) := by
  rw [cubeComplexMap_of_corner0, cubeComplexMap_of_corner0]

/-- For `N = 1` the square of the map vanishes exactly when `f₁₁` and `f₀₀` square to zero and
`f₁₀ f₁₁ + f₀₀ f₁₀ = 0`. -/
theorem cubeComplexMap_comp_self_one_iff :
    (cubeComplexMap Cc f 1 0).comp (cubeComplexMap Cc f 1 0) = 0 ↔
      (f 1 1).comp (f 1 1) = 0 ∧ (f 0 0).comp (f 0 0) = 0 ∧
        (f 1 0).comp (f 1 1) + (f 0 0).comp (f 1 0) = 0 := by
  classical
  constructor
  · intro h
    have h1 : ∀ x : Cc 1, of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1
        (f 1 1 (f 1 1 x)) + of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0
          (f 1 0 (f 1 1 x) + f 0 0 (f 1 0 x)) = 0 := fun x =>
      (cubeComplexMap_cubeComplexMap_of_corner1 Cc f x).symm.trans
        (show cubeComplexMap Cc f 1 0 (cubeComplexMap Cc f 1 0 _) = 0 from
          DFunLike.congr_fun h (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 x))
    have h0 : ∀ x : Cc 0, of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0
        (f 0 0 (f 0 0 x)) = 0 := fun x =>
      (cubeComplexMap_cubeComplexMap_of_corner0 Cc f x).symm.trans
        (show cubeComplexMap Cc f 1 0 (cubeComplexMap Cc f 1 0 _) = 0 from
          DFunLike.congr_fun h (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 x))
    refine ⟨AddMonoidHom.ext fun x => ?_, AddMonoidHom.ext fun x => ?_,
      AddMonoidHom.ext fun x => ?_⟩
    · have := congrArg (fun y : CubeComplexGroup Cc 1 0 => y corner1) (h1 x)
      simpa [DirectSum.add_apply, of_eq_same, of_eq_of_ne _ _ _ corner0_ne_corner1.symm] using this
    · have := congrArg (fun y : CubeComplexGroup Cc 1 0 => y corner0) (h0 x)
      simpa [of_eq_same] using this
    · have := congrArg (fun y : CubeComplexGroup Cc 1 0 => y corner0) (h1 x)
      simpa [DirectSum.add_apply, of_eq_same, of_eq_of_ne _ _ _ corner0_ne_corner1] using this
  · rintro ⟨h11, h00, h10⟩
    refine DirectSum.addHom_ext fun v x => ?_
    rcases corner_eq v with rfl | rfl
    · exact (cubeComplexMap_cubeComplexMap_of_corner0 Cc f x).trans (by
        rw [show f 0 0 (f 0 0 x) = 0 from DFunLike.congr_fun h00 x, map_zero]; rfl)
    · exact (cubeComplexMap_cubeComplexMap_of_corner1 Cc f x).trans (by
        rw [show f 1 1 (f 1 1 x) = 0 from DFunLike.congr_fun h11 x,
          show f 1 0 (f 1 1 x) + f 0 0 (f 1 0 x) = 0 from DFunLike.congr_fun h10 x,
          map_zero, map_zero, add_zero]; rfl)

end One

end InstantonFloer

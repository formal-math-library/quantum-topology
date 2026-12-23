/-
Subalgebras of the algebra of functions on ℤ/2 × ℤ/2 over a power series ring: the functions on
a quotient group.
-/
import Canon.Lemmas.Hadic.QuadFun

/-!
# Functions on a quotient of `ℤ/2 × ℤ/2`

For a map `π : ℤ/2 × ℤ/2 → ℤ/2`, the functions that factor through `π` form the subalgebra
`(Hadic.QuadFun.pullback k π).range` of the algebra `Hadic.QuadFun k`.  When `π` is additive,
the coproduct of the group maps this subalgebra into its completed tensor square
(`Hadic.QuadFun.comul_mem_range_pullback`); for the first projection the subalgebra is proper
and is not stable under the exchange of the two coordinates.  The proof compares two-tensors
through the forms `ev_c ⊗̂ ev_d`, which separate the points of the completed tensor square
(`Hadic.QuadFun.completedTensor_ext`).
-/

open PowerSeries TensorProduct

namespace Hadic.QuadFun

variable (k : Type*) [CommRing k]

/-- An element of the completed tensor square of the functions on `ℤ/2 × ℤ/2` is the
combination of the tensors `δ_c ⊗̂ δ_d` with its values under the forms `ev_c ⊗̂ ev_d` as
coefficients. -/
theorem sum_completedTensorForm_smul_tmul (w : completedTensor k (QuadFun k) (QuadFun k)) :
    ∑ c, ∑ d, completedTensorForm k (LinearMap.proj c) (LinearMap.proj d) w •
      tmul k (dirac k c) (dirac k d) = w := by
  have h : (∑ c : Quad, ∑ d : Quad,
      (completedTensorForm k (LinearMap.proj c : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)
        (LinearMap.proj d : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧)).smulRight
          (tmul k (dirac k c) (dirac k d))) = LinearMap.id :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, completedTensorForm_tmul,
        LinearMap.proj_apply, LinearMap.id_apply]
      conv_rhs => rw [← sum_smul_dirac k a, ← sum_smul_dirac k b]
      rw [sum_tmul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [tmul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [smul_tmul, tmul_smul, smul_smul]
  have h2 := LinearMap.congr_fun h w
  simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply] using h2

/-- Two elements of the completed tensor square of the functions on `ℤ/2 × ℤ/2` with the same
values under all the forms `ev_c ⊗̂ ev_d` are equal. -/
theorem completedTensor_ext {w w' : completedTensor k (QuadFun k) (QuadFun k)}
    (h : ∀ c d : Quad, completedTensorForm k (LinearMap.proj c) (LinearMap.proj d) w =
      completedTensorForm k (LinearMap.proj c) (LinearMap.proj d) w') : w = w' := by
  rw [← sum_completedTensorForm_smul_tmul k w, ← sum_completedTensorForm_smul_tmul k w']
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [h c d]

/-- The indicator function of the fibre of a map `π` onto `ℤ/2` over `i`, as an element of the
subalgebra of the functions that factor through `π`. -/
noncomputable def pullbackDirac (π : Quad → ZMod 2) (i : ZMod 2) : (pullback k π).range :=
  ⟨pullback k π (Pi.single i 1), ⟨_, rfl⟩⟩

/-- The indicator function of the fibre of `π` over `i` takes the value `1` at the points `c`
with `π c = i` and `0` elsewhere. -/
theorem pullbackDirac_apply (π : Quad → ZMod 2) (i : ZMod 2) (c : Quad) :
    (pullbackDirac k π i : QuadFun k) c = if π c = i then 1 else 0 := by
  change (Pi.single i 1 : ZMod 2 → k⟦X⟧) (π c) = _
  rw [Pi.single_apply]

/-- The form `ev_c ⊗̂ ev_d` on the image of `x ⊗̂ y`, for `x` and `y` in the subalgebra of the
functions that factor through `π`. -/
theorem completedTensorForm_proj_map_tmul (π : Quad → ZMod 2) (c d : Quad)
    (x y : (pullback k π).range) :
    (completedTensorForm k (LinearMap.proj c) (LinearMap.proj d) ∘ₗ
      (completedTensorMap k (pullback k π).range.val (pullback k π).range.val).toLinearMap)
        (tmul k x y) = (x : QuadFun k) c * (y : QuadFun k) d := by
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorMap_tmul,
    completedTensorForm_tmul]
  rfl

/-- The coproduct of a function `g ∘ π`, for an additive map `π` onto `ℤ/2`, is the image of
`∑ g(i + j) • e_i ⊗̂ e_j` in the completed tensor square, where the `e_i` are the indicator
functions of the fibres of `π`. -/
theorem comul_pullback {π : Quad → ZMod 2} (hπ : ∀ a b, π (a + b) = π a + π b)
    (g : ZMod 2 → k⟦X⟧) :
    completedTensorMap k (pullback k π).range.val (pullback k π).range.val
        (∑ i, ∑ j, g (i + j) • tmul k (pullbackDirac k π i) (pullbackDirac k π j)) =
      comul k (pullback k π g) := by
  refine completedTensor_ext k fun c d => ?_
  have hr : completedTensorForm k (LinearMap.proj c) (LinearMap.proj d)
      (comul k (pullback k π g)) = g (π c + π d) := by
    rw [completedTensorForm_proj_comul, pullback_apply, hπ]
  refine Eq.trans ?_ hr.symm
  change (completedTensorForm k (LinearMap.proj c) (LinearMap.proj d) ∘ₗ
      (completedTensorMap k (pullback k π).range.val (pullback k π).range.val).toLinearMap)
        (∑ i, ∑ j, g (i + j) • tmul k (pullbackDirac k π i) (pullbackDirac k π j)) = _
  rw [map_sum, Finset.sum_eq_single (π c)]
  · rw [map_sum, Finset.sum_eq_single (π d)]
    · rw [map_smul, completedTensorForm_proj_map_tmul, pullbackDirac_apply,
        pullbackDirac_apply, if_pos rfl, if_pos rfl, mul_one, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, completedTensorForm_proj_map_tmul, pullbackDirac_apply k π j,
        if_neg (Ne.symm hj), mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, completedTensorForm_proj_map_tmul, pullbackDirac_apply k π i,
      if_neg (Ne.symm hi), zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coproduct of a function that factors through an additive map `π` onto `ℤ/2` lies in the
completed tensor square of the subalgebra of such functions. -/
theorem comul_mem_range_pullback {π : Quad → ZMod 2} (hπ : ∀ a b, π (a + b) = π a + π b)
    (x : QuadFun k) (hx : x ∈ (pullback k π).range) :
    comul k x ∈ (completedTensorMap k (pullback k π).range.val (pullback k π).range.val).range := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨_, comul_pullback k hπ g⟩

/-- The indicator function of `(0, 1)` is not a function of the first coordinate. -/
theorem dirac_notMem_range_pullback_fst [Nontrivial k] :
    dirac k (0, 1) ∉ (pullback k Prod.fst).range := by
  rintro ⟨g, hg⟩
  have h1 := congrFun hg (0, 1)
  have h0 := congrFun hg (0, 0)
  change g 0 = dirac k (0, 1) (0, 1) at h1
  change g 0 = dirac k (0, 1) (0, 0) at h0
  rw [dirac_apply, if_pos rfl] at h1
  rw [dirac_apply, if_neg (by decide)] at h0
  exact one_ne_zero (h1.symm.trans h0)

/-- The exchange of the two coordinates does not map the functions of the first coordinate into
themselves: it sends the indicator function of the points with first coordinate `1` to a
function of the second coordinate. -/
theorem funLeft_swap_notMem_range_pullback_fst [Nontrivial k] :
    LinearMap.funLeft k⟦X⟧ k⟦X⟧ (Prod.swap : Quad → Quad)
      (pullback k Prod.fst (Pi.single 1 1)) ∉ (pullback k Prod.fst).range := by
  rintro ⟨g, hg⟩
  have h1 := congrFun hg (1, 1)
  have h0 := congrFun hg (1, 0)
  change g 1 = (Pi.single 1 1 : ZMod 2 → k⟦X⟧) 1 at h1
  change g 1 = (Pi.single 1 1 : ZMod 2 → k⟦X⟧) 0 at h0
  rw [Pi.single_eq_same] at h1
  rw [Pi.single_eq_of_ne (by decide)] at h0
  exact one_ne_zero (h1.symm.trans h0)

/-- No multiple of `h` is the unit function: multiplication by `h` is not onto. -/
theorem X_smul_ne_one [Nontrivial k] (y : QuadFun k) : (X : k⟦X⟧) • y ≠ 1 := by
  intro hy
  have h0 := congrFun hy 0
  change (X : k⟦X⟧) * y 0 = 1 at h0
  have h1 := congrArg (PowerSeries.constantCoeff (R := k)) h0
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-- An indicator function is not a scalar: it takes the values `1` and `0`. -/
theorem dirac_notMem_bot [Nontrivial k] (a : Quad) :
    dirac k a ∉ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) := by
  intro h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
  have hne : ∀ a : Quad, a + (1, 0) ≠ a := by decide
  have h2 := congrFun hc a
  have h3 := congrFun hc (a + (1, 0))
  rw [dirac_apply, if_pos rfl] at h2
  rw [dirac_apply, if_neg (hne a)] at h3
  exact one_ne_zero (h2.symm.trans h3)

end Hadic.QuadFun

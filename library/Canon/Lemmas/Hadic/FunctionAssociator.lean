/-
The algebra of functions on a finite group with the associator of a 3-cochain.
-/
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.Hadic.FormalSeriesContraction
import Canon.Lemmas.Hopf.FunctionGroup

/-!
# Functions on a finite group with the associator of a 3-cochain

For a finite group `G` and a commutative ring `k`, the algebra `G → k` of functions on `G` has
the coproduct `Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the counit `f ↦ f 1` and the antipode
`f ↦ (x ↦ f x⁻¹)`.  A function `ω` of three elements of `G` gives the element
`Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z` of the third tensor power.

* `Hadic.FunctionMonoid.comulFin k G`: the coproduct, with values in the tensor power indexed
  by `Fin 2`.
* `Hadic.FunctionMonoid.assoc k G ω`: the element `Φ_ω`; `assoc_mul`, `assoc_one`,
  `assoc_units_mul`, `eq_assoc_inv`: it is multiplicative in `ω`, so invertible when `ω` has
  invertible values.
* `Hadic.FunctionMonoid.mulLegsPlain_comulFin_apply`, `mulLegsPlain_assoc_apply`: the values of
  the contractions `a ⊗ b ↦ φ₀(a) φ₁(b)` and `a ⊗ b ⊗ c ↦ φ₀(a) φ₁(b) φ₂(c)` on the coproduct of
  a function and on `Φ_ω`, for legs of the form `f ↦ (g ↦ f(σ g) c(g))`.
* `Hadic.FunctionMonoid.antipode_mulLegsPlain_comulFin`, `mulLegsPlain_antipode_comulFin`,
  `mulLegsPlain_assoc_eq_one_iff`, `mulLegsPlain_assoc_inv_eq_one_iff`: the identities of an
  antipode `(S, α₀, β₀)` of a quasi-bialgebra for the antipode of functions.
* `Hadic.FunctionMonoid.cocycle_mul_inv`: `ω(g, g⁻¹, g) ω(g⁻¹, g, g⁻¹) = 1` for a normalised
  3-cocycle `ω`.
* `Hadic.FunctionMonoid.signCocycle k`: the 3-cocycle of the group with two elements that is
  `-1` at `(-1, -1, -1)` and `1` elsewhere.
* `Hadic.FunctionMonoid.cubeCocycle ζ`: the 3-cocycle of the cyclic group of order three given by
  a cube root of unity `ζ`, with `ω(g, g⁻¹, g) = ζ` at the generator `g`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic.FunctionMonoid

variable (k : Type*) [CommRing k] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The coproduct of the algebra of functions on a finite group, with values in the tensor
square written as the tensor power indexed by `Fin 2`: `Δ f = ∑ f (x y) δ_x ⊗ δ_y`. -/
noncomputable def comulFin : (G → k) →ₐ[k] ⨂[k] (_ : Fin 2), (G → k) :=
  (Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => G → k) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => G → k) 1)
    fun _ _ => Commute.all _ _).comp (comul k G)

/-- The coproduct of a function `f` in the tensors `δ_x ⊗ δ_y`. -/
theorem comulFin_apply (f : G → k) :
    comulFin k G f = ∑ x : G, ∑ y : G,
      f (x * y) • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1] := by
  rw [comulFin, AlgHom.comp_apply, comul_apply]
  simp only [map_sum, map_smul, Algebra.TensorProduct.lift_tmul,
    FormalSeries.single_mul_single_two]

/-- The element `Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z` of the third tensor power of the algebra of
functions on a finite group `G`, for a function `ω` of three elements of `G`. -/
noncomputable def assoc (ω : G → G → G → k) : ⨂[k] (_ : Fin 3), (G → k) :=
  ∑ x : G, ∑ y : G, ∑ z : G,
    ω x y z • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1]

variable {k G}

/-- The value at `g` of the contraction of the coproduct of `f` along two legs of the form
`f ↦ (g ↦ f(σ g) c(g))`. -/
theorem mulLegsPlain_comulFin_apply (f : G → k) (φ₀ φ₁ : (G → k) →ₗ[k] (G → k))
    (σ₀ σ₁ : G → G) (c₀ c₁ : G → k) (h₀ : ∀ f g, φ₀ f g = f (σ₀ g) * c₀ g)
    (h₁ : ∀ f g, φ₁ f g = f (σ₁ g) * c₁ g) (g : G) :
    FormalSeries.mulLegsPlain k ![φ₀, φ₁] (comulFin k G f) g =
      f (σ₀ g * σ₁ g) * (c₀ g * c₁ g) := by
  rw [comulFin_apply]
  simp only [map_sum, map_smul, FormalSeries.mulLegsPlain_tprod_two, Finset.sum_apply,
    Pi.smul_apply, Pi.mul_apply, h₀, h₁, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (σ₀ g), Finset.sum_eq_single (σ₁ g)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · simp

omit [Group G] in
/-- The value at `g` of the contraction of `Φ_ω` along three legs of the form
`f ↦ (g ↦ f(σ g) c(g))`. -/
theorem mulLegsPlain_assoc_apply (ω : G → G → G → k) (φ₀ φ₁ φ₂ : (G → k) →ₗ[k] (G → k))
    (σ₀ σ₁ σ₂ : G → G) (c₀ c₁ c₂ : G → k) (h₀ : ∀ f g, φ₀ f g = f (σ₀ g) * c₀ g)
    (h₁ : ∀ f g, φ₁ f g = f (σ₁ g) * c₁ g) (h₂ : ∀ f g, φ₂ f g = f (σ₂ g) * c₂ g) (g : G) :
    FormalSeries.mulLegsPlain k ![φ₀, φ₁, φ₂] (assoc k G ω) g =
      ω (σ₀ g) (σ₁ g) (σ₂ g) * (c₀ g * (c₁ g * c₂ g)) := by
  rw [assoc]
  simp only [map_sum, map_smul, FormalSeries.mulLegsPlain_tprod_three, Finset.sum_apply,
    Pi.smul_apply, Pi.mul_apply, h₀, h₁, h₂, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (σ₀ g), Finset.sum_eq_single (σ₁ g), Finset.sum_eq_single (σ₂ g)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    simp [Ne.symm hx]
  · simp

omit [Group G] [Fintype G] in
/-- The tensors `δ_x ⊗ δ_y ⊗ δ_z` are orthogonal idempotents. -/
theorem tprod_single_mul_tprod_single (x y z x' y' z' : G) :
    PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1] *
        PiTensorProduct.tprod k ![(Pi.single x' 1 : G → k), Pi.single y' 1, Pi.single z' 1] =
      if x = x' ∧ y = y' ∧ z = z' then
        PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1]
      else 0 := by
  rw [PiTensorProduct.tprod_mul_tprod]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    congr 1
    funext i
    fin_cases i <;> simp [← Pi.single_mul]
  · have hzero : ∀ a b : G, a ≠ b → (Pi.single a 1 : G → k) * Pi.single b 1 = 0 := by
      intro a b hab
      funext g
      by_cases hg : g = a
      · subst hg
        simp [hab]
      · simp [Pi.single_apply, hg]
    by_cases hx : x = x'
    · by_cases hy : y = y'
      · have hz : z ≠ z' := fun hz => h ⟨hx, hy, hz⟩
        exact MultilinearMap.map_coord_zero _ (2 : Fin 3) (by simpa using hzero z z' hz)
      · exact MultilinearMap.map_coord_zero _ (1 : Fin 3) (by simpa using hzero y y' hy)
    · exact MultilinearMap.map_coord_zero _ (0 : Fin 3) (by simpa using hzero x x' hx)

omit [Group G] in
/-- The tensors `δ_x ⊗ δ_y ⊗ δ_z` add up to `1`. -/
theorem sum_tprod_single :
    ∑ x : G, ∑ y : G, ∑ z : G,
      PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1] = 1 := by
  simp only [← FormalSeries.single_mul_single_three, ← Finset.mul_sum, ← Finset.sum_mul,
    ← map_sum]
  have h1 : ∑ x : G, (Pi.single x 1 : G → k) = 1 := by
    funext g
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, map_one, map_one, map_one, mul_one, mul_one]

omit [Group G] [Fintype G] in
/-- The product of two multiples of the tensors `δ_x ⊗ δ_y ⊗ δ_z`. -/
theorem smul_tprod_single_mul_smul_tprod_single (a b : k) (x y z x' y' z' : G) :
    a • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1] *
        b • PiTensorProduct.tprod k ![(Pi.single x' 1 : G → k), Pi.single y' 1, Pi.single z' 1] =
      if x = x' ∧ y = y' ∧ z = z' then
        (a * b) • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1]
      else 0 := by
  rw [PiTensorProduct.smul_tprod_mul_smul_tprod, ← PiTensorProduct.tprod_mul_tprod,
    tprod_single_mul_tprod_single]
  split_ifs
  · rfl
  · rw [smul_zero]

omit [Group G] in
/-- The product of `Φ_ω` and `Φ_ω'` is `Φ` of the product of `ω` and `ω'`. -/
theorem assoc_mul (ω ω' : G → G → G → k) :
    assoc k G ω * assoc k G ω' = assoc k G fun x y z => ω x y z * ω' x y z := by
  have key : ∀ x y z : G,
      ω x y z • PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1] *
          assoc k G ω' =
        (ω x y z * ω' x y z) •
          PiTensorProduct.tprod k ![(Pi.single x 1 : G → k), Pi.single y 1, Pi.single z 1] := by
    intro x y z
    rw [assoc, Finset.mul_sum, Finset.sum_eq_single x]
    · rw [Finset.mul_sum, Finset.sum_eq_single y]
      · rw [Finset.mul_sum, Finset.sum_eq_single z]
        · rw [smul_tprod_single_mul_smul_tprod_single, if_pos ⟨rfl, rfl, rfl⟩]
        · intro z' _ hz
          rw [smul_tprod_single_mul_smul_tprod_single, if_neg fun h => hz h.2.2.symm]
        · intro h
          exact absurd (Finset.mem_univ z) h
      · intro y' _ hy
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun z' _ => ?_
        rw [smul_tprod_single_mul_smul_tprod_single, if_neg fun h => hy h.2.1.symm]
      · intro h
        exact absurd (Finset.mem_univ y) h
    · intro x' _ hx
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun z' _ => ?_
      rw [smul_tprod_single_mul_smul_tprod_single, if_neg fun h => hx h.1.symm]
    · intro h
      exact absurd (Finset.mem_univ x) h
  conv_lhs => rw [assoc]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => key x y z

omit [Group G] in
/-- For the constant function `1` the element `Φ_ω` is `1`. -/
theorem assoc_one : assoc k G (fun _ _ _ => (1 : k)) = 1 := by
  rw [assoc]
  simp only [one_smul]
  exact sum_tprod_single

omit [Group G] in
/-- For a function `ω` with invertible values, `Φ_ω` has the inverse `Φ` of the inverse
function. -/
theorem assoc_units_mul (ω : G → G → G → kˣ) :
    assoc k G (fun x y z => (ω x y z : k)) * assoc k G (fun x y z => ((ω x y z)⁻¹ : kˣ)) = 1 ∧
      assoc k G (fun x y z => ((ω x y z)⁻¹ : kˣ)) * assoc k G (fun x y z => (ω x y z : k)) =
        1 := by
  rw [assoc_mul, assoc_mul]
  simp only [Units.mul_inv, Units.inv_mul]
  exact ⟨assoc_one, assoc_one⟩

omit [Group G] in
/-- The inverse of `Φ_ω`, for `ω` with invertible values, is unique. -/
theorem eq_assoc_inv (ω : G → G → G → kˣ) (s : ⨂[k] (_ : Fin 3), (G → k))
    (h : assoc k G (fun x y z => (ω x y z : k)) * s = 1) :
    s = assoc k G (fun x y z => ((ω x y z)⁻¹ : kˣ)) := by
  calc s = assoc k G (fun x y z => ((ω x y z)⁻¹ : kˣ)) *
        (assoc k G (fun x y z => (ω x y z : k)) * s) := by
        rw [← mul_assoc, (assoc_units_mul ω).2, one_mul]
    _ = _ := by rw [h, mul_one]

omit [Fintype G] [DecidableEq G] in
/-- The antipode of functions is an involution. -/
theorem antipode_involutive : Function.Involutive (antipode k G).toLinearMap := fun f => by
  funext g
  simp [antipode_apply]

omit [Fintype G] [DecidableEq G] in
/-- The leg `f ↦ S(f) α₀` at a point, for the antipode `S` of functions. -/
theorem mulRight_comp_antipode_apply (α₀ f : G → k) (g : G) :
    (LinearMap.mulRight k α₀ ∘ₗ (antipode k G).toLinearMap) f g = f g⁻¹ * α₀ g :=
  rfl

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The leg `f ↦ f β₀` at a point. -/
theorem mulRight_apply_apply (β₀ f : G → k) (g : G) :
    LinearMap.mulRight k β₀ f g = f g * β₀ g :=
  rfl

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The identity leg at a point. -/
theorem id_apply_apply (f : G → k) (g : G) :
    (LinearMap.id : (G → k) →ₗ[k] (G → k)) f g = f g * (1 : G → k) g :=
  (mul_one _).symm

omit [Fintype G] [DecidableEq G] in
/-- The leg of the antipode of functions at a point. -/
theorem antipode_apply_apply (f : G → k) (g : G) :
    (antipode k G).toLinearMap f g = f g⁻¹ * (1 : G → k) g :=
  (mul_one _).symm

/-- `∑ S(f₁) α₀ f₂ = f(1) α₀` for the coproduct and the antipode `S` of functions and every
function `α₀`. -/
theorem antipode_mulLegsPlain_comulFin (α₀ f : G → k) :
    FormalSeries.mulLegsPlain k
        ![LinearMap.mulRight k α₀ ∘ₗ (antipode k G).toLinearMap, LinearMap.id] (comulFin k G f) =
      f 1 • α₀ := by
  funext g
  rw [mulLegsPlain_comulFin_apply f _ _ (fun g => g⁻¹) (fun g => g) α₀ 1
    (mulRight_comp_antipode_apply α₀) id_apply_apply, inv_mul_cancel, Pi.one_apply, mul_one]
  rfl

/-- `∑ f₁ β₀ S(f₂) = f(1) β₀` for the coproduct and the antipode `S` of functions and every
function `β₀`. -/
theorem mulLegsPlain_antipode_comulFin (β₀ f : G → k) :
    FormalSeries.mulLegsPlain k ![LinearMap.mulRight k β₀, (antipode k G).toLinearMap]
        (comulFin k G f) =
      f 1 • β₀ := by
  funext g
  rw [mulLegsPlain_comulFin_apply f _ _ (fun g => g) (fun g => g⁻¹) β₀ 1
    (mulRight_apply_apply β₀) antipode_apply_apply, mul_inv_cancel, Pi.one_apply, mul_one]
  rfl

/-- `∑ X β₀ S(Y) α₀ Z = 1` for `Φ_ω = ∑ X ⊗ Y ⊗ Z` and the antipode `S` of functions exactly
when `ω(g, g⁻¹, g) β₀(g) α₀(g) = 1` for all `g`. -/
theorem mulLegsPlain_assoc_eq_one_iff (ω : G → G → G → k) (α₀ β₀ : G → k) :
    FormalSeries.mulLegsPlain k ![LinearMap.mulRight k β₀,
        LinearMap.mulRight k α₀ ∘ₗ (antipode k G).toLinearMap, LinearMap.id] (assoc k G ω) = 1 ↔
      ∀ g : G, ω g g⁻¹ g * (β₀ g * α₀ g) = 1 := by
  rw [funext_iff]
  refine forall_congr' fun g => ?_
  rw [mulLegsPlain_assoc_apply _ _ _ _ (fun g => g) (fun g => g⁻¹) (fun g => g) β₀ α₀ 1
    (mulRight_apply_apply β₀) (mulRight_comp_antipode_apply α₀) id_apply_apply, Pi.one_apply,
    mul_one]

/-- `∑ S(X) α₀ Y β₀ S(Z) = 1` for `Φ_ω = ∑ X ⊗ Y ⊗ Z` and the antipode `S` of functions exactly
when `ω(g⁻¹, g, g⁻¹) α₀(g) β₀(g) = 1` for all `g`. -/
theorem mulLegsPlain_assoc_inv_eq_one_iff (ω : G → G → G → k) (α₀ β₀ : G → k) :
    FormalSeries.mulLegsPlain k ![LinearMap.mulRight k α₀ ∘ₗ (antipode k G).toLinearMap,
        LinearMap.mulRight k β₀, (antipode k G).toLinearMap] (assoc k G ω) = 1 ↔
      ∀ g : G, ω g⁻¹ g g⁻¹ * (α₀ g * β₀ g) = 1 := by
  rw [funext_iff]
  refine forall_congr' fun g => ?_
  rw [mulLegsPlain_assoc_apply _ _ _ _ (fun g => g⁻¹) (fun g => g) (fun g => g⁻¹) α₀ β₀ 1
    (mulRight_comp_antipode_apply α₀) (mulRight_apply_apply β₀) antipode_apply_apply,
    Pi.one_apply, mul_one]

end Hadic.FunctionMonoid

namespace Hadic.FunctionMonoid

/-- For a normalised 3-cocycle `ω` of a group with values in a commutative group,
`ω(g, g⁻¹, g) ω(g⁻¹, g, g⁻¹) = 1`. -/
theorem cocycle_mul_inv {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M)
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (hω1 : ∀ g h : G, ω g 1 h = 1) (g : G) : ω g g⁻¹ g * ω g⁻¹ g g⁻¹ = 1 := by
  have hl : ∀ g h : G, ω 1 g h = 1 := fun g h => by
    have h1 := hω 1 1 g h
    rw [one_mul, one_mul, hω1, hω1, one_mul, mul_one] at h1
    exact (mul_eq_left.1 h1.symm)
  have hr : ∀ g h : G, ω g h 1 = 1 := fun g h => by
    have h1 := hω g h 1 1
    rw [mul_one, mul_one, hω1, hω1, mul_one, one_mul] at h1
    exact (mul_eq_left.1 h1.symm)
  have h1 := hω g g⁻¹ g g⁻¹
  rw [mul_inv_cancel, inv_mul_cancel, hl, hr, hω1, mul_one, mul_one] at h1
  exact h1.symm

variable (k : Type*) [CommRing k]

/-- The 3-cocycle of the group `{1, -1}` with two elements, with values in the units of `k`,
that is `-1` at `(-1, -1, -1)` and `1` elsewhere. -/
def signCocycle : ℤˣ → ℤˣ → ℤˣ → kˣ :=
  fun a b c => if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1

/-- The function `signCocycle` is a 3-cocycle. -/
theorem signCocycle_mul (g₁ g₂ g₃ g₄ : ℤˣ) :
    signCocycle k (g₁ * g₂) g₃ g₄ * signCocycle k g₁ g₂ (g₃ * g₄) =
      signCocycle k g₁ g₂ g₃ * signCocycle k g₁ (g₂ * g₃) g₄ * signCocycle k g₂ g₃ g₄ := by
  rcases Int.units_eq_one_or g₁ with rfl | rfl <;> rcases Int.units_eq_one_or g₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or g₃ with rfl | rfl <;>
    rcases Int.units_eq_one_or g₄ with rfl | rfl <;>
    simp [signCocycle]

/-- The 3-cocycle `signCocycle` is normalised. -/
theorem signCocycle_one (g h : ℤˣ) : signCocycle k g 1 h = 1 := by
  simp [signCocycle]

variable {k}

/-- The 3-cocycle of the cyclic group of order three given by a cube root of unity `ζ` of `k`:
for the representatives `0 ≤ a, b, c < 3` of three classes, `ω(a, b, c) = ζ ^ a` when
`b + c ≥ 3`, and `1` otherwise. -/
def cubeCocycle (ζ : kˣ) :
    Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → kˣ :=
  fun a b c => ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3))

/-- The function `cubeCocycle ζ` is a 3-cocycle when `ζ ^ 3 = 1`. -/
theorem cubeCocycle_mul {ζ : kˣ} (hζ : ζ ^ 3 = 1) (g₁ g₂ g₃ g₄ : Multiplicative (ZMod 3)) :
    cubeCocycle ζ (g₁ * g₂) g₃ g₄ * cubeCocycle ζ g₁ g₂ (g₃ * g₄) =
      cubeCocycle ζ g₁ g₂ g₃ * cubeCocycle ζ g₁ (g₂ * g₃) g₄ * cubeCocycle ζ g₂ g₃ g₄ := by
  have key : ∀ a b c d : ZMod 3,
      ((a + b).val * ((c.val + d.val) / 3) + a.val * ((b.val + (c + d).val) / 3)) % 3 =
        (a.val * ((b.val + c.val) / 3) + a.val * (((b + c).val + d.val) / 3) +
          b.val * ((c.val + d.val) / 3)) % 3 := by decide
  simp only [cubeCocycle, ← pow_add]
  rw [pow_eq_pow_mod _ hζ, pow_eq_pow_mod (_ + _ + _) hζ]
  exact congrArg (ζ ^ ·) (key g₁.toAdd g₂.toAdd g₃.toAdd g₄.toAdd)

/-- The 3-cocycle `cubeCocycle ζ` is normalised. -/
theorem cubeCocycle_one (ζ : kˣ) (g h : Multiplicative (ZMod 3)) : cubeCocycle ζ g 1 h = 1 := by
  have key : ∀ c : ZMod 3, ((0 : ZMod 3).val + c.val) / 3 = 0 := by decide
  rw [cubeCocycle, toAdd_one, key, mul_zero, pow_zero]

/-- At the generator `g` of the cyclic group of order three, the value `ω(g, g⁻¹, g)` of
`cubeCocycle ζ` is `ζ`. -/
theorem cubeCocycle_generator (ζ : kˣ) :
    cubeCocycle ζ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹ (Multiplicative.ofAdd 1) =
      ζ := by
  have h : ((Multiplicative.ofAdd (1 : ZMod 3)).toAdd.val *
      ((((Multiplicative.ofAdd (1 : ZMod 3))⁻¹).toAdd.val +
        (Multiplicative.ofAdd (1 : ZMod 3)).toAdd.val) / 3)) = 1 := by decide
  rw [cubeCocycle, h, pow_one]

end Hadic.FunctionMonoid

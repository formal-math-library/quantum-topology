/-
Closures in the h-adic topology under linear maps, and the closure of a subalgebra under the
extension of a bilinear map to the completed tensor square.
-/
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.Linear

/-!
# Closures under linear maps

Let `k` be a commutative ring and `h = X` the variable of `k⟦X⟧`.  The closure `Hadic.closure` of
a submodule for the `h`-adic topology is closed, and a linear map carries the closure of a
submodule into the closure of any submodule that contains the image of the submodule.  For a
subalgebra `B` of a complete algebra `A`, a bilinear map `φ` on `A` that sends `B × B` into the
closure of `B` extends to the completed tensor square, and the extension sends the closure of
the span of the tensors `x ⊗̂ y`, with `x` and `y` in `B`, into the closure of `B`.

* `Hadic.mem_closure_of_forall_exists_sub_eq_smul`: the closure is closed.
* `Hadic.map_mem_closure_of_mem_closure`: images of closures under linear maps.
* `Hadic.mul_mul_mem_closure`: `b g b'` lies in the closure of a subalgebra `B` for `b`, `b'` in
  `B` and `g` in the closure.
* `Hadic.completionLinearLift_lift_mem_closure`: the extension of a bilinear map.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

section Module

variable {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [AddCommGroup W] [Module k⟦X⟧ W]

/-- The closure of a submodule is closed: an element that is approximated to every order by
elements of the closure lies in the closure. -/
theorem mem_closure_of_forall_exists_sub_eq_smul {U : Submodule k⟦X⟧ V} {x : V}
    (h : ∀ n : ℕ, ∃ w ∈ closure k U, ∃ y : V, x - w = (X ^ n : k⟦X⟧) • y) :
    x ∈ closure k U := by
  intro n
  obtain ⟨w, hw, y, hy⟩ := h n
  obtain ⟨u, hu, z, hz⟩ := hw n
  exact ⟨u, hu, y + z, by rw [smul_add, ← hy, ← hz]; abel⟩

/-- A linear map that sends a submodule `U` into the closure of a submodule `U'` sends the
closure of `U` into the closure of `U'`. -/
theorem map_mem_closure_of_mem_closure (F : V →ₗ[k⟦X⟧] W) {U : Submodule k⟦X⟧ V}
    {U' : Submodule k⟦X⟧ W} (hF : ∀ u ∈ U, F u ∈ closure k U') {x : V}
    (hx : x ∈ closure k U) : F x ∈ closure k U' := by
  refine mem_closure_of_forall_exists_sub_eq_smul k fun n => ?_
  obtain ⟨u, hu, y, hy⟩ := hx n
  exact ⟨F u, hF u hu, F y, by rw [← map_sub, hy, map_smul]⟩

end Module

section Algebra

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- For elements `b`, `b'` of a subalgebra `B` and an element `g` of the closure of `B`, the
product `b g b'` lies in the closure of `B`. -/
theorem mul_mul_mem_closure {B : Subalgebra k⟦X⟧ A} {b b' g : A} (hb : b ∈ B) (hb' : b' ∈ B)
    (hg : g ∈ closure k (Subalgebra.toSubmodule B)) :
    b * g * b' ∈ closure k (Subalgebra.toSubmodule B) := by
  intro n
  obtain ⟨w, hw, y, hy⟩ := hg n
  refine ⟨b * w * b', B.mul_mem (B.mul_mem hb hw) hb', b * y * b', ?_⟩
  rw [← sub_mul, ← mul_sub, hy, mul_smul_comm, smul_mul_assoc]

/-- Let `φ` be a bilinear map on a complete algebra `A` that sends pairs of elements of a
subalgebra `B` into the closure of `B`.  Its extension to the completed tensor square sends the
closure of the span of the tensors `x ⊗̂ y`, with `x` and `y` in `B`, into the closure of `B`. -/
theorem completionLinearLift_lift_mem_closure [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {B : Subalgebra k⟦X⟧ A} (φ : A →ₗ[k⟦X⟧] A →ₗ[k⟦X⟧] A)
    (hφ : ∀ x ∈ B, ∀ y ∈ B, φ x y ∈ closure k (Subalgebra.toSubmodule B))
    {R : completedTensor k A A}
    (hR : R ∈ closure k (Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z})) :
    completionLinearLift k (TensorProduct.lift φ) R ∈ closure k (Subalgebra.toSubmodule B) := by
  have hle : Submodule.span k⟦X⟧ {z | ∃ x ∈ B, ∃ y ∈ B, tmul k x y = z} ≤
      (closure k (Subalgebra.toSubmodule B)).comap
        (completionLinearLift k (TensorProduct.lift φ)) := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, completionLinearLift_lift_tmul]
    exact hφ x hx y hy
  exact map_mem_closure_of_mem_closure k _ (fun u hu => hle hu) hR

end Algebra

end Hadic

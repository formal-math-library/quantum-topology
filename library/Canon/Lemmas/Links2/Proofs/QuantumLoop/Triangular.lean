import Canon.Lemmas.Links2.QuantumLoop.Borel

/-!
# Triangular products in the proofs about the Borel algebra

The proofs about the category `O` work in any algebra `A` with a map `π` from the quantum affine
algebra that sends `c^{1/2}` to `1`, that is, with a map `f` from the quantum loop algebra.  They
use the polynomials in the images of the `k_i^{±1}` and the `h_{i,r}`, `r ≥ 1`, and the span of
triangular products.  In finite type, for `q` not a root of unity, these are the images under `f` of
the Cartan part of the Borel algebra and of the triangular decomposition.

## Main results

* `Published2.Links.QuantumLoop.cartanPos_comp_toLoop`: the Cartan polynomials.
* `Published2.Links.QuantumLoop.triangular_comp_toLoop`: the span of the triangular products.
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.CategoryO
open Published2.QuantumLoop.Borel

namespace Published2.Links.QuantumLoop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B]
  [Algebra ℂ B] (π : QuantumAffine C q →ₐ[ℂ] A) (f : A →ₐ[ℂ] B)

/-- The image of the Cartan polynomials under an algebra map. -/
theorem map_cartanPos : (cartanPos π).map f = cartanPos (f.comp π) := by
  rw [cartanPos, AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

/-- The image of the positive polynomials under an algebra map. -/
theorem map_positive : (positive π).map f = positive (f.comp π) := by
  rw [positive, AlgHom.map_adjoin, ← Set.range_comp]
  rfl

/-- Lowering commutes with an algebra map. -/
theorem map_adLower (l : I) (y : A) :
    f (_root_.QuantumAffine.adLower (π (x C q (-1) l 0)) (kImage π l) y) =
      _root_.QuantumAffine.adLower (f.comp π (x C q (-1) l 0)) (kImage (f.comp π) l) (f y) := by
  simp only [_root_.QuantumAffine.adLower_apply, kImage_inv_val, kImage_val, map_sub, map_mul,
    AlgHom.comp_apply]

/-- The image of the negative vectors under an algebra map. -/
theorem map_negative [DecidableEq I] :
    (negative π).map f.toLinearMap = negative (f.comp π) := by
  rw [negative, Submodule.map_span]
  refine congrArg (Submodule.span ℂ) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨y, ⟨β, n, hy⟩, rfl⟩
    refine ⟨β, n, ?_⟩
    rw [AlgHom.toLinearMap_apply]
    induction hy with
    | one => exact (map_one f).symm ▸ .one
    | gen i m => exact .gen i m
    | down l _ ih => exact map_adLower π f l _ ▸ .down l ih
    | mul _ _ ih ih' => exact (map_mul f _ _).symm ▸ .mul ih ih'
  · rintro ⟨β, n, hz⟩
    suffices h : ∃ y, NegMonomial π β n y ∧ f y = z from
      h.elim fun y hy => ⟨y, ⟨β, n, hy.1⟩, hy.2⟩
    induction hz with
    | one => exact ⟨1, .one, map_one f⟩
    | gen i m => exact ⟨_, .gen i m, rfl⟩
    | down l _ ih =>
      obtain ⟨y, hy, rfl⟩ := ih
      exact ⟨_, .down l hy, map_adLower π f l y⟩
    | mul _ _ ih ih' =>
      obtain ⟨y, hy, rfl⟩ := ih
      obtain ⟨y', hy', rfl⟩ := ih'
      exact ⟨_, .mul hy hy', map_mul f y y'⟩

/-- The image of the triangular products under an algebra map. -/
theorem map_triangular [DecidableEq I] :
    (triangular π).map f.toLinearMap = triangular (f.comp π) := by
  rw [triangular, Submodule.map_mul, Submodule.map_mul, map_negative, ← Subalgebra.map_toSubmodule,
    ← Subalgebra.map_toSubmodule, map_cartanPos, map_positive]
  rfl

variable [Fintype I] [DecidableEq I]

/-- **The Cartan polynomials** are the images of the elements of the Cartan part of the Borel
algebra. -/
theorem cartanPos_comp_toLoop (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (f : QuantumLoop C q →ₐ[ℂ] A) :
    cartanPos (f.comp (toLoop C q)) = (triangularPart C q 0).map (f.comp (borel C q).val) := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  rw [← map_cartanPos, ← Subalgebra.map_map]
  refine congrArg (Subalgebra.map f) (le_antisymm (fun a ha => ?_) ?_)
  · exact ⟨⟨a, cartanPos_le_borel (borelModes hqi hC hind) ha⟩,
      (mem_triangularPart_zero hq).2 ha, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact (mem_triangularPart_zero hq).1 hb

/-- **The span of the triangular products** is the image of the triangular decomposition of the
Borel algebra. -/
theorem triangular_comp_toLoop (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (f : QuantumLoop C q →ₐ[ℂ] A) :
    triangular (f.comp (toLoop C q)) =
      (LinearMap.range (triangularMul C q)).map (f.comp (borel C q).val).toLinearMap := by
  have hB := borelModes (not_isOfFinOrder_qPow (C := C) hq) hC hind
  have h : triangular (toLoop C q) = Subalgebra.toSubmodule (borel C q) := by
    refine le_antisymm (Submodule.mul_le.2 fun y hy w hw => ?_) (borel_le_triangular C q)
    refine (borel C q).mul_mem (hB.negative_le hy) ((Submodule.mul_le (P :=
      Subalgebra.toSubmodule (borel C q))).2 (fun a ha z hz => ?_) hw)
    exact (borel C q).mul_mem (cartanPos_le_borel hB ha) (positive_le_borel hB hz)
  rw [range_triangularMul hC hind hq, ← map_triangular, h]
  exact Submodule.ext fun a => ⟨fun ⟨b, hb, e⟩ => ⟨⟨b, hb⟩, trivial, e⟩,
    fun ⟨b, _, e⟩ => ⟨b, b.2, e⟩⟩

end Published2.Links.QuantumLoop

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Tactic.Abel

/-!
# The homogeneous parts of a linear map

Let `A` and `B` be vector spaces with bases whose elements have degrees in a group.  A linear map
from `A` to `B` has a part in every degree, which takes a basis element of degree `s` to the part
of its image in degree `s + t`.

## Main definitions

* `FurtherTheorems.TangleCobordism.HasDegreeIn`: homogeneous vectors.
* `FurtherTheorems.TangleCobordism.mapPart`: the part of a linear map in one degree.
-/

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {k A B C X Y Z T : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup C] [Module k C] (α : Module.Basis X k A)
  (a : X → T) (β : Module.Basis Y k B) (b : Y → T) (γ : Module.Basis Z k C) (c : Z → T)

/-- The vector is homogeneous of degree `t`: the basis elements in it have this degree. -/
def HasDegreeIn (t : T) (v : A) : Prop := ∀ x, α.repr v x ≠ 0 → a x = t

open Classical in
/-- The part of a vector in one degree. -/
def vectorPart (t : T) : A →ₗ[k] A := α.constr k fun x => if a x = t then α x else 0

/-- The part of a linear map in one degree. -/
def mapPart [Add T] (t : T) (f : A →ₗ[k] B) : A →ₗ[k] B :=
  α.constr k fun x => vectorPart β b (a x + t) (f (α x))

variable {α a β b γ c}

theorem hasDegreeIn_basis (x : X) : HasDegreeIn α a (a x) (α x) := fun y hy => by
  classical
  rw [Module.Basis.repr_self, Finsupp.single_apply] at hy
  split at hy
  · next h => rw [h]
  · exact absurd rfl hy

theorem HasDegreeIn.add {t : T} {v w : A} (hv : HasDegreeIn α a t v) (hw : HasDegreeIn α a t w) :
    HasDegreeIn α a t (v + w) := fun x hx => by
  by_cases h : α.repr v x = 0
  · exact hw x fun h' => hx (by rw [map_add, Finsupp.add_apply, h, h', add_zero])
  · exact hv x h

theorem HasDegreeIn.smul {t : T} {v : A} (hv : HasDegreeIn α a t v) (r : k) :
    HasDegreeIn α a t (r • v) := fun x hx =>
  hv x fun h => hx (by rw [map_smul, Finsupp.smul_apply, h, smul_zero])

theorem repr_vectorPart (t : T) (v : A) (x : X) :
    α.repr (vectorPart α a t v) x = open Classical in if a x = t then α.repr v x else 0 := by
  classical
  have h : Finsupp.lapply x ∘ₗ α.repr.toLinearMap ∘ₗ vectorPart α a t =
      if a x = t then Finsupp.lapply x ∘ₗ α.repr.toLinearMap else 0 := by
    refine α.ext fun y => ?_
    simp only [LinearMap.comp_apply, vectorPart, Module.Basis.constr_basis, LinearEquiv.coe_coe,
      Finsupp.lapply_apply]
    by_cases hy : y = x
    · subst hy
      by_cases h : a y = t
      · rw [if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h, map_zero]
        rfl
    · have : α.repr (α y) x = 0 := by
        rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg hy]
      by_cases h : a x = t
      · rw [if_pos h]
        split
        · rfl
        · simp [hy]
      · rw [if_neg h]
        split
        · exact this
        · simp
  have := LinearMap.congr_fun h v
  refine this.trans ?_
  split <;> rfl

theorem hasDegreeIn_vectorPart (t : T) (v : A) : HasDegreeIn α a t (vectorPart α a t v) :=
  fun x hx => by
    classical
    rw [repr_vectorPart] at hx
    by_contra h
    exact hx (if_neg h)

open Classical in
theorem HasDegreeIn.vectorPart_eq {t : T} {v : A} (hv : HasDegreeIn α a t v) (s : T) :
    vectorPart α a s v = if t = s then v else 0 := by
  refine α.repr.injective (Finsupp.ext fun x => ?_)
  rw [repr_vectorPart]
  by_cases hx : α.repr v x = 0
  · rw [hx, ite_self]
    split
    · exact hx.symm
    · simp
  · rw [hv x hx]
    split
    · rfl
    · simp

variable [AddCommGroup T]

/-- The part of a map on a homogeneous vector. -/
theorem HasDegreeIn.mapPart_apply {s : T} {v : A} (hv : HasDegreeIn α a s v) (t : T)
    (f : A →ₗ[k] B) : mapPart α a β b t f v = vectorPart β b (s + t) (f v) := by
  rw [← α.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul, map_smul, map_smul, mapPart, Module.Basis.constr_basis,
    hv x (Finsupp.mem_support_iff.1 hx)]

/-- The part of a map is homogeneous. -/
theorem HasDegreeIn.mapPart {s : T} {v : A} (hv : HasDegreeIn α a s v) (t : T) (f : A →ₗ[k] B) :
    HasDegreeIn β b (s + t) (mapPart α a β b t f v) := by
  rw [hv.mapPart_apply]
  exact hasDegreeIn_vectorPart _ _

/-- A homogeneous map takes parts to parts. -/
theorem vectorPart_map {r : T} {g : A →ₗ[k] B}
    (hg : ∀ s v, HasDegreeIn α a s v → HasDegreeIn β b (s + r) (g v)) (s : T) (v : A) :
    vectorPart β b (s + r) (g v) = g (vectorPart α a s v) := by
  classical
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  refine LinearMap.congr_fun (α.ext fun x => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (hg _ _ (hasDegreeIn_basis x)).vectorPart_eq,
    (hasDegreeIn_basis x).vectorPart_eq]
  by_cases h : a x = s
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg fun e => h (add_right_cancel e), map_zero]

/-- A homogeneous map is its part in its degree. -/
theorem mapPart_eq_self {t : T} {f : A →ₗ[k] B}
    (hf : ∀ s v, HasDegreeIn α a s v → HasDegreeIn β b (s + t) (f v)) :
    mapPart α a β b t f = f := α.ext fun x => by
  classical
  rw [(hasDegreeIn_basis x).mapPart_apply, (hf _ _ (hasDegreeIn_basis x)).vectorPart_eq,
    if_pos rfl]

/-- The parts of the composite with a homogeneous map on the left. -/
theorem mapPart_comp_left {r : T} {g : B →ₗ[k] C}
    (hg : ∀ s v, HasDegreeIn β b s v → HasDegreeIn γ c (s + r) (g v)) (t : T) (f : A →ₗ[k] B) :
    mapPart α a γ c (t + r) (g ∘ₗ f) = g ∘ₗ mapPart α a β b t f := α.ext fun x => by
  rw [(hasDegreeIn_basis x).mapPart_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    (hasDegreeIn_basis x).mapPart_apply, ← add_assoc, vectorPart_map hg]

/-- The parts of the composite with a homogeneous map on the right. -/
theorem mapPart_comp_right {r : T} {g : A →ₗ[k] B}
    (hg : ∀ s v, HasDegreeIn α a s v → HasDegreeIn β b (s + r) (g v)) (t : T) (f : B →ₗ[k] C) :
    mapPart α a γ c (r + t) (f ∘ₗ g) = mapPart β b γ c t f ∘ₗ g := α.ext fun x => by
  rw [(hasDegreeIn_basis x).mapPart_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    (hg _ _ (hasDegreeIn_basis x)).mapPart_apply, add_assoc]

theorem mapPart_add (t : T) (f g : A →ₗ[k] B) :
    mapPart α a β b t (f + g) = mapPart α a β b t f + mapPart α a β b t g := α.ext fun x => by
  rw [LinearMap.add_apply]
  simp only [(hasDegreeIn_basis x).mapPart_apply, LinearMap.add_apply, map_add]

theorem mapPart_smul (t : T) (r : ℤ) (f : A →ₗ[k] B) :
    mapPart α a β b t (r • f) = r • mapPart α a β b t f := α.ext fun x => by
  rw [LinearMap.smul_apply]
  simp only [(hasDegreeIn_basis x).mapPart_apply, LinearMap.smul_apply, map_zsmul]

theorem mapPart_sub (t : T) (f g : A →ₗ[k] B) :
    mapPart α a β b t (f - g) = mapPart α a β b t f - mapPart α a β b t g := α.ext fun x => by
  rw [LinearMap.sub_apply]
  simp only [(hasDegreeIn_basis x).mapPart_apply, LinearMap.sub_apply, map_sub]

/-- A basis element in the image of a vector under a part of a map comes from one in the vector. -/
theorem exists_of_repr_mapPart_ne_zero {t : T} {f : A →ₗ[k] B} {v : A} {y : Y}
    (h : β.repr (mapPart α a β b t f v) y ≠ 0) :
    ∃ x, α.repr v x ≠ 0 ∧ b y = a x + t ∧ β.repr (f (α x)) y ≠ 0 := by
  classical
  rw [mapPart, α.constr_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨x, hx, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Finsupp.smul_apply, repr_vectorPart] at hy
  split_ifs at hy with hb
  · exact ⟨x, Finsupp.mem_support_iff.1 hx, hb, right_ne_zero_of_smul hy⟩
  · exact absurd (smul_zero _) hy

/-- When two maps do not lower degrees, the part of degree zero of their composite is that of their
parts of degree zero. -/
theorem mapPart_comp [PartialOrder T] {f : A →ₗ[k] B} {g : B →ₗ[k] C}
    (hf : ∀ x y, β.repr (f (α x)) y ≠ 0 → a x ≤ b y)
    (hg : ∀ y z, γ.repr (g (β y)) z ≠ 0 → b y ≤ c z) :
    mapPart α a γ c 0 (g ∘ₗ f) = mapPart β b γ c 0 g ∘ₗ mapPart α a β b 0 f := α.ext fun x => by
  classical
  rw [(hasDegreeIn_basis x).mapPart_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    (hasDegreeIn_basis x).mapPart_apply, add_zero]
  have hw := hf x
  generalize f (α x) = w at hw
  rw [← β.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun y hy => congrArg _ ?_
  rw [(hasDegreeIn_basis y).vectorPart_eq]
  split_ifs with h
  · rw [(hasDegreeIn_basis y).mapPart_apply, add_zero, h]
  · refine γ.repr.injective (Finsupp.ext fun z => ?_)
    rw [repr_vectorPart, map_zero, map_zero]
    split_ifs with hz
    · by_contra h'
      exact h (le_antisymm (hz ▸ hg y z h') (hw y (Finsupp.mem_support_iff.1 hy)))
    · rfl

end FurtherTheorems.TangleCobordism

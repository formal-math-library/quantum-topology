import Canon.Lemmas.FusionRules.Line
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The lines of a group

For a field `k` and a group `G` the spaces `W^x_l = Line k (x = l.prod)`, for an element `x` and
a list `l` of elements of `G`, are the spaces of morphisms from `x` to the tensor product of `l`
in the category of `G`-graded vector spaces over `k`: `k` if `x` is the product of `l`, and zero
otherwise. This file has the identifications between them that cut a list into pieces, turn it
round and remove a `1` at its end.

## Main definitions

* `FusionRules.vecSpace k G x l`: the space `W^x_l`, as a vector space of finite dimension.
* `FusionRules.vecSplit`, `FusionRules.vecSplitTwo`, `FusionRules.vecRotate`,
  `FusionRules.vecDeleteOne`: the identifications `W^x_{l₁l₂l₃} ≅ ⊕_y W^x_{l₁yl₃} ⊗ W^y_{l₂}`,
  `W^x_{l₁l₂} ≅ ⊕_{y,z} W^x_{yz} ⊗ W^y_{l₁} ⊗ W^z_{l₂}`, `W^x_{yl} ≅ W^{y⁻¹}_{lx⁻¹}` and
  `W^x_{l1} ≅ W^x_l`.
* `FusionRules.vecSingle`, `FusionRules.vecNil`: the identifications `W^x_{(x)} ≅ k` and
  `W^1_∅ ≅ k`.
* `FusionRules.vecCode`: the cyclic sequence `(x⁻¹, l)` and the scalar of a vector of `W^x_l`.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

universe w

variable (k : Type w) [Field k] (G : Type*) [Group G]

/-- The space `W^x_l` of a group: `k` if `x` is the product of `l`, zero otherwise. -/
noncomputable abbrev vecSpace (x : G) (l : List G) : FGModuleCat.{w} k :=
  FGModuleCat.of k (Line k (x = l.prod))

variable {k G}

/-- The space `vecSpace k G x l` has dimension `1` if `x` is the product of `l`, and `0` otherwise.
-/
theorem finrank_vecSpace [DecidableEq G] (x : G) (l : List G) :
    Module.finrank k (vecSpace k G x l) = if x = l.prod then 1 else 0 := by
  classical
  exact (Line.finrank_eq (x = l.prod)).trans (by congr)

/-- The identification `W^x_{l₁l₂l₃} ≅ ⊕_y W^x_{l₁yl₃} ⊗ W^y_{l₂}` of a group: a vector `v` goes
to `v ⊗ 1` in the summand of the product `y` of `l₂`. -/
noncomputable def vecSplit [DecidableEq G] (x : G) (l₁ l₂ l₃ : List G) :
    vecSpace k G x (l₁ ++ l₂ ++ l₃) ≃ₗ[k]
      ⨁ y, vecSpace k G x (l₁ ++ y :: l₃) ⊗[k] vecSpace k G y l₂ :=
  Line.sumTensor (x = (l₁ ++ l₂ ++ l₃).prod) (fun y => x = (l₁ ++ y :: l₃).prod)
    (fun y => y = l₂.prod) l₂.prod (fun _ => Iff.rfl)
    (by simp only [List.prod_append, List.prod_cons, mul_assoc])

/-- The component at `y` of `vecSplit x l₁ l₂ l₃ v` is the scalar `v` times the tensor of the unit
vectors of the two lines of the summand at `y`. -/
theorem component_vecSplit [DecidableEq G] (x : G) (l₁ l₂ l₃ : List G) (y : G)
    (v : vecSpace k G x (l₁ ++ l₂ ++ l₃)) :
    DirectSum.component k G (fun y => vecSpace k G x (l₁ ++ y :: l₃) ⊗[k] vecSpace k G y l₂) y
        (vecSplit x l₁ l₂ l₃ v) =
      Line.val (x = (l₁ ++ l₂ ++ l₃).prod) v •
        (Line.unit k (x = (l₁ ++ y :: l₃).prod) ⊗ₜ[k] Line.unit k (y = l₂.prod)) :=
  Line.component_sumTensor (r := x = (l₁ ++ l₂ ++ l₃).prod)
    (p := fun y => x = (l₁ ++ y :: l₃).prod) (q := fun y => y = l₂.prod) (i₀ := l₂.prod)
    (fun _ => Iff.rfl) (by simp only [List.prod_append, List.prod_cons, mul_assoc]) y v

/-- The identification `W^x_{l₁l₂} ≅ ⊕_{y,z} W^x_{yz} ⊗ W^y_{l₁} ⊗ W^z_{l₂}` of a group: a vector
`v` goes to `v ⊗ 1 ⊗ 1` in the summand of the products `y` of `l₁` and `z` of `l₂`. -/
noncomputable def vecSplitTwo [DecidableEq G] (x : G) (l₁ l₂ : List G) :
    vecSpace k G x (l₁ ++ l₂) ≃ₗ[k]
      ⨁ p : G × G, (vecSpace k G x [p.1, p.2] ⊗[k] vecSpace k G p.1 l₁) ⊗[k] vecSpace k G p.2 l₂ :=
  Line.sumTensor₃ (x = (l₁ ++ l₂).prod) (fun p : G × G => x = [p.1, p.2].prod)
    (fun p => p.1 = l₁.prod) (fun p => p.2 = l₂.prod) (l₁.prod, l₂.prod)
    (fun p => by rw [Prod.ext_iff]) (by simp [List.prod_append])

/-- The component at `(y, z)` of `vecSplitTwo x l₁ l₂ v` is the scalar `v` times the tensor of the
unit vectors of the three lines of the summand at `(y, z)`. -/
theorem component_vecSplitTwo [DecidableEq G] (x : G) (l₁ l₂ : List G) (y z : G)
    (v : vecSpace k G x (l₁ ++ l₂)) :
    DirectSum.component k (G × G)
        (fun p => (vecSpace k G x [p.1, p.2] ⊗[k] vecSpace k G p.1 l₁) ⊗[k] vecSpace k G p.2 l₂)
        (y, z) (vecSplitTwo x l₁ l₂ v) =
      Line.val (x = (l₁ ++ l₂).prod) v •
        ((Line.unit k (x = [y, z].prod) ⊗ₜ[k] Line.unit k (y = l₁.prod)) ⊗ₜ[k]
          Line.unit k (z = l₂.prod)) :=
  Line.component_sumTensor₃ (r := x = (l₁ ++ l₂).prod) (p := fun p : G × G => x = [p.1, p.2].prod)
    (q := fun p => p.1 = l₁.prod) (s := fun p => p.2 = l₂.prod) (i₀ := (l₁.prod, l₂.prod))
    (fun p => by rw [Prod.ext_iff]) (by simp [List.prod_append]) (y, z) v

/-- An element `x` is the product of `y :: l` exactly when `y⁻¹` is the product of `l ++ [x⁻¹]`. -/
theorem rotate_iff (x y : G) (l : List G) : x = (y :: l).prod ↔ y⁻¹ = (l ++ [x⁻¹]).prod := by
  rw [List.prod_cons, List.prod_append, List.prod_singleton, eq_mul_inv_iff_mul_eq,
    inv_mul_eq_iff_eq_mul]

/-- The identification `W^x_{yl} ≅ W^{y⁻¹}_{lx⁻¹}` of a group. -/
noncomputable def vecRotate (x y : G) (l : List G) :
    vecSpace k G x (y :: l) ≃ₗ[k] vecSpace k G y⁻¹ (l ++ [x⁻¹]) :=
  Line.congr (rotate_iff x y l)

/-- The rotation `vecRotate x y l` sends a vector `v` to the scalar `v` times the unit vector of its
target line. -/
theorem vecRotate_apply (x y : G) (l : List G) (v : vecSpace k G x (y :: l)) :
    vecRotate x y l v =
      Line.val (x = (y :: l).prod) v • Line.unit k (y⁻¹ = (l ++ [x⁻¹]).prod) :=
  Line.eq_smul_unit (Line.congr (rotate_iff x y l) v)

/-- The identification `W^x_{l1} ≅ W^x_l` of a group. -/
noncomputable def vecDeleteOne (x : G) (l : List G) :
    vecSpace k G x (l ++ [1]) ≃ₗ[k] vecSpace k G x l :=
  Line.congr (by simp [List.prod_append])

/-- The vector `vecDeleteOne x l v` is the same scalar as `v`. -/
theorem val_vecDeleteOne (x : G) (l : List G) (v : vecSpace k G x (l ++ [1])) :
    Line.val (x = l.prod) (vecDeleteOne x l v) = Line.val (x = (l ++ [1]).prod) v :=
  rfl

/-- The identification `W^x_{(x)} ≅ k` of a group. -/
noncomputable def vecSingle (x : G) : vecSpace k G x [x] ≃ₗ[k] k :=
  Line.equivSelf (List.prod_singleton).symm

/-- The inverse of `vecSingle x` sends `1` to the unit vector of the line `vecSpace k G x [x]`. -/
theorem vecSingle_symm_one (x : G) : (vecSingle x).symm 1 = Line.unit k (x = [x].prod) :=
  Line.equivSelf_symm_one _

/-- The identification `W^1_∅ ≅ k` of a group. -/
noncomputable def vecNil : vecSpace k G 1 [] ≃ₗ[k] k :=
  Line.equivSelf List.prod_nil.symm

/-- The inverse of `vecNil` sends `1` to the unit vector of the line `vecSpace k G 1 []`. -/
theorem vecNil_symm_one :
    (vecNil (k := k) (G := G)).symm 1 = Line.unit k ((1 : G) = ([] : List G).prod) :=
  Line.equivSelf_symm_one _

/-- The cyclic sequence `(x⁻¹, l)` and the scalar that a vector of `W^x_l` is, for a vector of
the spaces of a group. -/
noncomputable def vecCode (s : Σ (x : G) (l : List G), vecSpace k G x l) : List G × k :=
  (s.1⁻¹ :: s.2.1, Line.val (s.1 = s.2.1.prod) s.2.2)

/-- The map `vecCode` is injective. -/
theorem vecCode_injective : Function.Injective (vecCode (k := k) (G := G)) := by
  rintro ⟨x, l, v⟩ ⟨x', l', v'⟩ h
  simp only [vecCode, Prod.mk.injEq, List.cons.injEq, inv_inj] at h
  obtain ⟨⟨rfl, rfl⟩, hv⟩ := h
  rw [show v = v' from Subtype.ext hv]

end FusionRules

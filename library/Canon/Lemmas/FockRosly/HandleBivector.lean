/-
The Fock–Rosly bracket of a graph with one vertex by the bivector of its handles.
-/
import Canon.FockRosly.Bracket

/-!
# The Fock–Rosly bracket of handles

In a ciliated graph with one vertex the edges are handles.  Let each start at its first half-edge.
Then the Fock–Rosly bracket is that of the bivector `∑_e π_STS + ∑_(e<f) (π_ef - π_fe)` of
Ben-Zvi, Brochier and Jordan: for `ρ` and `t` the antisymmetric and the symmetric part of `r`,
`π_STS = ρ^(ad,ad) + t^(r,l) - t^(l,r)`, and `π_ef` is `r^(ad,ad)` for unlinked handles,
`r^(ad,ad) + 2 t^(r,l)` for linked and `r^(ad,ad) - 2 t^(r,r) + 2 t^(r,l)` for nested ones.

## Main definitions

* `Combinatorics.CiliatedGraph.handleBivector`: the value of this bivector.

## Main results

* `Combinatorics.CiliatedGraph.isFockRoslyBracket_iff_handleBivector`
-/

noncomputable section

open TensorProduct LinearAlgebraicGroup

namespace Combinatorics.CiliatedGraph

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {n : Type*} [Fintype n]
  [DecidableEq n] (G : Subgroup (GL n ℂ))

section Value

variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℂ 𝔤]

/-- The value of a 2-tensor on two linear forms. -/
def tensorValue (φ ψ : 𝔤 →ₗ[ℂ] ℂ) : 𝔤 ⊗[ℂ] 𝔤 →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ ψ)

@[simp]
theorem tensorValue_tmul (φ ψ : 𝔤 →ₗ[ℂ] ℂ) (x y : 𝔤) :
    tensorValue φ ψ (x ⊗ₜ y) = φ x * ψ y :=
  rfl

open Classical in
/-- The bivector `∑_e π_STS + ∑_(e<f) (π_ef - π_fe)` of the handles for the 2-tensor `T`, on a
function of the handle `e` and one of the same or a later handle `f`.  A handle is given by its
first half-edge; `φl` and `φr` are the derivatives of the first function along the left and the
right invariant fields, `ψl` and `ψr` those of the second.  In this order the cases are: the same
handle, unlinked, linked and nested handles. -/
def handleBivector (T : 𝔤 ⊗[ℂ] 𝔤) (e f : H) (φl φr ψl ψr : 𝔤 →ₗ[ℂ] ℂ) : ℂ :=
  let ρ := (2 : ℂ)⁻¹ • (T - TensorProduct.comm ℂ _ _ T)
  let t := (2 : ℂ)⁻¹ • (T + TensorProduct.comm ℂ _ _ T)
  let φad := φr - φl
  let ψad := ψr - ψl
  if e = f then tensorValue φad ψad ρ + tensorValue φr ψl t - tensorValue φl ψr t
  else if Γ.Before (Γ.flip e) f then tensorValue φad ψad T
  else if Γ.Before (Γ.flip e) (Γ.flip f) then tensorValue φad ψad T + 2 * tensorValue φr ψl t
  else tensorValue φad ψad T - 2 * tensorValue φr ψr t + 2 * tensorValue φr ψl t

end Value

variable {Γ} {G}

/-- At a single vertex the half-edges are ordered by the order there. -/
theorem before_iff {v : V} (hv : ∀ h, Γ.vert h = v) {h h' : H} :
    Γ.Before h h' ↔ (Γ.order v).lt ⟨h, hv h⟩ ⟨h', hv h'⟩ := by
  obtain rfl := hv h'
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

/-- The order is asymmetric. -/
theorem Before.not_before {v : V} (hv : ∀ h, Γ.vert h = v) {h h' : H} (hh : Γ.Before h h') :
    ¬ Γ.Before h' h := by
  rw [before_iff hv] at hh ⊢
  let _ := Γ.order v
  exact lt_asymm hh

/-- The order is irreflexive. -/
theorem Before.ne {v : V} (hv : ∀ h, Γ.vert h = v) {h h' : H} (hh : Γ.Before h h') : h ≠ h' := by
  rintro rfl
  exact hh.not_before hv hh

/-- The order is transitive. -/
theorem Before.trans {v : V} (hv : ∀ h, Γ.vert h = v) {h h' h'' : H} (hh : Γ.Before h h')
    (hh' : Γ.Before h' h'') : Γ.Before h h'' := by
  rw [before_iff hv] at hh hh' ⊢
  let _ := Γ.order v
  exact lt_trans hh hh'

/-- The order is total. -/
theorem before_of_not_before {v : V} (hv : ∀ h, Γ.vert h = v) {h h' : H} (hne : h ≠ h')
    (hh : ¬ Γ.Before h h') : Γ.Before h' h := by
  rw [before_iff hv] at hh ⊢
  let _ := Γ.order v
  exact (not_lt.1 hh).lt_of_ne fun e => hne (congrArg Subtype.val e).symm

attribute [local instance] LieRing.ofAssociativeRing

theorem coupling_of_before {v : V} (hv : ∀ h, Γ.vert h = v) (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    {h h' : H} (hh : Γ.Before h h') : coupling Γ G r h h' = r := by
  rw [coupling, if_neg (hh.ne hv), if_pos hh]

theorem coupling_of_before' {v : V} (hv : ∀ h, Γ.vert h = v) (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    {h h' : H} (hh : Γ.Before h h') : coupling Γ G r h' h = -TensorProduct.comm ℂ _ _ r := by
  rw [coupling, if_neg (hh.ne hv).symm, if_neg (hh.not_before hv), if_pos hh]

theorem coupling_self (r : lieAlgebra G ⊗[ℂ] lieAlgebra G) (h : H) :
    coupling Γ G r h h = (2 : ℂ)⁻¹ • (r - TensorProduct.comm ℂ _ _ r) := by
  rw [coupling, if_pos rfl]

/-- The couplings of the half-edges of two handles. -/
theorem sum_coupling {v : V} (hv : ∀ h, Γ.vert h = v) (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    {e f : H} (he : Γ.Before e (Γ.flip e)) (hf : Γ.Before f (Γ.flip f)) (hne : Γ.flip e ≠ f)
    (hef : e = f ∨ Γ.Before e f) (φl φr ψl ψr : lieAlgebra G →ₗ[ℂ] ℂ) :
    ∑ a : Bool, ∑ b : Bool, tensorValue (if a then -φr else φl) (if b then -ψr else ψl)
        (coupling Γ G r (Γ.edgeEnd e a) (Γ.edgeEnd f b)) =
      Γ.handleBivector r e f φl φr ψl ψr := by
  simp only [Fintype.sum_bool, edgeEnd, if_true, if_false, Bool.false_eq_true]
  rcases hef with rfl | hef
  · rw [coupling_self, coupling_self, coupling_of_before hv r he, coupling_of_before' hv r he,
      handleBivector, if_pos rfl]
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp; ring
    | add x y hx hy =>
      simp only [map_add, smul_add, smul_sub, map_neg, map_sub, map_smul, neg_add] at hx hy ⊢
      linear_combination hx + hy
  · rw [handleBivector, if_neg (hef.ne hv), coupling_of_before hv r hef,
      coupling_of_before hv r (hef.trans hv hf)]
    split_ifs with h1 h2
    · rw [coupling_of_before hv r h1, coupling_of_before hv r (h1.trans hv hf)]
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp; ring
      | add x y hx hy =>
        simp only [map_add] at hx hy ⊢
        linear_combination hx + hy
    · rw [coupling_of_before' hv r (before_of_not_before hv hne h1), coupling_of_before hv r h2]
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp; ring
      | add x y hx hy =>
        simp only [map_add, smul_add, map_neg, map_smul, neg_add] at hx hy ⊢
        linear_combination hx + hy
    · have hne' : Γ.flip e ≠ Γ.flip f := fun h => hef.ne hv (by
        rw [← Γ.flip_flip e, h, Γ.flip_flip])
      rw [coupling_of_before' hv r (before_of_not_before hv hne h1),
        coupling_of_before' hv r (before_of_not_before hv hne' h2)]
      induction r using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp; ring
      | add x y hx hy =>
        simp only [map_add, smul_add, map_neg, map_smul, neg_add] at hx hy ⊢
        linear_combination hx + hy

/-- The coupling is antisymmetric. -/
theorem coupling_eq_neg_comm {v : V} (hv : ∀ h, Γ.vert h = v)
    (r : lieAlgebra G ⊗[ℂ] lieAlgebra G) (h h' : H) :
    coupling Γ G r h h' = -TensorProduct.comm ℂ _ _ (coupling Γ G r h' h) := by
  have hcomm (T : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
      TensorProduct.comm ℂ _ _ (TensorProduct.comm ℂ _ _ T) = T :=
    (TensorProduct.comm ℂ _ _).symm_apply_apply T
  by_cases hne : h = h'
  · subst hne
    rw [coupling_self, map_smul, map_sub, hcomm, ← smul_neg, neg_sub]
  by_cases hh : Γ.Before h h'
  · rw [coupling_of_before hv r hh, coupling_of_before' hv r hh, map_neg, hcomm, neg_neg]
  · have hh' := before_of_not_before hv hne hh
    rw [coupling_of_before hv r hh', coupling_of_before' hv r hh']

theorem tensorValue_comm {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℂ 𝔤] (φ ψ : 𝔤 →ₗ[ℂ] ℂ)
    (T : 𝔤 ⊗[ℂ] 𝔤) : tensorValue φ ψ (TensorProduct.comm ℂ _ _ T) = tensorValue ψ φ T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The derivative of the matrix entry `(i, j)` at `U` along the left invariant field of `x`, the
entry of `U x`. -/
def leftDerivative (U : Matrix n n ℂ) (i j : n) : lieAlgebra G →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ i j ∘ₗ LinearMap.mulLeft ℂ U ∘ₗ
    ((lieAlgebra G).incl : lieAlgebra G →ₗ[ℂ] Matrix n n ℂ)

/-- The derivative of the matrix entry `(i, j)` at `U` along the right invariant field of `x`, the
entry of `x U`. -/
def rightDerivative (U : Matrix n n ℂ) (i j : n) : lieAlgebra G →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ i j ∘ₗ LinearMap.mulRight ℂ U ∘ₗ
    ((lieAlgebra G).incl : lieAlgebra G →ₗ[ℂ] Matrix n n ℂ)

theorem endField_eq (b : Bool) (U : Matrix n n ℂ) (i j : n) :
    endField G b U i j = if b then -rightDerivative U i j else leftDerivative U i j := by
  cases b
  · rfl
  · exact LinearMap.ext fun x => rfl

/-- **The Fock–Rosly bracket of a graph with one vertex is that of the bivector of its handles**,
the bivector `∑_e π_STS + ∑_(e<f) (π_ef - π_fe)` of Ben-Zvi, Brochier and Jordan, if each edge
starts at its first half-edge. -/
theorem isFockRoslyBracket_iff_handleBivector {v : V} (hv : ∀ h, Γ.vert h = v) {S : Set H}
    (hS : ∀ h ∈ S, Γ.Before h (Γ.flip h)) (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (P : PoissonAlgebra ℂ (powerRegularFunctions G S)) :
    Γ.IsFockRoslyBracket G S r P ↔ Γ.IsOrientation S ∧
      (LieAlgebra.IsClassicalYangBaxter ℂ r ∧
        ∀ x : lieAlgebra G, ⁅x, r + TensorProduct.comm ℂ _ _ r⁆ = 0) ∧
      ∀ e f : S, e = f ∨ Γ.Before e f → ∀ (i j k l : n) (g : S → G),
        (P.bracket (entryFun G e i j) (entryFun G f k l)).1 g =
          Γ.handleBivector r e f (leftDerivative ((g e : GL n ℂ) : Matrix n n ℂ) i j)
            (rightDerivative ((g e : GL n ℂ) : Matrix n n ℂ) i j)
            (leftDerivative ((g f : GL n ℂ) : Matrix n n ℂ) k l)
            (rightDerivative ((g f : GL n ℂ) : Matrix n n ℂ) k l) := by
  refine and_congr_right fun hO => and_congr_right fun _ => ?_
  have hsum (e f : S) (hef : e = f ∨ Γ.Before e f) (i j k l : n) (g : S → G) :
      ∑ a : Bool, ∑ b : Bool, TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
          (endField G a ((g e : GL n ℂ) : Matrix n n ℂ) i j)
          (endField G b ((g f : GL n ℂ) : Matrix n n ℂ) k l))
        (coupling Γ G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b)) =
          Γ.handleBivector r e f (leftDerivative ((g e : GL n ℂ) : Matrix n n ℂ) i j)
            (rightDerivative ((g e : GL n ℂ) : Matrix n n ℂ) i j)
            (leftDerivative ((g f : GL n ℂ) : Matrix n n ℂ) k l)
            (rightDerivative ((g f : GL n ℂ) : Matrix n n ℂ) k l) := by
    rw [← sum_coupling hv r (hS e e.2) (hS f f.2) (fun h => (hO e).1 e.2 (h ▸ f.2))
      (hef.imp_left (congrArg Subtype.val))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [endField_eq, endField_eq]
    rfl
  refine ⟨fun h e f hef i j k l g => (h e f i j k l g).trans (hsum e f hef i j k l g),
    fun h e f i j k l g => ?_⟩
  by_cases hef : e = f ∨ Γ.Before e f
  · exact (h e f hef i j k l g).trans (hsum e f hef i j k l g).symm
  push Not at hef
  have hfe := before_of_not_before hv (fun h => hef.1 (Subtype.ext h)) hef.2
  have hanti : P.bracket (entryFun G e i j) (entryFun G f k l) =
      -P.bracket (entryFun G f k l) (entryFun G e i j) := by
    have := P.bracket_self (entryFun G e i j + entryFun G f k l)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [hanti]
  refine (congrArg (-·) ((h f e (.inr hfe) k l i j g).trans
    (hsum f e (.inr hfe) k l i j g).symm)).trans ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coupling_eq_neg_comm hv r (Γ.edgeEnd e.1 a), map_neg]
  exact congrArg (-·) (tensorValue_comm _ _ _).symm

end Combinatorics.CiliatedGraph

end

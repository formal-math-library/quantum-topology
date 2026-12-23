import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Cancellation of an invertible component of a differential (Gaussian elimination)

Let `d` be an endomorphism of a module `U × V × W` with `d ∘ d = 0` whose component `U → V` is a
linear equivalence `φ`.  Then `U` and `V` can be cancelled: the complex is homotopy equivalent to
`W` with the reduced differential `δ = d_WW - d_WU ∘ φ⁻¹ ∘ d_VW`.  This is the algebraic step
behind the invariance of cube-of-resolutions homologies under local moves.  This file gives the
maps of the homotopy equivalence and the identities between them; the equivalences of homologies
that they induce, for matrices and degree by degree, are in
`Canon.Lemmas.Homology.GradedCancellation`.

The file is organised as follows.

* `Cancellation.homologyMap`, `Cancellation.homologyEquiv`: maps and equivalences between
  subquotients `ker g / im f` induced by linear maps that respect cycles and boundaries.
* `Cancellation.block`: the endomorphism of `U × V × W` with nine given components, with the
  reduced differential `Cancellation.redDiff`, the inclusion `Cancellation.incl`, the projection
  `Cancellation.proj` and the homotopy `Cancellation.htpy`.
* `Cancellation.block_comp_incl`, `Cancellation.proj_comp_block`, `Cancellation.proj_comp_incl`,
  `Cancellation.incl_comp_proj`: the inclusion and the projection commute with the differentials,
  and they are inverse to each other up to the homotopy.

All homologies are written out as `LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf
(LinearMap.ker g)`.
-/

open LinearMap

namespace Cancellation

variable {R : Type*} [Ring R]

section Subquotient

variable {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

/-- A linear map `φ : B → B'` that carries the kernel of `g` into the kernel of `g'` and the range
of `f` into the range of `f'` induces a linear map from `ker g / im f` to `ker g' / im f'`. -/
def homologyMap (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (φ : B →ₗ[R] B') (hker : ∀ x, g x = 0 → g' (φ x) = 0)
    (hrange : ∀ a, φ (f a) ∈ range f') :
    (ker g ⧸ (range f).submoduleOf (ker g)) →ₗ[R]
      (ker g' ⧸ (range f').submoduleOf (ker g')) :=
  Submodule.mapQ _ _ (φ.restrict (p := ker g) (q := ker g') fun x hx => hker x hx) (by
    rintro ⟨x, hx⟩ ⟨a, ha⟩
    change φ x ∈ range f'
    have : x = f a := ha.symm
    subst this
    exact hrange a)

/-- The map induced on `ker g / im f` sends the class of a cycle `x` to the class of `φ x`. -/
theorem homologyMap_mk (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (φ : B →ₗ[R] B') (hker : ∀ x, g x = 0 → g' (φ x) = 0)
    (hrange : ∀ a, φ (f a) ∈ range f') (x : B) (hx : g x = 0) :
    homologyMap f g f' g' φ hker hrange (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨φ x, hker x hx⟩ := rfl

/-- Two linear maps `φ : B → B'` and `ψ : B' → B` that respect cycles and boundaries and are
inverse to each other on cycles up to boundaries induce a linear equivalence between
`ker g / im f` and `ker g' / im f'`. -/
def homologyEquiv (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (φ : B →ₗ[R] B') (ψ : B' →ₗ[R] B)
    (hφ : ∀ x, g x = 0 → g' (φ x) = 0) (hφ' : ∀ a, φ (f a) ∈ range f')
    (hψ : ∀ y, g' y = 0 → g (ψ y) = 0) (hψ' : ∀ a, ψ (f' a) ∈ range f)
    (h₁ : ∀ x, g x = 0 → ψ (φ x) - x ∈ range f)
    (h₂ : ∀ y, g' y = 0 → φ (ψ y) - y ∈ range f') :
    (ker g ⧸ (range f).submoduleOf (ker g)) ≃ₗ[R]
      (ker g' ⧸ (range f').submoduleOf (ker g')) :=
  LinearEquiv.ofLinearMap (f := homologyMap f g f' g' φ hφ hφ')
    (g := homologyMap f' g' f g ψ hψ hψ')
    (by
      apply Submodule.linearMap_qext
      ext ⟨y, hy⟩
      have hy' : g' y = 0 := hy
      simp only [coe_comp, Function.comp_apply, Submodule.mkQ_apply, id_comp]
      rw [homologyMap_mk f' g' f g ψ hψ hψ' y hy', homologyMap_mk f g f' g' φ hφ hφ' _ (hψ y hy')]
      rw [Submodule.Quotient.eq]
      exact h₂ y hy')
    (by
      apply Submodule.linearMap_qext
      ext ⟨x, hx⟩
      have hx' : g x = 0 := hx
      simp only [coe_comp, Function.comp_apply, Submodule.mkQ_apply, id_comp]
      rw [homologyMap_mk f g f' g' φ hφ hφ' x hx', homologyMap_mk f' g' f g ψ hψ hψ' _ (hφ x hx')]
      rw [Submodule.Quotient.eq]
      exact h₁ x hx')

end Subquotient

section Block

variable {U V W : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The endomorphism of `U × V × W` with the nine given components: the triple `(u, v, w)` goes to
`(a u + b v + c w, p u + e v + k w, l u + m v + n w)`. -/
def block (a : U →ₗ[R] U) (b : V →ₗ[R] U) (c : W →ₗ[R] U)
    (p : U →ₗ[R] V) (e : V →ₗ[R] V) (k : W →ₗ[R] V)
    (l : U →ₗ[R] W) (m : V →ₗ[R] W) (n : W →ₗ[R] W) :
    (U × V × W) →ₗ[R] (U × V × W) :=
  (a.coprod (b.coprod c)).prod ((p.coprod (e.coprod k)).prod (l.coprod (m.coprod n)))

/-- The value of a block endomorphism, component by component. -/
@[simp] theorem block_apply (a : U →ₗ[R] U) (b : V →ₗ[R] U) (c : W →ₗ[R] U)
    (p : U →ₗ[R] V) (e : V →ₗ[R] V) (k : W →ₗ[R] V)
    (l : U →ₗ[R] W) (m : V →ₗ[R] W) (n : W →ₗ[R] W) (x : U × V × W) :
    block a b c p e k l m n x =
      (a x.1 + (b x.2.1 + c x.2.2), p x.1 + (e x.2.1 + k x.2.2), l x.1 + (m x.2.1 + n x.2.2)) :=
  rfl

variable (a : U →ₗ[R] U) (b : V →ₗ[R] U) (c : W →ₗ[R] U)
    (φ : U ≃ₗ[R] V) (e : V →ₗ[R] V) (k : W →ₗ[R] V)
    (l : U →ₗ[R] W) (m : V →ₗ[R] W) (n : W →ₗ[R] W)

/-- The differential left on `W` after cancelling `U` against `V` along `φ`:
`w ↦ n w - l (φ⁻¹ (k w))`. -/
def redDiff : W →ₗ[R] W := n - l ∘ₗ φ.symm.toLinearMap ∘ₗ k

/-- The inclusion of the reduced complex: `w ↦ (-φ⁻¹ (k w), 0, w)`. -/
def incl : W →ₗ[R] U × V × W :=
  (-(φ.symm.toLinearMap ∘ₗ k)).prod ((0 : W →ₗ[R] V).prod LinearMap.id)

/-- The projection onto the reduced complex: `(u, v, w) ↦ w - l (φ⁻¹ v)`. -/
def proj : (U × V × W) →ₗ[R] W :=
  (0 : U →ₗ[R] W).coprod ((-(l ∘ₗ φ.symm.toLinearMap)).coprod LinearMap.id)

/-- The homotopy of the cancellation: `(u, v, w) ↦ (φ⁻¹ v, 0, 0)`. -/
def htpy : (U × V × W) →ₗ[R] (U × V × W) :=
  ((0 : U →ₗ[R] U).coprod (φ.symm.toLinearMap.coprod (0 : W →ₗ[R] U))).prod 0

@[simp] theorem redDiff_apply (w : W) : redDiff φ k l n w = n w - l (φ.symm (k w)) := rfl

@[simp] theorem incl_apply (w : W) : incl φ k w = (-(φ.symm (k w)), 0, w) := rfl

@[simp] theorem proj_apply (x : U × V × W) :
    proj φ l x = 0 + (-(l (φ.symm x.2.1)) + x.2.2) := rfl

@[simp] theorem htpy_apply (x : U × V × W) :
    htpy (W := W) φ x = (0 + (φ.symm x.2.1 + 0), 0) := rfl

/-- The projection is a left inverse of the inclusion. -/
theorem proj_comp_incl : proj φ l ∘ₗ incl φ k = LinearMap.id := by
  ext w
  simp

variable {a b c φ e k l m n}

/-- The `V`-component of `d (d (u, 0, 0)) = 0`. -/
theorem block_VU
    (hD : block a b c φ.toLinearMap e k l m n ∘ₗ block a b c φ.toLinearMap e k l m n = 0)
    (u : U) : φ (a u) + e (φ u) + k (l u) = 0 := by
  have h := congrArg (fun f => (f (u, 0, 0)).2.1) hD
  simpa [add_assoc] using h

/-- The `W`-component of `d (d (u, 0, 0)) = 0`. -/
theorem block_WU
    (hD : block a b c φ.toLinearMap e k l m n ∘ₗ block a b c φ.toLinearMap e k l m n = 0)
    (u : U) : l (a u) + m (φ u) + n (l u) = 0 := by
  have h := congrArg (fun f => (f (u, 0, 0)).2.2) hD
  simpa [add_assoc] using h

/-- The `V`-component of `d (d (0, 0, w)) = 0`. -/
theorem block_VW
    (hD : block a b c φ.toLinearMap e k l m n ∘ₗ block a b c φ.toLinearMap e k l m n = 0)
    (w : W) : φ (c w) + e (k w) + k (n w) = 0 := by
  have h := congrArg (fun f => (f (0, 0, w)).2.1) hD
  simpa [add_assoc] using h

/-- The inclusion of the reduced complex commutes with the differentials. -/
theorem block_comp_incl
    (hD : block a b c φ.toLinearMap e k l m n ∘ₗ block a b c φ.toLinearMap e k l m n = 0) :
    block a b c φ.toLinearMap e k l m n ∘ₗ incl φ k = incl φ k ∘ₗ redDiff φ k l n := by
  refine LinearMap.ext fun w => ?_
  have h1 := block_VW hD w
  have h2 := block_VU hD (φ.symm (k w))
  simp only [LinearEquiv.apply_symm_apply] at h2
  simp only [coe_comp, Function.comp_apply, incl_apply, block_apply, redDiff_apply,
    LinearEquiv.coe_coe, map_neg, map_zero, map_sub, LinearEquiv.apply_symm_apply, zero_add,
    Prod.mk_sub_mk, Prod.mk.injEq, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply φ.injective
    simp only [map_add, map_neg, map_sub, LinearEquiv.apply_symm_apply]
    linear_combination (norm := abel) h1 - h2
  · abel
  · abel

/-- The projection onto the reduced complex commutes with the differentials. -/
theorem proj_comp_block
    (hD : block a b c φ.toLinearMap e k l m n ∘ₗ block a b c φ.toLinearMap e k l m n = 0) :
    proj φ l ∘ₗ block a b c φ.toLinearMap e k l m n = redDiff φ k l n ∘ₗ proj φ l := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, v, w⟩ := x
  have h1 := block_WU hD (φ.symm v)
  have h2 := block_VU hD (φ.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h1 h2
  have h3 : l (φ.symm (k (l (φ.symm v)))) = - l (a (φ.symm v)) - l (φ.symm (e v)) := by
    have : k (l (φ.symm v)) = - φ (a (φ.symm v)) - e v := by
      linear_combination (norm := abel) h2
    rw [this]
    simp
  simp only [coe_comp, Function.comp_apply, block_apply, proj_apply, LinearEquiv.coe_coe,
    map_add, LinearEquiv.symm_apply_apply, zero_add, redDiff_apply, map_neg, h3]
  linear_combination (norm := abel) h1

/-- The inclusion after the projection is homotopic to the identity, by the homotopy `htpy`. -/
theorem incl_comp_proj
    (hD : block a b c φ.toLinearMap e k l m n ∘ₗ block a b c φ.toLinearMap e k l m n = 0) :
    incl φ k ∘ₗ proj φ l = LinearMap.id - block a b c φ.toLinearMap e k l m n ∘ₗ htpy φ -
      htpy φ ∘ₗ block a b c φ.toLinearMap e k l m n := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, v, w⟩ := x
  have h2 := block_VU hD (φ.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h2
  simp only [coe_comp, Function.comp_apply, proj_apply, incl_apply, zero_add,
    LinearMap.sub_apply, id_coe, id_eq, htpy_apply, add_zero, block_apply, map_zero,
    LinearEquiv.coe_coe, Prod.mk_sub_mk, Prod.mk.injEq,
    Prod.snd_zero, Prod.fst_zero, sub_zero, LinearEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · apply φ.injective
    simp only [map_add, map_neg, map_sub, LinearEquiv.apply_symm_apply]
    linear_combination (norm := abel) h2
  · abel
  · abel

end Block

end Cancellation

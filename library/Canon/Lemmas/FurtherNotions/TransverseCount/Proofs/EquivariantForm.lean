/-
The intersection forms of regular coverings and of infinite cyclic coverings.
-/
import Canon.FurtherNotions.IntersectionNumber.Witnesses.EquivariantForm

/-!
# The intersection form of a covering

The Wall intersection numbers of a regular covering of an oriented manifold are the values of one
form with values in the group ring.  For an infinite cyclic covering the group ring is that of the
integers, and the values are the equivariant intersection numbers.

## Main results

* `FurtherNotions.Wall.existsUnique_form`: the form of a regular covering.
* `MixedLemmas.existsUnique_equivariantForm`: the form of an infinite cyclic covering.
* `MixedLemmas.exists_isEquivariantIntersectionNumber_iff_wall`: the comparison of the two.
-/

open AlgebraicTopology CategoryTheory TopManifold Topology
open FurtherNotions.Wall (H push)
open scoped LaurentPolynomial

noncomputable section

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ} {o : Orientation (k + k) E}
  {p : C(E, X)} {t : E ≃ₜ E} {e₀ : E} {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal]

/-- **The Wall form.**  Let `p : E → X` be a regular covering of oriented manifolds of dimension
`2k > 0` with connected `E`, and let `N` be the image of `π₁(E)` in `π₁(X)`.  The Wall intersection
numbers are the values of exactly one form `λ` on `H_k(E; ℤ)` with values in the group ring of
`π₁(X)/N`.  It is additive in both classes, `λ(τx, y) = τ λ(x, y)` for every covering transformation
`τ`, and `λ(y, x)` is `(-1)ᵏ` times the conjugate of `λ(x, y)`. -/
theorem FurtherNotions.Wall.existsUnique_form (hE : IsTopologicalManifold (k + k) E)
    (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k) [PathConnectedSpace E]
    (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃! Λ : H k E →+ H k E →+ MonoidAlgebra ℤ (FundamentalGroup.Concat X (p e₀) ⧸ N),
      (∀ x y f, IsIntersectionNumber o p N x y f ↔ Λ x y = f) ∧
      (∀ (τ : deckTransformations p) (γ : Path e₀ (τ.1 e₀)) x y, Λ (push (τ.1 : C(E, E)) x) y =
        .single (FundamentalGroup.Concat.mk
          ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm) :
            FundamentalGroup.Concat X (p e₀) ⧸ N) 1 * Λ x y) ∧
      ∀ x y a, (Λ y x).coeff a = (-1) ^ k * (Λ x y).coeff a⁻¹ := by
  have := hX.t2Space
  obtain ⟨Λ, hΛ⟩ := exists_form hE hk hp hs ho hN
  have h (x y) : IsIntersectionNumber o p N x y (Λ x y) := (hΛ x y _).2 rfl
  exact ⟨Λ, ⟨fun x y f => (hΛ x y f).trans eq_comm,
    fun τ γ x y => ((hΛ _ _ _).1 ((h x y).translate hE hX hk τ γ).1).symm,
    fun x y a => (h x y).symm hE hX hk (h y x) a⟩,
    fun Λ' h' => AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => (h'.1 x y _).1 (h x y)⟩

/-- **The equivariant intersection form.**  Let `p : E → X` be an infinite cyclic covering of
oriented manifolds of dimension `2k > 0` with the generating covering transformation `t`.  The
equivariant intersection numbers are the values of exactly one form `λ` on `H_k(E; ℤ)` with values
in the Laurent polynomials.  It is additive in both classes, `λ(tx, y) = t λ(x, y)`, and `λ(y, x)`
is `(-1)ᵏ` times `λ(x, y)` with `t⁻¹` in the place of `t`. -/
theorem MixedLemmas.existsUnique_equivariantForm (hE : IsTopologicalManifold (k + k) E)
    (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k) (hp : IsInfiniteCyclicCovering p t)
    (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) :
    ∃! Λ : H k E →+ H k E →+ ℤ[T;T⁻¹],
      (∀ x y f, IsEquivariantIntersectionNumber o p t x y f ↔ Λ x y = f) ∧
      (∀ x y, Λ (push (t : C(E, E)) x) y = .T 1 * Λ x y) ∧
      ∀ x y, Λ y x = (-1 : ℤ) ^ k • LaurentPolynomial.invert (Λ x y) := by
  have := hX.t2Space
  obtain ⟨Q, -, hQ⟩ := exists_bilinForm_isIntersectionNumber hE hk o
  choose Λ hΛ using fun x y : H k E =>
    exists_isEquivariantIntersectionNumber hp ho ((hQ x y _).2 rfl)
  have huniq {x y f} (h : IsEquivariantIntersectionNumber o p t x y f) : Λ x y = f :=
    AddMonoidAlgebra.ext (Finsupp.ext fun n => ((hΛ x y).2.2 n).eq hE hk (h.2.2 n))
  have hc (x y) (n : ℤ) : (Λ x y).coeff n = Q x (push ((t ^ n : E ≃ₜ E) : C(E, E)) y) :=
    (hQ _ _ _).1 ((hΛ x y).2.2 n)
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (Λ x) fun y y' => ?_)
    fun x x' => AddMonoidHom.ext fun y => ?_, ⟨fun x y f => ⟨huniq, fun h => h ▸ hΛ x y⟩,
      fun x y => huniq ?_, fun x y => (hΛ x y).symm hE hX hk (hΛ y x)⟩,
    fun Λ' h' => AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => (h'.1 x y _).1 (hΛ x y)⟩
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc, hc, hc, map_add, map_add]
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    refine (hc (x + x') y n).trans ?_
    rw [map_add, LinearMap.add_apply, ← hc x y n, ← hc x' y n]
    rfl
  · have h := (hΛ x y).translate_left hE hX hk 1
    rwa [zpow_one] at h

/-- **The group of the integers.**  For an infinite cyclic covering with the generating covering
transformation `t` the group `π₁(X)/N` consists of the powers of the class of `t`, and the
equivariant intersection numbers are the Wall intersection numbers, with the powers of the variable
in the place of the group elements. -/
theorem MixedLemmas.exists_isEquivariantIntersectionNumber_iff_wall
    (hp : IsInfiniteCyclicCovering p t) (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ φ : Multiplicative ℤ ≃* FundamentalGroup.Concat X (p e₀) ⧸ N,
      (∀ (n : ℤ) (τ : deckTransformations p), τ.1 = t ^ n → ∀ γ : Path e₀ (τ.1 e₀),
        φ (.ofAdd n) = FundamentalGroup.Concat.mk
          ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm)) ∧
      ∀ {o : Orientation (k + k) E} {x y} {f : ℤ[T;T⁻¹]} {g},
        (∀ n : ℤ, g.coeff (φ (.ofAdd n)) = f.coeff n) →
          (IsEquivariantIntersectionNumber o p t x y f ↔
            FurtherNotions.Wall.IsIntersectionNumber o p N x y g) :=
  FurtherNotions.Wall.exists_intMulEquiv hp hN

end

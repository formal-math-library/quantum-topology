import Canon.Lemmas.Lie.ClassicalRMatrix.Adapted
import Canon.Lemmas.Lie.ClassicalRMatrix.ConstantOperator
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Published.Lie.TripleOperator

/-!
# The operators of a Belavin–Drinfeld triple

Let `T` be a Belavin–Drinfeld triple of a split semisimple Lie algebra `g` with a splitting Cartan
subalgebra `H`, for a multiple `B` of the Killing form. An endomorphism `f` of `g` satisfies
`Published.Lie.IsTripleOperator` when it is the operator of a constant r-matrix of the triple. The
predicate `LieAlgebra.BelavinDrinfeld.IsTripleOperator` describes `f` by pairs `(f y, f y - y)`: it
preserves `H` and pairs each root vector, and each simple coroot, of the triple with its image.

The two agree for the endomorphisms with `B (f x) y + B x (f y) = B x y` on `H`, a condition on the
Cartan part that the operators of r-matrices satisfy and that the second notion leaves out. An
example shows that it cannot be dropped.

## Main results

* `Published.Links.TripleOperator.isTripleOperator_and_iff`: the agreement for given root vectors.
* `Published.Links.TripleOperator.isTripleOperator_iff`: the agreement.
* `Published.Links.TripleOperator.isTripleOperator_iff_of_isSimple`: the case of a simple Lie
  algebra and any nondegenerate invariant form.
* `Published.Links.TripleOperator.exists_isTripleOperator_not_isTripleOperator`: the condition on
  the Cartan part is needed.
-/

open Module LieModule TensorProduct LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace Published.Links.TripleOperator

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {base : (rootSystem H).Base} {B : LinearMap.BilinForm K g} {c : K}
  {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot base)} {e : Dual K H → g}
  {f : Module.End K g}

/-- For a multiple of the Killing form a triple preserves the products of the simple roots for the
Killing form. -/
theorem isIsometric (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) : T.IsIsometric :=
  fun i j => by
    have := T.form_map i j
    rw [dualForm_eq_mul hc hB, dualForm_eq_mul hc hB] at this
    exact mul_left_cancel₀ (inv_ne_zero hc) this

/-- For root vectors `e` adapted to the triple, `LieAlgebra.BelavinDrinfeld.IsTripleOperator T e f`
and the condition on the Cartan part say that `f` is the operator of the r-matrix built from `e` and
some compatible Cartan part. -/
theorem isTripleOperator_and_iff (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (he : IsAdapted base T e) :
    BelavinDrinfeld.IsTripleOperator T e f ∧
        (∀ x ∈ H, ∀ y ∈ H, B (f x) y + B x (f y) = B x y) ↔
      ∃ r₀, IsCompatibleCartanPart T r₀ ∧
        f = Published.Lie.tensorOperator B (constantRMatrix base T e r₀) := by
  obtain ⟨hn, θ, hadapt⟩ := he
  have hθ := isTransport_of_adapted (isIsometric hc hB) hc hB hn hadapt
  set B₀ := B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) with hB₀
  have hb₀ : Function.Bijective B₀ := bijective_restrict hc hB
  have hs₀ : LinearMap.BilinForm.IsSymm B₀ := ⟨fun x y => by
    simp only [hB₀, LinearMap.compl₁₂_apply, hB, LieModule.traceForm_comm K g g]⟩
  constructor
  · rintro ⟨hf, hform⟩
    obtain ⟨r₀, hr₀⟩ := (LinearMap.BilinForm.tensorOperator_bijective hb₀).2
      (f.restrict hf.map_cartan)
    have hcoe (x : H) : (LinearMap.BilinForm.tensorOperator B₀ r₀ x : g) = f x := by
      rw [hr₀]
      rfl
    have hsum : r₀ + TensorProduct.comm K H H r₀ = cartanCasimir B H := by
      refine (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hb₀ hs₀ r₀).mpr fun x y => ?_
      change B (LinearMap.BilinForm.tensorOperator B₀ r₀ x : g) y +
        B (x : g) (LinearMap.BilinForm.tensorOperator B₀ r₀ y : g) = B (x : g) y
      rw [hcoe, hcoe]
      exact hform x x.2 y y.2
    have hcompat : IsCompatibleCartanPart T r₀ := by
      refine ⟨hsum, fun γ => (restrict_tensorOperator_pair_iff hc hB hsum _ _).mp ?_⟩
      obtain ⟨y, hy, hy'⟩ := hf.pair_cartan γ
      refine Subtype.ext ((hcoe _).trans ?_)
      rw [← hy]
      congr 1
      push_cast
      rw [← hy, ← hy']
      abel
    refine ⟨r₀, hcompat, IsTripleOperator.eq_of_eq_on_cartan hθ hn.mem_and_ne_zero hf
      (isTripleOperator_constantRMatrix hc hB hn hθ hcompat) fun x hx => ?_⟩
    exact ((tensorOperator_constantRMatrix_cartan hB hn hθ ⟨x, hx⟩).trans (hcoe ⟨x, hx⟩)).symm
  · rintro ⟨r₀, hr₀, rfl⟩
    refine ⟨isTripleOperator_constantRMatrix hc hB hn hθ hr₀, fun x hx y hy => ?_⟩
    have h := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hb₀ hs₀ r₀).mp hr₀.1 ⟨x, hx⟩
      ⟨y, hy⟩
    change B (LinearMap.BilinForm.tensorOperator B (constantRMatrix base T e r₀) x) y +
      B x (LinearMap.BilinForm.tensorOperator B (constantRMatrix base T e r₀) y) = B x y
    rw [tensorOperator_constantRMatrix_cartan hB hn hθ ⟨x, hx⟩,
      tensorOperator_constantRMatrix_cartan hB hn hθ ⟨y, hy⟩]
    exact h

/-- **The operators of a triple.** An endomorphism `f` satisfies `Published.Lie.IsTripleOperator`,
that is, it is the operator of a constant r-matrix of the triple `T`, exactly when it satisfies
`LieAlgebra.BelavinDrinfeld.IsTripleOperator` for some root vectors adapted to `T` and
`B (f x) y + B x (f y) = B x y` on the Cartan subalgebra. -/
theorem isTripleOperator_iff (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) :
    Published.Lie.IsTripleOperator base T f ↔
      (∃ e, IsAdapted base T e ∧ BelavinDrinfeld.IsTripleOperator T e f) ∧
        ∀ x ∈ H, ∀ y ∈ H, B (f x) y + B x (f y) = B x y := by
  constructor
  · rintro ⟨e, r₀, he, hr₀, hf⟩
    have h := (isTripleOperator_and_iff hc hB he).2 ⟨r₀, hr₀, hf⟩
    exact ⟨⟨e, he, h.1⟩, h.2⟩
  · rintro ⟨⟨e, he, hf⟩, hform⟩
    obtain ⟨r₀, hr₀, h⟩ := (isTripleOperator_and_iff hc hB he).1 ⟨hf, hform⟩
    exact ⟨e, r₀, he, hr₀, h⟩

/-- The operators of a triple of a simple Lie algebra over an algebraically closed field, for any
nondegenerate invariant form. -/
theorem isTripleOperator_iff_of_isSimple [IsAlgClosed K] [IsSimple K g] (hB : B.Nondegenerate)
    (hinv : B.lieInvariant g) :
    Published.Lie.IsTripleOperator base T f ↔
      (∃ e, IsAdapted base T e ∧ BelavinDrinfeld.IsTripleOperator T e f) ∧
        ∀ x ∈ H, ∀ y ∈ H, B (f x) y + B x (f y) = B x y := by
  obtain ⟨c, hc, h⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  exact isTripleOperator_iff hc h

/-- The condition on the Cartan part is needed: for the triple with the empty set of roots, the
projection onto the span of the positive root vectors satisfies
`LieAlgebra.BelavinDrinfeld.IsTripleOperator`, but not `Published.Lie.IsTripleOperator`. -/
theorem exists_isTripleOperator_not_isTripleOperator [Nontrivial H] (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) (hT : T.source = ∅) (he : IsAdapted base T e) :
    ∃ f, BelavinDrinfeld.IsTripleOperator T e f ∧ ¬ Published.Lie.IsTripleOperator base T f := by
  classical
  let := (rootSystem H).indexNeg
  have hempty : IsEmpty T.source := by
    rw [hT]
    exact Finset.isEmpty_coe_sort.2 rfl
  have hmaps (k : H.root) (y : Dual K H) : ¬ T.Maps ((rootSystem H).root k) y := by
    rintro ⟨z, hz, -⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact (rootSystem H).ne_zero k hz
  obtain ⟨hn, θ, hadapt⟩ := he
  have hθ := isTransport_of_adapted (isIsometric hc hB) hc hB hn hadapt
  have hiter : T.iterates = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨-, h1, h2⟩ := BelavinDrinfeldTriple.mem_iterates.mp hp
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h1
    rw [hn] at h2
    obtain ⟨z, hz, -⟩ := T.mapsPow_succ_iff.mp h2
    exact hmaps _ _ hz
  set F := Published.Lie.tensorOperator B (constantRMatrix base T e 0) with hF
  have hcartan (x : H) : F x = 0 := by
    have h := tensorOperator_constantRMatrix_cartan (r₀ := 0) hB hn hθ x
    rw [map_zero, LinearMap.zero_apply] at h
    exact h
  have hroot (k : H.root) : F (e ((rootSystem H).root k)) =
      if base.IsPos k then e ((rootSystem H).root k) else 0 := by
    have h := tensorOperator_constantRMatrix_root (r₀ := 0) hB hn hθ k
    rw [hiter, Finset.filter_empty, Finset.filter_empty, Finset.sum_empty, Finset.sum_empty,
      add_zero, sub_zero] at h
    exact h
  refine ⟨F, ⟨fun x hx => ?_, fun k y h => (hmaps k y h).elim, fun k hk _ => ?_, fun k hk _ => ?_,
    fun γ => hempty.elim γ⟩, fun h => ?_⟩
  · rw [hcartan ⟨x, hx⟩]
    exact H.zero_mem
  · exact ⟨e ((rootSystem H).root k), by rw [hroot, if_pos hk], by rw [hroot, if_pos hk, sub_self]⟩
  · exact ⟨-e ((rootSystem H).root k), by rw [map_neg, hroot, if_neg hk, neg_zero],
      by rw [map_neg, hroot, if_neg hk, neg_zero, zero_sub, neg_neg]⟩
  · have h1 := ((isTripleOperator_iff hc hB).1 h).2
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine hx ((bijective_restrict hc hB).1 (LinearMap.ext fun y => ?_))
    have h2 := h1 x x.2 y y.2
    rw [hcartan, hcartan, map_zero, map_zero, LinearMap.zero_apply, add_zero] at h2
    rw [map_zero, LinearMap.zero_apply]
    exact h2.symm

end Published.Links.TripleOperator

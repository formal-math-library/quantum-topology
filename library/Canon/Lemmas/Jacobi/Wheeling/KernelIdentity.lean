import Canon.Lemmas.Jacobi.Wheeling.GraftModel
import Canon.Lemmas.Jacobi.Wheeling.Comb
import Canon.Lemmas.Jacobi.Wheeling.DoublingKernel
import Canon.Lemmas.Jacobi.Wheeling.DoublingWheel

/-!
# The identity of the two kernels of the Wheeling theorem

For a strand `z` and two plain colours `x`, `y`, let `X`, `Y` be the struts from `z` to `x` and
to `y`. The product of the kernels `Ω(x) exp X` and `Ω(y) exp Y` and the doubling
`Ω(x + y) exp (X + Y)` of the first kernel agree up to the link relators at `x` and `y`, in every
degree. This is the diagrammatic Kashiwara–Vergne identity: the space of diagrams with its
graftings of rooted trees is a graft model of the Kashiwara–Vergne calculus, for every map of
wheels with the properties collected in `Jacobi.TangleSpace.IsWheelMap`.

## Main definitions

* `Jacobi.TangleSpace.IsWheelMap`: the properties of a map of wheels from the noncommutative
  polynomials in two letters to the diagrams.
* `Jacobi.TangleSpace.graftModel`: the graft model of the diagrams on strands and plain colours.

## Main statements

* `Jacobi.TangleSpace.component_kernel_mul_kernel_sub_mem`: the terms of
  `Ω(x) exp X * Ω(y) exp Y - Δ(Ω(x) exp X)` are combinations of link relators at `x` and `y`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion KV

section Model

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The properties of a map of wheels `wh` from the noncommutative polynomials in two letters,
coloured by `col`, to the diagrams: it keeps the degree, its values have no legs on the strands,
it is a trace, it intertwines the tangential derivation of the polynomial of a comb with the
grafting of the comb, its value at `x_i ∂_i` of the polynomial of a comb is the divergence of
the comb, and on the powers of a letter and of the sum of the letters it gives the wheels of one
colour and their doublings. The signs are those of the wheels as traces of words in the adjoint
representation, for graftings that replace a leg `x` by the bracket of the tree with `x`. -/
structure IsWheelMap (col : Fin 2 → S) (hcol : ∀ i, κ (col i) = SiteKind.asterisk)
    (wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ) : Prop where
  mem_degreePart : ∀ d, ∀ p ∈ FreeAlgebra.gradedPart k (Fin 2) d, wh p ∈ degreePart k κ d
  mem_freeLegged : ∀ p, wh p ∈ freeLegged κ
  map_one : wh 1 = 0
  map_mul_comm : ∀ p q, wh (p * q) = wh (q * p)
  graft_comb : ∀ (i : Fin 2) (v : List (Fin 2)), v ≠ [] → ∀ a,
    graft κ (col i) (hcol i) (comb κ col v) (wh a) =
      -wh (polyTupleDer (Pi.single i (commWord (FreeAlgebra.ι k) v)) a)
  rootFuse_comb : ∀ (i : Fin 2) (v : List (Fin 2)), v ≠ [] →
    rootFuse κ (col i) (hcol i) (comb κ col v) =
      -wh (FreeAlgebra.ι k i * polyPartialDeriv k i (commWord (FreeAlgebra.ι k) v))
  pow_ι : ∀ (j : Fin 2) (m : ℕ), m ≠ 0 →
    wh (FreeAlgebra.ι k j ^ m) = (-1 : k) ^ m • colourHom k κ (col j) (hcol j) (wheel k m)
  pow_add : ∀ m : ℕ, m ≠ 0 →
    wh ((FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) ^ m) =
      (-1 : k) ^ m • doubling κ (col 0) (col 1) (hcol 0) (hcol 1)
        (colourHom k κ (col 0) (hcol 0) (wheel k m))

variable {k κ}

/-- The graft model of the diagrams on strands and plain colours, for a strand `z`, two plain
colours and a map of wheels: the elements of degree one are the struts from `z` to the two
colours, the trees are the rooted diagrams without legs on the strands, the graftings and the
divergences are the negatives of the grafts and of the mergings of the root at the two
colours. -/
def graftModel {col : Fin 2 → S} (hcol : ∀ i, κ (col i) = SiteKind.asterisk)
    (hinj : Function.Injective col) {z : S} (hz : κ z = SiteKind.interval)
    {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ} (hwh : IsWheelMap k κ col hcol wh) :
    GraftModel k (degreePart k κ) (TangleSpace k (rootKinds κ)) where
  x i := ⟨of k κ (struts z (col i) (ne_of_interval_of_asterisk κ hz (hcol i)) 1),
    of_struts_one_mem_degreePart k κ z (col i) _⟩
  tree d := degreePart k (rootKinds κ) d ⊓ freeLegged (rootKinds κ)
  comb := comb κ col
  graft i := -graft κ (col i) (hcol i)
  dv i := -rootFuse κ (col i) (hcol i)
  wh := wh
  comb_mem v _ := ⟨comb_mem_degreePart κ col v, comb_mem_freeLegged κ col hcol v⟩
  graft_mem i p q g hg a ha := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply]
    exact Submodule.neg_mem _ (graft_mem_degreePart κ (col i) (hcol i) hg.1 ha)
  graft_mul i p q q' g hg a _ b _ := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      graft_mul κ (col i) (hcol i) hg.2 a b, neg_add, neg_mul, mul_neg]
  graft_comb_x i j v _ := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply]
    refine (congrArg Neg.neg (graft_comb_struts κ col hz hcol
      (fun l => ne_of_interval_of_asterisk κ hz (hcol l)) v (col i) (hcol i) j)).trans ?_
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (congrArg col hij.symm), neg_sub]
    · rw [if_neg hij, if_neg fun h => hij (hinj h.symm), neg_zero]
  wh_mem := hwh.mem_degreePart
  wh_one := hwh.map_one
  wh_comm := hwh.map_mul_comm
  wh_central p b := mul_comm_of_mem_freeLegged (hwh.mem_freeLegged p) b
  graft_wh i v hv a := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, hwh.graft_comb i v hv a, neg_neg]
  dv_comb i v hv := by
    rw [LinearMap.neg_apply, hwh.rootFuse_comb i v hv, neg_neg]

/-- The wheel with an odd number of spokes, with its legs at a plain colour, vanishes. -/
theorem colourHom_wheel_of_odd (x : S) (hx : κ x = SiteKind.asterisk) {m : ℕ} (hm : Odd m) :
    colourHom k κ x hx (wheel k m) = 0 := by
  have h := of_colouredWheel_rev (k := k) κ (fun _ : Fin m => x) fun _ => Or.inl hx
  rw [hm.neg_one_pow, neg_one_smul] at h
  have h2 : (2 : k) • of k κ (colouredWheel fun _ : Fin m => x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [show (fun _ : Fin m => x) = (fun _ : Fin m => x) ∘ Fin.rev from rfl]
    rw [h, neg_add_cancel]
  rw [colourHom_wheel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The identity of the two kernels.** Let `z` be a strand, `x = col 0` and `y = col 1` two
plain colours, `X` and `Y` the struts from `z` to `x` and to `y`, and suppose that there is a map
of wheels for these colours. Then, in every degree, the product of the kernels `Ω(x) exp X` and
`Ω(y) exp Y` differs from the doubling `Δ(Ω(x) exp X)` of the first kernel by a combination of
link relators at `x` and at `y`. -/
theorem component_kernel_mul_kernel_sub_mem {col : Fin 2 → S}
    (hcol : ∀ i, κ (col i) = SiteKind.asterisk) (hinj : Function.Injective col) {z : S}
    (hz : κ z = SiteKind.interval) {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ}
    (hwh : IsWheelMap k κ col hcol wh) (d : ℕ) :
    component (degreePart k κ) d
        (kernel k κ z (col 0) (ne_of_interval_of_asterisk κ hz (hcol 0)) (hcol 0) *
          kernel k κ z (col 1) (ne_of_interval_of_asterisk κ hz (hcol 1)) (hcol 1)) -
      component (degreePart k κ) d
        (doublingSeries k κ (col 0) (col 1) (hcol 0) (hcol 1)
          (kernel k κ z (col 0) (ne_of_interval_of_asterisk κ hz (hcol 0)) (hcol 0))) ∈
      linkRelators κ (col 0) ⊔ linkRelators κ (col 1) := by
  set M := graftModel hcol hinj hz hwh with hM
  have hι : ∀ i : Fin 2, FreeAlgebra.ι k i ∈ FreeAlgebra.gradedPart k (Fin 2) 1 :=
    FreeAlgebra.ι_mem_gradedPart_one
  have hg : ∀ i : Fin 2, (Ass.gen i : Ass k (Fin 2)) =
      FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2)) (FreeAlgebra.ι k i) := fun i =>
    (FreeAlgebra.lift_ι_apply _ _).symm
  have hg01 : (Ass.gen 0 + Ass.gen 1 : Ass k (Fin 2)) =
      FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2))
        (FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) := by
    rw [map_add, ← hg, ← hg]
  -- the terms of the three series of wheels
  have hb : ∀ (m : ℕ) (a b : TangleSpace k κ), (m ≠ 0 → a = (-1 : k) ^ m • b) →
      (Odd m → b = 0) → algebraMap ℚ k (modifiedBernoulli m) • a =
        algebraMap ℚ k (modifiedBernoulli m) • b := by
    intro m a b hab hodd
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [modifiedBernoulli_zero, map_zero, zero_smul, zero_smul]
    · rcases Nat.even_or_odd m with he | ho
      · rw [hab hpos.ne', he.neg_one_pow, one_smul]
      · rw [hab hpos.ne', hodd ho, smul_zero]
  have hW : ∀ j : Fin 2, M.wheelSeries (Ass.gen j) =
      GradedCompletion.map (colourHom k κ (col j) (hcol j))
        (colourHom_mem_degreePart k κ (col j) (hcol j))
        ⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
          rw [PowerSeries.coeff_mk]
          exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩ := by
    intro j
    refine GradedCompletion.ext fun m => ?_
    rw [hg j, M.component_wheelSeries (hι j), component_map]
    change _ = colourHom k κ (col j) (hcol j)
      (PowerSeries.coeff m (PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) •
        wheel k m))
    rw [PowerSeries.coeff_mk, map_smul]
    exact hb m _ _ (hwh.pow_ι j m) fun ho => colourHom_wheel_of_odd (col j) (hcol j) ho
  have hΩ : ∀ j : Fin 2, exp (M.wheelSeries (Ass.gen j)) = wheelsAt k κ (col j) (hcol j) := by
    intro j
    rw [hW j, wheelsAt, wheelsElement, map_exp]
  have hΔ : M.wheelSeries (Ass.gen 0 + Ass.gen 1) =
      doubledWheelSeries k κ (col 0) (col 1) (hcol 0) (hcol 1) := by
    refine GradedCompletion.ext fun m => ?_
    rw [hg01, M.component_wheelSeries (Submodule.add_mem _ (hι 0) (hι 1)),
      component_doubledWheelSeries]
    refine hb m _ _ (hwh.pow_add m) fun ho => ?_
    rw [colourHom_wheel_of_odd (col 0) (hcol 0) ho, map_zero]
  -- the vanishing of the odd wheels
  have hodd : ∀ m, Odd m → M.wh (FreeAlgebra.ι k 0 ^ m) = 0 ∧ M.wh (FreeAlgebra.ι k 1 ^ m) = 0 ∧
      M.wh ((FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) ^ m) = 0 := by
    intro m hm
    have hm0 : m ≠ 0 := fun h => by
      rw [h] at hm
      exact Nat.not_odd_zero hm
    refine ⟨?_, ?_, ?_⟩
    · exact (hwh.pow_ι 0 m hm0).trans
        (by rw [colourHom_wheel_of_odd (col 0) (hcol 0) hm, smul_zero])
    · exact (hwh.pow_ι 1 m hm0).trans
        (by rw [colourHom_wheel_of_odd (col 1) (hcol 1) hm, smul_zero])
    · exact (hwh.pow_add m hm0).trans
        (by rw [colourHom_wheel_of_odd (col 0) (hcol 0) hm, map_zero, smul_zero])
  -- the graftings plus the divergences are combinations of link relators
  have hL : ∀ (i : Fin 2) (p q : ℕ), ∀ g ∈ M.tree p, ∀ a ∈ degreePart k κ q,
      M.graft i g a + M.dv i g * a ∈ linkRelators κ (col 0) ⊔ linkRelators κ (col 1) := by
    intro i p q g _ a _
    have h1 : M.graft i g a + M.dv i g * a =
        -(graft κ (col i) (hcol i) g a + rootFuse κ (col i) (hcol i) g * a) := by
      change (-graft κ (col i) (hcol i)) g a + (-rootFuse κ (col i) (hcol i)) g * a = _
      rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, neg_mul, neg_add]
    rw [h1]
    have h2 := Submodule.neg_mem _
      (graft_add_rootFuse_mul_mem_linkRelators κ (col i) (hcol i) g a)
    have hi : linkRelators (k := k) κ (col i) ≤
        linkRelators κ (col 0) ⊔ linkRelators κ (col 1) := by
      have h := Fin.exists_fin_two.mp ⟨i, rfl⟩
      rcases h with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    exact hi h2
  have key := M.component_kernel_mul_kernel_sub_mem hL hodd d
  rw [hΩ 0, hΩ 1, hΔ] at key
  rw [doublingSeries_kernel k κ (col 0) (col 1) (hcol 0) (hcol 1)
    (ne_of_interval_of_asterisk κ hz (hcol 0)) (ne_of_interval_of_asterisk κ hz (hcol 1))
    fun h => absurd (hinj h) (by decide)]
  exact key

end Model

end TangleSpace

end Jacobi

end

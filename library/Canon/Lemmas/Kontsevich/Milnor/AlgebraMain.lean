/-
The algebra that turns the two comparison formulas of the Habegger–Masbaum theorem into the
statement about the tree part.
-/
import Canon.Jacobi.TreeMap
import Canon.Lemmas.Jacobi.Forest.LegPart
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Canon.Lemmas.Jacobi.TreeKernel
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Algebra.Lie.FreeCentralizer

/-!
# From the two comparison formulas to the tree part

Let `β_d` be the part of degree `d` of the Kontsevich integral of a string link on `m` strings
without its framing, read as a combination of Jacobi diagrams with free legs of `m` colours. The
comparison of the tree part of `β` with the Milnor invariants rests on two formulas for the
elements `α_j` of the completed free algebra (the values at the bottom of the Wirtinger–KZ
family): one relates the commutator of `β_d` with the chord to an extra strand to the `α_j`
(the Kontsevich side), the other computes the `α_j` from the longitudes (the Milnor side). This
file contains the algebra that derives the statement on the tree part from these two formulas.
It is written for abstract linear maps with the properties that the maps of diagrams have, so
that it depends on none of their constructions:

* `dd j`, the polarised tree map: a forest `D` goes to the sum, over its components `K` and the
  legs `l` of `K` of colour `j`, of `T_l(K) ⊗ [D ∖ K]`;
* `glue j`, which puts a root of colour `j` back;
* `P`, the deframing transported to the diagrams with free legs;
* `Ξ`, the functional on the diagrams on `m` strands and one extra strand.

## Main results

* `Kontsevich.Milnor.mem_cyclePart_of_polarised_eq_of_tmul`: an element of positive degree that
  is fixed by `P` modulo cycles and whose polarised tree maps are of the form `A_j ⊗ y_j` is a
  combination of diagrams with a cycle.
* `Kontsevich.Milnor.treeMap_eq_of_polarised_eq`: the tree map of an element whose polarised
  tree maps are `ℓ_j ⊗ 1 + A_j ⊗ y_j`.
* `Kontsevich.Milnor.rTensor_adGen_polarised_eq`: the two comparison formulas give the
  polarised tree maps of `β_d` up to the kernel of `ad A_j`.
* `Kontsevich.Milnor.mem_cyclePart_and_treeMap_eq`: the conclusion: `β_n` is a combination of
  diagrams with a cycle for `1 ≤ n < K`, and the tree map of `β_K` is `∑_j a_j ⊗ ℓ_j`.
-/

noncomputable section

open TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] {X : Type*} [DecidableEq X]

/-- The coefficient of the generator `j` in an element of the free Lie algebra: the map of Lie
algebras to the scalars, with the zero bracket, that sends the generator `j` to one and the
other generators to zero. -/
def genCoeff (j : X) : FreeLieAlgebra R X →ₗ⁅R⁆ R :=
  lift R (Pi.single j 1)

variable {R}

/-- The coefficient of the generator `j` in the generator `x` is `1` if `x = j` and `0` if not. -/
theorem genCoeff_of (j x : X) : genCoeff R j (of R x) = if x = j then 1 else 0 := by
  rw [genCoeff, lift_of_apply, Pi.single_apply]

/-- The coefficient of a generator in a bracket is zero. -/
theorem genCoeff_lie (j : X) (u v : FreeLieAlgebra R X) : genCoeff R j ⁅u, v⁆ = 0 := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm, sub_self]

/-- The coefficient of a generator in a homogeneous element of degree at least two is zero. -/
theorem genCoeff_eq_zero_of_mem_gradedPart (j : X) {n : ℕ} (hn : 2 ≤ n)
    {ℓ : FreeLieAlgebra R X} (hℓ : ℓ ∈ gradedPart R X n) : genCoeff R j ℓ = 0 := by
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    cases a with
    | of x =>
      have h1 : (FreeMagma.of x).length = 1 := rfl
      rw [Set.mem_ofPred_eq, h1] at ha
      omega
    | mul a b => exact genCoeff_lie j _ _
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

variable (R)

/-- The coefficient of `a_j ⊗ A_j` in an element of `H ⊗ L(H)`: the linear form
`a ⊗ ℓ ↦ a_j · (coefficient of the generator j in ℓ)`. -/
def diagCoeff (j : X) : (X →₀ R) ⊗[R] FreeLieAlgebra R X →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (Finsupp.lapply j)
    (genCoeff R j : FreeLieAlgebra R X →ₗ[R] R))

variable {R}

/-- On a pure tensor `a ⊗ ℓ` the linear form is `a_j` times the coefficient of the generator `j` in
`ℓ`. -/
theorem diagCoeff_tmul (j : X) (a : X →₀ R) (ℓ : FreeLieAlgebra R X) :
    diagCoeff R j (a ⊗ₜ[R] ℓ) = a j * genCoeff R j ℓ :=
  rfl

/-- The coefficient of `a_j ⊗ A_j` vanishes on `H ⊗ L_n(H)` for `n ≥ 2`. -/
theorem diagCoeff_eq_zero_of_mem_range (j : X) {n : ℕ} (hn : 2 ≤ n)
    {t : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    (ht : t ∈ LinearMap.range (LinearMap.lTensor (X →₀ R) (gradedPart R X n).subtype)) :
    diagCoeff R j t = 0 := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a ℓ =>
    rw [LinearMap.lTensor_tmul, diagCoeff_tmul, Submodule.subtype_apply,
      genCoeff_eq_zero_of_mem_gradedPart j hn ℓ.2, mul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end FreeLieAlgebra

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.TangleSpace Jacobi.Forest FreeLieAlgebra

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- The bracket with the generator `A_j`, read in the noncommutative polynomials:
`ℓ ↦ A_j ℓ - ℓ A_j`. -/
def adGen (k : Type*) [Field k] [CharZero k] {m : ℕ} (j : Fin m) :
    FreeLieAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m) :=
  (toFreeAlgebra k (Fin m) : FreeLieAlgebra k (Fin m) →ₗ[k] FreeAlgebra k (Fin m)) ∘ₗ
    (LieAlgebra.ad k (FreeLieAlgebra k (Fin m)) (of k j) :
      Module.End k (FreeLieAlgebra k (Fin m)))

/-- The bracket with the generator `A_j`, read in the noncommutative polynomials, takes `ℓ` to
`A_j ℓ - ℓ A_j`. -/
theorem adGen_apply (j : Fin m) (ℓ : FreeLieAlgebra k (Fin m)) :
    adGen k j ℓ = FreeAlgebra.ι k j * toFreeAlgebra k (Fin m) ℓ -
      toFreeAlgebra k (Fin m) ℓ * FreeAlgebra.ι k j := by
  rw [adGen, LinearMap.comp_apply, LieAlgebra.ad_apply, LieHom.coe_toLinearMap, toFreeAlgebra_lie,
    toFreeAlgebra_of]

/-! ### Elements whose polarised tree maps are multiples of the generators -/

section Cycle

variable {P : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
  {SS : TangleDiagram (Fin m) → Prop}

omit [CharZero k] in
/-- The induction on the number of trivalent vertices: a combination `b` of diagrams with a
cycle and of diagrams with the property `SS`, fixed modulo cycles by an operator `P` that
preserves the cycles and sends a diagram with the property `SS` to a combination of cycles and
of diagrams with more trivalent vertices, is a combination of diagrams with a cycle. -/
theorem mem_cyclePart_of_mem_span_sup
    (hP0 : ∀ x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk),
      P x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk))
    (hP1 : ∀ D : TangleDiagram (Fin m), SS D → P (of k _ D) ∈
      cyclePart k (fun _ : Fin m => SiteKind.asterisk) ⊔ Submodule.span k
        {x | ∃ D' : TangleDiagram (Fin m), Fintype.card D.V < Fintype.card D'.V ∧ x = of k _ D'})
    {b : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ Submodule.span k {x | ∃ D : TangleDiagram (Fin m), SS D ∧ x = of k _ D} ⊔
      cyclePart k (fun _ : Fin m => SiteKind.asterisk))
    (hPb : P b - b ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :
    b ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
  -- `b` is, modulo cycles, a combination of `SS`-diagrams with at least `v` vertices
  have step : ∀ v : ℕ, b ∈ Submodule.span k
      {x | ∃ D : TangleDiagram (Fin m), (SS D ∧ v ≤ Fintype.card D.V) ∧ x = of k _ D} ⊔
        cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
    intro v
    induction v with
    | zero =>
      refine SetLike.le_def.mp (sup_le_sup_right (Submodule.span_mono ?_) _) hb
      rintro _ ⟨D, hD, rfl⟩
      exact ⟨D, ⟨hD, Nat.zero_le _⟩, rfl⟩
    | succ v ih =>
      obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.mp ih
      -- `P` sends `s` into cycles plus diagrams with more than `v` vertices
      have hPs : ∀ s ∈ Submodule.span k
          {x | ∃ D : TangleDiagram (Fin m), (SS D ∧ v ≤ Fintype.card D.V) ∧ x = of k _ D},
          P s ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) ⊔ Submodule.span k
            {x | ∃ D' : TangleDiagram (Fin m), v < Fintype.card D'.V ∧ x = of k _ D'} := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨D, ⟨hD, hv⟩, rfl⟩ := hx
          refine SetLike.le_def.mp (sup_le_sup_left (Submodule.span_mono ?_) _) (hP1 D hD)
          rintro _ ⟨D', hD', rfl⟩
          exact ⟨D', lt_of_le_of_lt hv hD', rfl⟩
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
      -- so the part of `b` with `v` vertices is a combination of cycles
      have hvb : vertexPart k v b ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
        have e : b = P s + P c - (P b - b) := by
          rw [← map_add, hsc]
          abel
        obtain ⟨c', hc', u, hu, hcu⟩ := Submodule.mem_sup.mp (hPs s hs)
        rw [e, map_sub, map_add, ← hcu, map_add,
          countPart_eq_zero_of_mem_span TangleDiagram.isFreeCount_card_V
            (P := fun D' : TangleDiagram (Fin m) => v < Fintype.card D'.V)
            (fun D' hD' => Nat.ne_of_gt hD') hu, add_zero]
        exact Submodule.sub_mem _ (Submodule.add_mem _
          (countPart_mem_cyclePart TangleDiagram.isFreeCount_card_V v hc')
          (countPart_mem_cyclePart TangleDiagram.isFreeCount_card_V v (hP0 c hc)))
          (countPart_mem_cyclePart TangleDiagram.isFreeCount_card_V v hPb)
      have hvs : vertexPart k v s ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
        have e : vertexPart k v s = vertexPart k v b - vertexPart k v c := by
          rw [← hsc, map_add, add_sub_cancel_right]
        rw [e]
        exact Submodule.sub_mem _ hvb
          (countPart_mem_cyclePart TangleDiagram.isFreeCount_card_V v hc)
      have e : b = (s - vertexPart k v s) + (vertexPart k v s + c) := by
        rw [← hsc]
        abel
      rw [e]
      refine Submodule.add_mem_sup (Submodule.span_mono ?_
        (sub_countPart_mem_span TangleDiagram.isFreeCount_card_V v hs)) (Submodule.add_mem _ hvs hc)
      rintro _ ⟨D, ⟨⟨hD, hv⟩, hne⟩, rfl⟩
      exact ⟨D, ⟨hD, Nat.succ_le_of_lt (lt_of_le_of_ne hv (Ne.symm hne))⟩, rfl⟩
  obtain ⟨N, hN⟩ := exists_forall_eq_sum_countPart (k := k) TangleDiagram.isFreeCount_card_V b
  obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.mp (step N)
  rw [hN N le_rfl]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← hsc, map_add, countPart_eq_zero_of_mem_span TangleDiagram.isFreeCount_card_V
    (P := fun D : TangleDiagram (Fin m) => SS D ∧ N ≤ Fintype.card D.V)
    (fun D hD => Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hq) hD.2)) hs, zero_add]
  exact countPart_mem_cyclePart TangleDiagram.isFreeCount_card_V q hc

variable
  {dd : Fin m → TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
    FreeLieAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk))}
  {glue : Fin m → FreeLieAlgebra k (Fin m) ⊗[k]
    (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)) →ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)}

omit [CharZero k] in
/-- Gluing the roots back multiplies by the number of legs, modulo cycles. -/
theorem sum_glue_eq_mkQ_legEuler
    (hG1 : ∀ D : TangleDiagram (Fin m), ∑ j, glue j (dd j (of k _ D)) =
      (Fintype.card D.L : k) • Submodule.mkQ _ (of k _ D))
    (x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) :
    ∑ j, glue j (dd j x) = Submodule.mkQ _ (legEuler k x) := by
  have h : ∑ j, (glue j).comp (dd j) = (Submodule.mkQ _).comp (legEuler k) :=
    hom_ext fun D => by
      rw [LinearMap.sum_apply, LinearMap.comp_apply, legEuler_of, map_smul, ← hG1 D]
      rfl
  have h1 := LinearMap.congr_fun h x
  rwa [LinearMap.sum_apply] at h1

/-- **Vanishing of the tree part.** Let `b` be a combination of Jacobi diagrams of degree
`n ≥ 1` with free legs of `m` colours, fixed modulo cycles by the operator `P`. If for every
colour `j` the polarised tree map `dd j b` is of the form `A_j ⊗ y_j`, then `b` is a combination
of diagrams with a cycle. Here `glue j` puts a root of colour `j` back, so that the sum over `j`
of `glue j ∘ dd j` multiplies a diagram by the number of its legs, modulo cycles, and `glue j`
sends `A_j ⊗ y` to a combination of diagrams with the property `SS` (a strut with both legs of
one colour among the components); `P` preserves the cycles and sends a diagram with the property
`SS` to a combination of cycles and of diagrams with more trivalent vertices. -/
theorem mem_cyclePart_of_polarised_eq_of_tmul
    (hP0 : ∀ x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk),
      P x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk))
    (hP1 : ∀ D : TangleDiagram (Fin m), SS D → P (of k _ D) ∈
      cyclePart k (fun _ : Fin m => SiteKind.asterisk) ⊔ Submodule.span k
        {x | ∃ D' : TangleDiagram (Fin m), Fintype.card D.V < Fintype.card D'.V ∧ x = of k _ D'})
    (hG1 : ∀ D : TangleDiagram (Fin m), ∑ j, glue j (dd j (of k _ D)) =
      (Fintype.card D.L : k) • Submodule.mkQ _ (of k _ D))
    (hG2 : ∀ j y, glue j (FreeLieAlgebra.of k j ⊗ₜ[k] y) ∈
      (Submodule.span k {x | ∃ D : TangleDiagram (Fin m), SS D ∧ x = of k _ D}).map
        (Submodule.mkQ _))
    {n : ℕ} (hn : 1 ≤ n) {b : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ degreePart k (fun _ : Fin m => SiteKind.asterisk) n)
    (hPb : P b - b ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk))
    (hd : ∀ j, ∃ y, dd j b = FreeLieAlgebra.of k j ⊗ₜ[k] y) :
    b ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
  -- the Euler operator of `b` is a combination of `SS`-diagrams and cycles
  have h1 : legEuler k b ∈
      Submodule.span k {x | ∃ D : TangleDiagram (Fin m), SS D ∧ x = of k _ D} ⊔
        cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
    have h2 : Submodule.mkQ (cyclePart k (fun _ : Fin m => SiteKind.asterisk)) (legEuler k b) ∈
        (Submodule.span k {x | ∃ D : TangleDiagram (Fin m), SS D ∧ x = of k _ D}).map
          (Submodule.mkQ _) := by
      rw [← sum_glue_eq_mkQ_legEuler hG1]
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨y, hy⟩ := hd j
      rw [hy]
      exact hG2 j y
    obtain ⟨s, hs, hse⟩ := h2
    have h3 : legEuler k b - s ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hse.symm
    have e : legEuler k b = s + (legEuler k b - s) := by abel
    rw [e]
    exact Submodule.add_mem_sup hs h3
  -- hence so is `b`, the sum of its parts with a given number of legs
  obtain ⟨N, hN⟩ := exists_forall_eq_sum_countPart (k := k) TangleDiagram.isFreeCount_card_L b
  refine mem_cyclePart_of_mem_span_sup hP0 hP1 ?_ hPb
  rw [hN N le_rfl]
  refine Submodule.sum_mem _ fun q _ => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [legPart_zero_of_mem_degreePart hn hb]
    exact Submodule.zero_mem _
  · have h4 : (q : k) • legPart k q b ∈
        Submodule.span k {x | ∃ D : TangleDiagram (Fin m), SS D ∧ x = of k _ D} ⊔
          cyclePart k (fun _ : Fin m => SiteKind.asterisk) := by
      rw [← legPart_legEuler]
      obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.mp h1
      rw [← hsc, map_add]
      refine Submodule.add_mem_sup (Submodule.span_mono ?_
        (countPart_mem_span TangleDiagram.isFreeCount_card_L q hs))
        (countPart_mem_cyclePart TangleDiagram.isFreeCount_card_L q hc)
      rintro _ ⟨D, hD, rfl⟩
      exact ⟨D, hD.1, rfl⟩
    have hq0 : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have e : legPart k q b = (q : k)⁻¹ • ((q : k) • legPart k q b) := by
      rw [smul_smul, inv_mul_cancel₀ hq0, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ h4

end Cycle

variable
  {dd : Fin m → TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
    FreeLieAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk))}
  {ε : (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
    cyclePart k (fun _ : Fin m => SiteKind.asterisk)) →ₗ[k] k}
  {one : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
    cyclePart k (fun _ : Fin m => SiteKind.asterisk)}

/-! ### The tree map of an element with given polarised tree maps -/

omit [CharZero k] in
/-- **The tree map from the polarised tree maps.** Let the tree map be recovered from the
polarised tree maps `dd j` and the coefficient `ε` of the empty diagram by
`treeMap b = ∑_j a_j ⊗ (id ⊗ ε) (dd j b)`. If `dd j b = ℓ_j ⊗ 1 + A_j ⊗ y_j` for every `j`,
where the coefficient of `A_j` in `ℓ_j` vanishes, and the coefficient of `a_j ⊗ A_j` in the tree
map of `b` vanishes, then the tree map of `b` is `∑_j a_j ⊗ ℓ_j`. -/
theorem treeMap_eq_of_polarised_eq (hε : ε one = 1)
    (hT : ∀ b, treeMap k m b = ∑ j, Finsupp.single j (1 : k) ⊗ₜ[k]
      TensorProduct.rid k (FreeLieAlgebra k (Fin m))
        ((ε.lTensor (FreeLieAlgebra k (Fin m))) (dd j b)))
    {b : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    {ℓ : Fin m → FreeLieAlgebra k (Fin m)} (hℓ : ∀ j, genCoeff k j (ℓ j) = 0)
    (hb : ∀ j, diagCoeff k j (treeMap k m b) = 0)
    (hd : ∀ j, ∃ y, dd j b = ℓ j ⊗ₜ[k] one + FreeLieAlgebra.of k j ⊗ₜ[k] y) :
    treeMap k m b = ∑ j, Finsupp.single j (1 : k) ⊗ₜ[k] ℓ j := by
  choose y hy using hd
  have h1 : treeMap k m b =
      ∑ j, Finsupp.single j (1 : k) ⊗ₜ[k] (ℓ j + ε (y j) • FreeLieAlgebra.of k j) := by
    rw [hT b]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, TensorProduct.rid_tmul, hε, one_smul]
  have h2 : ∀ j, ε (y j) = 0 := by
    intro j
    have h3 := hb j
    rw [h1, map_sum, Finset.sum_eq_single j] at h3
    · rw [diagCoeff_tmul, Finsupp.single_eq_same, one_mul, map_add, hℓ j, zero_add,
        map_smul, genCoeff_of, if_pos rfl, smul_eq_mul, mul_one] at h3
      exact h3
    · intro i _ hij
      rw [diagCoeff_tmul, Finsupp.single_eq_of_ne hij.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2 j, zero_smul, add_zero]

omit [CharZero k] in
/-- The coefficient of `a_j ⊗ A_j` in the tree map of an element of degree at least two
vanishes. -/
theorem diagCoeff_treeMap_eq_zero_of_mem_degreePart (j : Fin m) {n : ℕ} (hn : 2 ≤ n)
    {b : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hb : b ∈ degreePart k (fun _ : Fin m => SiteKind.asterisk) n) :
    diagCoeff k j (treeMap k m b) = 0 := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    by_cases hT : D.IsTree
    · rw [treeMap_of_isTree k m hT]
      have h1 := TangleDiagram.treeTensor_mem_bracketKernel_degree k hT
      rw [hD, mem_bracketKernel_iff_tensorBracket] at h1
      exact diagCoeff_eq_zero_of_mem_range j hn h1.1
    · rw [treeMap_of_not_isTree k m hT, map_zero]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]

/-! ### From the two comparison formulas to the polarised tree maps -/

variable
  {s : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.interval)}
  {β : ℕ → TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
  {Ξ : TangleSpace k (starKinds m) →ₗ[k]
    FreeAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk))}
  {a : Fin m → ℕ → FreeAlgebra k (Fin m)}

/-- **The polarised tree maps of the integral.** Let `s` carry the diagrams with free legs to
the diagrams on `m` strands, and let `Ξ` be a linear map on the diagrams on the `m` strands and
one extra strand `*` that vanishes on the diagrams with a cycle or with two legs on `*` in one
component, sends `top u` to `u ⊗ 1`, and sends the commutator of (the image of) `b` with the
chord from the strand `j` to `*` to `(ad A_j ⊗ id) (dd j b)`. Let `a j d` be elements of the
free algebra with `a j 0 = 0`, `a j 1 = A_j`, `a j d = 0` for `2 ≤ d ≤ K`, and let `β_d` satisfy
the comparison formula of the Kontsevich side:
`β_d · τ_j - ∑_{p + q = d + 1} top (a j p) · β_q` lies in the span of the diagrams with a cycle
or with two legs on `*` in one component. Then `(ad A_j ⊗ id) (dd j β_d)` vanishes for `d < K`
and equals `a j (K + 1) ⊗ 1` for `d = K`. -/
theorem rTensor_adGen_polarised_eq {K : ℕ} (hK : 1 ≤ K)
    (hΞ0 : ∀ x ∈ starPart k (starKinds m), Ξ x = 0)
    (hΞ2 : ∀ b j,
      Ξ (stack k (starKinds m) (starKinds_free m) (emb k m (s b)) (strutClass k m j) -
        stack k (starKinds m) (starKinds_free m) (strutClass k m j) (emb k m (s b))) =
        (adGen k j).rTensor _ (dd j b))
    (hΞ3 : ∀ u, Ξ (top k m u) = u ⊗ₜ[k] one)
    (ha0 : ∀ j, a j 0 = 0) (ha1 : ∀ j, a j 1 = FreeAlgebra.ι k j)
    (ha : ∀ j d, 2 ≤ d → d ≤ K → a j d = 0)
    (hβ0 : emb k m (s (β 0)) = of k (starKinds m) (TangleDiagram.empty _))
    (hKON : ∀ (d : ℕ) (j : Fin m),
      stack k (starKinds m) (starKinds_free m) (emb k m (s (β d))) (strutClass k m j) -
        ∑ p ∈ Finset.antidiagonal (d + 1),
          stack k (starKinds m) (starKinds_free m) (top k m (a j p.1)) (emb k m (s (β p.2))) ∈
        starPart k (starKinds m))
    {d : ℕ} (hd : d ≤ K) (j : Fin m) :
    (adGen k j).rTensor _ (dd j (β d)) = if d = K then a j (K + 1) ⊗ₜ[k] one else 0 := by
  have h1 := hΞ0 _ (hKON d j)
  rw [map_sub, sub_eq_zero] at h1
  rw [← hΞ2, map_sub, h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  -- the terms of the sum: only `p = 1` and, for `d = K`, `p = K + 1` survive
  have hz : ∀ p ∈ Finset.range (d + 1 + 1), p ≠ 1 → p ≠ K + 1 →
      Ξ (stack k (starKinds m) (starKinds_free m) (top k m (a j p))
        (emb k m (s (β (d + 1 - p))))) = 0 := by
    intro p hp hp1 hpK
    have hp' := Finset.mem_range.mp hp
    have hap : a j p = 0 := by
      rcases Nat.eq_zero_or_pos p with rfl | h0
      · exact ha0 j
      · exact ha j p (by omega) (by omega)
    rw [hap, map_zero, map_zero, LinearMap.zero_apply, map_zero]
  have hone : Ξ (stack k (starKinds m) (starKinds_free m) (top k m (a j 1))
      (emb k m (s (β (d + 1 - 1))))) =
      Ξ (stack k (starKinds m) (starKinds_free m) (strutClass k m j) (emb k m (s (β d)))) := by
    rw [ha1, top_ι, Nat.add_sub_cancel]
  by_cases hdK : d = K
  · subst hdK
    rw [if_pos rfl, Finset.sum_eq_add (1 : ℕ) (d + 1) (by omega)
      (fun p hp hpp => hz p hp hpp.1 hpp.2)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), hone, add_sub_cancel_left,
      Nat.sub_self, hβ0, stack_empty_right, hΞ3]
  · rw [if_neg hdK, Finset.sum_eq_single (1 : ℕ)
      (fun p hp hp1 => hz p hp hp1 (by have := Finset.mem_range.mp hp; omega))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), hone, sub_self]

/-! ### The conclusion -/

variable
  {glue : Fin m → FreeLieAlgebra k (Fin m) ⊗[k]
    (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)) →ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)}
  {P : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
  {SS : TangleDiagram (Fin m) → Prop}

/-- **The algebra of the Habegger–Masbaum theorem.** Let `β_d` be combinations of Jacobi
diagrams of degree `d` with free legs of `m` colours, fixed by `P` (the deframing), that satisfy
the comparison formula of the Kontsevich side for elements `a j d` of the free algebra, and let
the `a j d` be given by the Milnor side: `a j 0 = 0`, `a j 1 = A_j`, `a j d = 0` for
`2 ≤ d ≤ K` and `a j (K + 1) = A_j ℓ_j - ℓ_j A_j` for Lie elements `ℓ_j`. Suppose that the
coefficient of `A_j` in `ℓ_j` and the coefficient of `a_j ⊗ A_j` in the tree map of `β_K`
vanish (both hold for `K ≥ 2` if `ℓ_j` is homogeneous of degree `K`). Then `β_n` is a
combination of diagrams with a cycle for `1 ≤ n < K`, and the tree map of `β_K` is
`∑_j a_j ⊗ ℓ_j`. The maps `s`, `Ξ`, `dd`, `glue`, `P`, `ε` are any linear maps with the listed
properties of the maps of diagrams. -/
theorem mem_cyclePart_and_treeMap_eq {K : ℕ} (hK : 1 ≤ K)
    (hΞ0 : ∀ x ∈ starPart k (starKinds m), Ξ x = 0)
    (hΞ2 : ∀ b j,
      Ξ (stack k (starKinds m) (starKinds_free m) (emb k m (s b)) (strutClass k m j) -
        stack k (starKinds m) (starKinds_free m) (strutClass k m j) (emb k m (s b))) =
        (adGen k j).rTensor _ (dd j b))
    (hΞ3 : ∀ u, Ξ (top k m u) = u ⊗ₜ[k] one)
    (hP0 : ∀ x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk),
      P x ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk))
    (hP1 : ∀ D : TangleDiagram (Fin m), SS D → P (of k _ D) ∈
      cyclePart k (fun _ : Fin m => SiteKind.asterisk) ⊔ Submodule.span k
        {x | ∃ D' : TangleDiagram (Fin m), Fintype.card D.V < Fintype.card D'.V ∧ x = of k _ D'})
    (hG1 : ∀ D : TangleDiagram (Fin m), ∑ j, glue j (dd j (of k _ D)) =
      (Fintype.card D.L : k) • Submodule.mkQ _ (of k _ D))
    (hG2 : ∀ j y, glue j (FreeLieAlgebra.of k j ⊗ₜ[k] y) ∈
      (Submodule.span k {x | ∃ D : TangleDiagram (Fin m), SS D ∧ x = of k _ D}).map
        (Submodule.mkQ _))
    (hε : ε one = 1)
    (hT : ∀ b, treeMap k m b = ∑ j, Finsupp.single j (1 : k) ⊗ₜ[k]
      TensorProduct.rid k (FreeLieAlgebra k (Fin m))
        ((ε.lTensor (FreeLieAlgebra k (Fin m))) (dd j b)))
    {ℓ : Fin m → FreeLieAlgebra k (Fin m)} (ha0 : ∀ j, a j 0 = 0)
    (ha1 : ∀ j, a j 1 = FreeAlgebra.ι k j) (ha : ∀ j d, 2 ≤ d → d ≤ K → a j d = 0)
    (haK : ∀ j, a j (K + 1) = FreeAlgebra.ι k j * toFreeAlgebra k (Fin m) (ℓ j) -
      toFreeAlgebra k (Fin m) (ℓ j) * FreeAlgebra.ι k j)
    (hβ : ∀ d, β d ∈ degreePart k (fun _ : Fin m => SiteKind.asterisk) d)
    (hPβ : ∀ d, P (β d) = β d)
    (hβ0 : emb k m (s (β 0)) = of k (starKinds m) (TangleDiagram.empty _))
    (hKON : ∀ (d : ℕ) (j : Fin m),
      stack k (starKinds m) (starKinds_free m) (emb k m (s (β d))) (strutClass k m j) -
        ∑ p ∈ Finset.antidiagonal (d + 1),
          stack k (starKinds m) (starKinds_free m) (top k m (a j p.1)) (emb k m (s (β p.2))) ∈
        starPart k (starKinds m))
    (hℓ : ∀ j, genCoeff k j (ℓ j) = 0) (hβK : ∀ j, diagCoeff k j (treeMap k m (β K)) = 0) :
    (∀ n, 1 ≤ n → n < K → β n ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk)) ∧
      treeMap k m (β K) = ∑ j, Finsupp.single j (1 : k) ⊗ₜ[k] ℓ j := by
  have key := fun (d : ℕ) (hd : d ≤ K) (j : Fin m) =>
    rTensor_adGen_polarised_eq hK hΞ0 hΞ2 hΞ3 ha0 ha1 ha hβ0 hKON hd j
  refine ⟨fun n hn hnK => ?_, ?_⟩
  · refine mem_cyclePart_of_polarised_eq_of_tmul hP0 hP1 hG1 hG2 hn (hβ n) ?_ fun j => ?_
    · rw [hPβ n, sub_self]
      exact Submodule.zero_mem _
    · have h1 := key n hnK.le j
      rw [if_neg hnK.ne] at h1
      exact exists_eq_of_tmul_of_rTensor_toFreeAlgebra_comp_ad_eq_zero j h1
  · refine treeMap_eq_of_polarised_eq hε hT hℓ hβK fun j => ?_
    have h1 := key K le_rfl j
    rw [if_pos rfl, haK j, ← adGen_apply, ← LinearMap.rTensor_tmul, ← sub_eq_zero, ← map_sub]
      at h1
    obtain ⟨y, hy⟩ := exists_eq_of_tmul_of_rTensor_toFreeAlgebra_comp_ad_eq_zero j h1
    exact ⟨y, by rw [← hy]; abel⟩

end Milnor

end Kontsevich

end

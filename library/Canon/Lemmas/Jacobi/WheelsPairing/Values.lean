import Canon.Lemmas.Jacobi.FullOpenExamples
import Canon.Lemmas.Jacobi.WheelsPairing.SelfGlue

/-!
# Values of gluings of the wheels element to struts and to itself

By pseudo-linearity the operator of a term of the wheels element, or of a power of the strut, on
the wheels element is multiplication by a combination of graphs without legs. For a power of the
strut this is a power of `1 / 24` times the theta graph.

## Main definitions and results

* `Jacobi.FullOpenSpace.wheelsNorm k l`: the pairing of the term of degree `l` of `Ω` with itself.
* `Jacobi.FullOpenSpace.diffOp_component_wheels_component_wheels`: `∂` of a term of `Ω` on a term.
* `Jacobi.GaussianParts.selfGlue_component_wheels`: self-gluing of a term of `Ω`.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open Diagram GradedCompletion TangleDiagram

section ring

variable {R : Type*} [CommRing R] {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M]
  [DecidableEq M]

omit [DecidableEq V] in
/-- A graph without legs is the image of a trivalent graph. -/
theorem cls_eq_ofSpace_empty [IsEmpty M] (G : Diagram V M) :
    cls R G = ofSpace R Empty (Space.relabelLegs R (Equiv.equivOfIsEmpty M Empty) (G.cls R)) := by
  rw [ofSpace_relabelLegs, ofSpace_cls]

/-- The map of the trivalent graphs respects the disjoint union. -/
theorem ofSpace_empty_mul (a b : Space R Empty) :
    ofSpace R Empty (a * b) = ofSpace R Empty a * ofSpace R Empty b := by
  induction a using Space.induction_on with
  | h0 => simp
  | hadd a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | hof n D =>
    induction b using Space.induction_on with
    | h0 => simp
    | hadd b b' hb hb' => simp only [mul_add, map_add, hb, hb']
    | hsmul r b hb => simp only [mul_smul_comm, map_smul, hb]
    | hof m E =>
      rw [← Diagram.cls_fin, ← Diagram.cls_fin, Space.cls_mul_cls, ofSpace_cls, ofSpace_cls,
        ofSpace_cls, cls_mul_cls, closedSum, ← cls_map (D.sum E) (Equiv.refl _)
          (Equiv.sumEmpty Empty Empty), Diagram.relabelLegs]
      congr 2

/-- The empty trivalent graph goes to the empty graph. -/
theorem ofSpace_empty_one : ofSpace R Empty 1 = 1 := by
  rw [Space.one_def, ofSpace_cls, cls_eq_of _ (Equiv.refl (Fin 0))
    (Equiv.equivOfIsEmpty Empty (Fin 0)), of_zero_zero]

/-- The map of the trivalent graphs respects powers. -/
theorem ofSpace_empty_pow (a : Space R Empty) (n : ℕ) :
    ofSpace R Empty (a ^ n) = ofSpace R Empty a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ofSpace_empty_one]
  | succ n ih => rw [pow_succ, pow_succ, ofSpace_empty_mul, ih]

/-- Gluing all legs of two graphs with as many legs gives trivalent graphs. -/
theorem ofSpace_closedPart_diffOp {l : ℕ} {x y : FullOpenSpace R} (hx : x ∈ wheelsPart R l)
    (hy : y ∈ wheelsPart R l) :
    ofSpace R Empty (closedPart R (diffOp R x y)) = diffOp R x y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, -, rfl⟩ := hy
      rw [← cls_fin, ← cls_fin, diffOp_cls_cls, map_sum, map_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      have : IsEmpty {x : Fin l ⊕ Fin l // matching φ x = x} := by
        have h := Diagram.card_matching_fixed φ
        rw [Fintype.card_fin] at h
        exact Fintype.card_eq_zero_iff.mp (by omega)
      rw [cls_eq_ofSpace_empty, closedPart_ofSpace]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul r a _ ha => simp only [map_smul, ha]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

end ring

variable (k : Type*) [Field k] [CharZero k]

/-- The pairing of the term of degree `l` of the wheels element with itself. -/
def wheelsNorm (l : ℕ) : Space k Empty :=
  closedPart k (diffOp k (component (degreePart k) l (wheels k))
    (component (degreePart k) l (wheels k)))

variable {k}

/-- Pseudo-linearity for a combination of graphs with as many legs as vertices. -/
theorem diffOp_component_wheels_of_mem {l : ℕ} {x : FullOpenSpace k} (hx : x ∈ wheelsPart k l)
    (d : ℕ) :
    diffOp k x (component (degreePart k) d (wheels k)) =
      if l ≤ d then component (degreePart k) (d - l) (wheels k) *
        ofSpace k Empty (closedPart k (diffOp k x (component (degreePart k) l (wheels k))))
      else 0 := by
  rw [ofSpace_closedPart_diffOp hx (component_wheels_mem k l)]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    have h := diffOp_ofSpace_component_wheels (C.cls k) d
    rwa [ofSpace_cls, cls_fin, Fintype.card_fin] at h
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, LinearMap.add_apply]
    split_ifs <;> simp [mul_add]
  | smul r a _ ha =>
    rw [map_smul, LinearMap.smul_apply, ha, LinearMap.smul_apply]
    split_ifs <;> simp

/-- **The operator of a term of `Ω` on a term of `Ω`.** -/
theorem diffOp_component_wheels_component_wheels (l d : ℕ) :
    diffOp k (component (degreePart k) l (wheels k)) (component (degreePart k) d (wheels k)) =
      if l ≤ d then component (degreePart k) (d - l) (wheels k) *
        ofSpace k Empty (wheelsNorm k l) else 0 :=
  diffOp_component_wheels_of_mem (component_wheels_mem k l) d

omit [CharZero k] in
/-- The wheel with two spokes closed by joining its spokes is the theta graph. -/
theorem cls_glue_wheel_two (h : (wheelGraph 2).GlueValid (Equiv.swap (0 : Fin 2) 1)) :
    cls k ((wheelGraph 2).glue (Equiv.swap (0 : Fin 2) 1) h) =
      ofSpace k Empty (Diagram.theta.cls k) := by
  have hdec : ∀ x : Fin 2 × Fin 3, Sum.map id (fun _ => ()) (((wheelGraph 2).glue
      (Equiv.swap (0 : Fin 2) 1) ((wheelGraph 2).glueValid_of_involutive (by decide))).pair
        (Sum.inl x)) = Sum.map id (fun _ => ()) (Diagram.theta.pair (Sum.inl x)) := by decide
  have : IsEmpty {l : Fin 2 // Equiv.swap (0 : Fin 2) 1 l = l} :=
    ⟨fun ⟨l, hl⟩ => (show ∀ l : Fin 2, Equiv.swap (0 : Fin 2) 1 l ≠ l by decide) l hl⟩
  set g : {l : Fin 2 // Equiv.swap (0 : Fin 2) 1 l = l} ≃ Empty := Equiv.equivOfIsEmpty _ _
  rw [← cls_map _ (Equiv.refl (Fin 2)) g, ofSpace_cls]
  congr 1
  refine Diagram.ext fun y => ?_
  rcases y with x | e
  swap
  · exact e.elim
  obtain ⟨v, i⟩ := x
  have h1 := map_pair_apply (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 2))
    (Equiv.refl (Fin 3))) g) ((wheelGraph 2).glue (Equiv.swap (0 : Fin 2) 1) h) (Sum.inl (v, i))
  refine h1.trans ?_
  have h2 := hdec (v, i)
  rcases h3 : ((wheelGraph 2).glue (Equiv.swap (0 : Fin 2) 1) h).pair (Sum.inl (v, i)) with a | a
  swap
  · exact isEmptyElim a
  rw [h3] at h2
  rcases h4 : Diagram.theta.pair (Sum.inl (v, i)) with b | b
  swap
  · exact b.elim
  rw [h4] at h2
  simpa using h2

/-- The strut glued to the term of degree two of `Ω` is `1 / 24` times the theta graph. -/
theorem diffOp_strut_component_two_wheels :
    diffOp k (of k 0 2 OpenGraph.strut) (component (degreePart k) 2 (wheels k)) =
      (1 / 24 : k) • ofSpace k Empty (Diagram.theta.cls k) := by
  classical
  rw [component_two_wheels, map_smul, ← pow_one (of k 0 2 OpenGraph.strut),
    ← GaussianParts.cls_strutEnds, wheel, ← cls_fin, diffOp_cls_cls]
  have hswap : ∀ e : Fin 1 × Bool ↪ Fin 2,
      (GaussianParts.strutPairs e).1 = ⇑(Equiv.swap (0 : Fin 2) 1) := fun e => by
    have hfun : ∀ f : Fin 2 → Fin 2, (∀ x, f x ≠ x) → f = ⇑(Equiv.swap (0 : Fin 2) 1) := by
      decide
    refine hfun _ fun x => (GaussianParts.strutPairs_ne_iff e x).mpr ?_
    exact ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp⟩).2 x
  have hterm : ∀ e : Fin 1 × Bool ↪ Fin 2,
      cls k (((strutEnds 1).sum (wheelGraph 2)).glue (matching e)
        (glueValid_of_involutive _ (matching_matching e))) =
      ofSpace k Empty (Diagram.theta.cls k) := fun e => by
    rw [GaussianParts.glue_strutEnds, cls_map,
      ← cls_glue_wheel_two (k := k) ((wheelGraph 2).glueValid_of_involutive (by decide))]
    generalize hm : GaussianParts.strutPairs e = m
    obtain ⟨m, hm'⟩ := m
    obtain rfl : m = ⇑(Equiv.swap (0 : Fin 2) 1) := (congrArg Subtype.val hm).symm.trans (hswap e)
    rfl
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  norm_num [Fintype.card_prod, Nat.descFactorial]

/-- The powers of the strut glued to the terms of `Ω` of twice their degree. -/
theorem diffOp_strut_pow_component_wheels (s : ℕ) :
    diffOp k (of k 0 2 OpenGraph.strut ^ s) (component (degreePart k) (2 * s) (wheels k)) =
      ofSpace k Empty (((1 / 24 : k) • Diagram.theta.cls k) ^ s) := by
  induction s with
  | zero => rw [pow_zero, pow_zero, ofSpace_empty_one, diffOp_one, component_zero_wheels]
  | succ s ih =>
    have h := diffOp_ofSpace_component_wheels (k := k) (OpenGraph.strut.cls k) (2 * (s + 1))
    rw [ofSpace_cls, cls_fin, Fintype.card_fin, if_pos (by omega),
      diffOp_strut_component_two_wheels, show 2 * (s + 1) - 2 = 2 * s from by omega] at h
    rw [pow_succ, diffOp_mul, h, mul_comm (component (degreePart k) (2 * s) (wheels k)),
      ← map_smul, diffOp_ofSpace_mul, ih, ← ofSpace_empty_mul,
      ← pow_succ']

end FullOpenSpace

namespace GaussianParts

open FullOpenSpace GradedCompletion

variable {k : Type*} [Field k] [CharZero k]

/-- **Self-gluing of a term of `Ω`**: the pairs give powers of `a θ / 48`. -/
theorem selfGlue_component_wheels (a c : k) (d : ℕ) :
    selfGlue a c (component (FullOpenSpace.degreePart k) d (wheels k)) =
      ∑ s ∈ Finset.range (d / 2 + 1),
        (a ^ s * c ^ (d - 2 * s) / ((48 : k) ^ s * (s.factorial : k))) •
          (component (FullOpenSpace.degreePart k) (d - 2 * s) (wheels k) *
            ofSpace k Empty (Diagram.theta.cls k ^ s)) := by
  have h : ∀ x ∈ wheelsPart k d, selfGlue a c x = ∑ s ∈ Finset.range (d / 2 + 1),
      (a ^ s * c ^ (d - 2 * s) / ((2 : k) ^ s * (s.factorial : k))) •
        FullOpenSpace.diffOp k (FullOpenSpace.of k 0 2 OpenGraph.strut ^ s) x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      rw [← FullOpenSpace.cls_fin, selfGlue_eq_sum_diffOp hD, Fintype.card_fin]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
    | smul r x _ hx => simp only [map_smul, hx, Finset.smul_sum, smul_comm r]
  rw [h _ (component_wheels_mem k d)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs2 : 2 * s ≤ d := by
    have := Finset.mem_range.mp hs
    omega
  have h1 := diffOp_ofSpace_component_wheels (k := k) ((Diagram.strutEnds s).cls k) d
  rw [ofSpace_cls, cls_strutEnds, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm s 2, if_pos hs2, diffOp_strut_pow_component_wheels] at h1
  rw [h1, smul_pow, map_smul, mul_smul_comm, smul_smul]
  congr 1
  rw [one_div, inv_pow, show (48 : k) ^ s = 2 ^ s * 24 ^ s by rw [← mul_pow]; norm_num]
  field_simp

end GaussianParts

end Jacobi

end

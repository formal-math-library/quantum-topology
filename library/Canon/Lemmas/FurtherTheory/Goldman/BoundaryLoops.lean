/-
Boundary loops of an oriented surface and chains that they bound.
-/
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Surface.StandardGenerators.BoundaryLoopsUnique

/-!
# Boundary loops of surfaces

A boundary circle that is positive for an orientation is positive for the opposite one when it is
run backwards, so the opposite orientation has the inverse boundary loops; a chain that bounds the
loops gives one that bounds their inverses.  Disjoint boundary circles are at most as many as those
that make up the boundary.  On the chain of the relation the product of two characters, the first
of which vanishes on the boundary loops, is their intersection number on the handles.

## Main results

* `FurtherTheory.isPositiveBoundaryCircle_reverse`, `FurtherTheory.exists_boundaryCircles_reverse`,
  `FurtherTheory.d₂₁_reverse`, `FurtherTheory.isFundamentalGroupCycle_neg`: the opposite
  orientation.
* `FurtherTheory.le_of_boundaryCircles`: the number of boundary circles.
* `FurtherTheory.linearCombination_mul_relatorChain`: the intersection number.
-/

open Module
open FundamentalGroup (Concat)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A positive boundary circle run backwards is positive for the opposite orientation. -/
theorem isPositiveBoundaryCircle_reverse {γ : ℝ → S} (h : Surface.IsPositiveBoundaryCircle o γ) :
    Surface.IsPositiveBoundaryCircle (-o) fun t => γ (-t) := by
  have hneg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => -t := contDiff_neg.contMDiff
  refine ⟨h.1.comp hneg, fun t => ?_, fun s hs t ht he => ?_, ?_, ?_, fun t => ?_⟩
  · show γ (-(t + 1)) = γ (-t)
    rw [← h.2.1 (-(t + 1))]
    congr 1
    ring
  · obtain ⟨k, hk⟩ := h.exists_int_of_eq he
    have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
    have hk0 : k = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1))
      (Int.add_one_le_iff.2 (Int.cast_lt.1 h2))
    rw [hk0] at hk
    push_cast at hk
    linarith
  · simpa using h.2.2.2.1
  · show Set.range (fun t => γ (-t)) = connectedComponentIn _ (γ (-0))
    rw [neg_zero, show Set.range (fun t => γ (-t)) = Set.range γ from
      (Equiv.neg ℝ).surjective.range_comp γ]
    exact h.2.2.2.2.1
  · obtain ⟨e, he0, he1, heo⟩ := h.2.2.2.2.2 (-t)
    have hd : mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => γ (-t)) t (1 : ℝ) =
        -mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (-t) (1 : ℝ) := by
      have hd' := (hasFDerivAt_id (𝕜 := ℝ) t).neg.hasMFDerivAt
      have hc := ((h.1.mdifferentiableAt (x := -t) (by simp)).hasMFDerivAt.comp t hd').mfderiv
      refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc).trans ?_
      exact map_neg (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (-t)) (1 : ℝ)
    let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by simp⟩
    refine ⟨e.unitsSMul (Function.update 1 i (-1)), ?_, ?_, ?_⟩
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by simp [i]), Pi.one_apply, one_smul]
      exact he0
    · rw [hd, ← he1]
      simp [Basis.unitsSMul_apply, i]
    · rw [Basis.orientation_neg_single, heo]
      rfl

variable {x : S} {r : ℕ} {ℓ : Fin r → Concat S x}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A loop along a path, round and back, run backwards. -/
theorem mk_symm_eq_cast {y z : S} (h : z = y) (p : Path x y) (l : Path y y) :
    Concat.mk (p.trans (l.trans p.symm)).symm =
      Concat.mk ((p.cast rfl h).trans ((l.symm.cast h h).trans (p.cast rfl h).symm)) := by
  subst h
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_assoc]

/-- The inverses of the boundary loops are the boundary loops for the opposite orientation. -/
theorem exists_boundaryCircles_reverse
    (h : ∃ γ : Fin r → ℝ → S, (∀ j, Surface.IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧
          ℓ j = Concat.mk (p.trans (l.trans p.symm))) :
    ∃ γ : Fin r → ℝ → S, (∀ j, Surface.IsPositiveBoundaryCircle (-o) (γ j)) ∧
      (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧
          (ℓ j)⁻¹ = Concat.mk (p.trans (l.trans p.symm)) := by
  obtain ⟨γ, hγ, hd, hU, hl⟩ := h
  have hr : ∀ j, Set.range (fun t => γ j (-t)) = Set.range (γ j) := fun j =>
    (Equiv.neg ℝ).surjective.range_comp (γ j)
  refine ⟨fun j t => γ j (-t), fun j => isPositiveBoundaryCircle_reverse (hγ j),
    fun i j hij => ?_, ?_, fun j => ?_⟩
  · show Disjoint (Set.range fun t => γ i (-t)) (Set.range fun t => γ j (-t))
    rw [hr, hr]
    exact hd hij
  · simp only [hr]
    exact hU
  · obtain ⟨p, l, hl, he⟩ := hl j
    have h0 : γ j (-0) = γ j 0 := by rw [neg_zero]
    refine ⟨p.cast rfl h0, l.symm.cast h0 h0, fun t => ?_, ?_⟩
    · show l (unitInterval.symm t) = γ j (-t)
      rw [hl, unitInterval.coe_symm_eq, ← (hγ j).2.1 (-t), neg_add_eq_sub]
    · rw [he, Concat.inv_mk, mk_symm_eq_cast h0]

/-- The chain that bounds the inverse loops, from one that bounds the loops. -/
theorem d₂₁_reverse {π : Type} [Group π] {r : ℕ} {ℓ : Fin r → π} {z : π × π →₀ ℤ}
    (h : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z = ∑ j, Finsupp.single (ℓ j) 1) :
    (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom
        (∑ j, (Finsupp.single (ℓ j, (ℓ j)⁻¹) 1 + Finsupp.single (1, 1) 1) - z) =
      ∑ j, Finsupp.single (ℓ j)⁻¹ 1 := by
  have h' := (Goldman.d₂₁_trivial_apply z).symm.trans h
  refine (Goldman.d₂₁_trivial_apply _).trans ?_
  rw [map_sub, h', map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  simp only [one_smul, mul_one, mul_inv_cancel]
  abel

/-- The negative of a cycle of the fundamental class belongs to the opposite orientation. -/
theorem isFundamentalGroupCycle_neg {z : Concat S x × Concat S x →₀ ℤ}
    (h : Goldman.IsFundamentalGroupCycle o x z) : Goldman.IsFundamentalGroupCycle (-o) x (-z) := by
  obtain ⟨w, q, hw, hc⟩ := h
  refine ⟨-w, q, hw.neg_orientation, ?_⟩
  rw [← Finsupp.lmapDomain_apply ℤ ℤ, map_neg, Finsupp.lmapDomain_apply, sub_neg_eq_add,
    neg_add_eq_sub, ← neg_sub]
  exact neg_mem hc

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Disjoint boundary circles are at most as many as circles that make up the boundary. -/
theorem le_of_boundaryCircles [IsManifold (𝓡∂ 2) ∞ S] {o o' : Manifold.Orientation (𝓡∂ 2) S}
    {r r' : ℕ} {γ : Fin r → ℝ → S}
    {γ' : Fin r' → ℝ → S} (hγ : ∀ j, Surface.IsPositiveBoundaryCircle o (γ j))
    (hU : (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S)
    (hγ' : ∀ j, Surface.IsPositiveBoundaryCircle o' (γ' j))
    (hd : Pairwise fun i j => Disjoint (Set.range (γ' i)) (Set.range (γ' j))) : r' ≤ r := by
  have hex : ∀ j, ∃ i, Set.range (γ' j) = Set.range (γ i) := fun j => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.ge (hγ' j).2.2.2.1)
    refine ⟨i, ?_⟩
    rw [(hγ' j).2.2.2.2.1, (hγ i).2.2.2.2.1]
    exact (connectedComponentIn_eq ((hγ i).2.2.2.2.1 ▸ hi)).symm
  choose s hs using hex
  have hinj : Function.Injective s := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) (Set.mem_range_self 0)
      (by rw [hs j, ← hij, ← hs i]; exact Set.mem_range_self 0)
  simpa using Fintype.card_le_of_injective s hinj

/-- The product of two characters on the chain of the relation is their intersection number on
the handles, if the first one vanishes on the boundary loops. -/
theorem linearCombination_mul_relatorChain {π : Type*} [Group π] {g r : ℕ}
    (A B : π →* Multiplicative ℤ) (a b : Fin g → π) {c : Fin r → π} (hA : ∀ j, A (c j) = 1) :
    Finsupp.linearCombination ℤ (fun uv => (A uv.1).toAdd * (B uv.2).toAdd)
        (Goldman.relatorChain a b c) =
      ∑ i, ((A (a i)).toAdd * (B (b i)).toAdd - (A (b i)).toAdd * (B (a i)).toAdd) := by
  let U : (π →* Multiplicative ℤ) → π → ℚ := fun C x => ((C x).toAdd : ℤ)
  have hm : ∀ (C : π →* Multiplicative ℤ) (x y : π),
      U C (x * y) = U C x + (1 : Representation ℚ π ℚ) x (U C y) := fun C x y => by simp [U]
  have h0 : ∀ L : List π, (∀ x ∈ L, A x = 1) →
      QuasiHamiltonian.wordCup (1 : Representation ℚ π ℚ) (LinearMap.mul ℚ ℚ) id (U A) (U B) L =
        0 := fun L => by
    induction L with
    | nil => exact fun _ => rfl
    | cons x L ih =>
      intro hL
      rw [QuasiHamiltonian.wordCup_cons, ih fun y hy => hL y (List.mem_cons_of_mem x hy)]
      simp [U, hL x List.mem_cons_self]
  have h := Goldman.linearCombination_cup_relatorChain (B := LinearMap.mul ℚ ℚ)
    (fun w x y => rfl) (hm A) (hm B) a b c
  rw [h0 _ fun x hx => ?_, add_zero] at h
  · have h' : ((Finsupp.linearCombination ℤ (fun uv => (A uv.1).toAdd * (B uv.2).toAdd)
        (Goldman.relatorChain a b c) : ℤ) : ℚ) = Finsupp.linearCombination ℤ
          (fun xy => LinearMap.mul ℚ ℚ (U A xy.1) ((1 : Representation ℚ π ℚ) xy.1 (U B xy.2)))
          (Goldman.relatorChain a b c) := by
      simp [U, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [h, Goldman.handleSum] at h'
    refine Int.cast_injective (α := ℚ) (h'.trans ?_)
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [U]
    ring
  · rcases List.mem_cons.1 hx with rfl | hx
    · rw [Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      simp [commutatorElement_def]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact hA j

end FurtherTheory

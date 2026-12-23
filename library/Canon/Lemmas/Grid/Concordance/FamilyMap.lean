/-
Minus families and the maps of families of chains that carry both kinds of cluster families.
-/
import Canon.Lemmas.Grid.Concordance.ClusterFamily
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.LabelledMoves
import Mathlib.Algebra.CharP.Two

/-!
# Minus families and maps of families

A cluster family sees the grid complex of a link with the variable of one column of each
component set to zero.  A minus family adjoins a variable `u` instead and sees the complex in
which all these variables are equal to `u`: it is a sequence of families, the coefficients of the
powers of `u`, the first a cluster family and each later one having the one before it as the
correction in its boundary equation.  For a knot a minus family of level `k + 1` is the same as a
cycle of `C⁻(G)` of level `k` and Maslov grading zero with coefficient one at the top state.

The defect of a family with a correction is the chain by which its boundary equation fails.  A map
of families is additive and commutes with the defects, shifts the levels by `δ` and the gradings
by the change of the number of clusters, and carries the coefficients at the top state of cluster
families to those of cluster families.  So it carries families of both kinds.

## Main definitions

* `Grid.Diagram.familySum`, `Grid.Diagram.FamilyBoundary`: the boundary equation.
* `Grid.Diagram.familyDiff`: the defect of the equation.
* `Grid.Diagram.HasMinusFamily`: some minus family of a level exists.
* `Grid.Diagram.IsFamilyMap`: the maps.
* `Grid.IsFamilyKind`: a property of marked diagrams kept by these maps and by labelled moves.

## Main results

* `Grid.Diagram.IsFamilyMap.hasClusterFamily`, `Grid.Diagram.IsFamilyMap.hasMinusFamily`.
* `Grid.Diagram.familyDiff_familyDiff`: the defect of a defect is zero.
* `Grid.Diagram.familyDiff_contract`, `Grid.Diagram.familyDiff_homotopy`: the defects of derived
  families.
-/

open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {n n' l l' : ℕ}

/-- The right side of the boundary equation of the family `v` with the correction `u` at a set
of components. -/
noncomputable def familySum (m : Fin l → Fin n)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  ∑ t ∈ T, ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v (T.erase t) +
    u (T.erase t))

/-- The differential of the family `v` is the combination of the smaller members and of those of
the correction `u`. -/
def FamilyBoundary (G : Diagram n) (m : Fin l → Fin n)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  ∀ T, G.differential (ZMod 2) (fun _ => 1) (v T) = familySum m v u T

/-- The defect of the family `v` with the correction `u`: its differential and the combination
that it should be. -/
noncomputable def familyDiff (G : Diagram n) (m : Fin l → Fin n)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  G.differential (ZMod 2) (fun _ => 1) (v T) + familySum m v u T

/-- The sequence `v` is a minus family of level `L`: the coefficients of the powers of `u` of a
family for the variables `U_{m t} + u`, of which the first is a cluster family. -/
structure IsMinusFamily (G : Diagram n) (m : Fin l → Fin n) (cl : Fin l → ℕ) (L : ℤ)
    (v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) : Prop where
  /-- The part free of `u` is a cluster family. -/
  zero : G.IsClusterFamily m cl L (v 0)
  /-- Each later family has the one before it as correction. -/
  boundary : ∀ k, G.FamilyBoundary m (v (k + 1)) (v k)
  /-- The level of a member. -/
  level : ∀ (k : ℕ) T, v k T ∈ G.totalLevel (L + k - T.card)
  /-- The Maslov grading of a member. -/
  degree : ∀ (k : ℕ) T,
    v k T ∈ G.maslovPiece (ZMod 2) ((numClusters cl : ℤ) + 2 * k - T.card)

/-- The diagram has a minus family of level `L` for the marked columns and the clusters. -/
def HasMinusFamily (G : Diagram n) (m : Fin l → Fin n) (cl : Fin l → ℕ) (L : ℤ) : Prop :=
  ∃ v, G.IsMinusFamily m cl L v

/-- A map of families that shifts the level by `δ` and carries clusters `cl` to clusters `cl'`. -/
structure IsFamilyMap (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n)
    (m' : Fin l' → Fin n') (cl : Fin l → ℕ) (cl' : Fin l' → ℕ) (δ : ℤ)
    (Φ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
      Finset (Fin l') → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)) : Prop where
  /-- Sums go to sums. -/
  map_add : ∀ v v', Φ (v + v') = Φ v + Φ v'
  /-- The defects are respected. -/
  commutes : ∀ v u T, G'.familyDiff m' (Φ v) (Φ u) T = Φ (G.familyDiff m v u) T
  /-- The levels are shifted by `δ`. -/
  level : ∀ v (L : ℤ), (∀ T, v T ∈ G.totalLevel (L - T.card)) →
    ∀ T, Φ v T ∈ G'.totalLevel (L + δ - T.card)
  /-- The gradings are shifted by the change of the number of clusters. -/
  degree : ∀ v (e : ℤ),
    (∀ T, v T ∈ G.maslovPiece (ZMod 2) ((numClusters cl : ℤ) + e - T.card)) →
      ∀ T, Φ v T ∈ G'.maslovPiece (ZMod 2) ((numClusters cl' : ℤ) + e - T.card)
  /-- The coefficients at the top state find the new transversals. -/
  topCoeff_eq : ∀ v L, G.IsClusterFamily m cl L v → ∀ T,
    (IsTransversal cl' T → G'.topCoeff (Φ v T) = 1) ∧
      (¬ IsTransversal cl' T → G'.topCoeff (Φ v T) = 0)

/-- Without a correction the boundary equation is that of a cluster family. -/
theorem familyBoundary_zero_iff {G : Diagram n} {m : Fin l → Fin n}
    {v : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} :
    G.FamilyBoundary m v 0 ↔ ∀ T, G.differential (ZMod 2) (fun _ => 1) (v T) =
      ∑ t ∈ T, (MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v (T.erase t) := by
  simp [FamilyBoundary, familySum]

/-- A cluster family satisfies the boundary equation without a correction. -/
theorem IsClusterFamily.familyBoundary {G : Diagram n} {m : Fin l → Fin n} {cl : Fin l → ℕ}
    {L : ℤ} {v : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G.IsClusterFamily m cl L v) : G.FamilyBoundary m v 0 :=
  familyBoundary_zero_iff.2 hv.differential

/-- **The boundary equation applied twice gives zero.** -/
theorem familySum_familySum (m : Fin l → Fin n)
    (a b c : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) : familySum m (familySum m a b) (familySum m b c) T = 0 := by
  simp only [familySum, Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p hp => ?_) (fun p hp _ => ?_)
    (fun p hp => ?_) fun p _ => rfl
  · dsimp only
    rw [Finset.erase_right_comm (a := p.2) (b := p.1), mul_comm (MvPolynomial.X (m p.2))]
    ext x d
    simp only [Finsupp.add_apply, coeff_add, Finsupp.zero_apply, coeff_zero]
    ring_nf
    simp [CharTwo.two_eq_zero]
  · intro h
    exact (Finset.mem_erase.1 (Finset.mem_sigma.1 hp).2).1 (congrArg Sigma.fst h)
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
    exact Finset.mem_sigma.2 ⟨h4, Finset.mem_erase.2 ⟨h3.symm, h1⟩⟩

/-- An additive map that carries variables to variables carries sums of families to sums. -/
theorem map_familySum {m : Fin l → Fin n} {m' : Fin l → Fin n'}
    (f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)))
    (hf : ∀ t v, f ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v) =
      (MvPolynomial.X (m' t) : MvPolynomial (Fin n') (ZMod 2)) • f v)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) :
    f (familySum m v u T) = familySum m' (fun S => f (v S)) (fun S => f (u S)) T := by
  simp only [familySum, map_sum, map_add, hf]

/-- Twice a chain is zero. -/
theorem chain_add_self (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) : z + z = 0 := by
  ext x d
  simp [CharTwo.add_self_eq_zero]

/-- The sums over the images of sets of components. -/
theorem familySum_map (m : Fin l → Fin n) (s : Fin l' ↪ Fin l)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l')) :
    familySum m v u (T.map s) =
      familySum (m ∘ s) (fun S => v (S.map s)) (fun S => u (S.map s)) T := by
  simp only [familySum, Finset.sum_map, Finset.map_erase, Function.comp_apply]

/-- The sum over a set with one more component. -/
theorem familySum_insert (m : Fin l → Fin n)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    {x : Fin l} {T : Finset (Fin l)} (hx : x ∉ T) :
    familySum m v u (insert x T) =
      (MvPolynomial.X (m x) : MvPolynomial (Fin n) (ZMod 2)) • v T + u T +
        familySum m (fun S => v (insert x S)) (fun S => u (insert x S)) T := by
  rw [familySum, Finset.sum_insert hx, Finset.erase_insert hx]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.erase_insert_of_ne fun h : x = t => hx (h ▸ ht)]

/-- The sum of a sum of families. -/
theorem familySum_add (m : Fin l → Fin n)
    (v v' u u' : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) :
    familySum m (fun S => v S + v' S) (fun S => u S + u' S) T =
      familySum m v u T + familySum m v' u' T := by
  simp only [familySum, ← Finset.sum_add_distrib, smul_add]
  exact Finset.sum_congr rfl fun t _ => add_add_add_comm ..

/-- The members with the component `a` added, read at the sets without it. -/
noncomputable def contract (a : Fin l)
    (v : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  if a ∈ T then 0 else v (insert a T)

/-- The defect of the members with a component added. -/
theorem familyDiff_contract (G : Diagram n) (m : Fin l → Fin n)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (a : Fin l)
    (T : Finset (Fin l)) :
    G.familyDiff m (contract a v) (contract a u) T = contract a (G.familyDiff m v u) T +
      ((MvPolynomial.X (m a) : MvPolynomial (Fin n) (ZMod 2)) • v T + u T) := by
  by_cases ha : a ∈ T
  · rw [familyDiff, contract, contract, if_pos ha, if_pos ha, map_zero, zero_add, zero_add,
      familySum, Finset.sum_eq_single_of_mem a ha fun t _ hta => by
        simp [contract, Finset.mem_erase.2 ⟨Ne.symm hta, ha⟩],
      contract, contract, if_neg (Finset.notMem_erase a T), if_neg (Finset.notMem_erase a T),
      Finset.insert_erase ha]
  · rw [familyDiff, contract, contract, if_neg ha, if_neg ha, familyDiff,
      familySum_insert m v u ha,
      show familySum m (contract a v) (contract a u) T =
          familySum m (fun S => v (insert a S)) (fun S => u (insert a S)) T from
        Finset.sum_congr rfl fun t _ => by
          rw [contract, contract, if_neg fun hm => ha (Finset.mem_of_mem_erase hm),
            if_neg fun hm => ha (Finset.mem_of_mem_erase hm)]]
    linear_combination (norm := abel)
      -chain_add_self ((MvPolynomial.X (m a) : MvPolynomial (Fin n) (ZMod 2)) • v T + u T)

/-- The defect of the image of a family under a homotopy that is linear over the variables. -/
theorem familyDiff_homotopy {G : Diagram n} {m : Fin l → Fin n}
    {H : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))}
    {c : MvPolynomial (Fin n) (ZMod 2)}
    (hH : ∀ z, G.differential (ZMod 2) (fun _ => 1) (H z) +
      H (G.differential (ZMod 2) (fun _ => 1) z) = c • z)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) :
    G.familyDiff m (fun S => H (v S)) (fun S => H (u S)) T =
      H (G.familyDiff m v u T) + c • v T := by
  have h1 : H (familySum m v u T) = familySum m (fun S => H (v S)) (fun S => H (u S)) T :=
    map_familySum H.toAddMonoidHom (fun t z => map_smul H _ z) v u T
  rw [familyDiff, familyDiff, map_add, h1, ← hH (v T)]
  linear_combination (norm := abel)
    -chain_add_self (H (G.differential (ZMod 2) (fun _ => 1) (v T)))

/-- A map of chains that commutes with the differentials and carries variables to variables
carries defects to defects. -/
theorem map_familyDiff {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'}
    (f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)))
    (hf : ∀ t v, f ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v) =
      (MvPolynomial.X (m' t) : MvPolynomial (Fin n') (ZMod 2)) • f v)
    (hd : ∀ v, f (G.differential (ZMod 2) (fun _ => 1) v) =
      G'.differential (ZMod 2) (fun _ => 1) (f v))
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) :
    f (G.familyDiff m v u T) = G'.familyDiff m' (fun S => f (v S)) (fun S => f (u S)) T := by
  rw [familyDiff, familyDiff, map_add, hd, map_familySum f hf]

/-- The defects over the images of sets of components. -/
theorem familyDiff_map (G : Diagram n) (m : Fin l → Fin n) (s : Fin l' ↪ Fin l)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l')) :
    G.familyDiff m v u (T.map s) =
      G.familyDiff (m ∘ s) (fun S => v (S.map s)) (fun S => u (S.map s)) T := by
  rw [familyDiff, familyDiff, familySum_map]

/-- The defects add up. -/
theorem familyDiff_add (G : Diagram n) (m : Fin l → Fin n)
    (v v' u u' : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.familyDiff m (v + v') (u + u') = G.familyDiff m v u + G.familyDiff m v' u' := by
  funext T
  simp only [familyDiff, Pi.add_apply, map_add,
    show familySum m (v + v') (u + u') T = familySum m v u T + familySum m v' u' T from
      familySum_add m v v' u u' T]
  abel

/-- The defect of the zero families. -/
@[simp]
theorem familyDiff_zero (G : Diagram n) (m : Fin l → Fin n) : G.familyDiff m 0 0 = 0 := by
  funext T
  simp [familyDiff, familySum]

/-- The boundary equation says that the defect vanishes. -/
theorem familyBoundary_iff {G : Diagram n} {m : Fin l → Fin n}
    {v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} :
    G.FamilyBoundary m v u ↔ G.familyDiff m v u = 0 := by
  simp only [FamilyBoundary, funext_iff, familyDiff, Pi.zero_apply]
  refine forall_congr' fun T => ⟨fun h => by rw [h, chain_add_self], fun h => ?_⟩
  linear_combination (norm := abel) h - chain_add_self (familySum m v u T)

/-- **The defect of a defect is zero.** -/
theorem familyDiff_familyDiff (G : Diagram n) (m : Fin l → Fin n)
    (a b c : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.familyDiff m (G.familyDiff m a b) (G.familyDiff m b c) = 0 := by
  funext T
  have hd : ∀ z, G.differential (ZMod 2) (fun _ => 1)
      (G.differential (ZMod 2) (fun _ => 1) z) = 0 := fun z => by
    rw [← LinearMap.comp_apply,
      G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1,
      LinearMap.zero_apply]
  have hsplit : familySum m (G.familyDiff m a b) (G.familyDiff m b c) T =
      familySum m (fun S => G.differential (ZMod 2) (fun _ => 1) (a S))
        (fun S => G.differential (ZMod 2) (fun _ => 1) (b S)) T +
      familySum m (familySum m a b) (familySum m b c) T :=
    familySum_add m _ _ _ _ T
  rw [familyDiff, familyDiff, map_add, hd, hsplit, familySum_familySum, zero_add, add_zero,
    show G.differential (ZMod 2) (fun _ => 1) (familySum m a b T) = _ from
      map_familySum (G.differential (ZMod 2) (fun _ => 1)).toAddMonoidHom
        (fun t z => map_smul (G.differential (ZMod 2) (fun _ => 1)) _ z) a b T]
  exact chain_add_self _

/-- The members moved to the sets with the component `a`. -/
noncomputable def extend (a : Fin l)
    (g : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  if a ∈ T then g (T.erase a) else 0

/-- Moving the members commutes with the sums. -/
theorem familySum_extend (m : Fin l → Fin n) (a : Fin l)
    (g g' : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) :
    familySum m (extend a g) (extend a g') T = extend a (familySum m g g') T := by
  by_cases ha : a ∈ T
  · rw [extend, if_pos ha, familySum, ← Finset.add_sum_erase _ _ ha, extend, extend,
      if_neg (Finset.notMem_erase a T), if_neg (Finset.notMem_erase a T), smul_zero, add_zero,
      zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hm : a ∈ T.erase t := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ht).symm, ha⟩
    rw [extend, extend, if_pos hm, if_pos hm, Finset.erase_right_comm]
  · rw [extend, if_neg ha]
    exact Finset.sum_eq_zero fun t _ => by
      simp [extend, Finset.mem_erase, ha]

/-- Moving the members commutes with the defects. -/
theorem familyDiff_extend (G : Diagram n) (m : Fin l → Fin n) (a : Fin l)
    (g g' : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (T : Finset (Fin l)) :
    G.familyDiff m (extend a g) (extend a g') T = extend a (G.familyDiff m g g') T := by
  rw [familyDiff, familySum_extend]
  unfold extend
  split_ifs with ha
  · rfl
  · rw [map_zero, add_zero]

namespace IsFamilyMap

variable {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n} {m' : Fin l' → Fin n'}
  {cl : Fin l → ℕ} {cl' : Fin l' → ℕ} {δ L : ℤ}
  {Φ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
    Finset (Fin l') → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}

/-- The family of zeros goes to itself. -/
theorem map_zero (h : IsFamilyMap G G' m m' cl cl' δ Φ) : Φ 0 = 0 :=
  add_eq_left.1 ((h.map_add 0 0).symm.trans (congrArg Φ (add_zero 0)))

/-- The boundary equation is respected. -/
theorem boundary (h : IsFamilyMap G G' m m' cl cl' δ Φ)
    (v u : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (hb : G.FamilyBoundary m v u) : G'.FamilyBoundary m' (Φ v) (Φ u) :=
  familyBoundary_iff.2 (funext fun T => by
    rw [h.commutes, familyBoundary_iff.1 hb, h.map_zero])

/-- A map of families carries a cluster family to a cluster family. -/
theorem isClusterFamily (h : IsFamilyMap G G' m m' cl cl' δ Φ)
    {v : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G.IsClusterFamily m cl L v) : G'.IsClusterFamily m' cl' (L + δ) (Φ v) where
  differential := familyBoundary_zero_iff.1 (h.map_zero ▸ h.boundary v 0 hv.familyBoundary)
  level := h.level v L hv.level
  degree T := by simpa using h.degree v 0 (by simpa using hv.degree) T
  topCoeff_eq := h.topCoeff_eq v L hv

/-- **A map of families carries cluster families.** -/
theorem hasClusterFamily (h : IsFamilyMap G G' m m' cl cl' δ Φ)
    (hF : G.HasClusterFamily m cl L) : G'.HasClusterFamily m' cl' (L + δ) :=
  hF.elim fun _ hv => ⟨_, h.isClusterFamily hv⟩

/-- A map of families carries a minus family to a minus family. -/
theorem isMinusFamily (h : IsFamilyMap G G' m m' cl cl' δ Φ)
    {v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G.IsMinusFamily m cl L v) : G'.IsMinusFamily m' cl' (L + δ) fun k => Φ (v k) := by
  refine ⟨h.isClusterFamily hv.zero, fun k => h.boundary _ _ (hv.boundary k),
    fun k T => ?_, fun k => h.degree (v k) (2 * k) (hv.degree k)⟩
  convert h.level (v k) (L + k) (hv.level k) T using 2
  ring

/-- **A map of families carries minus families.** -/
theorem hasMinusFamily (h : IsFamilyMap G G' m m' cl cl' δ Φ)
    (hF : G.HasMinusFamily m cl L) : G'.HasMinusFamily m' cl' (L + δ) :=
  hF.elim fun _ hv => ⟨_, h.isMinusFamily hv⟩

end IsFamilyMap

end Diagram

/-- A property of marked diagrams with clusters and a level is of the kind of having a family: it
is carried by the maps of families and kept by labelled grid moves. -/
structure IsFamilyKind
    (P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop) : Prop where
  /-- Maps of families carry the property, the level shifted. -/
  map : ∀ {n n' l l' : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l' → Fin n'} {cl : Fin l → ℕ} {cl' : Fin l' → ℕ} {δ L : ℤ}
    {Φ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
      Finset (Fin l') → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)},
    Diagram.IsFamilyMap G G' m m' cl cl' δ Φ → P G m cl L → P G' m' cl' (L + δ)
  /-- Labelled moves keep the property. -/
  lMove : ∀ {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin l}
    {lab' : Fin n' → Fin l}, G.LMoveEquiv lab G' lab' → ∀ e : G.Component ≃ Fin l,
    (∀ c, e (G.comp c) = lab c) → ∀ {m : Fin l → Fin n}, (∀ i, lab (m i) = i) →
    ∀ {m' : Fin l → Fin n'}, (∀ i, lab' (m' i) = i) →
    ∀ (cl : Fin l → ℕ) (L : ℤ), P G m cl L ↔ P G' m' cl L

end Grid

import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.FurtherTheory.RTDefect.JoinSuspension

/-!
# Links of points of strata

In complexes modelled on defect data the link of a vertex in a stratum of positive dimension is
determined by the label of that stratum.

* `FurtherTheory.equivalent_joinSphere`: joins with isomorphic transverse spheres.
* `FurtherTheory.equivalent_link`: the links at two points with one label are isomorphic.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

universe u

namespace FurtherTheory

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i}

/-- A plain sphere of a stratum of positive dimension can be reflected, so joins with both of its
orientations are isomorphic. -/
theorem equivalent_joinSphere_neg_one (hc : c ≤ x.1) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    Equivalent (joinSphere c x o S) (joinSphere c x (-1) S) := by
  obtain ⟨k, hk⟩ : ∃ k, (x.1 : ℕ) + 1 = c + (k + 1) := ⟨x.1 - c, by omega⟩
  rcases Int.units_eq_one_or o with rfl | rfl
  · obtain ⟨e, -⟩ := exists_iso_map (joinSphere c x 1 S) (Equiv.injective
      (Equiv.swap (2 * (k + 1)) (2 * k))).injOn
    rw [map_swap_joinSphere hk, reverse_joinSphere] at e
    exact ⟨e⟩
  · exact equivalence_equivalent.refl _

/-- Joins of a plain sphere with isomorphic transverse spheres are isomorphic. -/
theorem equivalent_joinSphere (hc : c ≤ x.1) (o o' : ℤˣ) {S S' : StratifiedComplex L (x.1 + 1)}
    (h : Equivalent S S') : Equivalent (joinSphere c x o S) (joinSphere c x o' S') := by
  have key : ∀ k c, (x.1 : ℕ) + 1 = c + k →
      Equivalent (joinSphere c x (-1) S) (joinSphere c x (-1) S') := fun k => by
    induction k with
    | zero =>
      rintro c rfl
      have hm : ∀ P : StratifiedComplex L (x.1 + 1), Equivalent P (P.map (2 * · + 1)) := fun P =>
        (exists_iso_map P fun a _ b _ h => by simpa using h).nonempty
      rw [joinSphere_eq_map, joinSphere_eq_map]
      exact equivalence_equivalent.trans (equivalence_equivalent.symm (hm _))
        (equivalence_equivalent.trans h (hm _))
    | succ k ih =>
      intro c hk
      have hc' : c ≤ x.1 := by omega
      obtain ⟨K, p, q, hK, eK, eL, hl, ho⟩ := exists_isSuspension_joinSphere hc' (-1) S
      exact equivalence_equivalent.trans (equivalence_equivalent.symm eK)
        (hK.equivalent_joinSphere hc' hl ho
          (equivalence_equivalent.trans eL (ih (c + 1) (by omega))))
  exact equivalence_equivalent.trans (equivalent_joinSphere_neg_one hc o S)
    (equivalence_equivalent.trans (key (x.1 + 1 - c) c (by omega))
      (equivalence_equivalent.symm (equivalent_joinSphere_neg_one hc o' S')))

/-- **The link of a point of a stratum** of positive dimension is determined by the label of the
stratum. -/
theorem equivalent_link {D : DefectData.{u} n} {x : Σ i, D.Label i}
    {P P' : StratifiedComplex D.Label c} {v v' : ℕ}
    (h : IsModelledAt D.adjacency P v) (h' : IsModelledAt D.adjacency P' v')
    (hv : P.label {v} = some x) (hv' : P'.label {v'} = some x) (hx : c < x.1) :
    Equivalent (P.link v) (P'.link v') := by
  obtain ⟨y, o, hy, -, h⟩ := h
  obtain ⟨y', o', hy', -, h'⟩ := h'
  obtain rfl := Option.some_inj.1 (hv.symm.trans hy)
  obtain rfl := Option.some_inj.1 (hv'.symm.trans hy')
  suffices hs : ∃ S S', Equivalent S S' ∧ Equivalent (P.link v) (joinSphere (c + 1) x o S) ∧
      Equivalent (P'.link v') (joinSphere (c + 1) x o' S') by
    obtain ⟨S, S', hS, e, e'⟩ := hs
    exact equivalence_equivalent.trans e (equivalence_equivalent.trans
      (equivalent_joinSphere hx o o' hS) (equivalence_equivalent.symm e'))
  rcases h with ⟨hl, -, e⟩ | ⟨i, y, ε, S, rfl, hS, -, hε, -, e⟩
  · rcases h' with ⟨-, -, e'⟩ | ⟨i, y, ε, S, rfl, -⟩
    · exact ⟨_, _, equivalence_equivalent.refl _, e, e'⟩
    · exact absurd hl (Fin.castSucc_lt_last i).ne
  · rcases h' with ⟨hl, -⟩ | ⟨i', y', ε', S', hxy, hS', -, hε', -, e'⟩
    · exact absurd hl (Fin.castSucc_lt_last i).ne
    · obtain rfl : i = i' := Fin.castSucc_injective _ (congrArg Sigma.fst hxy)
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
      have hi : 0 < (i : ℕ) := Nat.zero_lt_of_lt hx
      rw [hε hi] at hS
      rw [hε' hi] at hS'
      exact ⟨S, S', class_mk_eq_mk_iff.1 (hS.trans hS'.symm), e, e'⟩

end FurtherTheory

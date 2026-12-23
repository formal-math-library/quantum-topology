import Canon.Graph.EdgeList
import Canon.Lemmas.Graph.PlanarRotation

/-!
# Planarity of the multigraph of an edge list

The darts of the multigraph of an edge list `es` are the pairs of a position of the list and a
mark, and its flip exchanges the two marks. This file restates planarity on these darts.

* `Graph.isPlanar_toGraph_iff`: the multigraph of `es` is planar exactly when the darts
  `Fin es.length × Bool` carry a rotation and a base map such that the two darts of a position
  are based at the two entries of its pair, the base map is constant exactly on the cycles of
  the rotation, and the rotation and the flip have genus zero.
* `Graph.IsPlanar.toGraph_of_map_eq`: planarity depends only on the unordered pairs.
* `CombinatorialMapB.isGenusZero_permCongr_iff`: genus zero is kept by a bijection of the
  darts.
-/

namespace CombinatorialMapB

open Equiv

/-- Genus zero does not depend on the names of the points. -/
theorem isGenusZero_permCongr_iff {D D' : Type*} (e : D ≃ D') (σ β : Perm D) :
    IsGenusZero (e.permCongr σ) (e.permCongr β) ↔ IsGenusZero σ β := by
  unfold IsGenusZero
  have h1 : ∀ g : Perm D,
      numOrbits ({e.permCongr g} : Set (Perm D')) = numOrbits ({g} : Set (Perm D)) := fun g => by
    rw [← Set.image_singleton, numOrbits_image_permCongr]
  have h2 : numOrbits ({e.permCongr σ, e.permCongr β} : Set (Perm D')) =
      numOrbits ({σ, β} : Set (Perm D)) := by
    rw [← Set.image_pair, numOrbits_image_permCongr]
  have h3 : e.permCongr σ * e.permCongr β = e.permCongr (σ * β) := by
    ext d
    simp [Equiv.permCongr_apply]
  rw [h3, h1, h1, h1, h2, Nat.card_congr e.symm]

end CombinatorialMapB

namespace Graph

open CombinatorialMapB Equiv

variable {n : ℕ}

/-- **Planarity of an edge list on its own darts.** The multigraph of the list `es` is planar
exactly when there are a permutation `σ` of the darts `Fin es.length × Bool` and a map `base`
from the darts to the vertices such that the two darts of every position are based at the two
entries of its pair, `base` is constant exactly on the cycles of `σ`, and `σ` has genus zero
with the flip of the marks. -/
theorem isPlanar_toGraph_iff (es : List (Fin n × Fin n)) :
    (Code.toGraph es).IsPlanar ↔
      ∃ (σ : Perm (Fin es.length × Bool)) (base : Fin es.length × Bool → Fin n),
        (∀ i : Fin es.length, s(base (i, false), base (i, true)) = s(es[i].1, es[i].2)) ∧
          (∀ d, base (σ d) = base d) ∧ (∀ d d', base d = base d' → σ.SameCycle d d') ∧
            IsGenusZero σ ((Equiv.refl (Fin es.length)).prodCongr boolNot) := by
  let e : ↥(Code.toGraph es).edgeSet × Bool ≃ Fin es.length × Bool :=
    (Equiv.Set.univ (Fin es.length)).prodCongr (Equiv.refl Bool)
  have hflip : e.permCongr (Code.toGraph es).dartFlip =
      (Equiv.refl (Fin es.length)).prodCongr boolNot := by
    ext1 d
    rfl
  have h1 : numOrbits ({(Equiv.refl (Fin es.length)).prodCongr boolNot} :
      Set (Perm (Fin es.length × Bool))) = es.length := by
    rw [numOrbits_prodCongr_boolNot, Nat.card_fin]
  have h2 : Nat.card (Fin es.length × Bool) = 2 * es.length := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  have h3 : (Code.toGraph es).edgeSet.ncard = es.length := by
    change (Set.univ : Set (Fin es.length)).ncard = es.length
    rw [Set.ncard_univ, Nat.card_fin]
  constructor
  · rintro ⟨-, -, base, σ, ⟨hlink, hbase, hcyc⟩, heq⟩
    refine ⟨e.permCongr σ, fun d => base (e.symm d), fun i => hlink ⟨i, trivial⟩, fun d => ?_,
      fun d d' hdd' => ?_, ?_⟩
    · change base (e.symm (e.permCongr σ d)) = base (e.symm d)
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hbase]
    · obtain ⟨i, hi⟩ := hcyc _ _ hdd'
      refine ⟨i, ?_⟩
      have hpow : e.permCongr σ ^ i = e.permCongr (σ ^ i) := (map_zpow e.permCongrHom σ i).symm
      rw [hpow, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]
    · rw [← hflip, isGenusZero_permCongr_iff]
      have k1 : numOrbits ({e.permCongr (Code.toGraph es).dartFlip} :
          Set (Perm (Fin es.length × Bool))) = numOrbits ({(Code.toGraph es).dartFlip} :
            Set (Perm (↥(Code.toGraph es).edgeSet × Bool))) := by
        rw [← Set.image_singleton, numOrbits_image_permCongr]
      rw [hflip, h1] at k1
      unfold IsGenusZero
      rw [← k1, Nat.card_congr e, h2]
      rw [h3] at heq
      change numOrbits {σ} + numOrbits {σ * (Code.toGraph es).dartFlip} =
        es.length + 2 * numOrbits {σ, (Code.toGraph es).dartFlip} at heq
      omega
  · rintro ⟨σ, base, hlink, hbase, hcyc, hgz⟩
    refine isPlanar_of_dartEquiv (Code.toGraph es) Set.finite_univ e.symm σ
      ((Equiv.refl (Fin es.length)).prodCongr boolNot) base (fun d => rfl) ?_ hbase hcyc ?_
    · rintro ⟨i, b⟩
      cases b
      · exact hlink i
      · exact Sym2.eq_swap.trans (hlink i)
    · unfold IsGenusZero at hgz
      rw [h1, h2] at hgz
      rw [h3]
      omega

/-- Planarity of the multigraph of an edge list depends only on the unordered pairs of the
list. -/
theorem IsPlanar.toGraph_of_map_eq {es es' : List (Fin n × Fin n)}
    (h : es.map (fun p => s(p.1, p.2)) = es'.map fun p => s(p.1, p.2))
    (hes : (Code.toGraph es).IsPlanar) : (Code.toGraph es').IsPlanar := by
  have hlen : es.length = es'.length := by
    have := congrArg List.length h
    rwa [List.length_map, List.length_map] at this
  obtain ⟨σ, base, hlink, hbase, hcyc, hgz⟩ := (isPlanar_toGraph_iff es).1 hes
  let c : Fin es.length × Bool ≃ Fin es'.length × Bool :=
    (finCongr hlen).prodCongr (Equiv.refl Bool)
  refine (isPlanar_toGraph_iff es').2 ⟨c.permCongr σ, fun d => base (c.symm d), fun i => ?_,
    fun d => ?_, fun d d' hdd' => ?_, ?_⟩
  · have h4 : (es.map fun p => s(p.1, p.2))[(i : ℕ)]'(by
        rw [List.length_map, hlen]; exact i.2) =
        (es'.map fun p => s(p.1, p.2))[(i : ℕ)]'(by rw [List.length_map]; exact i.2) :=
      List.getElem_of_eq h _
    rw [List.getElem_map, List.getElem_map] at h4
    exact (hlink ((finCongr hlen).symm i)).trans h4
  · change base (c.symm (c.permCongr σ d)) = base (c.symm d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hbase]
  · obtain ⟨i, hi⟩ := hcyc _ _ hdd'
    refine ⟨i, ?_⟩
    have hpow : c.permCongr σ ^ i = c.permCongr (σ ^ i) := (map_zpow c.permCongrHom σ i).symm
    rw [hpow, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]
  · have hflip : c.permCongr ((Equiv.refl (Fin es.length)).prodCongr boolNot) =
        (Equiv.refl (Fin es'.length)).prodCongr boolNot := by
      ext1 d
      rfl
    rw [← hflip, isGenusZero_permCongr_iff]
    exact hgz

end Graph

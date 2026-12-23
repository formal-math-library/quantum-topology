import Canon.Graph.EdgeList
import Canon.Graph.Planar
import Canon.Lemmas.CombinatorialMap.OrbitCount

/-!
# Planarity of the multigraph of an edge list from a rotation of genus zero

The darts of the multigraph `Graph.Code.toGraph es` are the pairs of a position of the list and a
direction. A permutation of these darts that turns the darts about their vertices and has genus
zero together with the flip (`CombinatorialMapB.IsGenusZero`) shows that the multigraph is
planar: `Graph.isPlanar_toGraph_of_isGenusZero`.
-/

namespace Graph

open CombinatorialMapB

/-- The vertex at a dart of an edge list: the dart `(i, false)` lies at the first entry of the
`i`-th pair and the dart `(i, true)` at the second. -/
def edgeListEnd {n : ℕ} (es : List (Fin n × Fin n)) (d : Fin es.length × Bool) : Fin n :=
  if d.2 then es[d.1].2 else es[d.1].1

/-- A certificate for the planarity of the multigraph of an edge list: a permutation `σ₀` of
the darts `Fin es.length × Bool` that keeps the vertex of every dart, is transitive on the
darts at each vertex and has genus zero together with the flip of the darts. -/
theorem isPlanar_toGraph_of_isGenusZero {n : ℕ} (es : List (Fin n × Fin n))
    (σ₀ : Equiv.Perm (Fin es.length × Bool))
    (hbase : ∀ d, edgeListEnd es (σ₀ d) = edgeListEnd es d)
    (hcyc : ∀ d d', edgeListEnd es d = edgeListEnd es d' → σ₀.SameCycle d d')
    (h : IsGenusZero σ₀ (Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot)) :
    (Code.toGraph es).IsPlanar := by
  set α₀ : Equiv.Perm (Fin es.length × Bool) :=
    Equiv.prodCongr (Equiv.refl (Fin es.length)) Equiv.boolNot with hα₀
  let e : Fin es.length × Bool ≃ ↥(Code.toGraph es).edgeSet × Bool :=
    Equiv.prodCongr (Equiv.Set.univ (Fin es.length)).symm (Equiv.refl Bool)
  have hα : (Code.toGraph es).dartFlip = e.permCongr α₀ := by
    ext1 d
    rw [Equiv.permCongr_apply]
    rfl
  have hφ : e.permCongr σ₀ * (Code.toGraph es).dartFlip = e.permCongr (σ₀ * α₀) := by
    rw [hα]
    exact (map_mul e.permCongrHom σ₀ α₀).symm
  refine ⟨Set.toFinite _, Set.toFinite _, edgeListEnd es ∘ e.symm, e.permCongr σ₀,
    ⟨fun x => rfl, fun d => ?_, fun d d' hdd' => ?_⟩, ?_⟩
  · change edgeListEnd es (e.symm (e.permCongr σ₀ d)) = edgeListEnd es (e.symm d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hbase]
  · obtain ⟨i, hi⟩ := hcyc (e.symm d) (e.symm d') hdd'
    refine ⟨i, ?_⟩
    have hpow : e.permCongr σ₀ ^ i = e.permCongr (σ₀ ^ i) := (map_zpow e.permCongrHom σ₀ i).symm
    rw [hpow, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]
  · have h1 : (Code.toGraph es).numDartOrbits {e.permCongr σ₀} = numOrbits ({σ₀} : Set _) := by
      have h1 : ({e.permCongr σ₀} : Set (Equiv.Perm (↥(Code.toGraph es).edgeSet × Bool))) =
          e.permCongr '' {σ₀} := by
        rw [Set.image_singleton]
      change numOrbits _ = _
      rw [h1, numOrbits_image_permCongr]
    have h2 : (Code.toGraph es).numDartOrbits {e.permCongr σ₀ * (Code.toGraph es).dartFlip} =
        numOrbits ({σ₀ * α₀} : Set _) := by
      have h2 : ({e.permCongr (σ₀ * α₀)} : Set (Equiv.Perm (↥(Code.toGraph es).edgeSet × Bool))) =
          e.permCongr '' {σ₀ * α₀} := by
        rw [Set.image_singleton]
      change numOrbits _ = _
      rw [hφ, h2, numOrbits_image_permCongr]
    have h3 : (Code.toGraph es).numDartOrbits {e.permCongr σ₀, (Code.toGraph es).dartFlip} =
        numOrbits ({σ₀, α₀} : Set _) := by
      have h3 : ({e.permCongr σ₀, (Code.toGraph es).dartFlip} :
          Set (Equiv.Perm (↥(Code.toGraph es).edgeSet × Bool))) = e.permCongr '' {σ₀, α₀} := by
        rw [Set.image_pair, hα]
      change numOrbits _ = _
      rw [h3, numOrbits_image_permCongr]
    have h4 : (Code.toGraph es).edgeSet.ncard = es.length := by
      change (Set.univ : Set (Fin es.length)).ncard = es.length
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h5 : numOrbits ({α₀} : Set _) = es.length := by
      rw [hα₀, numOrbits_prodCongr_boolNot, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h6 : Nat.card (Fin es.length × Bool) = 2 * es.length := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
    unfold IsGenusZero at h
    rw [h1, h2, h3, h4]
    omega

end Graph

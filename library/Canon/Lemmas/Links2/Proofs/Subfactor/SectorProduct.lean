import Canon.Lemmas.Links2.Proofs.Subfactor.ConnectionSector
import Canon.Lemmas.Subfactor.Connection.TensorIso
import Canon.Published2.Paragroup.SectorProduct

/-!
# The sectors of products of connections

The sector of a product of two connections is isomorphic to the product of their sectors, and that
of the identity connection is isomorphic to the unit.  The proofs and the official version give
these isomorphisms by matrices of strings whose rows and columns are vertical edges.  The entries
are the same; the proofs also have rows and columns for the vertical edges from vertices at which no
string starts, and their entries there are zero.

## Main results

* `Published2.Links.ConnectionSector.productIso_apply`: the isomorphism for a product.
* `Published2.Links.ConnectionSector.mem_range_of_tensorIso_ne_zero`: its other entries are zero.
* `Published2.Links.ConnectionSector.unitIso_apply`: the isomorphism for the identity connection.
* `Published2.Links.ConnectionSector.exists_index_of_unitIso_ne_zero`: its other entries are zero.
-/

open CategoryTheory Matrix
open Published2.Paragroup Published2.Paragroup.BiunitaryConnection
open Published2.Links.SubfactorConnection (weightedGraph official)

namespace Published2.Links.ConnectionSector

variable {K : Subfactor.StringGraph} [Nonempty K.V] (γ δ : Subfactor.Connection K K)

/-- The vertical edge of a product that is an index of the official sector, as the pair of a
vertical edge of the first and one of the second factor. -/
def productEdge (r : ((official γ).product (official δ)).SectorIndex) : (γ.comp δ).E :=
  ⟨(edge γ (upperIndex _ _ r), edge δ (lowerIndex _ _ r)),
    (upperIndex (official γ) (official δ) r).2.2.2.2.2.trans
      (lowerIndex (official γ) (official δ) r).2.2.2.2.1.symm⟩

omit [Nonempty K.V] in
/-- The isomorphism of the proofs consists of rows of the idempotent of the composite. -/
theorem tensorIso_hom_mat (r : (γ.comp δ).E) (p : γ.E × δ.E) :
    (Subfactor.Connection.tensorIso γ δ).hom.mat r p =
      Subfactor.Connection.sectorPair γ δ 1 r.1 p := by
  rw [Subfactor.Connection.sectorPair_one_apply]
  change (if r.1 = p then K.vertexProj (δ.t p.2) else 0) = _
  by_cases h : r.1 = p
  · rw [if_pos h, if_pos ⟨h, r.2⟩, h]
  · rw [if_neg h, if_neg fun h' => h h'.1]

omit [Nonempty K.V] in
/-- The inverse isomorphism of the proofs consists of columns of the idempotent of the
composite. -/
theorem tensorIso_inv_mat (r : (γ.comp δ).E) (p : γ.E × δ.E) :
    (Subfactor.Connection.tensorIso γ δ).inv.mat p r =
      Subfactor.Connection.sectorPair γ δ 1 p r.1 := by
  rw [Subfactor.Connection.sectorPair_one_apply]
  change (if r.1 = p then K.vertexProj (δ.t p.2) else 0) = _
  by_cases h : r.1 = p
  · rw [if_pos h, if_pos ⟨h.symm, h ▸ r.2⟩]
  · rw [if_neg h, if_neg fun h' => h h'.1.symm]

section

variable {e : K.Alg ≃⋆ₐ[ℂ] (strings K).Alg}
  (he : ∀ n (x : K.Level n),
    e (K.ofLevel n x) = (strings K).ofLevel n (level start_of_side x))

include he

/-- The idempotent of the composite of two official sectors has the entries of that of the
proofs. -/
theorem comp_official_one (p q : (official γ).SectorIndex × (official δ).SectorIndex) :
    (official γ).amplifiedEnd.comp (official δ).amplifiedEnd 1 p q =
      e (Subfactor.Connection.sectorPair γ δ 1 (edge γ p.1, edge δ p.2)
        (edge γ q.1, edge δ q.2)) := by
  rw [← map_one e, comp_amplifiedEnd_apply, sector_official he he, sector_official he he]
  rfl

/-- **The isomorphisms for a product agree.**  Let `γ` and `δ` be connections from a graph, not
empty, to itself.  Under the isomorphism of the string algebras (`existsUnique_algEquiv`), every
entry of the official isomorphism from the product of their sectors to the sector of their product
is the entry of the isomorphism of the proofs at the same vertical edges, and so are the entries of
the inverse. -/
theorem productIso_apply (r : ((official γ).product (official δ)).SectorIndex)
    (p : (official γ).SectorIndex × (official δ).SectorIndex) :
    (productIso (official γ) (official δ)).hom.1 r p =
        e ((Subfactor.Connection.tensorIso γ δ).hom.mat (productEdge γ δ r)
          (edge γ p.1, edge δ p.2)) ∧
      (productIso (official γ) (official δ)).inv.1 p r =
        e ((Subfactor.Connection.tensorIso γ δ).inv.mat (edge γ p.1, edge δ p.2)
          (productEdge γ δ r)) := by
  have h1 := comp_official_one γ δ he (upperIndex _ _ r, lowerIndex _ _ r) p
  have h2 := comp_official_one γ δ he p (upperIndex _ _ r, lowerIndex _ _ r)
  have h3 := congrArg e (tensorIso_hom_mat γ δ (productEdge γ δ r) (edge γ p.1, edge δ p.2))
  have h4 := congrArg e (tensorIso_inv_mat γ δ (productEdge γ δ r) (edge γ p.1, edge δ p.2))
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

end

/-- The other entries of the isomorphism of the proofs are zero. -/
theorem mem_range_of_tensorIso_ne_zero {r : (γ.comp δ).E} {p : γ.E × δ.E}
    (h : (Subfactor.Connection.tensorIso γ δ).hom.mat r p ≠ 0 ∨
      (Subfactor.Connection.tensorIso γ δ).inv.mat p r ≠ 0) :
    r ∈ Set.range (productEdge γ δ) ∧ p.1 ∈ Set.range (edge γ) ∧ p.2 ∈ Set.range (edge δ) := by
  have key : ∀ {p q : γ.E × δ.E}, Subfactor.Connection.sectorPair γ δ 1 p q ≠ 0 →
      (p.1 ∈ Set.range (edge γ) ∧ q.1 ∈ Set.range (edge γ)) ∧
        p.2 ∈ Set.range (edge δ) ∧ q.2 ∈ Set.range (edge δ) := by
    intro p q h
    refine ⟨mem_range_of_sector_ne_zero (x := 1) fun h' => h ?_,
      mem_range_of_sector_ne_zero (x := γ.sector 1 p.1 q.1) h⟩
    change δ.sector (γ.sector 1 p.1 q.1) p.2 q.2 = 0
    rw [h', map_zero]
    rfl
  have key' : r.1.1 ∈ Set.range (edge γ) → r.1.2 ∈ Set.range (edge δ) →
      r ∈ Set.range (productEdge γ δ) := by
    rintro ⟨s, hs⟩ ⟨u, hu⟩
    obtain ⟨r', hr⟩ := exists_upperIndex_lowerIndex (official γ) (official δ) (s := s) (u := u)
      (s.2.2.2.2.2.symm.trans ((congrArg γ.t hs).trans
        (r.2.trans ((congrArg δ.s hu).symm.trans u.2.2.2.2.1))))
    refine ⟨r', Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (congrArg (fun x => edge γ x.1) hr).trans hs
    · exact (congrArg (fun x => edge δ x.2) hr).trans hu
  rw [tensorIso_hom_mat, tensorIso_inv_mat] at h
  rcases h with h | h
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := key h
    exact ⟨key' h1 h3, h2, h4⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := key h
    exact ⟨key' h2 h4, h1, h3⟩

/-! ### The identity connection -/

/-- **The isomorphisms for the identity connection agree.**  Under the isomorphism of the string
algebras, every entry of the official isomorphism from the unit to the sector of the identity
connection is the entry of the isomorphism of the proofs at the same vertex, and so are the entries
of the inverse. -/
theorem unitIso_apply {e : K.Alg ≃⋆ₐ[ℂ] (strings K).Alg}
    (he : ∀ n (x : K.Level n),
      e (K.ofLevel n x) = (strings K).ofLevel n (level start_of_side x))
    (s : (BiunitaryConnection.one (weightedGraph K)).SectorIndex) (u : Unit) :
    (BiunitaryConnection.unitIso (weightedGraph K)).hom.1 s u =
        e ((Subfactor.Connection.unitIso K).hom.mat s.1 u) ∧
      (BiunitaryConnection.unitIso (weightedGraph K)).inv.1 u s =
        e ((Subfactor.Connection.unitIso K).inv.mat u s.1) := by
  have key : (strings K).ofLevel 0 ((strings K).startProj 0 s.1) =
      e (K.vertexProj s.1) := by
    refine Eq.trans (congrArg _ ?_) (he 0 _).symm
    ext v p q
    cases p with | start h
    cases q with | start h'
    obtain rfl := Subsingleton.elim h h'
    refine (Matrix.diagonal_apply_eq _ _).trans ?_
    by_cases hv : v = s.1
    · exact (if_pos hv).trans (if_pos ⟨rfl, hv⟩).symm
    · exact (if_neg hv).trans (if_neg fun h => hv h.2).symm
  exact ⟨key, key⟩

/-- The other entries of the isomorphism of the proofs are zero. -/
theorem exists_index_of_unitIso_ne_zero {v : K.V} {u : Unit}
    (h : (Subfactor.Connection.unitIso K).hom.mat v u ≠ 0 ∨
      (Subfactor.Connection.unitIso K).inv.mat u v ≠ 0) :
    ∃ s : (BiunitaryConnection.one (weightedGraph K)).SectorIndex, s.1 = v := by
  have h : K.vertexProj v ≠ 0 := h.elim id id
  refine ⟨⟨v, v, ⟨side_eq_false_iff.2 (by_contra fun hv => h ?_)⟩, ⟨rfl⟩⟩, rfl⟩
  refine (congrArg (K.ofLevel 0) (Subtype.ext (Matrix.ext fun p q => ?_))).trans (map_zero _)
  exact if_neg fun h' : p = q ∧ p.1 0 = v => hv (h'.2 ▸ p.2.1)

end Published2.Links.ConnectionSector

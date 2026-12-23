import Canon.Lemmas.Links2.Paragroup.IdentitySector
import Canon.Lemmas.Links2.Paragroup.ProductSector
import Canon.Lemmas.Links2.Sector.Select

/-!
# The amplified endomorphisms of products of connections

The matrices of the amplified endomorphism of a product of connections are those of the product of
the amplified endomorphisms, without some rows and columns that vanish. The entries of the matrices
of the identity connection are the parts of a string between projections.

## Main results

* `Published2.Paragroup.BiunitaryConnection.isSelection_product`
* `Published2.Paragroup.BiunitaryConnection.isCornerMatrix_one`
-/

namespace Published2.Paragroup.BiunitaryConnection

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {K : WeightedGraph V}

private theorem amplifiedEnd_apply (γ : BiunitaryConnection K K) (a : (K.strings K.even).Alg)
    (r r' : γ.SectorIndex) : γ.amplifiedEnd a r r' = γ.sector a r r' :=
  rfl

end Published2.Paragroup.BiunitaryConnection

private theorem Published2.AmplifiedEnd.comp_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (ρ σ : AmplifiedEnd k A) (a : A) (p q : ρ.index × σ.index) :
    ρ.comp σ a p q = σ (ρ a p.1 q.1) p.2 q.2 :=
  rfl

namespace Published2.Paragroup.BiunitaryConnection

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {K : WeightedGraph V}

theorem comp_amplifiedEnd_apply (α β : BiunitaryConnection K K) (a : (K.strings K.even).Alg)
    (p q : α.SectorIndex × β.SectorIndex) :
    (α.amplifiedEnd.comp β.amplifiedEnd) a p q = β.sector (α.sector a p.1 q.1) p.2 q.2 :=
  AmplifiedEnd.comp_apply α.amplifiedEnd β.amplifiedEnd a p q

/-- The amplified endomorphism of a product is that of the first factor, followed by that of the
second one, at the pairs of vertical edges that can be composed. -/
theorem isSelection_product (α β : BiunitaryConnection K K) :
    AmplifiedEnd.IsSelection (ρ := α.amplifiedEnd.comp β.amplifiedEnd)
      (σ := (α.product β).amplifiedEnd) fun r => (upperIndex α β r, lowerIndex α β r) where
  injective := upperIndex_lowerIndex_injective α β
  apply_eq a r r' := ((amplifiedEnd_apply (α.product β) a r r').trans
    (sector_product α β a r r')).trans (comp_amplifiedEnd_apply α β a
      (upperIndex α β r, lowerIndex α β r) (upperIndex α β r', lowerIndex α β r')).symm
  row a p q hp := (comp_amplifiedEnd_apply α β a p q).trans (sector_sector_eq_zero α β a _ _ _ _
    (Or.inl fun h => hp (exists_upperIndex_lowerIndex α β h)))
  col a p q hq := (comp_amplifiedEnd_apply α β a p q).trans (sector_sector_eq_zero α β a _ _ _ _
    (Or.inr fun h => hq (exists_upperIndex_lowerIndex α β h)))

variable (K) in
/-- The entries of the amplified endomorphism of the identity connection are the parts of a string
between the projections onto the strings from the vertices. -/
theorem isCornerMatrix_one : AmplifiedEnd.IsCornerMatrix (one K).amplifiedEnd
    fun s => (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 s.1) where
  apply_eq a s t := (amplifiedEnd_apply (one K) a s t).trans (sector_one K a s t)
  idem s := by
    have h := (sector_one K 1 s s).symm.trans ((one K).sector_one_self s)
    rwa [mul_one] at h
  sum_eq := sum_startProj K

end Published2.Paragroup.BiunitaryConnection

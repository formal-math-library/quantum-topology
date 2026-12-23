import Canon.Lemmas.Links2.Paragroup.EmbeddingTrace
import Canon.Lemmas.Links2.Paragroup.StringMatrix
import Canon.Published2.Paragroup.ConnectionSector

/-!
# The sector of a connection is an injective homomorphism that commutes with the star

The unit goes to the diagonal matrix of the projections onto the strings from the lower ends of the
vertical edges.

## Main results

* `Published2.Paragroup.BiunitaryConnection.sector_ofLevel`
* `Published2.Paragroup.BiunitaryConnection.sector_one_self`, `sector_one_of_ne`
* `Published2.Paragroup.BiunitaryConnection.star_sector`
* `Published2.Paragroup.BiunitaryConnection.injective_sector`
-/

namespace Published2.Paragroup.BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
  [Nonempty W] {K : WeightedGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K L)

omit [Nonempty W] in
/-- The large strings begin at the side `V₂` of `L`. -/
theorem side_of_start (c : W) (s : (large (K := K.strings K.even) α).Start c) :
    c ∈ L.even :=
  (α.side_eq _ _ s.2.2).symm.trans s.2.1.down

/-- The sector on strings of one length. -/
theorem sector_ofLevel {n : ℕ} (x : (K.strings K.even).Level n) (s t : α.SectorIndex) :
    α.sector ((K.strings K.even).ofLevel n x) s t = (L.strings L.even).ofLevel n
      (StringGraph.levelMatrix α.side_of_start n (transport (K := K.strings K.even) α n x) s t) :=
  rfl

theorem sector_one_apply (s t : α.SectorIndex) :
    α.sector 1 s t = StringGraph.toMatrix α.side_of_start 1 s t :=
  congrFun₂ (congrArg (StringGraph.toMatrix α.side_of_start)
    (map_one (embedding (K := K.strings K.even) α))) s t

/-- The diagonal entries of the sector at the unit are the projections onto the strings from the
lower ends of the vertical edges. -/
theorem sector_one_self (s : α.SectorIndex) :
    α.sector 1 s s = (L.strings L.even).ofLevel 0 ((L.strings L.even).startProj 0 s.1) :=
  (α.sector_one_apply s s).trans ((StringGraph.toMatrix_one α.side_of_start s s).trans (if_pos rfl))

/-- The other entries of the sector at the unit are zero. -/
theorem sector_one_of_ne {s t : α.SectorIndex} (h : s ≠ t) : α.sector 1 s t = 0 :=
  (α.sector_one_apply s t).trans ((StringGraph.toMatrix_one α.side_of_start s t).trans (if_neg h))

/-- The sector commutes with the star. -/
theorem star_sector (x : (K.strings K.even).Alg) : α.sector (star x) = star (α.sector x) :=
  (congrArg _ (map_star (embedding (K := K.strings K.even) α) x)).trans
    (StringGraph.star_toMatrix α.side_of_start _)

/-- The sector is injective. -/
theorem injective_sector : Function.Injective α.sector :=
  (StringGraph.injective_toMatrix α.side_of_start).comp
    (injective_embedding (K := K.strings K.even) α)

end Published2.Paragroup.BiunitaryConnection

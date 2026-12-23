import Canon.KLR.StendhalLocalQuotient
import Canon.Lemmas.KLR.StendhalDiagramAlgebra

/-!
# Lemmas on Stendhal diagrams modulo local relations

* The quotient map `StendhalDiagramAlgebra.LocalBlock.mk` is onto, its kernel is the ideal of
  the local relations, and the local relations hold in the quotient.
* The quotient of the algebra of Stendhal diagrams up to isotopy by the local relations is the
  algebra `KLR.StendhalAlgebra Q lam ν` presented by generators and relations
  (`StendhalDiagramAlgebra.LocalBlock.equivStendhal`).
-/

universe u v w

namespace KLR

namespace StendhalDiagramAlgebra

open StendhalAlgebra (Gen idemF dotF crossF upF downF IdemRel IsotopyRel BlackRel RedRel
  DotRedRel DiagramRel)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Multiset I)

variable {ν} in
/-- Sliding a dot through the crossing of its strand with a red strand is one of the relations
of `IsotopyRel`. -/
theorem isotopyRel_of_dotRedRel {p q : FreeAlgebra k (Gen lam ν)} (h : DotRedRel p q) :
    IsotopyRel p q := by
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, m, s, t, h, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, m, s, t, h, rfl, rfl⟩))))

variable {ν} in
/-- A local relation holds in the algebra `T̃^λ` presented by generators and relations. -/
theorem stendhal_mk_localRel {p q : FreeAlgebra k (Gen lam ν)} (h : LocalRel Q lam p q) :
    StendhalAlgebra.mk Q lam p = StendhalAlgebra.mk Q lam q := by
  rcases h with h | h | h
  · exact StendhalAlgebra.mk_blackRel Q lam h
  · exact StendhalAlgebra.mk_redRel Q lam h
  · exact StendhalAlgebra.mk_isotopyRel Q lam (isotopyRel_of_dotRedRel lam h)

namespace LocalBlock

/-- Every element of the quotient is the class of an element of `T̃̃`. -/
theorem mk_surjective : Function.Surjective (LocalBlock.mk Q lam ν) :=
  RingCon.mkₐ_surjective _

/-- Two elements of `T̃̃` have the same class exactly when their difference lies in the ideal of
the local relations. -/
theorem mk_eq_mk_iff (x y : StendhalDiagramAlgebra.Block k lam ν) :
    LocalBlock.mk Q lam ν x = LocalBlock.mk Q lam ν y ↔ x - y ∈ localIdeal Q lam ν :=
  (RingCon.eq _).trans (TwoSidedIdeal.rel_iff _ x y)

/-- The kernel of the quotient map is the ideal of the local relations. -/
theorem mk_eq_zero_iff (x : StendhalDiagramAlgebra.Block k lam ν) :
    LocalBlock.mk Q lam ν x = 0 ↔ x ∈ localIdeal Q lam ν := by
  rw [← map_zero (LocalBlock.mk Q lam ν), mk_eq_mk_iff, sub_zero]

variable {ν} in
/-- A local relation holds in the quotient. -/
theorem mk_localRel {p q : FreeAlgebra k (Gen lam ν)} (h : LocalRel Q lam p q) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam p) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam q) :=
  (mk_eq_mk_iff Q lam ν _ _).2 (TwoSidedIdeal.subset_span ⟨p, q, h, rfl⟩)

/-- The ideal of the local relations lies in the kernel of the map from `T̃̃` onto the algebra
`T̃^λ` presented by generators and relations. -/
theorem localIdeal_le_ker :
    localIdeal Q lam ν ≤ TwoSidedIdeal.ker (StendhalDiagramAlgebra.toStendhal k lam Q) := by
  refine TwoSidedIdeal.span_le.2 ?_
  rintro x ⟨p, q, h, rfl⟩
  exact (TwoSidedIdeal.mem_ker _).2 (by
    rw [map_sub, toStendhal_mk, toStendhal_mk, stendhal_mk_localRel Q lam h, sub_self])

/-- The map from the quotient to the algebra `T̃^λ` presented by generators and relations. -/
noncomputable def toStendhal : LocalBlock Q lam ν →ₐ[k] StendhalAlgebra Q lam ν :=
  RingCon.liftₐ _ (StendhalDiagramAlgebra.toStendhal k lam Q) fun x y h => by
    have h1 := (TwoSidedIdeal.mem_ker _).1
      (localIdeal_le_ker Q lam ν ((TwoSidedIdeal.rel_iff _ x y).1 h))
    rw [map_sub, sub_eq_zero] at h1
    exact h1

/-- The map to `T̃^λ` sends the class of a word to its class. -/
theorem toStendhal_mk (p : FreeAlgebra k (Gen lam ν)) :
    toStendhal Q lam ν (LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam p)) =
      StendhalAlgebra.mk Q lam p :=
  StendhalDiagramAlgebra.toStendhal_mk k lam Q p

/-- The map from the algebra `T̃^λ` presented by generators and relations to the quotient. -/
noncomputable def ofStendhal : StendhalAlgebra Q lam ν →ₐ[k] LocalBlock Q lam ν :=
  RingQuot.liftAlgHom k ⟨(LocalBlock.mk Q lam ν).comp (StendhalDiagramAlgebra.mk k lam),
    fun p q h => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      rcases h with h | h | h | h
      · rw [mk_idemRel k lam h]
      · by_cases hd : DotRedRel p q
        · exact mk_localRel Q lam (Or.inr (Or.inr hd))
        · rw [mk_isotopyRel k lam h hd]
      · exact mk_localRel Q lam (Or.inl h)
      · exact mk_localRel Q lam (Or.inr (Or.inl h))⟩

/-- The map from `T̃^λ` sends the class of a word to its class. -/
theorem ofStendhal_mk (p : FreeAlgebra k (Gen lam ν)) :
    ofStendhal Q lam ν (StendhalAlgebra.mk Q lam p) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam p) :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The quotient of the algebra of Stendhal diagrams up to isotopy by the local relations is
the algebra `T̃^λ` presented by generators and relations. -/
noncomputable def equivStendhal : LocalBlock Q lam ν ≃ₐ[k] StendhalAlgebra Q lam ν :=
  AlgEquiv.ofAlgHom (toStendhal Q lam ν) (ofStendhal Q lam ν)
    (AlgHom.ext fun y => by
      obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q lam y
      rw [AlgHom.comp_apply, ofStendhal_mk, toStendhal_mk, AlgHom.id_apply])
    (AlgHom.ext fun x => by
      obtain ⟨y, rfl⟩ := mk_surjective Q lam ν x
      obtain ⟨p, rfl⟩ := StendhalDiagramAlgebra.mk_surjective k lam y
      rw [AlgHom.comp_apply, toStendhal_mk, ofStendhal_mk, AlgHom.id_apply])

/-- The isomorphism sends the class of a word to its class. -/
theorem equivStendhal_mk (p : FreeAlgebra k (Gen lam ν)) :
    equivStendhal Q lam ν (LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam p)) =
      StendhalAlgebra.mk Q lam p :=
  toStendhal_mk Q lam ν p

end LocalBlock

end StendhalDiagramAlgebra

end KLR

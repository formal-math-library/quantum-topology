/-
Sums over the pairings of coloured legs within the colours, and the pairing with dual struts.
-/
import Canon.Aarhus.Proofs.ColourPairing
import Canon.Lemmas.Jacobi.GaussianParts.Matchings
import Canon.Lemmas.Jacobi.StateSumGlue
import Canon.Lemmas.Links2.Proofs.Jacobi.JoinLegs

/-!
# Joining the legs of each colour in pairs

The proofs sum a linear map `φ` over all ways of joining the legs of a graph in pairs of legs of
one colour; a circle without vertices counts as a scalar `δ`.  The official pairing
`Jacobi.strutPairing A` glues the legs through struts weighted by `-A` and drops the circles.  For
the matrix `A = -1` these are the same sums.

## Main results

* `Published2.Links.ColourPairing.colourSum_eq_strutPairing`: the sum with `δ = 0` is `φ` of the
  official pairing, for all coloured diagrams.
* `Published2.Links.ColourPairing.colourSum_eq_strutPairing_of_legsOnVertices`: the scalar `δ` is
  arbitrary if no edge of the diagram joins two legs.
* `Published2.Links.ColourPairing.colourSum_eq_glueThroughStruts`: graphs some of whose components
  have no legs.
-/

noncomputable section

open Jacobi Jacobi.GaussianParts Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Published2.Links.ColourPairing

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Joining all legs along a pairing is the official contraction along it. -/
theorem joinLegsCls_legged {R : Type} [CommRing R] (δ : R) (σ : LegPairing L)
    [IsEmpty {l // σ.1 l = l}] (u : Space R L) :
    joinLegsCls R δ σ.2.1 σ.2.2 (mapLegsCls R (Equiv.sumEmpty L Empty).symm (Space.legged R L u)) =
      Space.legged R Empty (Space.relabelLegs R (Equiv.equivOfIsEmpty {l // σ.1 l = l} Empty)
        (Space.contract R δ σ.1 (fun l => σ.2.1 l) u)) := by
  have h := JoinLegs.legged_contract (L := Empty) σ.2.1 σ.2.2 δ
    (Space.relabelLegs R (Equiv.sumEmpty L Empty).symm u)
  rw [Space.contract_relabelLegs R δ (Equiv.sumEmpty L Empty).symm σ.2.1 _ (fun _ => rfl),
    Space.legged_relabelLegs, Space.legged_relabelLegs] at h
  have h' := congrArg (mapLegsCls R (JoinLegs.remaining σ.2.2 Empty).symm) h
  rw [mapLegsCls_trans, mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl] at h'
  rw [← h', Space.legged_relabelLegs]
  exact LinearMap.congr_fun (congrArg (mapLegsCls R) (Subsingleton.elim _ _)) _

variable {K : Type} [Field K] [CharZero K] {p : ℕ} (c : L → Colour p)

/-- For the identity matrix a pairing counts if it keeps the colours. -/
theorem pairWeight_one (m : LegPairs L) :
    pairWeight (symEntry (1 : Matrix (Colour p) (Colour p) K) c) m.1 =
      if ∀ l, c (m.1 l) = c l then 1 else 0 := by
  have hentry : ∀ l, symEntry (1 : Matrix (Colour p) (Colour p) K) c s(l, m.1 l) =
      if c (m.1 l) = c l then 1 else 0 := fun l => by
    rw [symEntry_mk Matrix.isSymm_one, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  split_ifs with h
  · refine Finset.prod_eq_one fun z hz => ?_
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hentry, if_pos (h l)]
  · obtain ⟨l, hl⟩ := not_forall.1 h
    refine Finset.prod_eq_zero (mk_mem_movedPairs fun h' => hl (congrArg c h')) ?_
    rw [hentry, if_neg hl]

attribute [local instance] ColourPairing.fintype

variable {M : Type*} [AddCommGroup M] [Module K M] (φ : LeggedSpace K Empty →ₗ[K] M)

/-- **Joining the legs of each colour in pairs**, for graphs with any components: for every graph
with finitely many coloured legs and every linear map `φ`, the sum of the proofs in which a circle
counts zero is `φ` of the official gluing through struts for the matrix `-1`. -/
theorem colourSum_eq_glueThroughStruts (u : Space K L) :
    colourSum φ 0 c (Space.legged K L u) =
      φ (Space.legged K Empty (glueThroughStruts (-1) c u)) := by
  rw [colourSum_apply, glueThroughStruts_eq_sum, map_sum, map_sum]
  refine Fintype.sum_of_injective (fun σ : ColourPairing c => (⟨σ.1.1, σ.1.2.1⟩ : LegPairs L))
    (fun σ τ h => Subtype.ext (Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))))
    _ _ (fun m hm => ?_) fun σ => ?_
  · rw [neg_neg, pairWeight_one]
    split_ifs with hc
    · by_cases hfix : ∃ l, m.1 l = l
      · obtain ⟨l, hl⟩ := hfix
        rw [closeUp_of_fixed m hl]
        simp
      · exact absurd ⟨⟨⟨Function.Involutive.toPerm m.1 m.2, m.2, not_exists.1 hfix⟩, hc⟩, rfl⟩ hm
    · simp
  · have : IsEmpty {l // σ.1.1 l = l} := ⟨fun l => σ.1.2.2 l.1 l.2⟩
    rw [neg_neg, pairWeight_one, if_pos σ.2, one_smul, joinLegsCls_legged, closeUp_of_ne]

/-- **Joining the legs of each colour in pairs and the pairing with dual struts**: for every
coloured open diagram and every linear map `φ`, the sum of the proofs in which a circle counts zero
is `φ` of the official pairing for the matrix `-1`. -/
theorem colourSum_eq_strutPairing (D : TangleDiagram (Colour p)) :
    colourSum φ 0 D.site (Space.legged K D.L (D.graph.cls K)) =
      φ (Space.legged K Empty (strutPairing (-1) (TangleSpace.of K (colourKinds p) D))) := by
  rw [colourSum_eq_glueThroughStruts, strutPairing, TangleSpace.lift_of]

/-- The comparison for any value `δ` of a circle, if no edge of the diagram joins two legs: no
circle arises then. -/
theorem colourSum_eq_strutPairing_of_legsOnVertices (δ : K) (D : TangleDiagram (Colour p))
    (hD : D.graph.LegsOnVertices) :
    colourSum φ δ D.site (Space.legged K D.L (D.graph.cls K)) =
      φ (Space.legged K Empty (strutPairing (-1) (TangleSpace.of K (colourKinds p) D))) := by
  rw [← colourSum_eq_strutPairing, colourSum_apply, colourSum_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg φ ?_
  have : IsEmpty {l // σ.1.1 l = l} := ⟨fun l => σ.1.2.2 l.1 l.2⟩
  rw [joinLegsCls_legged, joinLegsCls_legged, Space.contract_cls, Space.contract_cls,
    D.graph.glueLoops_eq_zero hD]
  simp

end Published2.Links.ColourPairing

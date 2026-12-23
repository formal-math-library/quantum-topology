/-
Disjoint unions with the empty surface.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenSurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Renumbering

/-!
# Disjoint unions with the empty surface

The line of the empty surface is that of the numbers.  With the number `1` in it, the empty surface
is a unit for the isomorphisms of determinant lines for disjoint unions.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_pull_empty_tmul`, `exists_pull_tmul_empty`
-/

open ChainFactorization Function Set StatementNotions.OpenModuli TensorProduct PairOrientation

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L} {n : ℕ}
  {E : OpenClosedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n} [IsEmpty E.carrier]
  {X : OpenClosedFamily α β n}

variable (L K d n) in
/-- There is an empty surface, and its line has the number `1`. -/
theorem exists_isOne_empty :
    ∃ E : OpenClosedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n,
      IsEmpty E.carrier ∧ ∃ s : surfaceLine K d E.outgoingPart, surfaceLine.IsOne s := by
  obtain ⟨E, hE⟩ := StatementNotions.OpenModuli.OpenClosedFamily.exists_isThin_refl
    (OpenBoundary.empty L).1 n
  have h : IsEmpty E.carrier := ⟨fun x =>
    (EndPoint.isEmpty_empty L).false (hE.exists_eq (Classical.arbitrary _) x).choose⟩
  obtain ⟨-, a, b, -⟩ := exists_isOne (A := E.outgoingPart) fun q => isEmptyElim q.2
  obtain ⟨t, ht⟩ := linePower.exists_apply_eq (K := K) (d := d) a b 1
  exact ⟨E, h, E.relativeEquiv.symm t, (OpenClosedFamily.isOne_iff a b).2
    ((congrArg (fun t => t.1 0 0 a b) (E.relativeEquiv.apply_symm_apply t)).trans ht)⟩

/-- The number `1` in the line of the empty surface belongs to the standard orientation. -/
theorem exists_endEquiv_eq_power {s : surfaceLine K d E.outgoingPart} (hs : surfaceLine.IsOne s) :
    ∃ o : PairOrientation (outgoingEnds E), o.IsOne ∧ endEquiv E s = (1 : K) • o.power K d := by
  have hE : ∀ q, q ∈ outgoingEnds E := fun q => isEmptyElim q.2
  obtain ⟨o, ho⟩ := exists_isOne hE
  obtain ⟨a, b, H⟩ := exists_apply_eq_one_of_isOne (α := OpenBoundary.empty L)
    (β := OpenBoundary.empty L) hE fun a b => (OpenClosedFamily.isOne_iff a b).1 hs
  exact ⟨o, ho, eq_power_of_isOne ho H⟩

/-- The disjoint union of the empty surface and `X` is `X` with other numbers for its boundaries. -/
theorem isRenumbering_right {Z : OpenClosedFamily ((OpenBoundary.empty L).1.union α)
      ((OpenBoundary.empty L).1.union β) n} {i : ExtendedSimplex n → E.carrier → Z.carrier}
    {j : ExtendedSimplex n → X.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion E X Z i j) :
    IsRenumbering (emptyUnion α).symm (emptyUnion β).symm X Z j where
  isEmbedding := h.right
  surjective b z := (h.mem_range b z).resolve_left fun ⟨x, _⟩ => isEmptyElim x
  inPoint b p := (h.inPoint_inr b p).symm.trans (congrArg (Z.inPoint b) (EndPoint.map_injective _
    ((EndPoint.map_emptyUnion_inr p).trans (EndPoint.map_symm _ p).symm)))
  outPoint b p := (h.outPoint_inr b p).symm.trans (congrArg (Z.outPoint b) (EndPoint.map_injective _
    ((EndPoint.map_emptyUnion_inr p).trans (EndPoint.map_symm _ p).symm)))

/-- The disjoint union of `X` and the empty surface is `X` with other numbers for its boundaries. -/
theorem isRenumbering_left {Z : OpenClosedFamily (α.union (OpenBoundary.empty L).1)
      (β.union (OpenBoundary.empty L).1) n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → E.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X E Z i j) :
    IsRenumbering ((emptyUnion α).symm.trans (.swap _ α)) ((emptyUnion β).symm.trans (.swap _ β))
      X Z i := by
  have key : ∀ {γ : OpenClosedBoundary L} (p : EndPoint γ),
      EndPoint.inl _ p = p.map ((emptyUnion γ).symm.trans (.swap _ γ)) := fun {γ} p => by
    rw [EndPoint.map_trans, ← EndPoint.map_swap_inr, ← EndPoint.map_injective _
      ((EndPoint.map_emptyUnion_inr p).trans (EndPoint.map_symm _ p).symm)]
  exact ⟨h.left, fun b z => (h.mem_range b z).resolve_right fun ⟨x, _⟩ => isEmptyElim x,
    fun b p => (h.inPoint_inl b p).symm.trans (congrArg (Z.inPoint b) (key p)),
    fun b p => (h.outPoint_inl b p).symm.trans (congrArg (Z.outPoint b) (key p))⟩

/-- The disjoint union with the empty surface on the left. -/
theorem exists_pull_empty_tmul {Z : OpenClosedFamily ((OpenBoundary.empty L).1.union α)
      ((OpenBoundary.empty L).1.union β) n} {i : ExtendedSimplex n → E.carrier → Z.carrier}
    {j : ExtendedSimplex n → X.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion E X Z i j) {φ}
    (hφ : IsUnionIso (K := K) (d := d) h φ) {s : surfaceLine K d E.outgoingPart}
    (hs : surfaceLine.IsOne s) :
    ∃ (u : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier))
      (hu : MapsTo u X.outgoingPart Z.outgoingPart) (hu' : IsLineIso u hu),
      (∀ b x, u (b, x) = (b, j b x)) ∧ ∀ x, surfaceLine.pull u hu hu' (φ (s ⊗ₜ x)) = x := by
  have hr := isRenumbering_right h
  refine ⟨_, _, hr.isPairIso_outgoingPart.isLineIso, fun _ _ => rfl, fun x => ?_⟩
  obtain ⟨o, ho, hs⟩ := exists_endEquiv_eq_power hs
  have b := (nonempty_orientation X).some
  obtain ⟨r, hx⟩ := exists_eq_smul_power (endEquiv X x) b
  obtain ⟨z, H⟩ := (isPairGluing_union h).exists_isGlued b o
  refine (endEquiv X).injective ((hr.endEquiv_pull (((isPairGluing_union h).isGlued_one_right_iff ho
    hr.isPairIso_outgoingEnds.isQuis).1 H) (IsProductIso.endEquiv_eq hφ (isPairGluing_union h) H hx
      hs)).trans ?_)
  rw [one_mul, hx]

/-- The disjoint union with the empty surface on the right. -/
theorem exists_pull_tmul_empty {Z : OpenClosedFamily (α.union (OpenBoundary.empty L).1)
      (β.union (OpenBoundary.empty L).1) n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → E.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X E Z i j) {φ}
    (hφ : IsUnionIso (K := K) (d := d) h φ) {s : surfaceLine K d E.outgoingPart}
    (hs : surfaceLine.IsOne s) :
    ∃ (u : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier))
      (hu : MapsTo u X.outgoingPart Z.outgoingPart) (hu' : IsLineIso u hu),
      (∀ b x, u (b, x) = (b, i b x)) ∧ ∀ x, surfaceLine.pull u hu hu' (φ (x ⊗ₜ s)) = x := by
  have hr := isRenumbering_left h
  refine ⟨_, _, hr.isPairIso_outgoingPart.isLineIso, fun _ _ => rfl, fun x => ?_⟩
  obtain ⟨o, ho, hs⟩ := exists_endEquiv_eq_power hs
  have b := (nonempty_orientation X).some
  obtain ⟨r, hx⟩ := exists_eq_smul_power (endEquiv X x) b
  obtain ⟨z, H⟩ := (isPairGluing_union h).exists_isGlued o b
  refine (endEquiv X).injective ((hr.endEquiv_pull (((isPairGluing_union h).isGlued_one_left_iff ho
    hr.isPairIso_outgoingEnds.isQuis).1 H) (IsProductIso.endEquiv_eq hφ (isPairGluing_union h) H hs
      hx)).trans ?_)
  rw [mul_one, hx]

end FurtherNotions.OpenClosedModuli

end

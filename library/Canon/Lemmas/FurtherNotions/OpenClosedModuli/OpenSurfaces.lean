/-
The chains on the moduli spaces of open surfaces among those of all surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenClasses
import Canon.FurtherNotions.OpenClosedModuli.ChainOperations
import Canon.StatementNotions.OpenModuli.ChainOperations

/-!
# Open surfaces among all surfaces

For boundary types without circles the operations on chains of surfaces with open and closed
boundaries are those of open surfaces.

## Main results

* `FurtherNotions.OpenClosedModuli.comp_open`, `FurtherNotions.OpenClosedModuli.union_open`,
  `FurtherNotions.OpenClosedModuli.thin_open`
-/

open AlgebraicTopology ChainFactorization Function Module Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open PairOrientation

variable {L K : Type u} [CommRing K] {d : ℤ} {n : ℕ}

section Lines

variable {α β : OpenBoundary L}

/-- Gluing the empty family of outgoing circles does not change orientations. -/
theorem isGlued_circleMap {X : OpenClosedFamily α.1 β.1 n} (o : PairOrientation (outgoingEnds X))
    {b : PairOrientation (∅ : Set (Σ k, ClosedCollar β.1 n k))} (hb : b.IsOne) :
    IsGlued (.id _) (circleMap X) o b (openOrientation o) := by
  have hX : IsPairIso (outgoingEnds X) X.outgoingPart (ContinuousMap.id _) :=
    ⟨.id, surjective_id, fun q => ((isPairIso_id X).mem_iff q).symm⟩
  have : Nonempty (DetCohomology.Res (relCoboundary X.toOpen.outgoingPart)) := X.nonempty_res
  exact ((isPairGluing_circleMap X).isGlued_one_right_iff hb hX.isQuis).2
    ((isPullback_openOrientation o).symm hX.mapsTo hX.bijective fun _ => rfl)

/-- Without outgoing circles the line of the cohomology relative to the outgoing boundaries is that
relative to the open ones. -/
theorem relativeEquiv_eq {X : OpenClosedFamily α.1 β.1 n} {s : surfaceLine K d X.outgoingPart}
    {o : PairOrientation (outgoingEnds X)} {r : K} (h : endEquiv X s = r • o.power K d) :
    X.relativeEquiv s = r • (openOrientation o).power K d := by
  have := OpenClosedFamily.isEmpty_closed β
  obtain ⟨b, hb⟩ := exists_isOne (A := (∅ : Set (Σ k, ClosedCollar β.1 n k)))
    fun q => isEmptyElim q.1
  obtain ⟨t, u, m, x, y, ht, -, hu, H⟩ := isEndRelative_iff.2 h
  have key := ((isPairGluing_circleMap X).isLineProduct_iff (isGlued_circleMap o hb) rfl
    (eq_power_of_isOne hb hu)).1 H
  rw [one_mul] at key
  exact (OpenClosedFamily.isRelative_iff.1 ht).trans key

/-- The number `1` in the line of a family of thin surfaces. -/
theorem exists_apply_eq_one_of_isOne {X : OpenClosedFamily α.1 β.1 n}
    (hX : ∀ q, q ∈ outgoingEnds X) {s : surfaceLine K d X.outgoingPart}
    (hs : ∀ a b, (X.relativeEquiv s).1 0 0 a b = 1) :
    ∃ a b, (endEquiv X s).1 0 0 a b = 1 := by
  obtain ⟨o, ho⟩ := exists_isOne hX
  obtain ⟨r, hr⟩ := exists_eq_smul_power (endEquiv X s) o
  have ho' := (isPullback_openOrientation o).isOne_iff.2 ho
  have ⟨a, b, _⟩ := ho'
  rw [hr, PairOrientation.eq_of_smul_power_eq
    ((relativeEquiv_eq hr).symm.trans (eq_power_of_isOne ho' (hs a b))) a b, one_smul]
  exact power_eq_one ho

end Lines

section Gluing

open TensorProduct

variable {α α' β β' γ γ' : OpenBoundary L} {X : OpenClosedFamily α.1 α'.1 n}
  {Y : OpenClosedFamily β.1 β'.1 n} {Z : OpenClosedFamily γ.1 γ'.1 n}
  {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier)}
  {g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)}

/-- The isomorphisms of determinant lines for glued surfaces are those for open surfaces. -/
theorem isProductIso_of_open
    (h : IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) f g)
    (h' : IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart f g)
    {ψ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} (hψ : surfaceLine.IsGluing f g ψ) : IsProductIso f g ψ := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_isProductIso K d h
  obtain ⟨o⟩ := nonempty_orientation X
  obtain ⟨o'⟩ := nonempty_orientation Y
  obtain ⟨o'', H⟩ := h.exists_isGlued o o'
  have : Nonempty (DetCohomology.Res (relCoboundary X.outgoingPart)) := X.nonempty_res
  have : Nonempty (DetCohomology.Res (relCoboundary Y.outgoingPart)) := Y.nonempty_res
  have H' : IsGlued f g (openOrientation o) (openOrientation o') (openOrientation o'') :=
    h.isGlued_of_isPullback h' (fun _ => rfl) (fun _ => rfl) (isPullback_openOrientation o)
      (isPullback_openOrientation o') (isPullback_openOrientation o'') H
  suffices φ = ψ from this ▸ hφ
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun s' s =>
    Z.relativeEquiv.injective ?_)
  obtain ⟨r, hr⟩ := exists_eq_smul_power (endEquiv X s) o
  obtain ⟨r', hr'⟩ := exists_eq_smul_power (endEquiv Y s') o'
  exact (relativeEquiv_eq (hφ.endEquiv_eq h H hr hr')).trans
    (OpenClosedFamily.relativeEquiv_apply_tmul h' hψ H' (relativeEquiv_eq hr)
      (relativeEquiv_eq hr')).symm

end Gluing

section Operations

variable {α α' β β' γ : OpenBoundary L} {e e' : ℤ}

theorem isComposite_of_open {y : TwistedSimplex (StatementNotions.OpenModuli.det K d β γ) n e}
    {x : TwistedSimplex (StatementNotions.OpenModuli.det K d α β) n e'}
    {z : TwistedSimplex (StatementNotions.OpenModuli.det K d α γ) n (e + e')}
    (h : TwistedSimplex.IsComposite y x z) :
    IsComposite (α := α.1) (β := β.1) (γ := γ.1) y x z := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨o, r, hr⟩ := TwistedSimplex.exists_line_eq x
  obtain ⟨o', r', hr'⟩ := TwistedSimplex.exists_line_eq y
  obtain ⟨o'', H, hz⟩ := exists_line_eq_of_glues H.glues hr hr'
  exact ⟨i, j, h.lineEquiv K d, h, isProductIso_of_open (isPairGluing_composite h)
    (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing
    (h.existsUnique_isGluing K d).choose_spec.1,
      z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H hr hr').trans hz.symm)⟩

theorem isUnion_of_open {x : TwistedSimplex (StatementNotions.OpenModuli.det K d α α') n e}
    {y : TwistedSimplex (StatementNotions.OpenModuli.det K d β β') n e'}
    {z : TwistedSimplex (StatementNotions.OpenModuli.det K d (α.union β) (α'.union β')) n (e + e')}
    (h : TwistedSimplex.IsUnion x y z) :
    IsUnion (α := α.1) (β := β.1) (α' := α'.1) (β' := β'.1) x y z := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨o, r, hr⟩ := TwistedSimplex.exists_line_eq x
  obtain ⟨o', r', hr'⟩ := TwistedSimplex.exists_line_eq y
  obtain ⟨o'', H, hz⟩ := exists_line_eq_of_glues H.glues hr' hr
  exact ⟨i, j, h.lineEquiv K d, h, isProductIso_of_open (γ := α.union β) (γ' := α'.union β')
    (isPairGluing_union h) (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPairGluing
    (h.existsUnique_isGluing K d).choose_spec.1,
      z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H hr' hr).trans hz.symm)⟩

variable (K d)

/-- Composition of chains of open surfaces. -/
theorem comp_open (α β γ : OpenBoundary L) :
    comp K d α.1 β.1 γ.1 = SurfaceChains.comp K d α β γ :=
  (StatementNotions.OpenModuli.existsUnique_isProductMap_isComposite K d α β γ).unique
    (fun x y z hz => (existsUnique_isProductMap_isComposite K d α.1 β.1 γ.1).choose_spec.1 x y z
      fun S hS => isComposite_of_open (hz S hS))
    (StatementNotions.OpenModuli.existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1

/-- Disjoint unions of chains of open surfaces. -/
theorem union_open (α α' β β' : OpenBoundary L) :
    union K d α.1 α'.1 β.1 β'.1 = SurfaceChains.union K d α α' β β' :=
  (StatementNotions.OpenModuli.existsUnique_isProductMap_isUnion K d α α' β β').unique
    (fun x y z hz => (existsUnique_isProductMap_isUnion K d α.1 α'.1 β.1 β'.1).choose_spec.1 x y z
      fun S hS => isUnion_of_open (hz S hS))
    (StatementNotions.OpenModuli.existsUnique_isProductMap_isUnion K d α α' β β').choose_spec.1

/-- Identifications of the boundaries of open surfaces. -/
theorem thin_open {α β : OpenBoundary L} (f : BoundaryIso α.1 β.1) :
    thin K d f = SurfaceChains.strips K d f := by
  have := OpenClosedFamily.isEmpty_closed α
  obtain ⟨x, hx, h⟩ := (StatementNotions.OpenModuli.existsUnique_isStrip K d f).choose_spec.1
  have hX : ∀ q, q ∈ outgoingEnds x.1 := fun q =>
    let ⟨k, z, hz⟩ := hx.1.2 q.1 q.2
    ⟨.inr (f.intervals k), z, (hx.1.1 k q.1 z).trans hz⟩
  refine (existsUnique_isThin K d f).unique (existsUnique_isThin K d f).choose_spec.1
    ⟨x, isThin_iff.2 ⟨⟨fun b ⟨k, z⟩ => ?_, fun b p => ?_⟩,
      exists_apply_eq_one_of_isOne hX fun a b => ((isStrip_iff a b).1 hx).2⟩, h⟩
  · obtain k | k := k
    · exact isEmptyElim k
    · exact hx.1.1 k b z
  · exact (hx.1.2 b p).elim fun k ⟨z, hz⟩ => ⟨⟨.inr k, z⟩, hz⟩

end Operations

end FurtherNotions.OpenClosedModuli

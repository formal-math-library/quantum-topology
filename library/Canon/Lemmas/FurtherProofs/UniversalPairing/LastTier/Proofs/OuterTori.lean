/-
Marks on the common boundary of two manifolds next to a torus.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.CommonParts
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NextMarks

/-!
# Marks next to the tori at the boundary

Two three-manifolds have the same boundary, and the path classes in the pieces that meet it
correspond.  The marks of their unions that are seen on the boundary are the same for both
manifolds.  If such a mark is next to a torus of a piece at the boundary of the one manifold, then
it is next to the corresponding torus of the other one.

## Main definitions

* `UniversalPairing.Footprint.IsNextTo`: footprints next to a subgroup.

## Main results

* `UniversalPairing.UnionMarks.IsCommonPart.isNextTo`: marks next to a torus of a common part of two
  unions.
* `UniversalPairing.isNextTo_seamMark`: marks of the boundary next to corresponding tori.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open NormalSurfaces.TorusUniqueness (TopBandFamily)

noncomputable section

namespace UniversalPairing

namespace Mark

variable {Γ Γ' H : Type} [Group Γ] [Group Γ'] [Group H] {w : Mark Γ} {w' : Mark Γ'}

/-- Isomorphisms carry the marks next to a torus to those next to its image. -/
theorem isNextTo_map_iff {T : Subgroup Γ} (e : Γ ≃* Γ') :
    (w.map e).IsNextTo (T.map e.toMonoidHom) ↔ w.IsNextTo T := by
  cases w with
  | fibre c hc =>
    refine ⟨?_, fun h => IsAt.map (w := .fibre c hc) h e⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, PowerClass.map_injective (f := e.toMonoidHom) e.injective h⟩
  | rigid K hK => exact Subgroup.map_le_map_iff_of_injective e.injective
  | torus => exact .rfl

/-- A mark next to a torus from `H` agrees only with marks next to the same torus. -/
theorem Agree.isNextTo {f : H →* Γ} {f' : H →* Γ'} (hf : Injective f) (h : w.Agree f f' w')
    {T : Subgroup H} (hw : w.IsNextTo (T.map f)) : w'.IsNextTo (T.map f') := by
  cases w with
  | fibre c hc =>
    cases w' with
    | fibre c' hc' => exact Agree.isAt (m := .fibre c hc) (m' := .fibre c' hc') hf h hw
    | _ => exact h.elim
  | rigid K hK =>
    cases w' with
    | rigid K' hK' =>
      obtain ⟨L, rfl, rfl⟩ := h
      exact Subgroup.map_mono ((Subgroup.map_le_map_iff_of_injective hf).1 hw)
    | _ => exact h.elim
  | torus => exact hw.elim

/-- A mark next to a torus is no torus. -/
theorem IsNextTo.hasSolidSide {T : Subgroup Γ} (h : w.IsNextTo T) (f : H →* Γ) :
    w.HasSolidSide f := by
  cases w with
  | torus => exact h.elim
  | _ => trivial

end Mark

/-- **Footprints next to a subgroup**: fibre classes with a member in it, and the other ones that it
keeps. -/
def Footprint.IsNextTo {P : Type*} [Group P] (t : Footprint P) (E : Subgroup P) : Prop :=
  if t.colour = 0 then ∃ g ∈ E, g ∈ t.members else E ≤ t.keeper

/-- The marks next to a subgroup have such footprints. -/
theorem Mark.isNextTo_footprint_iff {P Γ : Type} [Group P] [Group Γ] {f : P →* Γ} {w : Mark Γ}
    {E : Subgroup P} (hw : (w.footprint f).colour ≠ 2) :
    (w.footprint f).IsNextTo E ↔ w.IsNextTo (E.map f) := by
  cases w with
  | fibre c hc =>
    rw [Footprint.IsNextTo, if_pos (by rfl)]
    constructor
    · rintro ⟨g, hg, h⟩
      exact ⟨f g, ⟨g, hg, rfl⟩, h⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
      exact ⟨g, hg, h⟩
  | rigid K hK =>
    rw [Footprint.IsNextTo, if_neg (by exact one_ne_zero)]
    exact Subgroup.map_le_iff_le_comap.symm
  | torus => exact (hw rfl).elim

variable {S : ClosedOrientedManifold 2}

/-- The groups of the pieces at the boundary in the fundamental group. -/
abbrev BasedMarks.outerHom {A : SigmaManifold S} {C R : Type}
    {M : ConnectedComponents S.carrier → Type} {s t : R → ConnectedComponents S.carrier}
    (W : BasedMarks A C M s t) (F : TopBandFamily A.carrier) (k : ConnectedComponents S.carrier) :
    FundamentalGroup (boundaryPart A F) (boundaryPartMap A F (Quotient.out k)) →*
      FundamentalGroup A.carrier W.base :=
  peripheral (inclusionMap (boundaryPart A F)) (s := boundaryPartMap A F (Quotient.out k)) (W.arc k)

section Union

variable {A : Bool → SigmaManifold S} {M : ConnectedComponents S.carrier → Type} {R : Type}
  {s t : R → ConnectedComponents S.carrier} {W : ∀ x, BasedMarks (A x) (Fin 3) M s t}
  {U : UnionMarks marks W} {x x' y : Bool} {α β α' β'} {X X' : ClosedOrientedManifold 3} {i j i' j'}
  {h : (A x).IsUnionAlong (A y) α β X i j} {h' : (A x').IsUnionAlong (A y) α' β' X' i' j'}
  {H : Type} [Group H] {f : H →* FundamentalGroup X.carrier (unionRight h (W y).base)}
  {f' : H →* FundamentalGroup X'.carrier (unionRight h' (W y).base)}

/-- **Marks on the common boundary next to a torus** of the common part of two unions. -/
theorem UnionMarks.IsCommonPart.isNextTo
    (hc : U.IsCommonPart (isPart_right h) (isPart_right h') f f')
    {k : ConnectedComponents S.carrier} (z : M k) {L : Type} [Group L]
    {θ : L →* FundamentalGroup X.carrier (unionLeft h (W x).base)}
    {θ' : L →* FundamentalGroup X'.carrier (unionLeft h' (W x').base)}
    (hθ : ∀ d, ∃ c, f c = fundamentalGroupMulEquivOfPath (unionPath W h k) (θ d) ∧
      f' c = fundamentalGroupMulEquivOfPath (unionPath W h' k) (θ' d)) {E : Subgroup L}
    (hz : (U.mark (isPart_left h) ((W x).mark k z)).IsNextTo (E.map θ)) :
    (U.mark (isPart_left h') ((W x').mark k z)).IsNextTo (E.map θ') := by
  obtain ⟨_, _, _, _, hf⟩ := hc.exists_isVertexMap
  choose c hc1 hc2 using hθ
  have hT : ∀ {G : Type} [Group G] (f : H →* G) (θ : L →* G), (∀ d, f (c d) = θ d) →
      (Subgroup.closure (c '' E)).map f = E.map θ := fun f θ h => by
    rw [MonoidHom.map_closure, image_image, funext h]
    exact (E.map θ).closure_eq
  have h1 := (Mark.isNextTo_map_iff (fundamentalGroupMulEquivOfPath (unionPath W h k))).2 hz
  have e1 := U.map_path h k z
  have e2 := U.map_path h' k z
  rw [Subgroup.map_map, ← hT f _ hc1, show Mark.map _ _ = _ from e1] at h1
  have h2 := (hc.agree _ (.inl (h1.hasSolidSide f))).isNextTo hf.injective h1
  rw [hT f' ((fundamentalGroupMulEquivOfPath (unionPath W h' k)).toMonoidHom.comp θ') hc2,
    ← show Mark.map _ _ = _ from e2, ← Subgroup.map_map] at h2
  exact (Mark.isNextTo_map_iff _).1 h2

/-- The elements of the pieces at the boundary, seen from the second part of a union. -/
theorem mulEquivOfPath_outerHom (h : (A x).IsUnionAlong (A y) α β X i j)
    {F : TopBandFamily (A x).carrier} {k : ConnectedComponents S.carrier}
    (d : FundamentalGroup (boundaryPart (A x) F) (boundaryPartMap (A x) F (Quotient.out k))) :
    fundamentalGroupMulEquivOfPath (unionPath W h k)
        (FundamentalGroup.map (unionLeft h) _ ((W x).outerHom F k d)) =
      peripheral ((unionLeft h).comp (inclusionMap (boundaryPart (A x) F)))
        (s := boundaryPartMap (A x) F (Quotient.out k)) ((((W y).arc k).map
          (unionRight h).continuous).cast rfl (unionLeft_boundary h _)) d := by
  let Φ : C(boundaryPart (A x) F, X.carrier) :=
    (unionLeft h).comp (inclusionMap (boundaryPart (A x) F))
  let γ : Path (unionLeft h (W x).base) (Φ (boundaryPartMap (A x) F (Quotient.out k))) :=
    ((W x).arc k).map (unionLeft h).continuous
  let δ : Path (unionRight h (W y).base) (Φ (boundaryPartMap (A x) F (Quotient.out k))) :=
    (((W y).arc k).map (unionRight h).continuous).cast rfl (unionLeft_boundary h _)
  have e1 : FundamentalGroup.map (unionLeft h) _ ((W x).outerHom F k d) = peripheral Φ γ d :=
    map_peripheral _ _ _ d
  have e2 : unionPath W h k = γ.trans (δ.symm.cast rfl rfl) := rfl
  exact (congrArg (fundamentalGroupMulEquivOfPath (unionPath W h k)) e1).trans
    (mulEquivOfPath_peripheral (f := Φ) rfl γ δ d)

end Union

section Arcs

variable {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))}
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {hglue}
  {F : ∀ x, TopBandFamily (A x).carrier} [∀ x, ConnectedSpace (A x).carrier] {x x' y : Bool}
  {α β α' β'} {X X' : ClosedOrientedManifold 3} {i j i' j'}

/-- **Marks on the common boundary next to a torus** of the pieces at the boundary, in two unions
with a common part. -/
theorem isNextTo_outerHom (h : (A x).IsUnionAlong (A y) α β X i j)
    (h' : (A x').IsUnionAlong (A y) α' β' X' i' j') (hX : IsToral X) (hX' : IsToral X')
    (ψ : ArcEquiv (boundaryPartMap (A x) (F x)) (boundaryPartMap (A x') (F x')))
    {k : ConnectedComponents S.carrier} (z : seamMarks g k)
    {E : Subgroup (FundamentalGroup (boundaryPart (A x) (F x))
      (boundaryPartMap (A x) (F x) (Quotient.out k)))}
    (hz : ((unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) hglue).mark (isPart_left h)
        ((basedMarks g hA hinj hfin outer x).mark k z)).IsNextTo
          (E.map ((FundamentalGroup.map (unionLeft h) (a x)).comp
            ((basedMarks g hA hinj hfin (s := s) (t := t) outer x).outerHom (F x) k)))) :
    ((unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) hglue).mark (isPart_left h')
        ((basedMarks g hA hinj hfin outer x').mark k z)).IsNextTo
          (E.map ((FundamentalGroup.map (unionLeft h') (a x')).comp
            (((basedMarks g hA hinj hfin (s := s) (t := t) outer x').outerHom (F x') k).comp
              (ψ.groupEquiv _).toMonoidHom))) := by
  have := hX.connectedSpace
  have := hX'.connectedSpace
  obtain ⟨H, _, k₀, f, f', hk, hk', hf, hf', -, harc⟩ := exists_commonPart_arcs h h'
    (injective_map_union h (hinj x) (hinj y)).1 (injective_map_union h' (hinj x') (hinj y)).1 ψ
      (a y)
  have hc := isCommonPart_unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s)
    (t := t) (outer := outer) (hglue := hglue) (isPart_right h) (isPart_right h') hX hX' hk hk' hf
      hf'
  refine hc.isNextTo z (fun d => ?_) hz
  obtain ⟨c, hc1, hc2⟩ := harc (g y k) d
  exact ⟨c, hc1.trans (mulEquivOfPath_outerHom (W := basedMarks g hA hinj hfin outer) h d).symm,
    hc2.trans (mulEquivOfPath_outerHom (W := basedMarks g hA hinj hfin outer) h' _).symm⟩

end Arcs

variable {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))}
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}

/-- **Marks on the common boundary next to the groups of the pieces at the boundary.** -/
theorem isNextTo_seamMark [Nonempty S.carrier] [∀ x, ConnectedSpace (A x).carrier]
    (hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x)))
    (htor : ∀ {x} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1)
    {F : ∀ x, TopBandFamily (A x).carrier} {x x' : Bool}
    (ψ : ArcEquiv (boundaryPartMap (A x) (F x)) (boundaryPartMap (A x') (F x')))
    {k : ConnectedComponents S.carrier} (z : seamMarks g k) (hc : z.1.colour ≠ 2)
    {E : Subgroup (FundamentalGroup (boundaryPart (A x) (F x))
      (boundaryPartMap (A x) (F x) (Quotient.out k)))}
    (hz : (seamMark g hA hinj x k z).1.IsNextTo (E.map
      (peripheral (inclusionMap (boundaryPart (A x) (F x)))
        (s := boundaryPartMap (A x) (F x) (Quotient.out k)) (g x k)))) :
    (seamMark g hA hinj x' k z).1.IsNextTo (E.map
      ((peripheral (inclusionMap (boundaryPart (A x') (F x')))
        (s := boundaryPartMap (A x') (F x') (Quotient.out k)) (g x' k)).comp
          (ψ.groupEquiv _).toMonoidHom)) := by
  obtain ⟨X, _, _, i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  obtain ⟨X', _, _, i', j', h'⟩ := SigmaManifold.exists_isUnion (A x') (A x)
  have hcol : ∀ x, (seamMark g hA hinj x k z).1.colour ≠ 2 := fun x e =>
    hc ((congrArg Footprint.colour (comap_seamMark g hA hinj x k z)).symm.trans e)
  have key := isNextTo_outerHom (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (R := PEmpty)
    (s := PEmpty.elim) (t := PEmpty.elim) (outer := fun _ => PEmpty.elim)
    (hglue := existsUnique_sideMark hT htf) h h' (htor (isPart_left h)) (htor (isPart_left h')) ψ z
    (E := E)
  have e := footprint_sideMark hA (isPart_left h) (seamMark g hA hinj x k z)
  have e' := footprint_sideMark hA (isPart_left h') (seamMark g hA hinj x' k z)
  rw [← e, Mark.isNextTo_footprint_iff (e ▸ hcol x), Subgroup.map_map] at hz
  rw [← e', Mark.isNextTo_footprint_iff (e' ▸ hcol x'), Subgroup.map_map]
  exact key hz

end UniversalPairing

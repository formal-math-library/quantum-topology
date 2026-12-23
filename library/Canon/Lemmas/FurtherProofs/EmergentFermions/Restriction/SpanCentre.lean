/-
The Drinfeld centre of the span of a centralizer.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.IsDrinfeldCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Generation
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre

/-!
# The centre of the span

Let `M` be a connected fusion 2-category, `N` a class of endomorphisms of its unit with trivial
Müger centre, and `S` the centralizer of `N`. A Drinfeld centre of `M` restricts to a Drinfeld
centre of the span of `S` as soon as its objects are presented there by points that commute with
`N`: half-braidings in the span extend to `M`, and a 1-morphism belongs to the span exactly when it
commutes with `N`.

## Main results

* `commutesWith_of_mem`, `mem_of_commutesWith`: the 1-morphisms of the span commute with `N`, and
  conversely.
* `isDrinfeldCentre_central`: the restriction to the span is a Drinfeld centre.
-/

universe w₀ w₁ w v₁ v u₁ u

open CategoryTheory Bicategory Limits TensorCat HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

section Span

variable {S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} [S.IsMonoidal]
  [S.IsStableUnderRetracts]

/-- The objects of the span are retracts of its unit. -/
theorem nonempty_pointRetraction_span (x : (span S).Obj) :
    Nonempty (PointRetraction (span S).monoidal.tensorUnit.unit x) := by
  obtain ⟨adj, s, hs⟩ := x.mark.exists_adjunction
  exact ⟨{
    point := ⟨x.mark.point, S.prop_of_retract (Retract.ofIso (λ_ _)) x.mark.mem⟩
    back := ⟨x.mark.back, S.prop_of_retract
      (Retract.ofIso (whiskerLeftIso x.mark.point (ρ_ x.mark.back))) x.mark.mem⟩
    sec := ⟨s⟩
    ret := ⟨adj.counit⟩
    sec_ret := Restriction.Cell.ext hs }⟩

end Span

variable (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (N S : ObjectProperty (EndMonoidal MC.tensorUnit.unit))

/-- The 1-morphisms of the span commute with `N` when the generating points do. -/
theorem commutesWith_of_mem
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    {u : TwoHalfBraiding MC MC.tensorUnit.unit} {a a' : M} {h : TwoHalfBraiding MC a}
    {h' : TwoHalfBraiding MC a'} {s : SpanMark S a} {t : SpanMark S a'}
    (hs : CommutesWith N u.squares h.squares s.point)
    (ht : CommutesWith N u.squares h'.squares t.point) {f : a ⟶ a'} (hf : SpanMark.Mem s t f) :
    CommutesWith N h.squares h'.squares f := by
  obtain ⟨adj, i, hi⟩ := s.exists_adjunction
  obtain ⟨adj', i', hi'⟩ := t.exists_adjunction
  have hb : CommutesWith N h.squares u.squares s.back :=
    .of_adjunction (nonempty_app_lApp_iso u) (nonempty_app_lApp_iso h) adj hs
  have h₁ : CommutesWith N u.squares u.squares (s.point ≫ f ≫ t.back) :=
    (commutesWith_unit_iff θ u _).2 (hS ▸ hf)
  refine .of_retract (nonempty_app_lApp_iso h) (nonempty_app_lApp_iso h')
    (g := s.back ≫ (s.point ≫ f ≫ t.back) ≫ t.point)
    ⟨𝟙 _ ⊗≫ i ▷ f ⊗≫ (s.back ≫ s.point ≫ f) ◁ i' ⊗≫ 𝟙 _,
      𝟙 _ ⊗≫ (s.back ≫ s.point ≫ f) ◁ adj'.counit ⊗≫ adj.counit ▷ f ⊗≫ 𝟙 _, ?_⟩
    (hb.comp (h₁.comp ht))
  calc _ = 𝟙 _ ⊗≫ i ▷ f ⊗≫ (s.back ≫ s.point ≫ f) ◁ (i' ≫ adj'.counit) ⊗≫
        adj.counit ▷ f ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (i ≫ adj.counit) ▷ f ⊗≫ 𝟙 _ := by rw [hi']; bicategory
    _ = _ := by rw [hi]; bicategory

/-- A 1-morphism that commutes with `N` belongs to the span when the generating points commute. -/
theorem mem_of_commutesWith
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    {u : TwoHalfBraiding MC MC.tensorUnit.unit} {a a' : M} {h : TwoHalfBraiding MC a}
    {h' : TwoHalfBraiding MC a'} {s : SpanMark S a} {t : SpanMark S a'}
    (hs : CommutesWith N u.squares h.squares s.point)
    (ht : CommutesWith N u.squares h'.squares t.point) {f : a ⟶ a'}
    (hf : CommutesWith N h.squares h'.squares f) : SpanMark.Mem s t f := by
  obtain ⟨adj, -⟩ := t.exists_adjunction
  exact hS.ge _ ((commutesWith_unit_iff θ u _).1 (hs.comp (hf.comp
    (.of_adjunction (nonempty_app_lApp_iso u) (nonempty_app_lApp_iso h') adj ht))))

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [IsFusion k (EndMonoidal MC.tensorUnit.unit)] [IsFusionSubcategory k N]
  [S.IsMonoidal] [S.IsStableUnderRetracts]

/-- **The centre of the span.** A Drinfeld centre of a connected fusion 2-category restricts to one
of the span of the centralizer of a nondegenerate class. -/
theorem isDrinfeldCentre_central (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) {K : CentralHomomorphism Br MC}
    (hK : K.IsDrinfeldCentre) {m : ∀ z, SpanMark S (K.obj z)} (hm : (span S).Lifts K m)
    (hp : ∀ z, CommutesWith N u.squares (K.halfBraiding z).squares (m z).point) :
    hm.central.IsDrinfeldCentre := by
  have := hC.isLinear.toLocallyLinear
  have hf := hC.isFiniteSemisimpleTwoCategory
  choose r _ _ using HigherFusion.Reduction.exists_pointRetraction_of_connected hf
    MC.tensorUnit.unit hconn
  have r' (x : (span S).Obj) := (nonempty_pointRetraction_span x).some
  refine ⟨fun x h => ?_, fun b b' => ?_⟩
  · obtain ⟨h', hx, hh⟩ := exists_extension hC hconn θ N S hN hS u x h
    obtain ⟨b, f, e, he⟩ := hK.exists_equivalence x.obj h'
    have h₁ : CommutesWith N (K.halfBraiding b).squares h'.squares e.hom :=
      he ▸ .of_cellNatural f.natural
    have h₂ : CommutesWith N h'.squares (K.halfBraiding b).squares e.inv :=
      .of_adjunction (nonempty_app_lApp_iso _) (nonempty_app_lApp_iso _)
        ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ h₁
    let E : Bicategory.Equivalence (hm.central.obj b) x := (span S).equivalence
      (X := hm.central.obj b) (Y := x) e (mem_of_commutesWith θ N S hS (hp b) hx h₁)
      (mem_of_commutesWith θ N S hS hx (hp b) h₂)
    let F : hm.central.obj b ⟶ x := ⟨f.hom, he ▸ mem_of_commutesWith θ N S hS (hp b) hx h₁⟩
    have h₃ : CommutesWith (MC := (span S).monoidal) ⊤ (hm.central.halfBraiding b).squares
        (Restriction.halfBraiding h' (span_admits S x h')).squares F :=
      ⟨Restriction.iso (f.cell _), fun p _ =>
        Restriction.Cell.ext (f.natural (Restriction.Hom.hom p))⟩
    obtain ⟨γ, hγ⟩ := CommutesWith.of_retract (nonempty_app_lApp_iso _) (nonempty_app_lApp_iso _)
      (Retract.ofIso (ρ_ F).symm) (h₃.comp hh)
    obtain ⟨G, hG⟩ := exists_hom_of_unit_cell r' (hm.central.halfBraiding b) h F γ
      fun p => hγ p trivial
    exact ⟨b, G, E, (Restriction.Hom.ext he).trans hG.symm⟩
  · have := hK.isEquivalence_lift b b'
    refine {
      faithful := ⟨fun {f g η η'} hη => ?_⟩
      full := ⟨fun {f g} η => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
    · exact (K.lift b b').map_injective
        (Subtype.ext (congrArg Restriction.Cell.val (congrArg Subtype.val hη)))
    · obtain ⟨ξ, hξ⟩ := (K.lift b b').map_surjective (X := f) (Y := g)
        ⟨Restriction.Cell.val η.1, cellCompatible_of_retraction r _⟩
      exact ⟨ξ, Subtype.ext (Restriction.Cell.ext (congrArg Subtype.val hξ))⟩
    · obtain ⟨⟨f, hfm⟩, c, hc, hc'⟩ := F
      let I := (span S).monoidal.tensorUnit.unit
      have h₁ : CommutesWith S (K.halfBraiding b).squares (K.halfBraiding b').squares f :=
        ⟨⟨Restriction.Cell.val (c I).hom, Restriction.Cell.val (c I).inv,
          congrArg Restriction.Cell.val (c I).hom_inv_id,
          congrArg Restriction.Cell.val (c I).inv_hom_id⟩, fun p hp => by
            let g : I ⟶ I := ⟨p, S.prop_of_retract (Retract.ofIso (λ_ _ ≪≫ ρ_ _)) hp⟩
            exact congrArg Restriction.Cell.val (hc g)⟩
      obtain ⟨γ, hγ⟩ := CommutesWith.of_centralizer θ N S hC.isLinear hN hS
        (commutesWith_of_mem θ N S hS (hp b) (hp b') hfm) h₁
      obtain ⟨G, rfl⟩ := exists_hom_of_unit_cell r (K.halfBraiding b) (K.halfBraiding b') f γ
        fun p => hγ p trivial
      let i := (K.lift b b').objObjPreimageIso G
      exact ⟨(K.lift b b').objPreimage G, ⟨⟨⟨⟨i.hom.1⟩, cellCompatible_of_retraction r' _⟩,
        ⟨⟨i.inv.1⟩, cellCompatible_of_retraction r' _⟩,
        Subtype.ext (Restriction.Cell.ext (congrArg Subtype.val i.hom_inv_id)),
        Subtype.ext (Restriction.Cell.ext (congrArg Subtype.val i.inv_hom_id))⟩⟩⟩

end FurtherProofs.EmergentFermions

/-
The value of two relative 2-handlebodies side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Equivalence
import Canon.Lemmas.FurtherNotions.KirbySum.ClosedVal
import Canon.Lemmas.FurtherNotions.KirbySum.FaceMoves
import Canon.Lemmas.FurtherNotions.KirbySum.HandlesBeside
import Canon.Lemmas.FurtherNotions.KirbySum.Juxtaposed
import Canon.Lemmas.FurtherNotions.KirbySum.Picture

/-!
# The value of a boundary connected sum

The picture of two families of bands side by side is the union of the two pictures, on the two sides
of a wall.  So its value is the tensor product of the two values.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.HasVal.beside`: the value of a boundary connected sum.
-/

open CategoryTheory MonoidalCategory Kirby RibbonGraphB Set Function Metric Skein
open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.KirbyHandles
open FurtherNotions.KirbySum
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {s t s' t' n n' : ℕ} {c : ℝ}

/-- The value is computed at straight positions, also if the 1-handles are not upright. -/
theorem Handlebody.hasVal_of_hasValue {W : Handlebody s t} {g : Fin n → ℝ × ℝ → W.region.Front}
    (hg : W.IsSweptBy g) (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (h : W.IsStraightUp g c)
    {a : Combination s t} (ha : W.HasValue (cutRadius fun _ => c) g a) : W.HasVal a := by
  obtain ⟨V, F, hV, hF, hWV⟩ := W.exists_isUpright
  have h1 : IsCarriedBy F W.toOneHandlebody V g _ := .of_isFaceIsotopy hF hWV g
  have h2 := h1.isStraightUp h
  exact ⟨n, g, hg, ⟨V, _, h2.1.isBandGerm⟩, c, .rel _ _ (.face h1), ⟨hc, hV, h2⟩,
    h1.hasValue hc (fun u hu => h2.1.exists_isDrawn hV rfl hu) ha⟩

/-- A functor between two categories with feet carries the colours of coupons. -/
theorem OneHandlebody.IsColouring.map {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
    {g : Fin n → ℝ × ℝ → V.region.Front} {N N' : ℕ} {u : AttachingMap → Bool → Arrow (KirbyFeet N)}
    (h : V.IsColouring ρ g (KirbyPlug.strands 1) u)
    (F : Map (KirbyPlug.handles KirbyValue.isRibbon_twist kirbyRings N)
      (KirbyPlug.handles KirbyValue.isRibbon_twist kirbyRings N')) :
    V.IsColouring ρ g (KirbyPlug.strands 1) fun φ e => F.functor.mapArrow.obj (u φ e) where
  left_eq φ hφ e := by
    rw [tensorList_replicate]
    exact congrArg F.functor.obj ((h.left_eq φ hφ e).trans (tensorList_replicate _))
  right_eq φ hφ e := by
    rw [tensorList_replicate]
    exact congrArg F.functor.obj ((h.right_eq φ hφ e).trans (tensorList_replicate _))

namespace OneHandlebody

variable {V : OneHandlebody s t} {V' : OneHandlebody s' t'}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n' → ℝ × ℝ → V'.region.Front}
  {a : Combination s t} {a' : Combination s' t'}

/-- **The value of two families of bands side by side.** -/
theorem HasValue.beside (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hV : ∀ φ ∈ V.handles, IsUpright φ)
    (hV' : ∀ φ ∈ V'.handles, IsUpright φ) (hg : V.IsStraightUp g c) (hg' : V'.IsStraightUp g' c)
    (ha : V.HasValue (cutRadius fun _ => c) g a) (ha' : V'.HasValue (cutRadius fun _ => c) g' a') :
    (V.beside V').HasValue (cutRadius fun _ => c) (besideBands g g') (a.beside a') := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  obtain ⟨M, ι', u', D', hu', hD', rfl⟩ := ha'
  obtain ⟨κ, hκ, hκr, hικ, hικ'⟩ := exists_numbering_beside (V := V) (V' := V') hu.injective
    hu.range_eq hu'.injective hu'.range_eq
  obtain ⟨w, hw⟩ := exists_plugColours (cutRadius fun _ => c) (besideBands g g') hκ hκr
  obtain ⟨F, G, hF, hF', hG, hG', hFG⟩ := exists_map_append (hθ := KirbyValue.isRibbon_twist)
    (R := kirbyRings) N M
  obtain ⟨D₁, hD₁⟩ := hg.1.exists_isDrawn hV rfl (hu.isColouring.map F)
  obtain ⟨D₁', hD₁'⟩ := hg'.1.exists_isDrawn hV' rfl (hu'.isColouring.map G)
  obtain ⟨H, hH, hHv⟩ := KirbySum.exists_juxtaposed
    (isRibbon_twistIso _ KirbyValue.isRibbon_twist) D₁ D₁' V.one_le_height V'.one_le_height
  have h0 := mem_closedBall_self (x := (0 : Space)) (zero_le_two (α := ℝ))
  have key : ∀ j, κ j ∈ (V.beside V').region.feet := fun j => hκr.le (mem_range_self j)
  have eq {f : Space → Space} {φ φ' φ'' : AttachingMap} (hφ' : φ' ∈ (V.beside V').region.feet)
      (hφ'' : φ'' ∈ (V.beside V').region.feet) (h : CarriesFeet f φ φ') (h' : CarriesFeet f φ φ'') :
      φ' = φ'' :=
    ((V.beside V').region.isFeet.injective φ' hφ' φ'' hφ'' false false 0 h0 0 h0
      ((h false h0).trans (h' false h0).symm)).1
  refine ⟨N + M, κ, w, H, hw, hH.trans ((congrArg₂ _ (congrArg _ hD₁) (congrArg _ hD₁')).trans
    (picture_beside _ hc ?_ ?_).symm), closedVal_eq_beside hFG ?_ ?_ hHv⟩
  · intro φ hφ φ' hφ' h
    obtain ⟨j, rfl⟩ := hu.range_eq.ge hφ
    obtain rfl := eq hφ' (key _) h (hικ j)
    funext e
    rw [hw.colour_eq, hu.colour_eq, legCount_beside_left hc hφ hφ' h,
      legCount_beside_left hc hφ hφ' h]
    exact (congrArg Arrow.mk
      ((⟨fun P => hF P j, fun P => hF' P j⟩ : CarriesHandle F j (Fin.castAdd M j)).plug e _ _)).symm
  · intro φ hφ φ' hφ' h
    obtain ⟨j, rfl⟩ := hu'.range_eq.ge hφ
    obtain rfl := eq hφ' (key _) h (hικ' j)
    funext e
    rw [hw.colour_eq, hu'.colour_eq, legCount_beside_right hc hφ hφ' h,
      legCount_beside_right hc hφ hφ' h]
    exact (congrArg Arrow.mk
      ((⟨fun P => hG P j, fun P => hG' P j⟩ : CarriesHandle G j (Fin.natAdd N j)).plug e _ _)).symm
  · rw [hD₁, hD]
    exact picture_map F.functor (KirbyPlug.strands 1) fun _ _ _ => rfl
  · rw [hD₁', hD']
    exact picture_map G.functor (KirbyPlug.strands 1) fun _ _ _ => rfl

end OneHandlebody

namespace Handlebody

/-- Every relative 2-handlebody is 2-equivalent to one with upright 1-handles and with a framed link
that is swept out by straight bands. -/
theorem exists_isStraightUp (W : Handlebody s t) :
    ∃ (W₁ : Handlebody s t) (n : ℕ) (g : Fin n → ℝ × ℝ → W₁.region.Front), W.TwoEquivalent W₁ ∧
      W₁.IsSweptBy g ∧ (∀ φ ∈ W₁.handles, IsUpright φ) ∧ W₁.IsStraightUp g 1 := by
  obtain ⟨x, W₁, -, hx, h₁⟩ := W.exists_realises_twoEquivalent
  obtain ⟨W₂, n, b, w, hW, hb, hlink, h, -⟩ := x.exists_realises_hasLegs
  refine ⟨W₂, n, b, h₁.trans _ _ _ (hx.twoEquivalent hW), ⟨hb, hlink⟩, fun φ hφ => ?_,
    h.followsLegs.isStraightUp hb h.handles_eq h.four_le_height (by norm_num)⟩
  rw [h.handles_eq] at hφ
  obtain ⟨i, -, rfl⟩ := hφ
  exact isUpright_standardFoot _ _

/-- **The value of a boundary connected sum** is the tensor product of the values. -/
theorem HasVal.beside {W : Handlebody s t} {W' : Handlebody s' t'} {a : Combination s t}
    {a' : Combination s' t'} (ha : W.HasVal a) (ha' : W'.HasVal a') :
    (W.beside W').HasVal (a.beside a') := by
  have hc : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by norm_num
  obtain ⟨W₁, n, g, h, hg, hup, hs⟩ := W.exists_isStraightUp
  obtain ⟨W₁', n', g', h', hg', hup', hs'⟩ := W'.exists_isStraightUp
  exact ((h.beside h').hasVal _).2 (hasVal_of_hasValue (hg.beside hg') hc (hs.beside hs')
    (.beside hc hup hup' hs hs'
      ((Position.hasVal_iff (.refl _) ⟨hc, hup, hs⟩).1 (((h.hasVal _).1 ha).of_isSweptBy hg))
      ((Position.hasVal_iff (.refl _) ⟨hc, hup', hs'⟩).1 (((h'.hasVal _).1 ha').of_isSweptBy hg'))))

end Handlebody

end FurtherNotions.RelativeHandlebody

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.KoszulProjection
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.SlicePush

/-!
# The Knörrer functor and induction

The Knörrer functors carry the push-forward of a product for three blocks of strands, on the reduced
spaces, to that on the spaces `𝒳_2°`.  There the push-forward is left adjoint to the restriction to
the points with `X` and `g` block upper triangular, twisted by a character and the parity.

## Main definitions

* `FurtherTheory.threeRestriction`: the twisted restriction.
* `FurtherTheory.sideStrands`: the product with straight strands on both sides.

## Main results

* `FurtherTheory.nonempty_push_sliceKnorrer_iso`
* `FurtherTheory.nonempty_inclusion_sliceKnorrer_iso`: the case of the inclusion functor.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open FurtherTheory.GSlice (sliceSpace slicePotential slicePotential_toSlice toSlice_ofSlice
  ofSlice_smul)

namespace FurtherTheory

/-- Twists by equal characters. -/
def twistCongr {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
    {F : S.Point → ℂ} {χ ψ : EquivGroup G n ℓ →* ℂˣ} {p q : ℕ}
    {hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ}
    {hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ} (e : χ = ψ) (e' : p = q) :
    (characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p :
      LargeHomotopyCategory S F (split := false) ⥤ LargeHomotopyCategory S F (split := false)) ≅
        characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy q :=
  eqToIso (by subst e e'; rfl)

variable {n : ℕ}

theorem slicePotential_smul (h : EquivGroup Unit n 2) (z : (sliceSpace n 1).Point) :
    slicePotential n (h • z) = (h.2.2.2 : ℂ) ^ 2 * slicePotential n z := by
  have hp (z : (sliceSpace n 1).Point) : slicePotential n z = potential n (GSlice.ofSlice z) := by
    rw [← slicePotential_toSlice, toSlice_ofSlice]
  rw [hp, hp, ofSlice_smul]
  exact potential_smul (GSlice.stabilize n 1 h) (GSlice.ofSlice z)

/-- The push-forward from the points with `g` block upper triangular, followed by that from the
points with `X` upper triangular, is a left adjoint of the restriction to the points with `X` and
`g` block upper triangular, up to the character by which the left adjoints of the restrictions to
the points with `X` upper triangular differ. -/
theorem exists_push_iso {b : Fin n → ℕ} {hb : Monotone b} {χ ψ φ : EquivGroup Unit n 2 →* ℂˣ}
    {p q r : ℕ} (hφ : (fun h => (φ h : ℂ)) ∈ equivGroupRing unitFunctions n 2)
    (hx : HasTwistedAdjoints ((sliceSpace n 1).inclusion (upperSliceLocus n)) χ p)
    (hy : HasTwistedAdjoints ((fullSpace b hb).inclusion (upperFullLocus b hb)) ψ q)
    (e : ψ * φ = χ) (e' : q + r = p)
    {L : LargeHomotopyCategory (split := false) (fullSpace b hb) (fun z => slicePotential n z.1) ⥤
      LargeHomotopyCategory (split := false) (sliceSpace n 1) (slicePotential n)}
    (adj : L ⊣ ((sliceSpace n 1).inclusion (fullLocus b hb)).pullbackHomotopy ⋙
      characterTwistHomotopy φ hφ ⋙ shiftParityHomotopy r) :
    ∃ R R', Nonempty (((sliceSpace n 1).inclusion (upperSliceLocus n)).pullbackHomotopy
        (F := slicePotential n) ⊣ R) ∧
      Nonempty (((fullSpace b hb).inclusion (upperFullLocus b hb)).pullbackHomotopy
        (F := fun z => slicePotential n z.1) ⊣ R') ∧
      Nonempty (parabolicPushForward neg_reducedPotential_mem_span hb ⋙ upperSlicePullback n ⋙ R ≅
        upperFullPullback hb ⋙ R' ⋙ L) := by
  obtain ⟨hχ, hx⟩ := hx
  obtain ⟨hψ, hy⟩ := hy
  obtain ⟨R, ⟨a⟩, ⟨a'⟩⟩ := hx _ slicePotential_mem slicePotential_smul
  obtain ⟨R', ⟨b⟩, ⟨b'⟩⟩ := hy (fun z => slicePotential n z.1) ⟨_, slicePotential_mem, rfl⟩
    fun h z => slicePotential_smul h z.1
  obtain ⟨η, hη⟩ := exists_universal_push hb
  let k := upperFullInclusion _ hb
  let κ : k.pullbackHomotopy (F := fun z : (upperSliceSpace n).Point => slicePotential n z.1) ≅
      k.pullbackHomotopy ⋙ characterTwistHomotopy 1 (Subalgebra.one_mem _) ⋙
        shiftParityHomotopy 0 :=
    CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := k.pullback)
      (B := k.pullback ⋙ characterTwist 1 (Subalgebra.one_mem _) ⋙ shiftParity 0)
      (fun X => twistOne _ _ (k.pullbackObj X)) fun f => ConstantIso.natural_refl (k.pullbackMap f))
  subst e e'
  obtain ⟨u⟩ := nonempty_comp_leftAdjoint_iso (b'.comp adj) a' (Functor.isoWhiskerLeft _ κ ≪≫
    twistedPullbackHomotopyComp k ((sliceSpace n 1).inclusion (upperSliceLocus n)) ≪≫
      Functor.isoWhiskerLeft (((fullSpace _ hb).inclusion (upperFullLocus _ hb)).comp
        ((sliceSpace n 1).inclusion (fullLocus _ hb))).pullbackHomotopy
          (twistCongr (MonoidHom.ext fun _ => one_mul _) (zero_add _)) ≪≫
        (twistedPullbackHomotopyComp ((fullSpace _ hb).inclusion (upperFullLocus _ hb))
          ((sliceSpace n 1).inclusion (fullLocus _ hb)) (hχ := hψ) (hψ := hφ)).symm) η hη
  exact ⟨R, R', ⟨a⟩, ⟨b⟩, ⟨u.symm⟩⟩

section Sides

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] (F : A ⥤ A') (G : B ⥤ B') (H : C ⥤ C') (X : A) (Y : C)

/-- The product of three functors on the triples with two fixed objects. -/
def sidesProdIso : Prod.sectL B Y ⋙ Prod.sectR X (B × C) ⋙ F.prod (G.prod H) ≅
    G ⋙ Prod.sectL B' (H.obj Y) ⋙ Prod.sectR (F.obj X) (B' × C') :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact Prod.ext (F.map_id X) (Prod.ext rfl (H.map_id Y))

end Sides

section Three

variable {a r : ℕ}

/-- The character of the entries of `X` outside of the blocks. -/
def threeCharacter (a r n : ℕ) : EquivGroup Unit n 2 →* ℂˣ :=
  ∏ k ∈ outerRoots (threeBlocks a r), sliceCharacter k * ((MonoidHom.snd ℂˣ ℂˣ).comp
    ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹

theorem threeCharacter_mem (a r n : ℕ) :
    (fun g => (threeCharacter a r n g : ℂ)) ∈ equivGroupRing unitFunctions n 2 := by
  convert prod_mem fun k (_ : k ∈ outerRoots (n := n) (threeBlocks a r)) =>
    mul_mem (sliceCharacter_mem k) (show (fun g : EquivGroup Unit n 2 => (g.2.2.2 : ℂ)⁻¹) ∈ _ from
      Algebra.subset_adjoin (Or.inr (by simp))) using 1
  exact funext fun g => by simp [threeCharacter, Finset.prod_apply]

/-- The restriction to the points with `X` and `g` block upper triangular for three blocks, with a
twist for each entry of `X` outside of the blocks. -/
def threeRestriction (a r n : ℕ) :
    LargeHomotopyCategory (split := false) (sliceSpace n 1) (slicePotential n) ⥤
      LargeHomotopyCategory (split := false) (threeFullSpace a r n) fun z => slicePotential n z.1 :=
  ((sliceSpace n 1).inclusion (fullLocus _ (monotone_threeBlocks a r))).pullbackHomotopy ⋙
    characterTwistHomotopy (threeCharacter a r n) (threeCharacter_mem a r n) ⋙
      shiftParityHomotopy (outerRoots (n := n) (threeBlocks a r)).card

/-- The straight strands `C_∥` on `𝒳_2°`. -/
abbrev sliceStrands (n : ℕ) :
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) :=
  (sliceKnorrer n).obj ((Quotient.functor _).obj (reducedStrands n))

variable (h : a + r ≤ n)

/-- The product `F ↦ C_∥ ⊠ F ⊠ C_∥` on the points of `𝒳_2°` with `X` and `g` block upper triangular
for the three blocks. -/
def sideStrands : LargeHomotopyCategory (sliceSpace r 1) (slicePotential r) (split := false) ⥤
    LargeHomotopyCategory (threeFullSpace a r n) (fun z => slicePotential n z.1) (split := false) :=
  Prod.sectL _ (sliceStrands (n - (a + r))) ⋙ Prod.sectR (sliceStrands a) _ ⋙ fullProduct h

/-- The product with straight strands on both sides, as one for three blocks. -/
def strandProductIso : strandProduct h ≅
    Prod.sectL _ ((Quotient.functor _).obj (reducedStrands (n - (a + r)))) ⋙
      Prod.sectR ((Quotient.functor _).obj (reducedStrands a)) _ ⋙ threeProduct h :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    have e₁ := (inflateHomotopy (left_le h) ⋙ (leftProjection h).pullbackHomotopy
      (F := fun z => -reducedPotential a z)).map_id ((Quotient.functor _).obj (reducedStrands a))
    have e₂ := (inflateHomotopy (right_le h) ⋙ (rightProjection h).pullbackHomotopy
      (F := fun z => -reducedPotential _ z)).map_id
        ((Quotient.functor _).obj (reducedStrands (n - (a + r))))
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg₂ (fun u v => (EquivariantHomotopyCategory.tensor _ _ _ ⋙
      EquivariantHomotopyCategory.ofPotentialEq (neg_reducedPotential_three h)).map
        (Prod.mkHom u ((EquivariantHomotopyCategory.tensor _ _ _).map (Prod.mkHom
          ((inflateHomotopy h ⋙ (middleProjection h).pullbackHomotopy).map f) v)))) e₁.symm e₂.symm

variable {L : LargeHomotopyCategory (split := false) (threeFullSpace a r n)
      (fun z => slicePotential n z.1) ⥤
    LargeHomotopyCategory (split := false) (sliceSpace n 1) (slicePotential n)}
  (adj : L ⊣ threeRestriction a r n)

include adj

/-- **The Knörrer functors carry the push-forward of a product to that on the full spaces.** -/
theorem nonempty_push_sliceKnorrer_iso : Nonempty (threeProduct h ⋙
    parabolicPushForward neg_reducedPotential_mem_span (monotone_threeBlocks a r) ⋙ sliceKnorrer n ≅
      (sliceKnorrer a).prod ((sliceKnorrer r).prod (sliceKnorrer (n - (a + r)))) ⋙
        fullProduct h ⋙ L) := by
  obtain ⟨k, hk⟩ := exists_isEntryFamily_three h
  obtain ⟨R, R', ⟨x⟩, ⟨y⟩, ⟨e⟩⟩ := exists_push_iso (threeCharacter_mem a r n)
    ((isEntryFamily_sliceSpace n).hasTwistedAdjoints (V := upperSliceLocus n)
      fun _ => mem_upperSliceLocus)
    (hk.hasTwistedAdjoints (V := upperFullLocus _ (monotone_threeBlocks a r))
      fun _ => mem_upperFullLocus_three h)
    (prod_threeRoot h fun k => sliceCharacter k * ((MonoidHom.snd ℂˣ ℂˣ).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹) (card_threeRoot h) adj
  obtain ⟨u⟩ := nonempty_sliceKnorrer_iso x
  obtain ⟨v⟩ := nonempty_fullProduct_iso h y
  exact ⟨Functor.isoWhiskerLeft (threeProduct h) (Functor.isoWhiskerLeft _ u ≪≫ e) ≪≫
    Functor.isoWhiskerRight v.symm L⟩

/-- **The Knörrer functors carry the inclusion functor to that of the full spaces.** -/
theorem nonempty_inclusion_sliceKnorrer_iso :
    Nonempty (inclusionFunctor h ⋙ sliceKnorrer n ≅ sliceKnorrer r ⋙ sideStrands h ⋙ L) := by
  obtain ⟨u⟩ := nonempty_push_sliceKnorrer_iso h adj
  exact ⟨Functor.isoWhiskerRight (strandProductIso h) (parabolicPushForward
      neg_reducedPotential_mem_span (monotone_threeBlocks a r) ⋙ sliceKnorrer n) ≪≫
    Functor.isoWhiskerLeft (Prod.sectL _ _ ⋙ Prod.sectR _ _) u ≪≫
      Functor.isoWhiskerRight (sidesProdIso (sliceKnorrer a) (sliceKnorrer r) (sliceKnorrer _) _ _)
        (fullProduct h ⋙ L)⟩

end Three

end FurtherTheory

end

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ClosedPullback
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LowerEntries
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledParts

/-!
# The Thom class of the entries below the diagonal

The matrices that relate two decompositions of the strands of a web into lines have entries below
the diagonal. Their Thom class gives a factorisation of the product of the differences of the Chern
classes of the lines, on the constant sheaf of the zeros of first columns.

## Main definitions

* `FurtherNotions.WebsterWilliamson.LowerEntry ρ`: the entries below the diagonal.
* `FurtherNotions.WebsterWilliamson.flagCharacter k V x i`: the character of a line.
* `FurtherNotions.WebsterWilliamson.lowerThom c e h`: the Thom class.

## Main results

* `FurtherNotions.WebsterWilliamson.toClosed_comp_lowerThom`: the product of the differences.
* `FurtherNotions.WebsterWilliamson.exists_comp_eq_pulledMap`: the factorisation.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

/-- A composite through an isomorphism and its inverse. -/
theorem comp_comp_inv_comp_hom_comp {C : Type*} [Category* C] {A B L M B' A' : C} (f : A ⟶ B)
    (g : B ⟶ L) (i : M ≅ L) (t : L ⟶ B') (f' : B' ⟶ A') :
    (f ≫ g ≫ i.inv) ≫ i.hom ≫ t ≫ f' = f ≫ (g ≫ t) ≫ f' := by
  simp

variable {N : ℕ} {W : Web N} (ρ : W.Edge → Fin N → ℕ)

/-- The entries below the diagonal. -/
abbrev LowerEntry : Type :=
  {p : W.Edge × Fin N × Fin N // p.2 ∈ W.lowerEntries ρ p.1}

/-- The entries below the diagonal, as entries of matrices of vertices. -/
abbrev lowerFrames : W.framed.Vertex → Set (Fin N × Fin N) :=
  Sum.elim (fun _ ↦ ∅) (W.lowerEntries ρ)

theorem vertex_eq_of_mem_lowerFrames :
    ∀ a, ∀ p ∈ lowerFrames ρ a, W.framed.vertex a p.1 = W.framed.vertex a p.2
  | .inr _, _, hp => hp.1

/-- The entries below the diagonal, in the list of all entries. -/
def frameEntries : LowerEntry ρ ≃ EntriesIn (W := W.framed) (lowerFrames ρ) where
  toFun p := ⟨(.inr p.1.1, p.1.2), p.2⟩
  invFun
    | ⟨(.inl _, _), hp⟩ => hp.elim
    | ⟨(.inr x, p), hp⟩ => ⟨(x, p), hp⟩
  left_inv _ := rfl
  right_inv
    | ⟨(.inl _, _), hp⟩ => hp.elim
    | ⟨(.inr _, _), _⟩ => rfl

variable (k : Type) [Field k]

/-- The character of a line. -/
abbrev flagCharacter (V : Web N) (x : V.Edge) (i : Fin N) : Character (V.flags.stack k) :=
  V.flags.strandCharacter k x i fun _ ↦ id

/-- The characters of the first decomposition. -/
theorem pullback_firstLines (x : W.Edge) (i : Fin N) :
    (flagCharacter k W x i).pullback (W.firstLines.map k) = flagCharacter k W.framed (.inl x) i :=
  rfl

/-- The characters of the second decomposition. -/
theorem pullback_secondLines (x : W.Edge) (i : Fin N) :
    (flagCharacter k W x i).pullback (W.secondLines k) = flagCharacter k W.framed (.inr x) i :=
  rfl

variable {k} [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {E : W.Vertex → Set (Fin N × Fin N)} {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {ρ} {r : ℕ} (e : Fin r ≃ LowerEntry ρ) {b b' : ℤ} (h : b + r = b')

/-- The Thom class of the entries below the diagonal. -/
def lowerThom : partTwist F ℓ (entryOpen (W := W.framed) (lowerFrames ρ) k) b ⟶
    constantTwist F ℓ (W.framed.flags.stack k) b' :=
  thomMap c (entryCoordinates k (vertex_eq_of_mem_lowerFrames ρ) (e.trans (frameEntries ρ)))
    (isOff_entryOpen _ _).mem_iff h

/-- The restriction of the Thom class is the product of the differences of the Chern classes. -/
theorem toClosed_comp_lowerThom : (toClosed F ℤ_[ℓ] _).app _ ≫ lowerThom c e h =
    eulerMap c (fun t ↦ flagCharacter k W.framed (.inl (e t).1.1) (e t).1.2.1 /
      flagCharacter k W.framed (.inr (e t).1.1) (e t).1.2.2) h :=
  toClosed_comp_thomMap ..

/-- The product of the differences is a composite over the zeros of the lower entries. -/
theorem exists_comp_eq_pulledMap (hE : W.IsInitial ρ E) :
    ∃ (r : (inverseImage (isSmooth_secondLines W) ℤ_[ℓ]).mapDerivedPlus.obj
          (partTwist F ℓ (entryOpen E k) b) ⟶
        partTwist F ℓ (entryOpen (W := W.framed) (Sum.elim E (W.lowerEntries ρ)) k) b)
      (s : partTwist F ℓ (entryOpen (W := W.framed) (Sum.elim E (W.lowerEntries ρ)) k) b ⟶
        (inverseImage (isSmooth_secondLines W) ℤ_[ℓ]).mapDerivedPlus.obj
          (partTwist F ℓ (entryOpen E k) b')),
      r ≫ s = pulledMap (isSmooth_secondLines W) (entryOpen E k) (eulerMap c (fun t ↦
        flagCharacter k W.framed (.inl (e t).1.1) (e t).1.2.1 /
          flagCharacter k W.framed (.inr (e t).1.1) (e t).1.2.2) h) := by
  let u := isUnion_secondLines (k := k) hE
  have := u.isIso_closedPair (F := F) (R := ℤ_[ℓ])
    (M := constantTwist F ℓ (W.framed.flags.stack k) b)
  let i := asIso (u.closedPair F ℤ_[ℓ] (constantTwist F ℓ (W.framed.flags.stack k) b))
  let C := closedPart F ℤ_[ℓ] (openPreimage (W.secondLines k) (entryOpen E k)) false
  refine ⟨(pulledPartIso F ℓ (isSmooth_secondLines W) _ b).hom ≫
    C.map ((toClosed F ℤ_[ℓ] _).app _) ≫ i.inv, i.hom ≫ C.map (lowerThom c e h) ≫
      (pulledPartIso F ℓ (isSmooth_secondLines W) _ b').inv, ?_⟩
  refine (comp_comp_inv_comp_hom_comp ..).trans (congrArg (fun m ↦
    (pulledPartIso F ℓ (isSmooth_secondLines W) _ b).hom ≫ m ≫
      (pulledPartIso F ℓ (isSmooth_secondLines W) _ b').inv) ?_)
  exact (C.map_comp _ _).symm.trans (congrArg C.map (toClosed_comp_lowerThom c e h))

end FurtherNotions.WebsterWilliamson

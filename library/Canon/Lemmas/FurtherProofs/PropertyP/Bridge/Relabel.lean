/-
Pieces and twisted spaces on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Other labels

The covering of a piece is given by two classes modulo two.  If the classes are replaced by others
with the same span, the covering stays, and the group acts on it through an automorphism.

## Main definitions

* `FurtherProofs.PropertyP.Relabelled σ M`: the space `M` with the action through `σ`.
* `FurtherProofs.PropertyP.Piece.relabel`, `FurtherProofs.PropertyP.TwistedSpace.relabel`,
  `FurtherProofs.PropertyP.Place.relabel`: pieces, twisted spaces and places for insertions.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.relabel`,
  `FurtherProofs.PropertyP.Piece.CarriesField.relabel`: maps of pieces.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The space `M`, on which the element `g` of the group acts as `σ g` does on `M`. -/
def Relabelled {G : Type*} [Group G] (_ : G ≃* G) (M : Type*) : Type _ := M

section Instances

variable {G M : Type*} [Group G] {σ : G ≃* G}

instance [MulAction G M] : MulAction G (Relabelled σ M) := MulAction.compHom M σ.toMonoidHom

variable [TopologicalSpace M]

instance : TopologicalSpace (Relabelled σ M) := ‹TopologicalSpace M›

instance [T2Space M] : T2Space (Relabelled σ M) := ‹T2Space M›

instance [SigmaCompactSpace M] : SigmaCompactSpace (Relabelled σ M) := ‹SigmaCompactSpace M›

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H M]

instance : ChartedSpace H (Relabelled σ M) := ‹ChartedSpace H M›

instance [IsManifold I n M] : IsManifold I n (Relabelled σ M) := ‹IsManifold I n M›

end Instances

section Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} (σ : G ≃* G)

/-- The piece `X` with the action of the group through `σ`. -/
def Piece.relabel (X : Piece G q) : Piece G q where
  carrier := Relabelled σ X
  frame := X.frame
  isLocalFrameOn := X.isLocalFrameOn
  isTwist := ⟨fun g => X.isTwist.contMDiff_smul (σ g), fun g x h =>
    (map_eq_one_iff σ σ.injective).1 (X.isTwist.eq_one_of_smul_eq (σ g) x h),
    fun g => X.isTwist.mfderiv_smul (σ g), X.isTwist.norm_eq_one, X.isTwist.mul⟩

/-- A place for an insertion with the action of the group through `σ`. -/
def Place.relabel (p : Place X) : Place (X.relabel σ) :=
  { p with
    smul_mem := fun g => p.smul_mem (σ g)
    apply_smul := fun g => p.apply_smul (σ g) }

theorem Piece.IsPart.relabel {f : X → Y} (hf : IsPart f) :
    IsPart (X := X.relabel σ) (Y := Y.relabel σ) f :=
  { hf with map_smul := fun g => hf.map_smul (σ g) }

theorem Piece.CarriesField.relabel {f : X → Y} {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]}
    (hf : CarriesField f s s') : CarriesField (X := X.relabel σ) (Y := Y.relabel σ) f s s' := by
  obtain ⟨T, hT⟩ := hf
  exact ⟨{ T with
    left_smul := fun g => T.left_smul (σ g)
    right_smul := fun g => T.right_smul (σ g)
    path_smul := fun g => T.path_smul (σ g) }, hT⟩

theorem IsSeparated.relabel {l : List (Place X)} (hl : IsSeparated l) :
    IsSeparated (l.map (Place.relabel σ)) := List.pairwise_map.2 hl

end Piece

namespace TwistedSpace

variable (X : TwistedSpace) (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ))

/-- The twisted space `X` with the action of the group through `σ`. -/
def relabel : TwistedSpace where
  carrier := Relabelled σ X
  frame := X.frame
  isLocalFrameOn := X.isLocalFrameOn
  isTwist := (X.toPiece.relabel σ).isTwist
  time := X.time
  card := X.card
  ends k :=
    { X.ends k with
      shift := fun g => (X.ends k).shift (σ g)
      smul_toFun := fun g => (X.ends k).smul_toFun (σ g) }
  isEndSystem := { X.isEndSystem with smul := fun g => X.isEndSystem.smul (σ g) }
  complexField := X.complexField
  isComplexField := { X.isComplexField with smul := fun g => X.isComplexField.smul (σ g) }

variable {X} in
theorem IsConnected.relabel (hX : X.IsConnected) : (X.relabel σ).IsConnected :=
  ⟨hX.1, fun U hU h => hX.2 U hU fun g x hx => by
    have h1 : σ (σ.symm g) • (x : X) ∈ U := h (σ.symm g) x hx
    rwa [σ.apply_symm_apply] at h1⟩

end TwistedSpace

end FurtherProofs.PropertyP

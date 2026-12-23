import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NonzeroPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Parts of a family of coordinates

Some of the coordinates in a family are coordinates themselves. The complement of the common zeros
of all of them is an open part. It is the union of those for two complementary parts of the family.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.coordinates`: some coordinates on a sum of line bundles.
* `WebsterWilliamson.QuotientStack.OpenPart.Coordinates.IsOff D V`: the open part `V` is the
  complement of the common zeros.
* `WebsterWilliamson.QuotientStack.OpenPart.Coordinates.IsPart D' D σ`: the coordinates `D'` are
  those of the coordinates `D` with the indices `σ i`.

## Main results

* `FurtherNotions.WebsterWilliamson.isUnion_of_isPart`: two complementary parts.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Coordinates

variable {k : Type} [CommRing k] {S : QuotientStack k} {U U' V V' : OpenPart S} {m N : ℕ}

/-- The identity. -/
protected def Map.id (S : QuotientStack k) : Map S S where
  onGroup _ _ _ := .id _
  onPoints x := x
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

theorem Map.isSmooth_id : (Map.id S).IsSmooth :=
  fun h ↦ h

/-- The whole quotient stack as an open part. -/
instance : Top (OpenPart S) :=
  ⟨⟨fun _ _ _ ↦ ⊤, fun _ _ _ _ ↦ ⟨⊤, fun _ _ _ f ↦ iff_of_true trivial (Ideal.map_top f)⟩⟩⟩

/-- Some coordinates on a sum of line bundles. -/
def lineSum.coordinates (χ : Fin N → Character S) {σ : Fin m → Fin N} (hσ : Function.Injective σ) :
    OpenPart.Coordinates (S := lineSum χ) ⊤ m where
  base := S
  weight := χ ∘ σ
  map := restrict χ σ
  isSmooth_map := (isAffineBundle_restrict_of_injective χ hσ).isSmooth
  mem _ _ := trivial

namespace OpenPart.Coordinates

/-- The open part is the complement of the common zeros of the coordinates. -/
def IsOff (D : U.Coordinates m) (V : OpenPart S) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    x ∈ V.1 A ↔ Ideal.span ((fun c : SemiInvariant S ↦ c.value x) '' D.zeros) = ⊤

/-- The complement of the common zeros as an inverse image. -/
theorem isOff_iff {D : U.Coordinates m} : D.IsOff V ↔
    ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A ↔
      D.map.onPoints x ∈ (lineSum.nonzeroPart D.weight).1 A := by
  refine forall_congr' fun A ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦
    iff_congr .rfl ?_
  rw [zeros, ← Set.range_comp, Ideal.eq_top_iff_one]
  exact Submodule.mem_span_range_iff_exists_fun A

theorem exists_isOff (D : U.Coordinates m) : ∃ V, D.IsOff V :=
  ⟨FurtherNotions.WebsterWilliamson.openPreimage D.map (lineSum.nonzeroPart D.weight),
    isOff_iff.2 fun _ _ _ _ ↦ .rfl⟩

/-- Coordinates that are some of the coordinates in another family. -/
def IsPart (D' : U'.Coordinates m) (D : U.Coordinates N) (σ : Fin m → Fin N) : Prop :=
  ∃ (β : Map D'.base D.base) (hw : ∀ i, (D.weight (σ i)).pullback β = D'.weight i), β.IsSmooth ∧
    (lineSum.map β hw).comp D'.map = (lineSum.restrict D.weight σ).comp D.map

theorem isPart_id (D : U.Coordinates m) : D.IsPart D id :=
  ⟨.id D.base, fun _ ↦ rfl, Map.isSmooth_id, rfl⟩

theorem isPart_coordinates (χ : Fin N → Character S) {σ : Fin m → Fin N}
    (hσ : Function.Injective σ) : (lineSum.coordinates χ hσ).IsPart
      (lineSum.coordinates χ Function.injective_id) σ :=
  ⟨.id S, fun _ ↦ rfl, Map.isSmooth_id, rfl⟩

namespace IsPart

variable {D : U.Coordinates N} {D' : U'.Coordinates m} {σ : Fin m → Fin N} (h : D'.IsPart D σ)

include h

theorem value_eq {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) (i : Fin m) :
    (lineSum.coordinate D'.weight i).value (D'.map.onPoints x) =
      (lineSum.coordinate D.weight (σ i)).value (D.map.onPoints x) := by
  obtain ⟨β, hw, -, h⟩ := h
  exact congrArg (fun φ : Map S (lineSum (D.weight ∘ σ)) ↦
    (lineSum.coordinate (D.weight ∘ σ) i).value (φ.onPoints x)) h

theorem mem (hV' : D'.IsOff V') (hV : D.IsOff V) {A : Type} [CommRing A] [Algebra k A]
    (x : S.Points A) (hx : x ∈ V'.1 A) : x ∈ V.1 A := by
  rw [hV, eq_top_iff, ← (hV' A x).1 hx, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨_, ⟨σ i, rfl⟩, (h.value_eq x i).symm⟩

theorem isOff (hσ : Function.Surjective σ) (hV : D.IsOff V) : D'.IsOff V := by
  refine isOff_iff.2 fun A _ _ x ↦ (hV A x).trans ?_
  rw [zeros, ← Set.range_comp, ← hσ.range_comp, Ideal.eq_top_iff_one]
  refine (Submodule.mem_span_range_iff_exists_fun A).trans ?_
  exact iff_of_eq (congrArg (fun v : Fin m → A ↦ ∃ w : Fin m → A, w ⬝ᵥ v = 1)
    (funext fun i ↦ (h.value_eq x i).symm))

end IsPart

end OpenPart.Coordinates

end Coordinates

theorem OpenPart.Coordinates.IsOff.mem_iff {k : Type} [Field k] {S : QuotientStack k}
    {U V : OpenPart S} {m : ℕ} {D : U.Coordinates m} (h : D.IsOff V) {F : Type} [Field F]
    [Algebra k F] (p : Chart S F) : p.point ∈ V.1 p.ring ↔ p.locusIdeal D.zeros = ⊤ :=
  h p.ring p.point

end WebsterWilliamson.QuotientStack

open WebsterWilliamson.QuotientStack in
/-- The complement of the common zeros of coordinates is a union, if they have two parts. -/
theorem FurtherNotions.WebsterWilliamson.isUnion_of_isPart {k : Type} [Field k]
    {S : WebsterWilliamson.QuotientStack k} {U U₁ U₂ V V₁ V₂ : S.OpenPart} {m n N : ℕ}
    {D : U.Coordinates N} {D₁ : U₁.Coordinates m} {D₂ : U₂.Coordinates n} {σ : Fin m → Fin N}
    {τ : Fin n → Fin N} (h₁ : D₁.IsPart D σ) (h₂ : D₂.IsPart D τ)
    (hστ : Function.Surjective (Sum.elim σ τ)) (hV : D.IsOff V) (hV₁ : D₁.IsOff V₁)
    (hV₂ : D₂.IsOff V₂) : IsUnion V V₂ V₁ := by
  refine ⟨fun A _ _ x ↦ h₂.mem hV₂ hV x, fun A _ _ x ↦ h₁.mem hV₁ hV x, fun L _ _ x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, (lineSum.coordinate D.weight i).value (D.map.onPoints x) ≠ 0 := by
    by_contra! h
    refine bot_ne_top (α := Ideal L) (top_le_iff.1 (((hV L x).1 hx).ge.trans (Ideal.span_le.2 ?_)))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h i
  have key {m : ℕ} {U V : OpenPart S} {D' : U.Coordinates m} {ρ : Fin m → Fin N} (h : D'.IsPart D ρ)
      (hV : D'.IsOff V) (j : Fin m) (hj : ρ j = i) : x ∈ V.1 L :=
    (hV L x).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
      (isUnit_iff_ne_zero.2 fun h₀ ↦ hi (hj ▸ (h.value_eq x j).symm.trans h₀)))
  obtain ⟨j | j, hj⟩ := hστ i
  · exact .inr (key h₁ hV₁ j hj)
  · exact .inl (key h₂ hV₂ j hj)

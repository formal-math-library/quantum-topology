/-
Maps which respect complex structures on open parts of a piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SumPiece

/-!
# Complex structures on open parts

## Main results

* `FurtherProofs.PropertyP.Piece.CarriesField.mono`: smaller open parts.
* `FurtherProofs.PropertyP.Piece.CarriesField.union`: disjoint unions of open parts.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece.CarriesField

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y} {s : X → ℍ[ℝ]}
  {s' : Y → ℍ[ℝ]} {U V O : Opens X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
  (hUs : CarriesField (X := X.restrict U hU) (fun x : U => f x) (fun x : U => s x) s')
  (hUf : IsPart (X := X.restrict U hU) fun x : U => f x)
include hUs hUf

/-- A map respects complex structures on a smaller open part. -/
theorem mono (hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V) (h : V ≤ U) :
    CarriesField (X := X.restrict V hV) (fun x : V => f x) (fun x : V => s x) s' := by
  have h1 := isEmbedding_codRestrict (isEmbedding_val V hV) U hU fun x : V => h x.2
  exact hUs.comp (h1.carriesField (s := fun x : V => s x) (s' := fun x : U => s x) fun _ => rfl) hUf
    h1.isPart

/-- A map respects complex structures on the union of two disjoint open parts if it does so on both
of them. -/
theorem union {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V}
    (hVs : CarriesField (X := X.restrict V hV) (fun x : V => f x) (fun x : V => s x) s')
    (hVf : IsPart (X := X.restrict V hV) fun x : V => f x)
    (hO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) (h : (O : Set X) = (U : Set X) ∪ V)
    (hd : Disjoint (U : Set X) V) :
    CarriesField (X := X.restrict O hO) (fun x : O => f x) (fun x : O => s x) s' := by
  have hUO (x : U) : x.1 ∈ O := h.superset (.inl x.2)
  have hVO (x : V) : x.1 ∈ O := h.superset (.inr x.2)
  have h1 : IsSum (L := X.restrict U hU) (R := X.restrict V hV) (X := X.restrict O hO)
      (fun x : U => (⟨x, hUO x⟩ : O)) fun x : V => (⟨x, hVO x⟩ : O) :=
    { left := isEmbedding_codRestrict (isEmbedding_val U hU) O hO hUO
      right := isEmbedding_codRestrict (isEmbedding_val V hV) O hO hVO
      disjoint := disjoint_range_iff.2 fun (x : U) (y : V) hxy =>
        disjoint_left.1 hd x.2 ((congrArg Subtype.val hxy : (x : X) = y) ▸ y.2)
      mem_or := fun z : O => (h.subset z.2).imp (fun hz => ⟨(⟨z, hz⟩ : U), rfl⟩)
        fun hz => ⟨(⟨z, hz⟩ : V), rfl⟩ }
  refine (congrArg (CarriesField (X := X.restrict O hO) · _ s') (funext fun z => ?_)).mp
    (h1.carriesField_elim hUf.contMDiff hVf.contMDiff hUs hVs)
  rcases h1.mem_or z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact h1.elim_left _ _ x
  · exact h1.elim_right _ _ y

end FurtherProofs.PropertyP.Piece.CarriesField

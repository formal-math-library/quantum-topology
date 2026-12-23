/-
The exact Lagrangian ℝ³ in ℂ³.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatChain
import Canon.Lemmas.FurtherProofs.SkeinCount.FourChainMap
import Canon.Lemmas.FurtherProofs.SkeinCount.Liouville
import Canon.Lemmas.FurtherProofs.SkeinCount.UpwardField

/-!
# The exact Lagrangian `ℝ³` in `ℂ³`

The standard form of `ℂ³` is the derivative of a one-form that vanishes on `ℝ³`.

## Main definitions and results

* `SkeinCount.FlatPair.isEmpty_of_isHolomorphic`: curves with boundary on `ℝ³` are empty.
* `SkeinCount.FlatPair.brane`: the third coordinate field and the flat chain as brane data.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount.FlatPair

open SkeinsOnBranes.Flat

/-- The standard structure is compatible with the standard form. -/
theorem form_mulI (v w : Fin 3 → ℂ) : form ![mulI v, mulI w] = form ![v, w] := by
  rw [form_apply, form_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mulI_apply]; ring

instance : ConnectedSpace (thickening univ) := by
  have h : (thickening univ : Set (EuclideanSpace ℝ (Fin 3))) = univ := by
    simp [thickening, Homfly.thickening]
  exact isConnected_iff_connectedSpace.1 (h ▸ isConnected_univ)

/-- The one-form vanishes on `ℝ³`. -/
theorem vanishesOn_range_space : VanishesOn (X := Fin 3 → ℂ) liouville (range space) :=
  vanishesOn_liouville (range_subset_iff.2 fun m => mem_range_self m.1)

/-- Holomorphic curves with boundary on `ℝ³` are empty. -/
theorem isEmpty_of_isHolomorphic {u : BareMap (range space)}
    (h : u.IsHolomorphic fun _ => complexStructure) : IsEmpty u.carrier :=
  SkeinCount.isEmpty_of_isHolomorphic isSmoothForm_liouville extDeriv_liouville
    vanishesOn_range_space isAlmostComplexStructure isTamed (fun _ => form_mulI) (ε := 0)
    (by norm_num) (fun _ x => isWithin_self isTamed 0 x _) h

/-- The thickened plane is all of three-space. -/
theorem isHomeomorph_val :
    IsHomeomorph (Subtype.val : thickening univ → EuclideanSpace ℝ (Fin 3)) :=
  ⟨continuous_subtype_val, (thickening univ).isOpen.isOpenMap_subtype_val,
    Subtype.val_injective, fun x => ⟨⟨x, by simp [thickening, Homfly.thickening]⟩, rfl⟩⟩

/-- The flat brane data on `ℝ³`. -/
def brane {p₀ : OrientedFrameBundle (thickeningOrientation univ)}
    (𝔰 : SpinStructureB (thickeningOrientation univ) p₀) : Brane complexStructure space 𝔰 :=
  .ofChain 𝔰
    { (isFourChain_chainMap.comp contMDiff_subtype_val isHomeomorph_val
        (Orientation.restrictOpens_preserves _ _) (contMDiff_upward _) fun m =>
        DFunLike.congr_fun (mfderiv_opens_subtype_val _ m) field :
        IsFourChain complexStructure space (thickeningOrientation univ) _ chainOrientation chainMap
          (boundaryParam ∘ Sum.map Subtype.val Subtype.val)) with
      carrier := Chain
      orientation := chainOrientation
      toFun := chainMap
      edge := boundaryParam ∘ Sum.map Subtype.val Subtype.val }

end SkeinCount.FlatPair

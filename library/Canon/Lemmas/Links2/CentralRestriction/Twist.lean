import Canon.PrTensor.Bimodule
import Canon.Published2.BimoduleTwist

/-!
# The twist of a bimodule category in the presentable setting

A linear and cocontinuous monoidal functor into a tensor category lets its source act on the
bimodule categories over the target. The result is the twist of the bimodule category structure.

* `PrTensor.BimodCatB.toBimoduleStructure M`: the bimodule category structure of `M`.
* `PrTensor.BimodCatB.twistLeft H hH M`, `PrTensor.BimodCatB.twistRight K hK M`: the twists of `M`.
-/

namespace PrTensor.BimodCatB

open CategoryTheory MonoidalCategory TensorCat.BimoduleCategory Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C' C D' D : TensCat k}

/-- The bimodule category structure of a bimodule category in the presentable setting. -/
def toBimoduleStructure (M : BimodCatB C D) :
    TensorCat.BimoduleStructure C.carrier D.carrier M.carrier where
  middle := middleAssocIso
  middle_hom_naturality := middleAssocIso_hom_naturality
  pentagon_left := pentagon_left
  pentagon_right := pentagon_right

private theorem unit_triangle_left (H : C'.carrier ⥤ C.carrier) [H.Monoidal] (M : BimodCatB C D)
    (m : M.carrier) (d : D.carrier) :
    (middleAssocIso (H.obj (𝟙_ C'.carrier)) m d).hom ≫ η H ⊵ₗ (m ⊙ᵣ d) ≫ (λₗ (m ⊙ᵣ d)).hom =
      (η H ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ d := by
  have h := middleAssocIso_hom_naturality (η H) (𝟙 m) (𝟙 d)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at h
  rw [MonoidalRightAction.comp_actionHomLeft, ← triangle_left, reassoc_of% h]

private theorem unit_triangle_right (K : D'.carrier ⥤ D.carrier) [K.Monoidal] (M : BimodCatB C D)
    (c : C.carrier) (m : M.carrier) :
    (middleAssocIso c m (K.obj (𝟙_ D'.carrier))).hom ≫ c ⊴ₗ (m ⊴ᵣ η K ≫ (ρᵣ m).hom) =
      (c ⊙ₗ m) ⊴ᵣ η K ≫ (ρᵣ (c ⊙ₗ m)).hom := by
  have h := middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) (η K)
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id] at h
  rw [MonoidalLeftAction.actionHomRight_comp, ← triangle_right, reassoc_of% h]

/-- The twist of a `C`–`D`-bimodule category `M` in the presentable setting by a linear and
cocontinuous monoidal functor `H : C' ⥤ C`: the `C'`–`D`-bimodule category on `M` whose structure is
the twist of that of `M` by `H` on the left, so that `c` sends `m` to `H c ⊙ₗ m`. -/
def twistLeft (H : C'.carrier ⥤ C.carrier) [H.Monoidal] (hH : IsCocontinuousLinear k H)
    (M : BimodCatB C D) : BimodCatB C' D :=
  letI B := Published2.BimoduleTwist.twistLeft H M.toBimoduleStructure
  letI := B.leftAction
  letI := B.rightAction
  { carrier := M.carrier
    bimodule :=
      { middleAssocIso := B.middle
        middleAssocIso_hom_naturality := B.middle_hom_naturality
        pentagon_left := B.pentagon_left
        pentagon_right := B.pentagon_right
        triangle_left := unit_triangle_left H M
        triangle_right c m := M.bimodule.triangle_right (H.obj c) m }
    isLocallyPresentable := M.isLocallyPresentable
    leftAction_bilinear :=
      ⟨fun c => M.leftAction_bilinear.1 (H.obj c),
        fun m => IsCocontinuousLinear.comp k hH (M.leftAction_bilinear.2 m)⟩
    rightAction_bilinear := M.rightAction_bilinear }

/-- The twist of a `C`–`D`-bimodule category `M` in the presentable setting by a linear and
cocontinuous monoidal functor `K : D' ⥤ D`: the `C`–`D'`-bimodule category on `M` whose structure is
the twist of that of `M` by `K` on the right, so that `d` sends `m` to `m ⊙ᵣ K d`. -/
def twistRight (K : D'.carrier ⥤ D.carrier) [K.Monoidal] (hK : IsCocontinuousLinear k K)
    (M : BimodCatB C D) : BimodCatB C D' :=
  letI B := Published2.BimoduleTwist.twistRight K M.toBimoduleStructure
  letI := B.leftAction
  letI := B.rightAction
  { carrier := M.carrier
    bimodule :=
      { middleAssocIso := B.middle
        middleAssocIso_hom_naturality := B.middle_hom_naturality
        pentagon_left := B.pentagon_left
        pentagon_right := B.pentagon_right
        triangle_left m d := M.bimodule.triangle_left m (K.obj d)
        triangle_right := unit_triangle_right K M }
    isLocallyPresentable := M.isLocallyPresentable
    leftAction_bilinear := M.leftAction_bilinear
    rightAction_bilinear :=
      ⟨fun d => M.rightAction_bilinear.1 (K.obj d),
        fun m => IsCocontinuousLinear.comp k hK (M.rightAction_bilinear.2 m)⟩ }

end PrTensor.BimodCatB

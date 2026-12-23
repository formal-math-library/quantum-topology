import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.ConservativeReflection
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Transfer of preservation of small colimits

Preservation of small colimits passes to inverses of equivalences, and maps all whose values are
initial preserve small colimits, when the target has them.

## Main results

* `InfinityCat.preservesSmallColimits_of_forall_isHomInitial`
* `InfinityCat.preservesSmallColimits_of_inverse`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- A map all whose values are initial preserves small colimits. -/
theorem preservesSmallColimits_of_forall_isHomInitial
    (hY : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Y) {z : Y _⦋0⦌}
    (hz : IsHomInitial Y z) {f : X ⟶ Y} (hf : ∀ x, IsHomInitial Y (f.app _ x)) :
    SSet.PreservesSmallColimits.{w} f := by
  obtain ⟨W, W₀, W₁⟩ := exists_transformation_of_isHomInitial (SSet.const z) f fun x => by
    rw [SSet.const_app_vertex]; exact hz
  refine preservesSmallColimits_of_areNaturallyEquivalent hY
    (preservesSmallColimits_const_of_isHomInitial hz) ⟨W, W₀, W₁, fun k => ?_⟩
  refine isInvertibleEdge_of_edge_eq (f := MapEdge.component W W₀ W₁ k) rfl ?_
  exact (isStronglyInitial_of_isHomInitial
    ((congrArg (IsHomInitial Y) (SSet.const_app_vertex z k)).mpr hz)).isInvertibleEdge
    (isStronglyInitial_of_isHomInitial (hf k)) _

/-- An inverse of an equivalence that preserves small colimits preserves them. -/
theorem preservesSmallColimits_of_inverse
    (hX : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K X) {F : X ⟶ Y}
    {G : Y ⟶ X} (hF : SSet.PreservesSmallColimits.{w} F)
    (h₁ : AreNaturallyEquivalent (𝟙 X) (F ≫ G)) (h₂ : AreNaturallyEquivalent (G ≫ F) (𝟙 Y)) :
    SSet.PreservesSmallColimits.{w} G := by
  have hE : IsEquivalence F := ⟨inferInstance, inferInstance, G, h₁, h₂⟩
  rw [preservesSmallColimits_iff] at hF ⊢
  intro K hK c y hc
  obtain ⟨d, a, hd₀, hd⟩ := hX K hK (ι₀ ≫ c ≫ G)
  have hb : ι₁ ≫ c ≫ G = SSet.const (G.app _ y) := by
    rw [← Category.assoc, hc.1, const_comp]
  refine hd.of_comp_of_reflects (fun e he => hE.isInvertibleEdge_of_map e he)
    (hF K hK d a hd) hd₀.symm hb ?_
  obtain ⟨W, W₀, W₁, hW⟩ := h₂.symm
  have hcG : (c ≫ G) ≫ F = c ≫ ι₁ ≫ W := by rw [W₁, Category.assoc]
  rw [hcG]
  have ey : F.app _ (G.app _ y) = (ι₁ ≫ W).app _ y := by rw [W₁]; rfl
  rw [ey]
  exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
    (by rw [W₀, Category.comp_id]; exact hc) (hF K hK d a hd)
    (by rw [W₁, ← Category.assoc ι₀ d F, hd₀]; simp)

end InfinityCat

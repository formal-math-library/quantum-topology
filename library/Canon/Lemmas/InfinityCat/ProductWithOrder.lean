import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.MarkedFinSet
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ProductWithOrder.Edges

/-!
# Products of the nerve of a preorder with a base

For a preorder `P` and a simplicial set `B`, every fibre of the projection `nerve P ⊗ B ⟶ B` is the
nerve of `P`.  Forgetting the marked points of finite sets does not see their indices.

## Main results

* `InfinityCat.ProductWithOrder.fibreSndIso`: the fibres.
* `InfinityCat.NMarked.relabel_comp_collapse`: renaming marked points and forgetting them.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Renaming the marked points and then forgetting them is forgetting them. -/
theorem NMarked.relabel_comp_collapse {ι κ : Type} (φ : ι → Option κ) :
    NMarked.relabel.{u} φ ≫ NMarked.collapse = NMarked.collapse := by
  refine congrArg nerveMap (?_ : MarkedFin.relabel.{u} φ ⋙ MarkedFin.collapse = MarkedFin.collapse)
  refine CategoryTheory.Functor.ext (fun x => rfl) fun x y f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  funext i
  change ((f i).relabel φ).elem? = (f i).elem?
  rcases f i with _ | a | j
  · rfl
  · change MarkedPos.elem? ((φ a).map Sum.inl) = none
    cases φ a <;> rfl
  · rfl

namespace ProductWithOrder

variable {P : Type u} [Preorder P] {B : SSet.{u}}

/-- The fibre of the projection over a vertex is the nerve of the preorder. -/
noncomputable def fibreSndIso (b : B _⦋0⦌) :
    (fibre (snd (nerve P) B) b : SSet.{u}) ≅ nerve P where
  hom := (fibre (snd (nerve P) B) b).ι ≫ fst _ _
  inv := Subcomplex.lift (lift (𝟙 _) (const b)) (range_le_fibre _ b _ (lift_snd _ _))
  hom_inv_id := by
    rw [← cancel_mono (fibre (snd (nerve P) B) b).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, comp_const]
      exact (fibre_ι_comp _ b).symm
  inv_hom_id := by rw [Subcomplex.lift_ι_assoc, lift_fst]

end ProductWithOrder

/-- Preservation of colimits in each variable passes along isomorphisms of the three
simplicial sets. -/
theorem PreservesColimitsInEachVariable.conj {X Y Z X' Y' Z' : SSet.{u}} {G : X ⊗ Y ⟶ Z}
    (h : PreservesColimitsInEachVariable.{w} G) (a : X' ≅ X) (b : Y' ≅ Y) (c : Z ≅ Z') :
    PreservesColimitsInEachVariable.{w} ((a.hom ⊗ₘ b.hom) ≫ G ≫ c.hom) := by
  constructor
  · intro y K hK p k hk
    have h₁ := MapsToColimit.comp (mapsToColimit_of_isIso a.hom hk) fun k' hk' =>
      MapsToColimit.comp (h.1 (b.hom.app _ y) K hK _ k' hk') fun _ hk'' =>
        mapsToColimit_of_isIso c.hom hk''
    have e : lift (𝟙 X') (const y) ≫ (a.hom ⊗ₘ b.hom) =
        a.hom ≫ lift (𝟙 X) (const (b.hom.app _ y)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% e]
    simpa only [Category.assoc] using h₁
  · intro x K hK p k hk
    have h₁ := MapsToColimit.comp (mapsToColimit_of_isIso b.hom hk) fun k' hk' =>
      MapsToColimit.comp (h.2 (a.hom.app _ x) K hK _ k' hk') fun _ hk'' =>
        mapsToColimit_of_isIso c.hom hk''
    have e : lift (const x) (𝟙 Y') ≫ (a.hom ⊗ₘ b.hom) =
        b.hom ≫ lift (const (a.hom.app _ x)) (𝟙 Y) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% e]
    simpa only [Category.assoc] using h₁

end InfinityCat

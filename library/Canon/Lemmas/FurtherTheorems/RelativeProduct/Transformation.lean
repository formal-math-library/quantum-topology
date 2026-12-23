import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal transformations to a composed functor

* `FurtherTheorems.RelativeProduct.exists_isMonoidal_comp`: a monoidal transformation `t ⟶ G ⋙ U`,
  carried along functors of both sides.
* `FurtherTheorems.RelativeProduct.exists_isMonoidal_tensor`: the tensor product of two monoidal
  transformations, when `U` is lax braided.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

namespace FurtherTheorems.RelativeProduct

/-- A monoidal transformation `t ⟶ G ⋙ U`, followed by lax monoidal functors on both sides. -/
theorem exists_isMonoidal_comp {D W W' P P' : Type*} [Category* D] [MonoidalCategory D]
    [Category* W] [MonoidalCategory W] [Category* W'] [MonoidalCategory W'] [Category* P]
    [MonoidalCategory P] [Category* P'] [MonoidalCategory P'] {G : D ⥤ W} [G.LaxMonoidal]
    {U : W ⥤ P} [U.LaxMonoidal] {t : D ⥤ P} [t.LaxMonoidal] (u : t ⟶ G ⋙ U) [NatTrans.IsMonoidal u]
    (K : W ⥤ W') [K.LaxMonoidal] (U' : W' ⥤ P') [U'.LaxMonoidal]
    (V : P ⥤ P') [V.LaxMonoidal] (w : U ⋙ V ⟶ K ⋙ U') [NatTrans.IsMonoidal w]
    {t' : D ⥤ P'} [t'.LaxMonoidal] (g : t' ⟶ t ⋙ V) [NatTrans.IsMonoidal g] :
    ∃ u' : t' ⟶ (G ⋙ K) ⋙ U', NatTrans.IsMonoidal u' ∧
      ∀ d, u'.app d = g.app d ≫ V.map (u.app d) ≫ w.app (G.obj d) := by
  refine ⟨g ≫ Functor.whiskerRight u V ≫ (Functor.associator G U V).hom ≫
    Functor.whiskerLeft G w ≫ (Functor.associator G K U').inv, inferInstance, fun d => ?_⟩
  simp

/-- The tensor product of monoidal transformations to a lax braided functor. -/
theorem exists_isMonoidal_tensor {D D' W P : Type*} [Category* D] [MonoidalCategory D]
    [Category* D'] [MonoidalCategory D'] [Category* W] [MonoidalCategory W] [BraidedCategory W]
    [Category* P] [MonoidalCategory P] [BraidedCategory P] (U : W ⥤ P) [U.LaxBraided]
    {t : D ⥤ P} [t.LaxMonoidal] {t' : D' ⥤ P} [t'.LaxMonoidal] {G : D ⥤ W} [G.LaxMonoidal]
    {G' : D' ⥤ W} [G'.LaxMonoidal] (u : t ⟶ G ⋙ U) [NatTrans.IsMonoidal u] (u' : t' ⟶ G' ⋙ U)
    [NatTrans.IsMonoidal u'] :
    ∃ w : t.prod t' ⋙ tensor P ⟶ (G.prod G' ⋙ tensor W) ⋙ U, NatTrans.IsMonoidal w ∧
      ∀ d d', w.app (d, d') = (u.app d ⊗ₘ u'.app d') ≫ μ U (G.obj d) (G'.obj d') := by
  let w : t.prod t' ⋙ tensor P ⟶ (G.prod G' ⋙ tensor W) ⋙ U :=
    { app := fun p => (u.app p.1 ⊗ₘ u'.app p.2) ≫ μ U (G.obj p.1) (G'.obj p.2)
      naturality := fun p q f => by
        change (t.map f.1 ⊗ₘ t'.map f.2) ≫ (u.app q.1 ⊗ₘ u'.app q.2) ≫ μ U _ _ =
          ((u.app p.1 ⊗ₘ u'.app p.2) ≫ μ U _ _) ≫ U.map (G.map f.1 ⊗ₘ G'.map f.2)
        rw [tensorHom_comp_tensorHom_assoc, u.naturality, u'.naturality, Category.assoc,
          ← μ_natural, tensorHom_comp_tensorHom_assoc]
        rfl }
  refine ⟨w, ⟨?_, fun p q => ?_⟩, fun _ _ => rfl⟩
  · have h1 : ε t ≫ u.app (𝟙_ D) = ε U ≫ U.map (ε G) := NatTrans.IsMonoidal.unit
    have h2 : ε t' ≫ u'.app (𝟙_ D') = ε U ≫ U.map (ε G') := NatTrans.IsMonoidal.unit
    change ((λ_ (𝟙_ P)).inv ≫ (ε t ⊗ₘ ε t')) ≫ (u.app (𝟙_ D) ⊗ₘ u'.app (𝟙_ D')) ≫ μ U _ _ =
      ε U ≫ U.map ((λ_ (𝟙_ W)).inv ≫ (ε G ⊗ₘ ε G'))
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h1, h2, ← tensorHom_comp_tensorHom_assoc,
      μ_natural, U.map_comp, ← left_unitality_inv_assoc, tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc]
  · have h1 : μ t p.1 q.1 ≫ u.app (p.1 ⊗ q.1) =
      (u.app p.1 ⊗ₘ u.app q.1) ≫ μ U _ _ ≫ U.map (μ G p.1 q.1) := NatTrans.IsMonoidal.tensor _ _
    have h2 : μ t' p.2 q.2 ≫ u'.app (p.2 ⊗ q.2) =
      (u'.app p.2 ⊗ₘ u'.app q.2) ≫ μ U _ _ ≫ U.map (μ G' p.2 q.2) :=
      NatTrans.IsMonoidal.tensor _ _
    change (tensorμ (t.obj p.1) (t'.obj p.2) (t.obj q.1) (t'.obj q.2) ≫
        (μ t p.1 q.1 ⊗ₘ μ t' p.2 q.2)) ≫ (u.app (p.1 ⊗ q.1) ⊗ₘ u'.app (p.2 ⊗ q.2)) ≫ μ U _ _ =
      (((u.app p.1 ⊗ₘ u'.app p.2) ≫ μ U _ _) ⊗ₘ ((u.app q.1 ⊗ₘ u'.app q.2) ≫ μ U _ _)) ≫
        μ U _ _ ≫ U.map (tensorμ (G.obj p.1) (G'.obj p.2) (G.obj q.1) (G'.obj q.2) ≫
          (μ G p.1 q.1 ⊗ₘ μ G' p.2 q.2))
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h1, h2, ← tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom_assoc, μ_natural, ← tensorμ_natural_assoc]
    refine (congrArg (_ ≫ ·) (tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc U _ _ _ _ _)).trans ?_
    rw [← tensorHom_comp_tensorHom_assoc, U.map_comp]

end FurtherTheorems.RelativeProduct

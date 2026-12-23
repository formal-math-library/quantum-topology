import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.Translations.LoopsChain

/-!
# Moves in a chain glued by loops

The unit sections of the trivial bundles of a chain glued by loops differ on the disc punctured at
the point by the quotient of their loops.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.isMove_loopsChain`: the moves of the unit sections.
* `LanglandsTheory.Translations.lift_one_comp_loopMap`: their restrictions.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation
open LanglandsTheory.ChainMoves

open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]
  {ρ : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ)]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x}

/-- The unit section of a bundle of the chain. -/
abbrev unitSectionAt (n : ChainNode ρ) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶
      (SchemeTorsor.trivial G
        (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)))).tot :=
  lift (𝟙 _) 1

/-- A section of a trivial bundle moved by a point. -/
theorem lift_lift_act {Y : Over (Spec (CommRingCat.of k))} (d a : Y ⟶ G) :
    lift (lift (𝟙 Y) d) a ≫ (SchemeTorsor.trivial G Y).act = lift (𝟙 Y) (d * a) := by
  change lift (lift (𝟙 Y) d) a ≫
    lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

variable (g) in
/-- The unit section of the bundle at `n`, read on the disc of a node to which it restricts. -/
theorem eq_sectionAt_loopsChain {n N : ChainNode ρ} (hn : n ≤ N)
    (hs : (unitSectionAt (G := G) (x := x) n) ≫ ((loopsChain hρ x g).torsor n).proj = 𝟙 _) :
    lift (𝟙 _) (transition g n N)⁻¹ =
      sectionAt (C := loopsChain hρ x g) hn (unitSectionAt n) hs := by
  refine eq_sectionAt (C := loopsChain hρ x g) hn _ hs (lift_fst _ _) ?_
  refine lift_comp_loopMap g hn (d := 1) ?_
  rw [mul_inv_cancel, MonObj.comp_one]

/-- **The move between unit sections** is the quotient of the loops. -/
theorem isMove_loopsChain {n m N : ChainNode ρ} (hn : n ≤ N) (hm : m ≤ N)
    (hs : (unitSectionAt (G := G) (x := x) n) ≫ ((loopsChain hρ x g).torsor n).proj = 𝟙 _)
    (ht : (unitSectionAt (G := G) (x := x) m) ≫ ((loopsChain hρ x g).torsor m).proj = 𝟙 _) :
    IsMove (C := loopsChain hρ x g) hn hm hs ht
      ((frameAt g n.inputs N)⁻¹ * frameAt g m.inputs N) := by
  have hb : (transition g n N)⁻¹ * ((frameAt g n.inputs N)⁻¹ * frameAt g m.inputs N) =
      (transition g m N)⁻¹ := by
    rw [transition, transition]
    group
  exact ((congrArg (fun z => lift z ((frameAt g n.inputs N)⁻¹ * frameAt g m.inputs N) ≫
      ((loopsChain hρ x g).torsor N).act) (eq_sectionAt_loopsChain g hn hs).symm).trans
    ((lift_lift_act _ _).trans (congrArg (lift (𝟙 _)) hb))).trans
      (eq_sectionAt_loopsChain g hm ht)

/-- Unit sections go to unit sections along translations by the unit. -/
theorem unit_comp_translate {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {a : Y' ⟶ G}
    (ha : a = 1) {s' : Y' ⟶ (SchemeTorsor.trivial G Y').tot} (hs' : s' = lift (𝟙 Y') 1)
    {s : Y ⟶ (SchemeTorsor.trivial G Y).tot} (hs : s = lift (𝟙 Y) 1) :
    s' ≫ (SatakeTheory.translateMap f a).hom = f ≫ s := by
  subst hs hs'
  exact lift_comp_translate (by rw [ha, mul_one, MonObj.comp_one])

/-- Restriction between nodes with the same steps keeps the unit section. -/
theorem lift_one_comp_loopMap {n n' : ChainNode ρ} (h : n ≤ n') (e : n.inputs = n'.inputs) :
    unitSectionAt n' ≫ (loopMap g h).hom =
      functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ unitSectionAt n := by
  have ht : transition g n n' = 1 := by rw [transition, e, inv_mul_cancel]
  unfold loopMap
  with_reducible exact
    unit_comp_translate ht (s' := unitSectionAt n') (s := unitSectionAt n) rfl rfl

end LanglandsTheory.Translations

end

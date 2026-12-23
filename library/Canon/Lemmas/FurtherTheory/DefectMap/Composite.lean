import Canon.DefectTQFT.Bord.DefectMap
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Composites of morphisms of defect data

* `FurtherTheory.DefectMap.compIso`: the composite of the functors of two morphisms of defect data
  is the functor of their composite, by a monoidal isomorphism.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory

/-- Two changes of labels one after the other. -/
theorem mapLabel_mapLabel {n c : ℕ} {L L' L'' : Fin (n + 1) → Type u} (f : ∀ i, L i → L' i)
    (g : ∀ i, L' i → L'' i) (S : StratifiedComplex L c) :
    (S.mapLabel f).mapLabel g = S.mapLabel fun i x => g i (f i x) :=
  StratifiedComplex.ext (funext fun s => by
    simp [StratifiedComplex.mapLabel, Option.map_map, Function.comp_def]) rfl

namespace DefectMap

variable {n : ℕ} {D D₁ D₂ : DefectData.{u} n} (f : DefectMap D D₁) (g : DefectMap D₁ D₂)
  (h : DefectMap D D₂) (e : ∀ i x, g.label i (f.label i x) = h.label i x)
include e

/-- The complexes with labels changed in two steps and in one. -/
theorem mapLabel_comp {c : ℕ} (K : StratifiedComplex D.Label c) :
    K.mapLabel h.label = (K.mapLabel f.label).mapLabel g.label :=
  ((mapLabel_mapLabel _ _ K).trans
    (congrArg (fun f => K.mapLabel f) (funext fun i => funext (e i)))).symm

/-- The composite of the functors of two morphisms of defect data. -/
def compIso : f.functor ⋙ g.functor ≅ h.functor :=
  NatIso.ofComponents (fun X => objIso (mapLabel_comp f g h e X.complex)) fun {X Y} φ => by
    obtain ⟨M, rfl⟩ := DefectBordism.exists_toHom_eq φ
    exact toHom_comp_objIso (g.bordism (f.bordism M)) (h.bordism M) _ _
      (mapLabel_comp f g h e M.complex).symm rfl rfl

theorem compIso_hom_app (X : DefectObj D) :
    (compIso f g h e).hom.app X = (objIso (mapLabel_comp f g h e X.complex)).hom :=
  rfl

omit e in
/-- Three renamings one after the other and two. -/
theorem renameHom_comp_comp_eq_comp {A B C E B' : DefectObj D} {a b c a' b' : ℕ → ℕ}
    {ha : Set.InjOn a A.complex.vertices} {hB : B.complex = A.complex.map a}
    {hb : Set.InjOn b B.complex.vertices} {hC : C.complex = B.complex.map b}
    {hc : Set.InjOn c C.complex.vertices} {hE : E.complex = C.complex.map c}
    {ha' : Set.InjOn a' A.complex.vertices} {hB' : B'.complex = A.complex.map a'}
    {hb' : Set.InjOn b' B'.complex.vertices} {hE' : E.complex = B'.complex.map b'}
    (e : ∀ v, c (b (a v)) = b' (a' v)) :
    (DefectObj.renameHom a ha hB ≫ DefectObj.renameHom b hb hC) ≫ DefectObj.renameHom c hc hE =
      DefectObj.renameHom a' ha' hB' ≫ DefectObj.renameHom b' hb' hE' := by
  rw [DefectObj.renameHom_comp, DefectObj.renameHom_comp, DefectObj.renameHom_comp]
  exact DefectObj.renameHom_congr fun v _ => e v

/-- The isomorphism is monoidal. -/
instance isMonoidal_compIso : NatTrans.IsMonoidal (compIso f g h e).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε]
    show (DefectObj.renameHom id _ _ ≫ g.functor.map (DefectObj.renameHom id _ _)) ≫
      DefectObj.renameHom id _ _ = DefectObj.renameHom id _ _
    rw [map_renameHom]
    exact (Category.assoc _ _ _).trans (renameHom_eq_comp_comp fun _ => rfl).symm
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ]
    show (DefectObj.renameHom id _ _ ≫ g.functor.map (DefectObj.renameHom id _ _)) ≫
      DefectObj.renameHom id _ _ =
        DefectObj.tensorMor (DefectObj.renameHom id _ _) (DefectObj.renameHom id _ _) ≫
          DefectObj.renameHom id _ _
    rw [map_renameHom, DefectObj.tensorMor_renameHom]
    exact renameHom_comp_comp_eq_comp fun v => by simp [pairMap_id]

end DefectMap

end FurtherTheory

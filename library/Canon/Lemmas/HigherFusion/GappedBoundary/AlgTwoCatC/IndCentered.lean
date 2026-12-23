/-
Ind-completion of centered bimodule categories in finitely cocomplete categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndBimodule
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCentral
import Canon.PrTensor.Centered

/-!
# Ind-completion of centered bimodule categories

* `HigherFusion.CenteredBimodC.ind`: the ind-completion of a centered bimodule category in finitely
  cocomplete categories is one in the presentable setting.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

open scoped MonoidalLeftAction MonoidalRightAction

namespace HigherFusion.CenteredBimodC

variable {k : Type u} [Field k] {A B : BrTensorCatC k} {C D : CentralAlgC A B}
  (M : CenteredBimodC C D)

theorem centering_naturality' {p p' : A.carrier × B.bop.carrier} {m m' : M.carrier} (f : p ⟶ p')
    (g : m ⟶ m') :
    ((C.functor.map f).f ⊵ₗ m ≫ (C.functor.obj p').1 ⊴ₗ g) ≫ (M.centering p' m').hom =
      (M.centering p m).hom ≫ g ⊵ᵣ (D.functor.obj p).1 ≫ m' ⊴ᵣ (D.functor.map f).f := by
  rw [← MonoidalLeftAction.actionHom_def, ← MonoidalRightAction.actionHom_def,
    M.centering_naturality]

theorem centering_inv_naturality {p p' : A.carrier × B.bop.carrier} {m m' : M.carrier} (f : p ⟶ p')
    (g : m ⟶ m') :
    (g ⊵ᵣ (D.functor.obj p).1 ≫ m' ⊴ᵣ (D.functor.map f).f) ≫ (M.centering p' m').inv =
      (M.centering p m).inv ≫ (C.functor.map f).f ⊵ₗ m ≫ (C.functor.obj p').1 ⊴ₗ g := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, centering_naturality']

attribute [local instance] IndDiagram.leftAction IndDiagram.rightAction bimoduleCategory

/-- The centered structure of the ind-completion, index by index. -/
noncomputable def indCentering (X : IndDiagram A.carrier) (Y : IndDiagram B.bop.carrier)
    (Z : IndDiagram M.carrier) :
    mapObj₂ (centralCurry C.functor) X Y ⊙ₗ Z ≅ Z ⊙ᵣ mapObj₂ (centralCurry D.functor) X Y where
  hom := level (fun i => (i.2, i.1))
    (fun i => (M.centering (X.F.obj i.1.1, Y.F.obj i.1.2) (Z.F.obj i.2)).hom)
    fun u => ⟨(u.2, u.1), by
      have h := M.centering_naturality' (Prod.mkHom (X.F.map u.1.1) (Y.F.map u.1.2)) (Z.F.map u.2)
      rw [← uncurry_centralCurry_map, ← uncurry_centralCurry_map] at h
      exact h⟩
  inv := level (fun i => (i.2, i.1))
    (fun i => (M.centering (X.F.obj i.2.1, Y.F.obj i.2.2) (Z.F.obj i.1)).inv)
    fun u => ⟨(u.2, u.1), by
      have h := M.centering_inv_naturality (Prod.mkHom (X.F.map u.2.1) (Y.F.map u.2.2))
        (Z.F.map u.1)
      rw [← uncurry_centralCurry_map, ← uncurry_centralCurry_map] at h
      exact h⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _)

theorem rep_indCentering (X : IndDiagram A.carrier) (Y : IndDiagram B.bop.carrier)
    (Z : IndDiagram M.carrier) (i : X.J) (j : Y.J) (l : Z.J) :
    Rep (X := mapObj₂ (centralCurry C.functor) X Y ⊙ₗ Z)
      (Y := Z ⊙ᵣ mapObj₂ (centralCurry D.functor) X Y) (j := ((i, j), l)) (k := (l, (i, j)))
      (M.indCentering X Y Z).hom (M.centering (X.F.obj i, Y.F.obj j) (Z.F.obj l)).hom :=
  rfl

/-- The ind-completion of a centered bimodule category. -/
noncomputable def ind : CenteredBimod C.ind D.ind where
  toBimodCatB := M.toBimodCatC.ind
  centering p m := M.indCentering p.1 p.2 m
  centering_naturality {p p' : IndDiagram A.carrier × IndDiagram B.bop.carrier}
      {m m' : IndDiagram M.carrier} (s : p ⟶ p') (t : m ⟶ m') := hom_ext fun i => by
    obtain ⟨i₁, f₁, h₁⟩ := exists_rep s.1 i.1.1
    obtain ⟨i₂, f₂, h₂⟩ := exists_rep s.2 i.1.2
    obtain ⟨l, g, hg⟩ := exists_rep t i.2
    exact ((rep_leftActionHom (rep_uncurry_centralCurry_map C.functor h₁ h₂) hg).comp
      (M.rep_indCentering p'.1 p'.2 m' i₁ i₂ l)).eq
        ((M.rep_indCentering p.1 p.2 m i.1.1 i.1.2 i.2).comp (rep_rightActionHom hg
          (rep_uncurry_centralCurry_map D.functor h₁ h₂)))
        (M.centering_naturality (Prod.mkHom f₁ f₂) g)
  centering_left p c m := hom_ext fun i => congrArg Point.mk (M.centering_left _ _ _)
  centering_right p m d := hom_ext fun i => congrArg Point.mk (M.centering_right _ _ _)
  centering_tensor (p q : IndDiagram A.carrier × IndDiagram B.bop.carrier)
      (m : IndDiagram M.carrier) := hom_ext fun i => congrArg Point.mk (M.centering_tensor
    (p.1.F.obj i.1.1.1, p.2.F.obj i.1.2.1) (q.1.F.obj i.1.1.2, q.2.F.obj i.1.2.2) (m.F.obj i.2))

theorem ind_regular (C : CentralAlgC A B) :
    (CenteredBimodC.regular C).ind = CenteredBimod.regular C.ind :=
  rfl

end HigherFusion.CenteredBimodC

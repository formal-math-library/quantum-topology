/-
Monads on pointed objects of a family of pseudofunctors.
-/
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Pointed
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Images

/-!
# Monads on pointed objects

The naturality squares of a transformation out of the underlying objects at a monad form a square
of monads, and at a 1-morphism it acts on they are linear.  Compatibility of a 2-morphism can be
tested after whiskering with 1-morphisms that are jointly faithful.

* `HigherFusion.Reduction.Pointed.isMonadSquare_naturality`,
  `HigherFusion.Reduction.Pointed.linear_naturality`: the squares.
* `HigherFusion.Reduction.Pointed.isCompat_of_whiskerLeft`: the test.
-/

universe t w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.Pointed

variable {M : Type u} [Bicategory.{w, v} M] {K : Type t} {T : K → M ⥤ᵖ M} {G : M ⥤ᵖ M}
  (τ : forget T ⟶ (forget T).comp G)

/-- The naturality squares at two composable 1-morphisms against the one of a third. -/
theorem legsComm_naturality {X Y Z : Pointed T} {f : X ⟶ Y} {f' : Y ⟶ Z} {h : X ⟶ Z}
    (θ : f ≫ f' ⟶ h) :
    LegsComm (sqVPaste (τ.naturality f) (τ.naturality f')) (τ.naturality h) θ.1
      ((G.mapComp f.hom f'.hom).inv ≫ G.map₂ θ.1) := by
  have hθ := (LegsComm.inv _ _ (τ.legsComm_mapComp f f')).comp (τ.naturality_naturality θ)
  have e₁ : ((forget T).mapComp f f').inv ≫ (forget T).map₂ θ = θ.1 := Category.id_comp _
  have e₂ : (((forget T).comp G).mapComp f f').inv ≫ ((forget T).comp G).map₂ θ =
      (G.mapComp f.hom f'.hom).inv ≫ G.map₂ θ.1 := by
    change ((G.mapComp f.hom f'.hom).inv ≫ G.map₂ (𝟙 _)) ≫ G.map₂ θ.1 = _
    simp
  rw [e₁, e₂] at hθ
  exact hθ

/-- The naturality square at a monad is a square of monads. -/
theorem isMonadSquare_naturality {X : Pointed T} (P : X ⟶ X) [MonObj P] :
    IsMonadSquare (monadMul P).1 (monadUnit P).1 (mapMul G (monadMul P).1)
      ((G.mapId X.obj).inv ≫ G.map₂ (monadUnit P).1) (τ.naturality P) where
  one := by
    have h := (LegsComm.inv _ _ (τ.legsComm_mapId X)).comp
      (τ.naturality_naturality (monadUnit P))
    have e₁ : ((forget T).mapId X).inv ≫ (forget T).map₂ (monadUnit P) = (monadUnit P).1 :=
      Category.id_comp _
    have e₂ : (((forget T).comp G).mapId X).inv ≫ ((forget T).comp G).map₂ (monadUnit P) =
        (G.mapId X.obj).inv ≫ G.map₂ (monadUnit P).1 := by
      change ((G.mapId X.obj).inv ≫ G.map₂ (𝟙 _)) ≫ G.map₂ (monadUnit P).1 = _
      simp
    have e₃ : (idNat (τ.app X)).symm = λ_ (τ.app X) ≪≫ (ρ_ (τ.app X)).symm := by
      simp [idNat]
    rw [e₁, e₂, ← e₃] at h
    exact h
  mul := legsComm_naturality τ (monadMul P)

/-- The naturality square at a 1-morphism with an action is linear. -/
theorem linear_naturality {X Y : Pointed T} {P : X ⟶ X} {L : X ⟶ Y}
    {μ : P.hom ≫ P.hom ⟶ P.hom} {η : 𝟙 X.obj ⟶ P.hom} (S : Codescent μ η L.hom)
    (θ : P ≫ L ⟶ L) (hθ : θ.1 = S.act) :
    IsLinearSquare S.act (S.map G).act (τ.naturality P) (τ.naturality L) := by
  rw [Codescent.map_act, ← hθ]
  exact legsComm_naturality τ θ

/-- Compatibility is tested after whiskering with jointly faithful 1-morphisms. -/
theorem isCompat_of_whiskerLeft {Y Z : Pointed T} {ι : Type*} {X : ι → Pointed T}
    (f : ∀ j, X j ⟶ Y) (hf : ∀ {d : M} {x y : Y.obj ⟶ d} {σ σ' : x ⟶ y},
      (∀ j, (f j).hom ◁ σ = (f j).hom ◁ σ') → σ = σ')
    {g g' : Y ⟶ Z} {γ : g.hom ⟶ g'.hom}
    (h : ∀ j, IsCompat (f j ≫ g) (f j ≫ g') ((f j).hom ◁ γ)) : IsCompat g g' γ := fun i ↦ by
  refine hf fun j ↦ ?_
  have e : (f j).hom ◁ γ ▷ Z.pt i ≫ (f j).hom ◁ (g'.sq i).hom ≫
        (α_ _ _ _).inv ≫ ((f j).sq i).hom ▷ (T i).map g'.hom =
      (f j).hom ◁ (g.sq i).hom ≫ (f j).hom ◁ Y.pt i ◁ (T i).map₂ γ ≫
        (α_ _ _ _).inv ≫ ((f j).sq i).hom ▷ (T i).map g'.hom := by
    have hj : ((f j).hom ◁ γ) ▷ Z.pt i ≫ (compSq (f j) g' i).hom =
        (compSq (f j) g i).hom ≫ (X j).pt i ◁ (T i).map₂ ((f j).hom ◁ γ) := h j i
    simp only [compSq, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, (T i).map₂_whisker_left] at hj
    rw [← cancel_epi (α_ (f j).hom g.hom (Z.pt i)).hom,
      ← cancel_mono (α_ ((X j).pt i) ((T i).map (f j).hom) ((T i).map g'.hom)).hom,
      ← cancel_mono ((X j).pt i ◁ ((T i).mapComp (f j).hom g'.hom).inv)]
    have ex : (f j).hom ◁ Y.pt i ◁ (T i).map₂ γ ≫ (α_ _ _ _).inv ≫
        ((f j).sq i).hom ▷ (T i).map g'.hom = (α_ _ _ _).inv ≫
          ((f j).sq i).hom ▷ (T i).map g.hom ≫ (α_ _ _ _).hom ≫
            (X j).pt i ◁ (T i).map (f j).hom ◁ (T i).map₂ γ ≫ (α_ _ _ _).inv := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
      simp
    simpa [reassoc_of% ex] using hj
  simpa only [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp_assoc,
    cancel_mono] using e

end HigherFusion.Reduction.Pointed

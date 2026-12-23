/-
Unions of open surfaces that are given by cells and by families of surfaces at once.
-/
import Canon.Lemmas.CategoryTheory.Twisted.DensityFunctor
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof

/-!
# Unions over cells and moduli spaces

The projections of the roof over cells and surfaces to the two categories of open–closed surfaces
take unions to unions.

## Main definitions

* `FurtherNotions.OpenClosedModuli.cellsOf`, `FurtherNotions.OpenClosedModuli.chainsOf`: the images of a
  morphism of the roof.
* `FurtherNotions.OpenClosedModuli.roofUnion`: the union of two morphisms of the roof.

## Main results

* `FurtherNotions.OpenClosedModuli.cellsOf_roofUnion`, `FurtherNotions.OpenClosedModuli.chainsOf_roofUnion`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension ChainDGCategory
  DGSymmetricMonoidalCategory StatementNotions.OpenModuli

universe u

noncomputable section

namespace CategoryTheory.DGSymmetricMonoidalFunctor

variable {R : Type*} [CommRing R] {A : Type*} [Category* A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type*} [Category* B] [Preadditive B]
  [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B] {C : Type*} [Category* C]
  [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- The comparison maps are identities. -/
def IsStrict (F : DGSymmetricMonoidalFunctor R A B) : Prop := ∀ X Y, ∃ h, F.μ X Y = eqToHom h

theorem IsStrict.comp {F : DGSymmetricMonoidalFunctor R A B} {G : DGSymmetricMonoidalFunctor R B C}
    (hF : F.IsStrict) (hG : G.IsStrict) : (F.comp G).IsStrict := fun X Y => by
  obtain ⟨h, e⟩ := hF X Y
  obtain ⟨h', e'⟩ := hG (F.obj X) (F.obj Y)
  refine ⟨h'.trans (congrArg G.obj h), ?_⟩
  have : (F.comp G).μ X Y = G.μ (F.obj X) (F.obj Y) ≫ G.map (F.μ X Y) := rfl
  rw [this, e, e']
  exact (congrArg (eqToHom h' ≫ ·) (eqToHom_map G.toFunctor h)).trans (eqToHom_trans _ _)

end CategoryTheory.DGSymmetricMonoidalFunctor

namespace CategoryTheory

variable {R : Type*} [CommRing R] {E : Type*} [Category* E] [Preadditive E] [Linear R E]
  [ChainDGCategory R E] [DGSymmetricMonoidalCategory R E] {C : Type*} [Category* C] [Preadditive C]
  [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- Unions of closed morphisms are closed. -/
theorem ChainDGCategory.d_tensorHom_of_closed {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : d _ _ f = 0) (hg : d _ _ g = 0) : d _ _ (tensorHom f g) = 0 :=
  mem_of_closed (S := LinearMap.ker (d (tensorObj X Y) (tensorObj X' Y') ∘ₗ tensorHom.flip g))
    (fun n x hx hdx => by simp [d_tensorHom _ hx, hdx, hg]) hf

theorem ChainDGCategory.tensorHom_smul_smul {X X' Y Y' : C} (r s : R) (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHom (r • f) (s • g) = (r * s) • tensorHom f g := by
  rw [map_smul, LinearMap.map_smul₂, smul_smul, mul_comm]

/-- The union of two morphisms that factor up to boundaries. -/
theorem _root_.StatementNotions.OpenModuli.AreHomologous.tensorHom_comp {X X' Y Y' Z Z' : C}
    {f : X ⟶ Z} {f' : X' ⟶ Z'} {x : X ⟶ Y} {x' : X' ⟶ Y'} {k : Y ⟶ Z} {k' : Y' ⟶ Z'}
    (h : AreHomologous (R := R) f (x ≫ k)) (h' : AreHomologous (R := R) f' (x' ≫ k'))
    (hf' : d _ _ f' = 0) (hx : closedDegZero C x) {n : ℤ} (hk : k ∈ homDeg Y Z n)
    (hdk : d _ _ k = 0) :
    AreHomologous (R := R) (tensorHom f f') (tensorHom x x' ≫ tensorHom k k') := by
  rw [tensorHom_comp_of_left _ _ _ hx.1]
  exact (h.tensorHom_right hf').trans
    (h'.tensorHom_left (comp_mem_of_left hx.1 hk) ((closed C).comp_mem _ _ hx.2 hdk))

namespace DGSymmetricMonoidalFunctor

variable (F : DGSymmetricMonoidalFunctor R E C) {w w' v u u' v' : E} (j : tensorObj w w' ≅ v)
  {j' : tensorObj u u' ≅ v'} {e : w ⟶ u} {e' : w' ⟶ u'}

theorem map_union : F.μ w w' ≫ F.map j.hom ≫ F.map (j.inv ≫ tensorHom e e' ≫ j'.hom) =
    tensorHom (F.map e) (F.map e') ≫ F.μ u u' ≫ F.map j'.hom := by
  rw [← F.map_comp, j.hom_inv_id_assoc, F.map_comp, ← Category.assoc, ← F.μ_natural, Category.assoc]

end DGSymmetricMonoidalFunctor

end CategoryTheory

namespace StatementNotions.OpenModuli

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} {S T : OrientedCategory L} [CharZero K]
  (D : Universal.DiscSystem T K d) (F : S.Hom T) {B : Type u} [Category.{u} B] [Preadditive B]
  [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
  (H : DGSymmetricMonoidalFunctor K (S.ChainCategory K d) B) {C : Type u} [Category.{u} C]
  [Preadditive C] [Linear K C] [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C]
  (H' : DGSymmetricMonoidalFunctor K B C)

theorem map_pullbackObjUnion_hom (α β : OpenBoundary L) :
    (((DGPullback.sndFunctor D.functor (F.chainFunctor K d)).comp H).comp H').map
      (pullbackObjUnion D F α β).hom = 𝟙 (H'.obj (H.obj ⟨α.union β⟩)) :=
  (congrArg H'.map (H.map_id ⟨α.union β⟩)).trans (H'.map_id _)

end StatementNotions.OpenModuli

namespace FurtherNotions.OpenClosedModuli

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u}

omit [CharZero K] in
theorem isStrict_toSurfaceClasses : (toSurfaceClasses K d L).IsStrict :=
  .comp (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨rfl, rfl⟩

theorem isStrict_roofChains : (roofChains K d L).IsStrict :=
  .comp (.comp (fun _ _ => ⟨rfl, rfl⟩) (.comp (isStrict_toSurfaceClasses K d)
    fun _ _ => ⟨rfl, rfl⟩)) fun _ _ => ⟨rfl, rfl⟩

theorem isStrict_roofCells : (roofCells K d L).IsStrict :=
  .comp (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨rfl, rfl⟩

theorem map_roofChains_union (β γ : OpenBoundary L) :
    (roofChains K d L).map (pullbackObjUnion _ _ β γ).hom =
      𝟙 ((OpenClosedChains.openInclusion K d L).obj ((forgetFlags K d L).obj ⟨β.union γ⟩)) := by
  rw [map_pullbackObjUnion_hom]

theorem μ_roofChains (β γ : OpenBoundary L) :
    (roofChains K d L).μ (roofObj K d β) (roofObj K d γ) =
      𝟙 (⟨(β.union γ).1⟩ : OpenClosedChains K d L) :=
  (isStrict_roofChains K d (roofObj K d β) (roofObj K d γ)).choose_spec

theorem μ_roofCells (β γ : OpenBoundary L) :
    (roofCells K d L).μ (roofObj K d β) (roofObj K d γ) =
      𝟙 (⟨(β.union γ).1⟩ : OpenClosed K d L) :=
  (isStrict_roofCells K d (roofObj K d β) (roofObj K d γ)).choose_spec

/-- The union of two objects. -/
def roofObjUnion (β γ : OpenBoundary L) :
    tensorObj (roofObj K d β) (roofObj K d γ) ≅ roofObj K d (β.union γ) :=
  pullbackObjUnion _ _ β γ

variable {K d}

theorem roofObjUnion_mem (β γ : OpenBoundary L) : closedDegZero _ (roofObjUnion K d β γ).hom :=
  pullbackObjUnion_mem _ _ β γ

theorem μ_comp_map_roofCells (β γ : OpenBoundary L) :
    (roofCells K d L).μ (roofObj K d β) (roofObj K d γ) ≫
      (roofCells K d L).map (roofObjUnion K d β γ).hom =
        𝟙 (⟨(β.union γ).1⟩ : OpenClosed K d L) := by
  rw [μ_roofCells]
  exact Category.id_comp _

theorem μ_comp_map_roofChains (β γ : OpenBoundary L) :
    (roofChains K d L).μ (roofObj K d β) (roofObj K d γ) ≫
      (roofChains K d L).map (roofObjUnion K d β γ).hom =
        𝟙 (⟨(β.union γ).1⟩ : OpenClosedChains K d L) := by
  rw [μ_roofChains, roofObjUnion, map_roofChains_union]
  exact Category.id_comp _

/-- The union of two morphisms of the roof. -/
def roofUnion {β β' γ γ' : OpenBoundary L} (e : roofObj K d β ⟶ roofObj K d γ)
    (e' : roofObj K d β' ⟶ roofObj K d γ') :
    roofObj K d (β.union β') ⟶ roofObj K d (γ.union γ') :=
  (roofObjUnion K d β β').inv ≫ tensorHom e e' ≫ (roofObjUnion K d γ γ').hom

theorem d_roofUnion {β β' γ γ' : OpenBoundary L} {e : roofObj K d β ⟶ roofObj K d γ}
    {e' : roofObj K d β' ⟶ roofObj K d γ'} (he : ChainDGCategory.d _ _ e = 0)
    (he' : ChainDGCategory.d _ _ e' = 0) : ChainDGCategory.d _ _ (roofUnion e e') = 0 :=
  (closed _).comp_mem _ _ (closedDegZero_iso_inv _ (roofObjUnion_mem _ _)).2
    ((closed _).comp_mem _ _ (d_tensorHom_of_closed he he') (roofObjUnion_mem _ _).2)

/-- The image of a morphism of the roof in the category of cells. -/
def cellsOf {β γ : OpenBoundary L} (e : roofObj K d β ⟶ roofObj K d γ) :
    (⟨β.1⟩ : OpenClosed K d L) ⟶ ⟨γ.1⟩ :=
  (roofCells K d L).map (X := roofObj K d β) (Y := roofObj K d γ) e

/-- The image of a morphism of the roof in the category of moduli spaces. -/
def chainsOf {β γ : OpenBoundary L} (e : roofObj K d β ⟶ roofObj K d γ) :
    (⟨β.1⟩ : OpenClosedChains K d L) ⟶ ⟨γ.1⟩ :=
  (roofChains K d L).map (X := roofObj K d β) (Y := roofObj K d γ) e

theorem d_cellsOf {β γ : OpenBoundary L} {e : roofObj K d β ⟶ roofObj K d γ}
    (he : ChainDGCategory.d _ _ e = 0) : ChainDGCategory.d _ _ (cellsOf e) = 0 :=
  (roofCells K d L).d_map_eq_zero (X := roofObj K d β) (Y := roofObj K d γ) he

theorem d_chainsOf {β γ : OpenBoundary L} {e : roofObj K d β ⟶ roofObj K d γ}
    (he : ChainDGCategory.d _ _ e = 0) : ChainDGCategory.d _ _ (chainsOf e) = 0 :=
  (roofChains K d L).d_map_eq_zero (X := roofObj K d β) (Y := roofObj K d γ) he

/-- The union of two morphisms of cells. -/
def unionCells {β β' γ γ' : OpenClosedBoundary L} (f : (⟨β⟩ : OpenClosed K d L) ⟶ ⟨γ⟩)
    (f' : (⟨β'⟩ : OpenClosed K d L) ⟶ ⟨γ'⟩) : (⟨β.union β'⟩ : OpenClosed K d L) ⟶ ⟨γ.union γ'⟩ :=
  let g := tensorHom f f'
  g

/-- The union of two morphisms of surfaces. -/
def unionChains {β β' γ γ' : OpenClosedBoundary L} (f : (⟨β⟩ : OpenClosedChains K d L) ⟶ ⟨γ⟩)
    (f' : (⟨β'⟩ : OpenClosedChains K d L) ⟶ ⟨γ'⟩) :
    (⟨β.union β'⟩ : OpenClosedChains K d L) ⟶ ⟨γ.union γ'⟩ :=
  let g := tensorHom f f'
  g

variable {β β' γ γ' : OpenBoundary L} (e : roofObj K d β ⟶ roofObj K d γ)
  (e' : roofObj K d β' ⟶ roofObj K d γ')

theorem cellsOf_roofUnion : cellsOf (roofUnion e e') = unionCells (cellsOf e) (cellsOf e') := by
  have h := (roofCells K d L).map_union (roofObjUnion K d β β') (j' := roofObjUnion K d γ γ')
    (e := e) (e' := e')
  rw [← Category.assoc, μ_comp_map_roofCells, μ_comp_map_roofCells] at h
  exact (Category.id_comp (cellsOf (roofUnion e e'))).symm.trans (h.trans
    (Category.comp_id (unionCells (cellsOf e) (cellsOf e'))))

theorem chainsOf_roofUnion :
    chainsOf (roofUnion e e') = unionChains (chainsOf e) (chainsOf e') := by
  have h := (roofChains K d L).map_union (roofObjUnion K d β β') (j' := roofObjUnion K d γ γ')
    (e := e) (e' := e')
  rw [← Category.assoc, μ_comp_map_roofChains, μ_comp_map_roofChains] at h
  exact (Category.id_comp (chainsOf (roofUnion e e'))).symm.trans (h.trans
    (Category.comp_id (unionChains (chainsOf e) (chainsOf e'))))

/-- The union of two morphisms that factor up to boundaries and scalars. -/
theorem areHomologous_unionChains {α α' β β' γ γ' : OpenClosedBoundary L} {r s : K}
    {f : (⟨α⟩ : OpenClosedChains K d L) ⟶ ⟨γ⟩} {f' : (⟨α'⟩ : OpenClosedChains K d L) ⟶ ⟨γ'⟩}
    {x : (⟨α⟩ : OpenClosedChains K d L) ⟶ ⟨β⟩} {x' : (⟨α'⟩ : OpenClosedChains K d L) ⟶ ⟨β'⟩}
    {y : (⟨β⟩ : OpenClosedChains K d L) ⟶ ⟨γ⟩} {y' : (⟨β'⟩ : OpenClosedChains K d L) ⟶ ⟨γ'⟩}
    (h : AreHomologous (R := K) f ((r • x) ≫ y)) (h' : AreHomologous (R := K) f' ((s • x') ≫ y'))
    (hf' : ChainDGCategory.d _ _ f' = 0) (hx : closedDegZero _ (r • x)) {n : ℤ}
    (hy : y ∈ homDeg _ _ n) (hdy : ChainDGCategory.d _ _ y = 0) :
    AreHomologous (R := K) (unionChains f f')
      (((r * s) • unionChains x x') ≫ unionChains y y') := by
  have e := h.tensorHom_comp h' hf' hx hy hdy
  rw [tensorHom_smul_smul] at e
  exact e

end FurtherNotions.OpenClosedModuli

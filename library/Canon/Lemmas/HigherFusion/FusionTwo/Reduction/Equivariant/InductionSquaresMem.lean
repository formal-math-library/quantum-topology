/-
The squares of the unit of induction respect the merging cells.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionSquares

/-!
# The squares of the unit of induction respect the merging cells

A 1-morphism from an equivariant object to a cone with squares that carry the merging cells at the
object into the comparisons of the projections respects the merging cells.  The squares of the
unit of induction are of this kind.

* `HigherFusion.Reduction.MergeData.Cone.μ_squareComm_equivariant`: 1-morphisms into cones.
* `HigherFusion.Reduction.ModuleMergeData.mem_unitSquare`: the squares of the unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

namespace MergeData

variable {K : Type} [Semigroup K] {M : Type u₂} [Bicategory.{w₂, v₂} M] {D : MergeData K M}

/-- The merging cell of an equivariant object after a 1-morphism into an image. -/
theorem Equivariant.whiskerRightIso_μ (X : D.Equivariant) {f g h d v n : K} (p : f * g = d)
    (q : g * h = v) (r : d * h = n) (s : f * v = n) :
    whiskerRightIso (X.μ q) ((D.T v).map (X.pt f) ≫ D.mApp s X.obj) =
      (waySource (X.pt h) ((D.T h).map (X.pt g)) (D.α p q r s X.obj)
          ((D.m q).naturality (X.pt f))).symm ≪≫
        wayFirst (D.T h) (X.μ p) (X.μ r) ≪≫ (X.μ s).symm ≪≫
          α_ (X.pt v) ((D.T v).map (X.pt f)) (D.mApp s X.obj) := by
  have key {x y z c a : X.obj ⟶ (D.T n).obj X.obj} (A : x ≅ y) (W : y ≅ a) (b : c ≅ z)
      (i : c ≅ a) (F : x ≅ z) (hF : A ≪≫ W ≪≫ i.symm ≪≫ b = F) :
      W = A.symm ≪≫ F ≪≫ b.symm ≪≫ i := by
    subst hF
    exact Iso.ext (by simp)
  exact key _ _ _ _ _ ((waySecond_eq (D.α p q r s X.obj) ((D.m q).naturality (X.pt f)) (X.μ q)
    (X.μ s)).symm.trans (X.coherence p q r s).symm)

/-- **Squares from an equivariant object to a cone respect the merging cells.** -/
theorem Cone.μ_squareComm_equivariant (X : D.Equivariant) {e : M} (S : D.Cone e) (φ : X.obj ⟶ e)
    (F : X.toPointed ⟶ S.pointed) (nπ : ∀ f, F.hom ≫ S.π f ≅ X.pt f ≫ (D.T f).map φ)
    (hβ : ∀ {f h u : K} (p : f * h = u), SquareComm
      (pasteNat (pasteNat (F.sq h) ((D.T h).mapSquare (nπ f))) ((D.m p).naturality φ)) (nπ u)
      (X.μ p).hom (S.β p).hom)
    {g h v : K} (q : g * h = v) :
    SquareComm (D.prodSquare q F) (F.sq v) (X.μ q).hom (S.μ q).hom := by
  unfold SquareComm
  refine S.eq_of_whiskerRight fun {f n} s ↦ ?_
  refine squareComm_of_whiskerRight
    (r := pasteNat ((D.T v).mapSquare (nπ f)) ((D.m s).naturality φ)) ?_
  have r₀ : (f * g) * h = n := (mul_assoc f g h).trans ((congrArg (f * ·) q).trans s)
  have hN : SquareComm
      (pasteNat ((D.T h).mapSquare ((D.T g).mapSquare (nπ f)))
        ((D.m q).naturality ((D.T f).map φ)))
      (pasteNat ((D.m q).naturality F.hom) ((D.T v).mapSquare (nπ f)))
      ((D.m q).naturality (X.pt f)).hom ((D.m q).naturality (S.π f)).hom := by
    rw [← Pseudofunctor.mapSquare_comp]
    exact (D.m q).naturality_squareComm (nπ f)
  have h₁ := waySource_squareComm (n₀ := F.sq h) (na := (D.T h).mapSquare (F.sq g))
    (squareComm_α D rfl q r₀ s φ) hN
  have h₂ := wayFirst_squareComm (D.T h) (hβ (f := f) (h := g) rfl) (hβ r₀)
  have h₃ := (SquareComm.inv _ _ h₁).comp (h₂.comp ((SquareComm.inv _ _ (hβ s)).comp
    (SquareComm.associator_hom _ _ _)))
  have e₁ := congrArg Iso.hom (X.whiskerRightIso_μ rfl q r₀ s)
  have e₂ := congrArg Iso.hom (S.whiskerRightIso_μ rfl q r₀ s)
  exact (congr (congrArg (fun z ↦ SquareComm _ _ z) e₁) e₂).mpr h₃

end MergeData

section Lift

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] (T : M ⥤ᵖ M) {W S Y Z : M} {E : W ⟶ S}
  {P : S ⟶ T.obj S} {Q : W ⟶ T.obj W} {πf : S ⟶ Y} {x : W ⟶ Y} {m : T.obj Y ⟶ Z} {πu : S ⟶ Z}
  {xu : W ⟶ Z} {j : Y ⟶ Y} {j' : Z ⟶ Z}

/-- A square over identities that a projection carries into the given comparisons. -/
theorem squareComm_of_projection (sq : E ≫ P ≅ Q ≫ T.map E) (proj : E ≫ πf ≅ x)
    (σ : (P ≫ T.map πf) ≫ m ≅ πu) (proj' : E ≫ πu ≅ xu) (μ : (Q ≫ T.map x) ≫ m ≅ xu)
    (i : 𝟙 Y ≅ j) (i' : 𝟙 Z ≅ j') (N : T.map j ≫ m ≅ m ≫ j')
    (hN : N.hom ≫ m ◁ i'.inv =
      (T.map₂ i.inv ≫ (T.mapId Y).hom) ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv)
    (h : whiskerRightIso sq (T.map πf ≫ m) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ σ) ≪≫ proj' ≪≫ μ.symm ≪≫
        whiskerRightIso (whiskerLeftIso Q (T.map₂Iso proj.symm ≪≫ T.mapComp _ _)) _ ≪≫
        whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _) :
    SquareComm
      (pasteNat (pasteNat sq (T.mapSquare (proj ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x i))) N)
      (proj' ≪≫ (ρ_ xu).symm ≪≫ whiskerLeftIso xu i') μ.hom σ.hom := by
  have hN' : N.hom =
      (T.map₂ i.inv ≫ (T.mapId Y).hom) ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ i'.hom := by
    rw [← cancel_mono (m ◁ i'.inv), hN]
    simp
  have hρ : T.map₂ ((ρ_ x).inv ≫ x ◁ i.hom) ≫ (T.mapComp x j).hom =
      (ρ_ (T.map x)).inv ≫ T.map x ◁ ((T.mapId Y).inv ≫ T.map₂ i.hom) := by
    have hr : T.map₂ (ρ_ x).inv =
        (ρ_ (T.map x)).inv ≫ T.map x ◁ (T.mapId Y).inv ≫ (T.mapComp x (𝟙 Y)).inv := by
      rw [← cancel_epi (T.map₂ (ρ_ x).hom), ← T.map₂_comp, Iso.hom_inv_id, T.map₂_id,
        T.map₂_right_unitor]
      simp
    rw [T.map₂_comp, hr, T.map₂_whisker_left]
    simp
  have hj : T.map x ◁ ((T.mapId Y).inv ≫ T.map₂ i.hom) ▷ m ≫ T.map x ◁ N.hom =
      T.map x ◁ ((λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ i'.hom) := by
    rw [← whiskerLeft_comp, hN', ← comp_whiskerRight_assoc, Category.assoc,
      ← T.map₂_comp_assoc, Iso.hom_inv_id, T.map₂_id, Category.id_comp, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have hs : sq.hom ▷ (T.map πf ≫ m) =
      (α_ _ _ _).hom ≫ E ◁ ((α_ _ _ _).inv ≫ σ.hom) ≫ proj'.hom ≫ μ.inv ≫
        (Q ◁ (T.map₂ proj.inv ≫ (T.mapComp E πf).hom)) ▷ m ≫ (α_ _ _ _).inv ▷ m ≫
          (α_ _ _ _).hom := by
    exact congrArg Iso.hom h
  have hp : (T.mapSquare (proj ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x i)).hom =
      (T.mapComp E πf).inv ≫ T.map₂ proj.hom ≫
        (ρ_ (T.map x)).inv ≫ T.map x ◁ ((T.mapId Y).inv ≫ T.map₂ i.hom) := by
    rw [← hρ]
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc]
  unfold SquareComm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [hp]
  calc
    _ = 𝟙 _ ⊗≫ E ◁ σ.hom ⊗≫ proj'.hom ⊗≫ (μ.inv ≫ μ.hom) ⊗≫ xu ◁ i'.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ E ◁ σ.hom ⊗≫ proj'.hom ⊗≫ μ.inv ⊗≫
        ((Q ≫ T.map x) ≫ m) ◁ i'.hom ⊗≫ μ.hom ▷ j' ⊗≫ 𝟙 _ := by
      have := whisker_exchange μ.hom i'.hom
      calc _ = 𝟙 _ ⊗≫ E ◁ σ.hom ⊗≫ proj'.hom ⊗≫ μ.inv ⊗≫
            (μ.hom ▷ 𝟙 Z ≫ xu ◁ i'.hom) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← this]; bicategory
    _ = 𝟙 _ ⊗≫ E ◁ σ.hom ⊗≫ proj'.hom ⊗≫ μ.inv ⊗≫
        Q ◁ ((T.map₂ (proj.inv ≫ proj.hom)) ▷ m) ⊗≫
        Q ◁ (T.map x ◁ ((λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ i'.hom)) ⊗≫ μ.hom ▷ j' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, T.map₂_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫ E ◁ ((α_ _ _ _).inv ≫ σ.hom) ≫ proj'.hom ≫ μ.inv ≫
          (Q ◁ (T.map₂ proj.inv ≫ (T.mapComp E πf).hom)) ▷ m ≫ (α_ _ _ _).inv ▷ m ≫
            (α_ _ _ _).hom) ⊗≫
        Q ◁ ((T.mapComp E πf).inv ≫ T.map₂ proj.hom) ▷ m ⊗≫
        Q ◁ (T.map x ◁ ((λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ i'.hom)) ⊗≫ μ.hom ▷ j' ⊗≫ 𝟙 _ := by
      rw [T.map₂_comp]
      calc _ = 𝟙 _ ⊗≫ E ◁ σ.hom ⊗≫ proj'.hom ⊗≫ μ.inv ⊗≫
            Q ◁ ((T.map₂ proj.inv ≫ ((T.mapComp E πf).hom ≫ (T.mapComp E πf).inv) ≫
              T.map₂ proj.hom) ▷ m) ⊗≫
            Q ◁ (T.map x ◁ ((λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ i'.hom)) ⊗≫ μ.hom ▷ j' ⊗≫ 𝟙 _ := by
            rw [Iso.hom_inv_id, Category.id_comp]
        _ = _ := by bicategory
    _ = _ := by
      rw [← hs, ← hj]; bicategory

end Lift

namespace ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] [A.IsLinear k]
  [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part)
  (e : D.toModuleMerge.forgetModule ⟶ D.toModuleMerge.forgetModule.comp S.pt.1)
  (η : ∀ f, e ≫ preTransformation D.toModuleMerge.forgetModule (S.π f).hom ≅
    D.toModuleMerge.ptTransformation f)
  (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- **The squares of the unit respect the merging cells.** -/
theorem mem_unitSquare (X : D.toModuleMerge.mergeData.Equivariant) :
    MergeData.Mem X ((D.inductionLift hm S hD).obj X.obj)
      (show X.toPointed ⟶ ((D.inductionLift hm S hD).obj X.obj).toPointed from
        ⟨e.trans.app X, D.unitSquare hm S e η X⟩) := by
  intro g h v q
  refine MergeData.Cone.μ_squareComm_equivariant X (D.inductionCone hm S X.obj) (𝟙 X.obj)
    ⟨e.trans.app X, D.unitSquare hm S e η X⟩
    (fun f ↦ D.unitProj S e η f X ≪≫ (ρ_ (X.pt f)).symm ≪≫
      whiskerLeftIso (X.pt f) ((D.φ f).toPseudofunctor.mapId X.obj).symm)
    (fun {f h u} p ↦ ?_) q
  refine squareComm_of_projection (D.φ h).toPseudofunctor _ _ _ _ _ _ _ _ ?_
    (Iso.ext (D.whiskerRight_unitSquare hm S e η X p))
  exact (D.m p).trans.naturality_id X.obj

end ModuleMergeData

end HigherFusion.Reduction

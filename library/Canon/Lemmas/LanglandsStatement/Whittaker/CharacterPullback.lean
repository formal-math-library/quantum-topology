import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterCoordinates
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterLifts
import Canon.Lemmas.LanglandsStatement.Whittaker.LineFunctions

/-!
# Sections of the line of a character on the bundle of a point

A section of the line `L_α` of `F` is a function on `F`. Pulled back to the bundle of a point of
`Bun_{N,F}` it is twisted by the character of `B` that is `α` on `T`.

## Main results

* `LanglandsStatement.pullFixed_toTotal`, `LanglandsStatement.scalarFunctions_eq_toTotal`:
  functions of the base on the bundle.
* `LanglandsStatement.isTwisted_pullFixed_lineFunction`: the twisting.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent.Cospan
open scoped TensorProduct MonObj

namespace LanglandsStatement

/-- Functions on the group pulled back along a map of products. -/
theorem overMap_groupMap {k : Type u} [Field k] {G G' : Type u} [CommRing G] [Bialgebra k G]
    [CommRing G'] [Bialgebra k G'] {Y Y' T T' : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : T ⟶ Y)
    (f' : Y' ⟶ Spec (.of k)) (π' : T' ⟶ Y') (φ : G →ₐ[k] G')
    (Q : pullback (π' ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k G'))) ⟶
      pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k G))))
    (hQ : Q ≫ pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k G))) ≫ π ≫ f =
      pullback.fst (π' ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k G'))) ≫ π' ≫ f')
    (hφ : Q ≫ pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k G))) =
      pullback.snd (π' ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k G'))) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom))
    {U : Y.Opens} {U' : Y'.Opens}
    (e : pullback.fst (π' ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k G'))) ⁻¹ᵁ (π' ⁻¹ᵁ U') ≤
      Q ⁻¹ᵁ (pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k G))) ⁻¹ᵁ
        (π ⁻¹ᵁ U))) (b : G) :
    overMap Q hQ e (groupMap f π U b) = groupMap f' π' U' (φ b) := by
  have h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k G)) =
      Spec.map (CommRingCat.ofHom (algebraMap k G')) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext φ.comp_algebraMap)
  refine (overMap_comp _ pullback.condition.symm Q hQ le_top e (toSpecSections G b)).trans ?_
  refine (overMap_congr hφ _ ((Category.assoc _ _ _).trans
    ((congrArg (pullback.snd _ _ ≫ ·) h).trans pullback.condition.symm)) _ le_top _).trans ?_
  refine (overMap_comp _ h (pullback.snd _ _) pullback.condition.symm le_rfl le_top
    (toSpecSections G b)).symm.trans ?_
  exact congrArg _ (toSpecSections_map φ h b)

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F)

/-- The inclusion of inverse images of opens of the curve. -/
theorem preimageOpen_mono {U V : C.left.Opens} (h : V ≤ U) :
    preimageOpen A V ≤ preimageOpen A U :=
  ((TopologicalSpace.Opens.map (fst C _).left.base).map (homOfLE h)).le

/-- Numbers as functions on the total space of a torus bundle. -/
theorem toTotal_algebraMap (U : C.left.Opens) (b : k) :
    SquareRoot.toTotal C.hom F.proj.left U (algebraMap k (overSections C.hom U) b) =
      algebraMap k _ b := by
  have e (o : Γ(C.left, U)) : SquareRoot.toTotal C.hom F.proj.left U o =
      overMap F.proj.left (z := C.hom) rfl (le_refl (F.proj.left ⁻¹ᵁ U)) o :=
    congrArg (fun φ ↦ φ.hom o) (Scheme.Hom.app_eq_appLE F.proj.left (U := U))
  exact (e _).trans (AlgHom.commutes _ b)

/-- The scalars are functions of the base. -/
theorem scalarFunctions_eq_toTotal (U : C.left.Opens) (r : A.borel.algebra) :
    scalarFunctions A U r = SquareRoot.toTotal _ A.borel.torsor.proj.left (preimageOpen A U)
      (scalarInclusion A.borel.algebra U r) := by
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.hom (scalarInclusion A.borel.algebra U r))
    (Scheme.Hom.app_eq_appLE A.borel.torsor.proj.left (U := preimageOpen A U))).symm
  exact (overMap_comp (snd C (affineBase A.borel.algebra)).left (Over.w _)
    A.borel.torsor.proj.left rfl le_top le_rfl (toSpecSections A.borel.algebra r)).symm

/-- A function of the curve pulls back to a function of the base. -/
theorem pullFixed_toTotal (U : C.left.Opens) (o : Γ(C.left, U)) :
    pullFixed A U (SquareRoot.toTotal C.hom F.proj.left U o) =
      SquareRoot.toTotal _ A.borel.torsor.proj.left (preimageOpen A U)
        (baseInclusion A.borel.algebra U o) := by
  change A.toFixed.left.appLE _ _ _ (F.proj.left.app U o) =
    A.borel.torsor.proj.left.app _ ((fst C (affineBase A.borel.algebra)).left.appLE _ _ _ o)
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
  exact overMap_square (z := C.hom) (z'' := A.borel.torsor.proj.left ≫ (C ⊗ _).hom)
    F.proj.left rfl A.toFixed.left
    (by rw [Over.w F.proj, Over.w A.toFixed]; exact (Over.w A.borel.torsor.proj).symm)
    (fst C (affineBase A.borel.algebra)).left (Over.w _) A.borel.torsor.proj.left rfl
    (congrArg CommaMorphism.left A.fixed.comp_proj) le_rfl _ le_rfl le_rfl o

/-- The scalars restrict. -/
theorem totalRes_scalarFunctions {U V : C.left.Opens} (h : V ≤ U) (r : A.borel.algebra) :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) (scalarFunctions A U r) =
      scalarFunctions A V r := by
  refine (overMap_comp (A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra)).left
    ((Over.w _).trans (Over.w A.borel.torsor.proj).symm) (𝟙 _) (Category.id_comp _) le_top
    (fun _ hx ↦ preimageOpen_mono A h hx) (toSpecSections A.borel.algebra r)).trans ?_
  exact overMap_congr (Category.id_comp _) _
    ((Over.w _).trans (Over.w A.borel.torsor.proj).symm) _ _ _

/-- Pullback commutes with restriction. -/
theorem totalRes_pullFixed {U V : C.left.Opens} (h : V ≤ U)
    (x : totalSections C.hom F.proj.left U) :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) (pullFixed A U x) =
      pullFixed A V (totalRes C.hom F.proj.left h x) :=
  overMap_square (z'' := A.borel.torsor.proj.left ≫ (C ⊗ _).hom) _ _ _ _ _ _ _ _ (by simp) _ _ _ _ x

variable {α : X} {U : C.left.Opens}

/-- **The function of a section of `L_α`, pulled back, is twisted by the character of `B` that is
`α` on `T`.** -/
theorem isTwisted_pullFixed_lineFunction {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    A.borel.torsor.IsTwisted (r (AddMonoidAlgebra.single α 1)) (preimageOpen A U)
      (pullFixed A U (lineFunction s)) := by
  let E := A.borel.torsor
  let h := A.toFixed
  have hF := (SplitTorus.mem_equivariantSections_lineVector_iff F U α (lineFunction s)).1
    (tmul_lineFunction s ▸ (show equivariantSections C.hom F.proj.left F.schemeAct
      F.schemeAct_proj (FDComod.character k α) U from s).2)
  let π := BorelTorus.borelProjection r
  let Q : E.groupProdOver ⟶ SplitTorus.productOver F :=
    Over.homMk (pullback.lift (E.groupProdFst ≫ h).left (E.groupProdSnd ≫ π).left (by
        rw [Over.w F.proj, Over.w (E.groupProdFst ≫ h)]
        exact (Over.w (E.groupProdSnd ≫ π)).symm)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ F.proj.left ≫ C.hom = _
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      rw [Over.w F.proj]
      exact Over.w (E.groupProdFst ≫ h))
  have hQ₁ : Q ≫ SplitTorus.productProj F = E.groupProdFst ≫ h :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hQ₂ : Q ≫ SplitTorus.productGroup F = E.groupProdSnd ≫ π :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hQ : Q ≫ SplitTorus.productAct F = E.groupProdAct ≫ h := by
    rw [SplitTorus.productAct_eq, comp_lift_assoc, hQ₁, hQ₂, E.groupProdAct_eq, Category.assoc,
      ((BorelTorus.inducesTorusTorsor_iff hinj hr).1 A.fixed).2, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc]
  have hle : E.proj.left ⁻¹ᵁ preimageOpen A U ≤ h.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left,
      ← Over.comp_left, A.fixed.comp_proj]
  let T := overMap (W := pullback.fst (F.proj.left ≫ C.hom) _ ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U))
    (W' := pullback.fst (E.proj.left ≫ _) _ ⁻¹ᵁ (E.proj.left ⁻¹ᵁ preimageOpen A U))
    Q.left (Over.w Q) (by
      rw [← Scheme.Hom.comp_preimage Q.left, show Q.left ≫ pullback.fst _ _ =
        (E.groupProdFst ≫ h).left from congrArg CommaMorphism.left hQ₁]
      change _ ≤ E.groupProdFst.left ⁻¹ᵁ (h.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U))
      exact fun x hx ↦ hle hx)
  have hP : ∀ a, projMap (H := H ⧸ P.borel) _ E.proj.left _ (pullFixed A U a) =
      T (projMap (H := AddMonoidAlgebra k X) C.hom F.proj.left U a) := fun a ↦
    overMap_square (z'' := E.groupProdOver.hom) _ _ _ _ _ _ _ _
      (congrArg CommaMorphism.left hQ₁).symm _ _ _ _ a
  have hA : ∀ a, actMap _ E.proj.left E.schemeAct E.schemeAct_proj _ (pullFixed A U a) =
      T (actMap C.hom F.proj.left F.schemeAct F.schemeAct_proj U a) := fun a ↦
    overMap_square (z'' := E.groupProdOver.hom) _ _ _ _ _ _ _ _
      (congrArg CommaMorphism.left hQ).symm _ _ _ _ a
  have hG : ∀ f, groupMap _ E.proj.left (preimageOpen A U) (r f) =
      T (groupMap C.hom F.proj.left U f) := fun f ↦
    (overMap_groupMap C.hom F.proj.left (C ⊗ _).hom E.proj.left
      (r : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel) Q.left (Over.w Q)
      (congrArg CommaMorphism.left hQ₂) _ f).symm
  unfold SchemeTorsor.IsTwisted
  rw [hA, hP, hG, ← map_mul, ← hF]

end LanglandsStatement

import Canon.Lemmas.FoundationalLemmas.NonIdempotentComplete.Homotopy
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The even differential modules have finite colimits

A span of chain maps is replaced by the span of the inclusions into their mapping cylinders, along
the homotopy equivalences onto the targets, and the pushout of the two cylinders, again of even
dimension, is a strict pushout.  So the coherent nerve has pushouts; it has an initial object,
the module zero, and hence all finite colimits.

## Main results

* `FoundationalLemmas.DifferentialModules.hasFiniteColimits`
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open FoundationalLemmas.SigmaInfinity (squareOfMaps squareOfMaps_top squareOfMaps_left
  squareOfMaps_right squareOfMaps_bottom yonedaEquiv_comp_strictSquare)

noncomputable section

namespace FoundationalLemmas.DifferentialModules

attribute [local instance 2000] Preorder.smallCategory

attribute [local instance] EvenModule.addCommGroup EvenModule.module
  EvenModule.finiteDimensional kanComplex_sHom

variable {X Y Z : EvenModule}

/-- The mapping cylinder of a chain map. -/
abbrev cylinder (f : X ⟶ Y) : EvenModule where
  carrier := Y.carrier × X.carrier × X.carrier
  d := (Y.d ∘ₗ LinearMap.fst _ _ _ + linearMap f ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _).prod
    ((X.d ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ +
        LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _).prod
      (X.d ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _))
  d_comp_d := by
    have hX := fun x => LinearMap.congr_fun X.d_comp_d x
    have hY := fun x => LinearMap.congr_fun Y.d_comp_d x
    have hf := fun x => LinearMap.congr_fun (d_comp_linearMap f) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hX hY hf
    refine LinearMap.ext fun ⟨y, a, b⟩ => ?_
    simp [hX, hY, hf, ZModModule.add_self]
  even_finrank := by
    rw [Module.finrank_prod, Module.finrank_prod]
    exact Y.even_finrank.add (X.even_finrank.add X.even_finrank)

/-- The inclusion of the source into the cylinder. -/
def cylinderStart (f : X ⟶ Y) : X ⟶ cylinder f :=
  ofChainMap (LinearMap.inr _ _ _ ∘ₗ LinearMap.inl _ _ _)
    (LinearMap.ext fun x => by simp [cylinder])

/-- The retraction of the cylinder onto the target. -/
def cylinderEnd (f : X ⟶ Y) : cylinder f ⟶ Y :=
  ofChainMap (LinearMap.fst _ _ _ + linearMap f ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _) (by
    have hf := fun x => LinearMap.congr_fun (d_comp_linearMap f) x
    simp only [LinearMap.comp_apply] at hf
    refine LinearMap.ext fun ⟨y, a, b⟩ => ?_
    simp only [cylinder, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, hf, Function.prod_apply]
    rw [add_add_add_comm, ZModModule.add_self, add_zero])

/-- The chain map factors through the cylinder. -/
theorem cylinderStart_end (f : X ⟶ Y) : cylinderStart f ≫ cylinderEnd f = f :=
  hom_ext (LinearMap.ext fun x => by simp [cylinderStart, cylinderEnd, cylinder])

/-- The retraction is a homotopy equivalence. -/
theorem isInvertibleEdge_cylinderEnd (f : X ⟶ Y) :
    SSet.IsInvertibleEdge (SimplicialNerve EvenModule)
      ((CoherentNerve.ofNerve EvenModule).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cylinderEnd f))) := by
  refine isInvertibleEdge_ofNerve _ (ofChainMap (LinearMap.inl _ _ _)
    (LinearMap.ext fun y => by simp [cylinder])) ?_ ?_
  · refine ⟨LinearMap.inr _ _ _ ∘ₗ LinearMap.inr _ _ _ ∘ₗ LinearMap.fst _ _ _ ∘ₗ
      LinearMap.snd _ _ _, LinearMap.ext fun ⟨y, a, b⟩ => ?_⟩
    simp [cylinderEnd, cylinder]
    exact ⟨by rw [← add_assoc, ZModModule.add_self, zero_add],
      by rw [← add_assoc, ZModModule.add_self, zero_add]⟩
  · refine ⟨0, LinearMap.ext fun y => ?_⟩
    simp [cylinderEnd, cylinder, ZModModule.add_self]

/-- Composition with the inclusion of the source is a fibration of mapping objects. -/
instance fibration_sPrecomp_cylinderStart (f : X ⟶ Y) (W : EvenModule) :
    Fibration (CoherentNerve.sPrecomp (cylinderStart f) W) :=
  fibration_sPrecomp _ (LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _)
    (LinearMap.ext fun x => by simp [cylinderStart, cylinder]) W

variable (f : X ⟶ Y) (g : X ⟶ Z)

/-- The two cylinders glued along their common source. -/
abbrev doubleCylinder : EvenModule where
  carrier := Y.carrier × Z.carrier × X.carrier × X.carrier × X.carrier
  d :=
    let b := LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ
      LinearMap.snd _ Y.carrier (Z.carrier × X.carrier × X.carrier × X.carrier)
    let c := LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ
      LinearMap.snd _ Y.carrier (Z.carrier × X.carrier × X.carrier × X.carrier)
    (Y.d ∘ₗ LinearMap.fst _ _ _ + linearMap f ∘ₗ b).prod
      ((Z.d ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ + linearMap g ∘ₗ c).prod
        ((X.d ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ + b + c).prod
          ((X.d ∘ₗ b).prod (X.d ∘ₗ c))))
  d_comp_d := by
    have hX := fun x => LinearMap.congr_fun X.d_comp_d x
    have hY := fun x => LinearMap.congr_fun Y.d_comp_d x
    have hZ := fun x => LinearMap.congr_fun Z.d_comp_d x
    have hf := fun x => LinearMap.congr_fun (d_comp_linearMap f) x
    have hg := fun x => LinearMap.congr_fun (d_comp_linearMap g) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hX hY hZ hf hg
    refine LinearMap.ext fun ⟨y, z, a, b, c⟩ => ?_
    simp [hX, hY, hZ, hf, hg, ZModModule.add_self]
    abel_nf
    simp [two_smul, ZModModule.add_self]
  even_finrank := by
    simp only [Module.finrank_prod]
    exact Y.even_finrank.add (Z.even_finrank.add
      (X.even_finrank.add (X.even_finrank.add X.even_finrank)))

/-- The first cylinder in the double cylinder. -/
def doubleLeft : cylinder f ⟶ doubleCylinder f g :=
  ofChainMap ((LinearMap.fst _ _ _).prod ((0 : _ →ₗ[ZMod 2] Z.carrier).prod
    ((LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _).prod
      ((LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _).prod 0)))) (by
    refine LinearMap.ext fun ⟨y, a, b⟩ => ?_
    simp [cylinder, doubleCylinder])

/-- The second cylinder in the double cylinder. -/
def doubleRight : cylinder g ⟶ doubleCylinder f g :=
  ofChainMap ((0 : _ →ₗ[ZMod 2] Y.carrier).prod ((LinearMap.fst _ _ _).prod
    ((LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _).prod
      ((0 : _ →ₗ[ZMod 2] X.carrier).prod (LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _))))) (by
    refine LinearMap.ext fun ⟨z, a, c⟩ => ?_
    simp [cylinder, doubleCylinder])

/-- The square of the two cylinders commutes. -/
theorem cylinderStart_double :
    cylinderStart g ≫ doubleRight f g = cylinderStart f ≫ doubleLeft f g :=
  hom_ext (LinearMap.ext fun x => by
    simp [cylinderStart, doubleLeft, doubleRight, cylinder, doubleCylinder])

/-- The differential of a cochain followed by a chain map on the source. -/
theorem total_comp_linearMap {n : ℕ} {W : EvenModule} (h : X ⟶ Y)
    (a : Cochain (Fin n) Y W) (S : Finset (Fin n)) :
    total (fun T => a T ∘ₗ linearMap h) S = total a S ∘ₗ linearMap h := by
  simp only [total, LinearMap.add_comp, sum_comp, LinearMap.comp_assoc, d_comp_linearMap]

/-- **The double cylinder is a strict pushout.** -/
theorem existsUnique_doubleCylinder (W : EvenModule) (d : SimplexCategoryᵒᵖ)
    (wa : (sHom (cylinder g) W).obj d) (wb : (sHom (cylinder f) W).obj d)
    (h : CoherentNerve.sComp (CoherentNerve.constSimplex (cylinderStart g) d) wa =
      CoherentNerve.sComp (CoherentNerve.constSimplex (cylinderStart f) d) wb) :
    ∃! x : (sHom (doubleCylinder f g) W).obj d,
      CoherentNerve.sComp (CoherentNerve.constSimplex (doubleRight f g) d) x = wa ∧
        CoherentNerve.sComp (CoherentNerve.constSimplex (doubleLeft f g) d) x = wb := by
  let π : (doubleCylinder f g).carrier →ₗ[ZMod 2] (cylinder f).carrier :=
    (LinearMap.fst _ _ _).prod ((LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ
      LinearMap.snd _ _ _).prod (LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ
        LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _))
  let ρ : (doubleCylinder f g).carrier →ₗ[ZMod 2] (cylinder g).carrier :=
    (LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _).prod ((0 : _ →ₗ[ZMod 2] X.carrier).prod
      (LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ
        LinearMap.snd _ _ _))
  have hsum : ∀ m : (doubleCylinder f g).carrier →ₗ[ZMod 2] W.carrier,
      m = (m ∘ₗ linearMap (doubleLeft f g)) ∘ₗ π + (m ∘ₗ linearMap (doubleRight f g)) ∘ₗ ρ := by
    intro m
    refine LinearMap.ext fun ⟨y, z, a, b, c⟩ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ← map_add]
    refine congrArg m ?_
    simp [π, ρ, doubleLeft, doubleRight, cylinder, doubleCylinder]
  have hw : ∀ S a, (toCycle wa).val S (0, a, 0) = (toCycle wb).val S (0, a, 0) := fun S a => by
    have h' := congrFun (congrArg (fun x => (toCycle x).val) h) S
    dsimp only [toCycle] at h'
    rw [val_sComp_constSimplex_left, val_sComp_constSimplex_left] at h'
    have h'' := LinearMap.congr_fun h' a
    simpa [cylinderStart, cylinder, toCycle] using h''
  let x : Cochain (Fin (d.unop.len + 1)) (doubleCylinder f g) W := fun S =>
    (toCycle wb).val S ∘ₗ π + (toCycle wa).val S ∘ₗ ρ
  have hl : ∀ S, x S ∘ₗ linearMap (doubleLeft f g) = (toCycle wb).val S := fun S => by
    refine LinearMap.ext fun ⟨y, a, b⟩ => ?_
    simp only [x, LinearMap.add_comp, LinearMap.add_apply, LinearMap.comp_apply]
    have h₀ : ρ (linearMap (doubleLeft f g) (y, a, b)) = 0 := by
      simp [ρ, doubleLeft, cylinder, doubleCylinder]
    have h₁ : π (linearMap (doubleLeft f g) (y, a, b)) = (y, a, b) := by
      simp [π, doubleLeft, cylinder, doubleCylinder]
    rw [h₀, h₁, map_zero, add_zero]
  have hr : ∀ S, x S ∘ₗ linearMap (doubleRight f g) = (toCycle wa).val S := fun S => by
    refine LinearMap.ext fun ⟨z, a, c⟩ => ?_
    simp only [x, LinearMap.add_comp, LinearMap.add_apply, LinearMap.comp_apply]
    have h₀ : ρ (linearMap (doubleRight f g) (z, a, c)) = (z, 0, c) := by
      simp [ρ, doubleRight, cylinder, doubleCylinder]
    have h₁ : π (linearMap (doubleRight f g) (z, a, c)) = (0, a, 0) := by
      simp [π, doubleRight, cylinder, doubleCylinder]
    rw [h₀, h₁, ← hw, ← map_add]
    refine congrArg _ ?_
    simp
  have hx₀ : x ∅ = 0 := by
    simp only [x, (toCycle wa).val_empty, (toCycle wb).val_empty, LinearMap.zero_comp, add_zero]
  have hx : ∀ S, total x S = 0 := fun S => by
    rw [hsum (total x S), ← total_comp_linearMap, ← total_comp_linearMap, funext hl, funext hr,
      (toCycle wa).total_val, (toCycle wb).total_val, LinearMap.zero_comp, LinearMap.zero_comp,
      add_zero]
  refine ⟨(⟨x, hx₀, hx⟩ : Cycle _ _ d.unop),
    ⟨Cycle.ext ((val_sComp_constSimplex_left _ _).trans (funext hr)),
      Cycle.ext ((val_sComp_constSimplex_left _ _).trans (funext hl))⟩, fun x' hx' => ?_⟩
  refine Cycle.ext (funext fun S => ?_)
  obtain ⟨ha, hb⟩ := hx'
  rw [hsum (Cycle.val x' S)]
  have ha' := congrFun (congrArg (fun y => (toCycle y).val) ha) S
  have hb' := congrFun (congrArg (fun y => (toCycle y).val) hb) S
  dsimp only [toCycle] at ha' hb'
  rw [val_sComp_constSimplex_left] at ha' hb'
  dsimp only at ha' hb'
  rw [ha', hb']
  rfl

/-- The square of the two cylinders and the double cylinder. -/
def pushoutSquare : Fin 2 × Fin 2 ⥤ EvenModule :=
  squareOfMaps (cylinderStart f) (cylinderStart g) (doubleLeft f g) (doubleRight f g)
    (cylinderStart_double f g)

/-- The square of the cylinders is a pushout square of the coherent nerve. -/
theorem isPushoutSquare_pushoutSquare :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (pushoutSquare f g)))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (pushoutSquare f g))) := by
  have : ∀ y, Fibration (CoherentNerve.sPrecomp
      (SigmaInfinity.cornerMap (pushoutSquare f g) (0, 0) (0, 1)) y) :=
    fun y => by
      simp only [SigmaInfinity.cornerMap, pushoutSquare, squareOfMaps_left]
      exact fibration_sPrecomp_cylinderStart g y
  have : ∀ y, Fibration (CoherentNerve.sPrecomp
      (SigmaInfinity.cornerMap (pushoutSquare f g) (0, 0) (1, 0)) y) :=
    fun y => by
      simp only [SigmaInfinity.cornerMap, pushoutSquare, squareOfMaps_top]
      exact fibration_sPrecomp_cylinderStart f y
  refine SigmaInfinity.isPushoutSquare_strictSquare_of_strictPushout _ fun W d wa wb => ?_
  simp only [SigmaInfinity.cornerMap, pushoutSquare, squareOfMaps_left, squareOfMaps_top,
    squareOfMaps_right,
    squareOfMaps_bottom]
  exact existsUnique_doubleCylinder f g W d wa wb

/-- An edge of the coherent nerve is the edge of a morphism. -/
theorem exists_eq_ofNerve (σ : (SimplicialNerve EvenModule) _⦋1⦌) :
    ∃ (P Q : EvenModule) (h : P ⟶ Q),
      σ = (CoherentNerve.ofNerve EvenModule).app (op ⦋1⦌) (ComposableArrows.mk₁ h) :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ σ⟩

/-- **The coherent nerve has pushouts.** -/
theorem hasColimitsOfShape_horn :
    HasColimitsOfShape (Λ[2, 0] : SSet.{1}) (SimplicialNerve EvenModule) := by
  intro p
  obtain ⟨P, Y, f, hf⟩ := exists_eq_ofNerve (SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ p))
  obtain ⟨P', Z, g, hg⟩ := exists_eq_ofNerve (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ p))
  obtain rfl : P = P' := by
    have h : (SimplicialNerve EvenModule).δ 1 (SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ p)) =
        (SimplicialNerve EvenModule).δ 1 (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ p)) := by
      rw [δ_yonedaEquiv_eq_app, δ_yonedaEquiv_eq_app]
      exact congrArg (p.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l; rfl))
    rw [hf, hg] at h
    exact congrArg (fun v : (SimplicialNerve EvenModule) _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h
  let S := pushoutSquare f g
  let Sf := squareOfMaps (cylinderStart f) (𝟙 P) (cylinderEnd f) f
    (by rw [Category.id_comp, cylinderStart_end])
  let Sg := squareOfMaps (cylinderStart g) (𝟙 P) (cylinderEnd g) g
    (by rw [Category.id_comp, cylinderStart_end])
  have hside : stdSimplex.δ (1 : Fin 2) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{1})) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, stdSimplex.δ_one_eq_const,
        SSet.comp_const]
    · simp
  have hstart : ∀ T : Fin 2 × Fin 2 ⥤ EvenModule,
      stdSimplex.δ (1 : Fin 2) ▷ Δ[1] ≫ CoherentNerve.strictSquare T =
        snd _ _ ≫ SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve EvenModule).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (T.map
            (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))))) := fun T => by
    rw [hside, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) ((Equiv.eq_symm_apply _).2
      (yonedaEquiv_comp_strictSquare T _ _ rfl rfl))
  let PO := horn₂₀.isPushout.{1}.map (tensorRight (Δ[1] : SSet.{1}))
  let H : (Λ[2, 0] : SSet.{1}) ⊗ Δ[1] ⟶ SimplicialNerve EvenModule :=
    PO.desc (CoherentNerve.strictSquare Sf) (CoherentNerve.strictSquare Sg) (by
      change _ ▷ _ ≫ _ = _ ▷ _ ≫ _
      rw [hstart, hstart]
      simp only [Sf, Sg, squareOfMaps_left]
      rfl)
  have h₁ : horn₂₀.ι₀₁ ▷ Δ[1] ≫ H = CoherentNerve.strictSquare Sf := PO.inl_desc _ _ _
  have h₂ : horn₂₀.ι₀₂ ▷ Δ[1] ≫ H = CoherentNerve.strictSquare Sg := PO.inr_desc _ _ _
  have hp : AreNaturallyEquivalent (ι₀ ≫ spanCollapse ≫ CoherentNerve.strictSquare S) p := by
    refine ⟨H, horn₂₀.isPushout.hom_ext ?_ ?_, horn₂₀.isPushout.hom_ext ?_ ?_, fun v => ?_⟩
    · rw [← ι₀_comp_assoc, h₁, ← ι₀_comp_assoc, ← Category.assoc (horn₂₀.ι₀₁ ▷ Δ[1]),
        ι₀₁_spanCollapse, ← Category.assoc ι₀]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sf ι₀
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans
          (Eq.trans ?_ (yonedaEquiv_comp_strictSquare S _
            (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).symm))
      simp only [Sf, S, pushoutSquare, squareOfMaps_top]
      rfl
    · rw [← ι₀_comp_assoc, h₂, ← ι₀_comp_assoc, ← Category.assoc (horn₂₀.ι₀₂ ▷ Δ[1]),
        ι₀₂_spanCollapse, ← Category.assoc ι₀]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sg ι₀
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans
          (Eq.trans ?_ (yonedaEquiv_comp_strictSquare S _
            (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl).symm))
      simp only [Sg, S, pushoutSquare, squareOfMaps_top, squareOfMaps_left]
      rfl
    · rw [← ι₁_comp_assoc, h₁]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sf ι₁
        (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans ?_)
      rw [hf]
      simp only [Sf, squareOfMaps_bottom]
      rfl
    · rw [← ι₁_comp_assoc, h₂]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sg ι₁
        (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans ?_)
      rw [hg]
      simp only [Sg, squareOfMaps_bottom]
      rfl
    · have key : ∀ (ι : (Δ[1] : SSet.{1}) ⟶ (Λ[2, 0] : SSet.{1}))
          (T : Fin 2 × Fin 2 ⥤ EvenModule) (w : (Δ[1] : SSet.{1}) _⦋0⦌)
          (a b : Fin 2 × Fin 2) (hab : a ≤ b),
          ι ▷ Δ[1] ≫ H = CoherentNerve.strictSquare T →
          CoherentNerve.squareVertices (SSet.yonedaEquiv
            (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{1})))) 0 = a →
          CoherentNerve.squareVertices (SSet.yonedaEquiv
            (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{1})))) 1 = b →
          SSet.IsInvertibleEdge (SimplicialNerve EvenModule)
            ((CoherentNerve.ofNerve EvenModule).app (op ⦋1⦌)
              (ComposableArrows.mk₁ (T.map (homOfLE hab)))) →
          SSet.IsInvertibleEdge (SimplicialNerve EvenModule)
            (SSet.yonedaEquiv (lift (SSet.const (ι.app _ w)) (𝟙 Δ[1]) ≫ H)) := by
        intro ι T w a b hab hι ha hb hinv
        rw [← SSet.const_comp w ι, ← lift_whiskerRight, Category.assoc, hι,
          yonedaEquiv_comp_strictSquare T _ hab ha hb]
        exact hinv
      have inv' : (SimplicialNerve EvenModule).IsInvertibleEdge
          (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H)) := by
        obtain h | h | h : v.1 0 = (0 : Fin 3) ∨ v.1 0 = 1 ∨ v.1 0 = 2 :=
          (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) _
        · obtain rfl : v = horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0) :=
            Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
          refine key _ Sf _ (0, 0) (0, 1) (by decide) h₁ rfl rfl ?_
          simp only [Sf, squareOfMaps_left]
          exact isInvertibleEdge_ofNerve_id P
        · obtain rfl : v = horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1) :=
            Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
          refine key _ Sf _ (1, 0) (1, 1) (by decide) h₁ rfl rfl ?_
          simp only [Sf, squareOfMaps_right]
          exact isInvertibleEdge_cylinderEnd f
        · obtain rfl : v = horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1) :=
            Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
          refine key _ Sg _ (1, 0) (1, 1) (by decide) h₂ rfl rfl ?_
          simp only [Sg, squareOfMaps_right]
          exact isInvertibleEdge_cylinderEnd g
      exact InfinityCat.isInvertibleEdge_of_edge_eq rfl
        (InfinityCat.isInvertibleEdge_of_invStruct inv'.some)
  obtain ⟨h', x', hh₀, hh, -⟩ := InfinityCat.IsColimitCocone.exists_of_areNaturallyEquivalent
    ((isPushoutSquare_iff_isColimitCocone
      (z := CoherentNerve.strictSquare S)).1 (isPushoutSquare_pushoutSquare f g)) hp
  exact ⟨h', x', hh₀, hh⟩

/-- **The coherent nerve has all finite colimits.** -/
theorem hasFiniteColimits : SSet.HasFiniteColimits (SimplicialNerve EvenModule) :=
  InfinityCat.hasFiniteColimits_of_pushouts
    (CoherentNerve.isStronglyInitial_of_initial zero (fun _ _ => uniqueFromZero _)
      (CoherentNerve.vertexOf zero) rfl)
    (hasColimitsOfShape_of_iso_shape squareSpanIsoPushout
      (hasColimitsOfShape_of_iso_shape squareSpanIsoHorn hasColimitsOfShape_horn))

end FoundationalLemmas.DifferentialModules

end

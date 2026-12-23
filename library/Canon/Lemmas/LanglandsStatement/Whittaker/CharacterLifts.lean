import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CharacterFrame
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Cocycle
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Presentation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle

/-!
# Twisted functions and crossed functions on a torsor

Let `E` be a torsor under `G = Spec H` and `ξ` a character of `G`.  A function `d` on `E` is
twisted by `ξ` when `ξ (g) d (p g) = d (p)`.  A section of `E` over an open gives every point `p`
over it an element `g (p)` with `g (p g') = g (p) g'`, and with it a function `f` with
`ξ (g) f (p g) + a (g) = f (p)` for every crossed homomorphism `a`.  A twisted function is a
multiple of an invertible one by a function on the base.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_translationFunctions`: the functions `h (g (p))`.
* `AlgebraicGeometry.SchemeTorsor.exists_crossedFunction`: the function `f`.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_twisted_eq`: twisted functions are multiples.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ClassicalLanglands HopfAlgebra PositiveGradedBialgebra BunUnipotent.Cospan
open scoped MonObj TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z Z' : Over (Spec (CommRingCat.of k))}

/-- The functions of a point of an affine scheme with values in a scheme. -/
def pointFunctions (x : Z ⟶
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : H →ₐ[k] overSections Z.hom ⊤ :=
  (overMap x.left (Over.w x) le_top).comp (toSpecSections H)

/-- The functions of a point on an open subscheme, on the open. -/
def openFunctions {W : Z.left.Opens} (x : openOver W ⟶
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : H →ₐ[k] overSections Z.hom W :=
  AlgHom.comp
    { toRingHom := (show overSections (openOver W).hom ⊤ →+* overSections Z.hom W from
        W.topIso.hom.hom)
      commutes' := fun r ↦ by
        change ((Scheme.ΓSpecIso (.of k)).inv ≫ (W.ι ≫ Z.hom).appLE ⊤ ⊤ le_top ≫
            W.topIso.hom).hom r = ((Scheme.ΓSpecIso (.of k)).inv ≫ Z.hom.appLE ⊤ W le_top).hom r
        congr 3
        rw [← Scheme.Hom.appLE_comp_appLE W.ι Z.hom ⊤ W ⊤ le_top (by simp), Category.assoc]
        refine (congrArg (Z.hom.appLE ⊤ W le_top ≫ ·) ?_).trans (Category.comp_id _)
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
        exact (Z.left.presheaf.map_comp _ _).symm.trans (Z.left.presheaf.map_id _) }
    (pointFunctions x)

/-- The functions of a point pull back along morphisms. -/
theorem openFunctions_openRestrict (ψ : Z' ⟶ Z) {V : Z.left.Opens} {V' : Z'.left.Opens}
    (e : V' ≤ ψ.left ⁻¹ᵁ V) (x : openOver V ⟶
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    openFunctions (openRestrict ψ e ≫ x) =
      (overMap ψ.left (Over.w ψ) e).comp (openFunctions x) := by
  refine AlgHom.ext fun h ↦ ?_
  have hc : (openRestrict ψ e).left.appTop ≫ V'.topIso.hom =
      V.topIso.hom ≫ ψ.left.appLE V V' e := by
    change (ψ.left.resLE V V' e).appTop ≫ V'.topIso.hom = _
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE,
      Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
    exact (ψ.left.appLE_map _ _).trans (ψ.left.map_appLE _ _).symm
  change V'.topIso.hom
      (((openRestrict ψ e).left ≫ x.left).appLE ⊤ ⊤ le_top (toSpecSections (k := k) H h)) =
    ψ.left.appLE V V' e (V.topIso.hom (x.left.appLE ⊤ ⊤ le_top (toSpecSections (k := k) H h)))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom hc
    (x.left.appLE ⊤ ⊤ le_top (toSpecSections (k := k) H h)))
  refine congrArg V'.topIso.hom ?_
  exact (congrArg (fun f ↦ f.hom (toSpecSections (k := k) H h))
    (Scheme.Hom.appLE_comp_appLE (openRestrict ψ e).left x.left ⊤ ⊤ ⊤ le_top le_top)).symm.trans
    (congrArg (fun f ↦ f.hom (x.left.appLE ⊤ ⊤ le_top (toSpecSections (k := k) H h)))
      (show (openRestrict ψ e).left.appLE ⊤ ⊤ le_top = (openRestrict ψ e).left.appTop by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl))

/-- The functions of a point given on the whole scheme. -/
theorem openFunctions_openι (x : Z ⟶
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (W : Z.left.Opens) :
    openFunctions (k := k) (H := H) (W := W) (openι W ≫ x) =
      (overMap x.left (Over.w x) le_top).comp (toSpecSections H) := by
  refine AlgHom.ext fun h ↦ ?_
  change W.topIso.hom ((W.ι ≫ x.left).appLE ⊤ ⊤ le_top (toSpecSections (k := k) H h)) =
    x.left.appLE ⊤ W le_top (toSpecSections (k := k) H h)
  refine congrArg (fun f ↦ f.hom (toSpecSections (k := k) H h)) (?_ :
    (W.ι ≫ x.left).appLE ⊤ ⊤ le_top ≫ W.topIso.hom = x.left.appLE ⊤ W le_top)
  rw [← Scheme.Hom.appLE_comp_appLE W.ι x.left ⊤ W ⊤ le_top (by simp), Category.assoc]
  refine (congrArg (x.left.appLE ⊤ W le_top ≫ ·) ?_).trans (Category.comp_id _)
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
  exact (Z.left.presheaf.map_comp _ _).symm.trans (Z.left.presheaf.map_id _)

/-- The functions of a product of points. -/
theorem pointFunctions_mul (x y : Z ⟶
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (h : H) :
    pointFunctions (x * y) h = Algebra.TensorProduct.lift (pointFunctions x) (pointFunctions y)
      (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul h) := by
  let S := overSections Z.hom (⊤ : Z.left.Opens)
  let toS : Z ⟶ affineBase S := Over.homMk Z.left.toSpecΓ (by
    have e : CommRingCat.ofHom (algebraMap k S) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Z.hom.appTop := by
      ext r
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ Z.hom.appLE ⊤ ⊤ le_top).hom r = _
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    change Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap k S)) = Z.hom
    refine (congrArg (fun φ ↦ Z.left.toSpecΓ ≫ Spec.map φ) e).trans ?_
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp [toSpecΓ_SpecMap_ΓSpecIso_inv])
  have hf : ∀ φ : Points k H S,
      pointFunctions (toS ≫ Generators.specPointsEquiv S φ) = pointHom φ := fun φ ↦ by
    refine AlgHom.ext fun a ↦ ?_
    let ψ : CommRingCat.of H ⟶ Γ(Z.left, ⊤) := CommRingCat.ofHom (pointHom φ).toRingHom
    change (Z.left.toSpecΓ ≫ Spec.map ψ).appLE ⊤ ⊤ le_top (toSpecSections (k := k) H a) = _
    refine Eq.trans ?_
      (congrArg (fun f ↦ f.hom a) (SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap ψ))
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  have hx : ∀ z : Z ⟶ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      z = toS ≫ Generators.specPointsEquiv S (Points.ofAlgHom k H (pointFunctions z)) := fun z ↦ by
    have : IsAffine (
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
        ).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of H)))
    refine Over.OverMorphism.ext (ext_of_isAffine ?_)
    refine (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of H)).inv).1 (CommRingCat.hom_ext
      (RingHom.ext fun a ↦ ?_))
    have e := DFunLike.congr_fun (hf (Points.ofAlgHom k H (pointFunctions z))) a
    rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
    exact e.symm
  have hxy : x * y = toS ≫ Generators.specPointsEquiv S
      (Points.ofAlgHom k H (pointFunctions x) * Points.ofAlgHom k H (pointFunctions y)) :=
    (congrArg₂ (· * ·) (hx x) (hx y)).trans
      ((MonObj.comp_mul _ _ _).symm.trans (congrArg (toS ≫ ·) (map_mul _ _ _).symm))
  refine (DFunLike.congr_fun ((congrArg pointFunctions hxy).trans (hf _)) h).trans ?_
  exact pointHom_mul _ _ h

/-- The functions of a product of points on an open. -/
theorem openFunctions_mul {W : Z.left.Opens} (x y : openOver W ⟶
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (h : H) :
    openFunctions (x * y) h = Algebra.TensorProduct.lift (openFunctions x) (openFunctions y)
      (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul h) := by
  change (AlgHom.comp _ (pointFunctions (x * y))) h = _
  rw [AlgHom.comp_apply, pointFunctions_mul]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp only [Algebra.TensorProduct.lift_tmul, map_mul]; rfl

namespace SchemeTorsor

variable {Y : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- A function on a torsor twisted by a function of the group: `ξ (g) d (p g) = d (p)`. -/
def IsTwisted (ξ : H) (U : Y.left.Opens) (d : totalSections Y.hom E.proj.left U) : Prop :=
  actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U d *
      groupMap (H := H) Y.hom E.proj.left U ξ =
    projMap (H := H) Y.hom E.proj.left U d

/-- A function `f` on a torsor with `ξ (g) f (p g) + a (g) = f (p)`. -/
def IsCrossed (ξ a : H) (U : Y.left.Opens) (f : totalSections Y.hom E.proj.left U) : Prop :=
  actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U f *
        groupMap (H := H) Y.hom E.proj.left U ξ +
      groupMap (H := H) Y.hom E.proj.left U a =
    projMap (H := H) Y.hom E.proj.left U f

/-- The product `E × G` over `k`. -/
abbrev groupProdOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk (pullback.fst (E.proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫ E.proj.left ≫ Y.hom)

/-- The projection `E × G ⟶ E` over `k`. -/
abbrev groupProdFst : E.groupProdOver ⟶ E.tot :=
  Over.homMk (pullback.fst _ _) (congrArg (pullback.fst _ _ ≫ ·) (Over.w E.proj).symm)

/-- The projection `E × G ⟶ G` over `k`. -/
abbrev groupProdSnd :
    E.groupProdOver ⟶ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  Over.homMk (pullback.snd _ _) pullback.condition.symm

/-- The action `E × G ⟶ E` over `k`. -/
abbrev groupProdAct : E.groupProdOver ⟶ E.tot :=
  Over.homMk E.schemeAct (by
    change E.schemeAct ≫ E.tot.hom = _
    rw [← Over.w E.proj, ← Category.assoc, E.schemeAct_proj, Category.assoc]
    rfl)

/-- The action read on the product over `k`. -/
theorem groupProdAct_eq : E.groupProdAct = lift E.groupProdFst E.groupProdSnd ≫ E.act := by
  refine Over.OverMorphism.ext (congrArg (· ≫ E.act.left) ?_)
  refine Eq.trans ?_ (Over.lift_left E.groupProdFst E.groupProdSnd).symm
  exact pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm))

/-- **A section translates to every point**: the functions `h (g (p))` of the element of the
group carrying the section to `p`. -/
theorem exists_translationFunctions {U : Y.left.Opens} (σ : openOver U ⟶ E.tot)
    (hσ : σ ≫ E.proj = openι U) :
    ∃ Φ : H →ₐ[k] totalSections Y.hom E.proj.left U, ∀ h,
      actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U (Φ h) =
      Algebra.TensorProduct.lift ((projMap (H := H) Y.hom E.proj.left U).comp Φ)
        (groupMap (H := H) Y.hom E.proj.left U) (fun _ _ ↦ Commute.all _ _)
        (Coalgebra.comul h) := by
  obtain ⟨g, hg, -⟩ := E.existsUnique_translation
    (openRestrict (V' := E.proj.left ⁻¹ᵁ U) E.proj le_rfl ≫ σ) (openι (E.proj.left ⁻¹ᵁ U))
    (by rw [Category.assoc, hσ, openRestrict_openι])
  let q := pullback.fst (E.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom (algebraMap k H)))
  let PG := E.groupProdOver
  let p₁ : PG ⟶ E.tot := E.groupProdFst
  let p₂ := E.groupProdSnd
  let m : PG ⟶ E.tot := E.groupProdAct
  have hm : m = lift p₁ p₂ ≫ E.act := E.groupProdAct_eq
  let W' : PG.left.Opens := q ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)
  have ea : W' ≤ m.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U) :=
    (fst_preimage_eq Y.hom E.proj.left E.schemeAct E.schemeAct_proj U).le
  let p : openOver W' ⟶ openOver (E.proj.left ⁻¹ᵁ U) := openRestrict p₁ le_rfl
  let a : openOver W' ⟶ openOver (E.proj.left ⁻¹ᵁ U) := openRestrict m ea
  let x : openOver (W := E.tot) (E.proj.left ⁻¹ᵁ U) ⟶ E.tot := openRestrict E.proj le_rfl ≫ σ
  have hax : a ≫ x = p ≫ x := by
    simp only [x, ← Category.assoc]
    congr 1
    exact (openRestrict_comp _ _ _ _).trans ((openRestrict_congr (Over.OverMorphism.ext
      (f := m ≫ E.proj) (g := p₁ ≫ E.proj) E.schemeAct_proj) _ _).trans
        (openRestrict_comp _ _ _ _).symm)
  have key : a ≫ g = p ≫ g * openι W' ≫ p₂ := by
    have hp : (p ≫ x) ≫ E.proj = (a ≫ openι (E.proj.left ⁻¹ᵁ U)) ≫ E.proj := by
      rw [← hax]
      simp only [x, Category.assoc, hσ, openRestrict_openι]
    refine (E.existsUnique_translation (p ≫ x) (a ≫ openι _) hp).unique ?_ ?_
    · rw [← hax, ← hg, comp_lift_assoc]
    · have h₁ : a ≫ openι (E.proj.left ⁻¹ᵁ U) =
          lift (p ≫ openι (E.proj.left ⁻¹ᵁ U)) (openι W' ≫ p₂) ≫ E.act := by
        rw [openRestrict_openι m ea, openRestrict_openι p₁ (le_rfl : W' ≤ _), hm, comp_lift_assoc]
      rw [h₁, ← hg, comp_lift_assoc]
      exact E.action.act_mul _ _ _
  have halg : ∀ z, E.tot.hom = z → ∀ r : k,
      algebraMap k (overSections E.tot.hom (E.proj.left ⁻¹ᵁ U)) r =
        (show Γ(E.tot.left, E.proj.left ⁻¹ᵁ U) from
          algebraMap k (overSections z (E.proj.left ⁻¹ᵁ U)) r) := by
    rintro _ rfl r; rfl
  refine ⟨{ toRingHom := (show H →+* totalSections Y.hom E.proj.left U from
        (openFunctions g).toRingHom)
            commutes' := fun r ↦ ((openFunctions g).commutes r).trans
              (halg _ (Over.w E.proj).symm r) }, fun h ↦ ?_⟩
  have e := congrArg (fun y ↦ openFunctions y h) key
  simp only [openFunctions_mul] at e
  rw [show openFunctions (a ≫ g) = _ from openFunctions_openRestrict m ea g,
    show openFunctions (p ≫ g) = _ from openFunctions_openRestrict p₁ le_rfl g,
    openFunctions_openι] at e
  exact e

/-- **A section gives a function `f` with `ξ (g) f (p g) + a (g) = f (p)`** for a character `ξ`
and a crossed homomorphism `a`. -/
theorem exists_crossedFunction {U : Y.left.Opens} (σ : openOver U ⟶ E.tot)
    (hσ : σ ≫ E.proj = openι U) {ξ a : H} (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] ξ)
    (hξ0 : Coalgebra.counit (R := k) ξ = 1)
    (ha : Coalgebra.comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1) :
    ∃ f, E.IsCrossed ξ a U f := by
  obtain ⟨Φ, hΦ⟩ := E.exists_translationFunctions σ hσ
  have hinv : antipode k ξ * ξ = 1 := by
    have e := mul_antipode_rTensor_comul_apply (R := k) ξ
    rwa [hξ, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hξ0, map_one] at e
  refine ⟨-(Φ a * Φ (antipode k ξ)), ?_⟩
  unfold IsCrossed
  set A := actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U
  set P := projMap (H := H) Y.hom E.proj.left U
  set G := groupMap (H := H) Y.hom E.proj.left U
  have h₁ : A (Φ ξ) = P (Φ ξ) * G ξ := by rw [hΦ, hξ]; simp
  have h₂ : A (Φ a) = P (Φ ξ) * G a + P (Φ a) := by rw [hΦ, ha]; simp
  have hone : A (Φ (antipode k ξ)) * (P (Φ ξ) * G ξ) = 1 := by
    rw [← h₁, ← map_mul, ← map_mul, hinv, map_one, map_one]
  have hone' : P (Φ (antipode k ξ)) * P (Φ ξ) = 1 := by
    rw [← map_mul, ← map_mul, hinv, map_one, map_one]
  simp only [map_neg, map_mul, h₂]
  linear_combination (-(G a) - P (Φ a) * P (Φ (antipode k ξ))) * hone +
    P (Φ a) * A (Φ (antipode k ξ)) * G ξ * hone'

variable {E}

/-- The difference of two crossed functions is twisted. -/
theorem IsCrossed.sub {ξ a : H} {U : Y.left.Opens} {f f' : totalSections Y.hom E.proj.left U}
    (hf : E.IsCrossed ξ a U f) (hf' : E.IsCrossed ξ a U f') : E.IsTwisted ξ U (f - f') := by
  unfold IsTwisted IsCrossed at *
  rw [map_sub, map_sub, ← hf, ← hf']
  ring

/-- A crossed function moved by a twisted one is crossed. -/
theorem IsCrossed.add_twisted {ξ a : H} {U : Y.left.Opens}
    {f d : totalSections Y.hom E.proj.left U} (hf : E.IsCrossed ξ a U f)
    (hd : E.IsTwisted ξ U d) : E.IsCrossed ξ a U (f + d) := by
  unfold IsTwisted IsCrossed at *
  rw [map_add, map_add, ← hf, ← hd]
  ring

/-- A function of the base times a twisted function is twisted. -/
theorem IsTwisted.toTotal_mul {ξ : H} {U : Y.left.Opens}
    {d : totalSections Y.hom E.proj.left U} (hd : E.IsTwisted ξ U d) (r : Γ(Y.left, U)) :
    E.IsTwisted ξ U (SquareRoot.toTotal Y.hom E.proj.left U r * d) := by
  unfold IsTwisted at *
  rw [map_mul, map_mul, ← hd,
    show projMap (H := H) Y.hom E.proj.left U (SquareRoot.toTotal Y.hom E.proj.left U r) =
      actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U
        (SquareRoot.toTotal Y.hom E.proj.left U r) from (actMap_app _ _ _ _ U r).symm]
  ring

/-- Crossed functions restrict. -/
theorem IsCrossed.res {ξ a : H} {U U' : Y.left.Opens} (h : U' ≤ U)
    {f : totalSections Y.hom E.proj.left U} (hf : E.IsCrossed ξ a U f) :
    E.IsCrossed ξ a U' (totalRes Y.hom E.proj.left h f) := by
  unfold IsCrossed at *
  have hg : ∀ b : H, groupMap (H := H) Y.hom E.proj.left U' b =
      productRes Y.hom E.proj.left h (groupMap (H := H) Y.hom E.proj.left U b) := fun b ↦ by
    refine (Eq.trans (overMap_comp (pullback.snd (E.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom
      (algebraMap k H)))) pullback.condition.symm (𝟙 _) (Category.id_comp _) le_top
      (fun _ hx => h hx) (toSpecSections H b)) ?_).symm
    exact overMap_congr (Category.id_comp _) _ pullback.condition.symm _ _ _
  rw [actMap_res, projMap_res, hg ξ, hg a, ← map_mul, ← map_add, hf]

/-- **A twisted function is a unique multiple of an invertible one by a function on the base.** -/
theorem existsUnique_twisted_eq {ξ : H} {U : Y.left.Opens}
    {d e e' : totalSections Y.hom E.proj.left U} (hd : E.IsTwisted ξ U d)
    (he : E.IsTwisted ξ U e) (hee : e * e' = 1) :
    ∃! r, d = SquareRoot.toTotal Y.hom E.proj.left U r * e := by
  have hT := isTorsorAction_of_schemeTorsor E E.schemeAct rfl E.schemeAct_proj
  unfold IsTwisted at *
  obtain ⟨r, hr, huniq⟩ := hT.existsUnique_toTotal U (d * e') (by
    set A := actMap Y.hom E.proj.left E.schemeAct E.schemeAct_proj U
    set P := projMap (H := H) Y.hom E.proj.left U
    set G := groupMap (H := H) Y.hom E.proj.left U
    have h1 : A e * A e' = 1 := by rw [← map_mul, hee, map_one]
    have h2 : P e * P e' = 1 := by rw [← map_mul, hee, map_one]
    have he' : A e' = G ξ * P e' := by
      linear_combination (-(A e')) * h2 - A e' * P e' * he + G ξ * P e' * h1
    rw [map_mul, map_mul, he', ← hd]
    ring)
  refine ⟨r, ?_, fun r' (hr' : d = _) ↦ huniq r' ?_⟩
  · change d = _
    rw [hr, mul_assoc, mul_comm e', hee, mul_one]
  · change _ = d * e'
    rw [hr', mul_assoc, hee, mul_one]

end SchemeTorsor

end AlgebraicGeometry

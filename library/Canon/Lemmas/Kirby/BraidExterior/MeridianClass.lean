/-
Classes of link exteriors given by their values on the meridians.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses.Basic
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Kirby.BraidExterior.Diffeomorph
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Classes of link exteriors

The first homology of the exterior of a link in the 3-sphere is free on the meridians: a
homomorphism out of it is given by its values on them, which are arbitrary.  In particular there
is one class which is one on every meridian, and diffeomorphisms of exteriors which carry
meridians onto meridians preserve it.

* `Knot.Tube.meridianH1`: the class of a meridian in the homology of the exterior.
* `Knot.Tube.existsUnique_hom_meridianH1`: classes from their values on the meridians.
* `Knot.Tube.SameExterior.exists_homeomorph`: the correspondence preserves these classes.
-/

open scoped Manifold ContDiff
open Metric Set SingularHomology FundamentalGroup

noncomputable section

namespace Knot.Tube

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n m : ℕ} {L : Link (𝓡 3) S3 n}

/-- The meridian `z ↦ T i (0, z)` as a curve in the exterior. -/
def exteriorMeridian (T : Tube L) (i : Fin n) : C(Circle, ↥T.exterior) where
  toFun z :=
    ⟨T i (0, (z : ℂ)), fun h => (Circle.norm_coe z).not_lt (T.apply_mem_openTube_iff.1 h)⟩
  continuous_toFun := ((T.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _

/-- The homology class of a meridian in the exterior. -/
def meridianH1 (T : Tube L) (i : Fin n) : integralH1 ↥T.exterior :=
  integralH1.map (T.exteriorMeridian i)
    integralH1.circleGenerator

/-- In the complement of the link the class of a meridian is that of the meridian loop of its
boundary torus, carried to any base point. -/
theorem map_exteriorInclusion_meridianH1 (T : Tube L) (i : Fin n) {y₀ : L.complement}
    (P : Path (T.basePoint i) y₀) :
    integralH1.map T.exteriorInclusion (T.meridianH1 i) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y₀
        (Additive.ofMul (fundamentalGroupMulEquivOfPath P
          (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))))) := by
  let ℓ : C(Circle, L.complement) := T.exteriorInclusion.comp (T.exteriorMeridian i)
  obtain ⟨q, hq⟩ : RepresentsLoop (fundamentalGroupMulEquivOfPath P
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))) ℓ := by
    refine (representsLoop_mulEquivOfPath_iff P).2 (representsLoop_fromPath _ ℓ fun t => ?_)
    apply Subtype.ext
    rw [T.coe_torusLoop]
    show T i (0, _) = _
    simp [Circle.coe_exp]
  rw [meridianH1, ← integralH1.map_comp_apply]
  refine (Hurewicz.loopClass_map _ ℓ _ _).trans ?_
  rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q]
  exact congrArg _ (congrArg _ hq.symm)

/-- **Classes of the exterior of a link in the 3-sphere**: exactly one homomorphism out of the
first homology takes given values on the meridians. -/
theorem existsUnique_hom_meridianH1 (T : Tube L) {G : Type*} [AddCommGroup G] (a : Fin n → G) :
    ∃! c : integralH1 ↥T.exterior →+ G, ∀ i, c (T.meridianH1 i) = a i := by
  classical
  have : PathConnectedSpace L.complement := L.pathConnectedSpace_complement_sphere
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  choose χ hχ hχne hχk hχnull hχl using fun b => T.exists_monoidHom_torusLoop_sphere P b
  let ξ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
    ∏ b, (AddMonoidHom.toMultiplicative (zmultiplesHom G (a b))).comp (χ b)
  have hξ : ∀ i, ξ (fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))) =
        Multiplicative.ofAdd (a i) := by
    intro i
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
    · simp [hχ]
    · intro b _ hb
      simp [hχne b i hb.symm]
    · simp
  let e :=
    Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y₀
  let c : integralH1 ↥T.exterior →+ G :=
    ((MonoidHom.toAdditiveLeft (Abelianization.lift ξ)).comp e.symm.toAddMonoidHom).comp
      (integralH1.map T.exteriorInclusion).toAddMonoidHom
  have hc : ∀ i, c (T.meridianH1 i) = a i := fun i => by
    show MonoidHom.toAdditiveLeft (Abelianization.lift ξ)
      (e.symm (integralH1.map T.exteriorInclusion (T.meridianH1 i))) = a i
    rw [T.map_exteriorInclusion_meridianH1 i (P i),
      ← Hurewicz.hurewiczAddEquiv_apply, AddEquiv.symm_apply_apply]
    exact congrArg Multiplicative.toAdd ((Abelianization.lift_apply_of ξ _).trans (hξ i))
  refine ⟨c, hc, fun d hd => ?_⟩
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hρ : ∀ x, integralH1.map T.exteriorRetraction (integralH1.map T.exteriorInclusion x) =
      x := fun x => by
    rw [← integralH1.map_comp_apply,
      show T.exteriorRetraction.comp T.exteriorInclusion = ContinuousMap.id _ from
        ContinuousMap.ext T.exteriorRetraction_exteriorInclusion,
      integralH1.map_id, LinearMap.id_apply]
  let δ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
    AddMonoidHom.toMultiplicativeRight (((d - c).comp
      (integralH1.map T.exteriorRetraction).toAddMonoidHom).comp
        (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y₀))
  have hδ := T.eq_one_of_forall_torusLoop δ P fun i => by
    show Multiplicative.ofAdd ((d - c) (integralH1.map T.exteriorRetraction _)) = 1
    rw [← T.map_exteriorInclusion_meridianH1 i (P i), hρ, AddMonoidHom.sub_apply, hd, hc,
      sub_self]
    rfl
  refine sub_eq_zero.1 (AddMonoidHom.ext fun x => ?_)
  obtain ⟨u, hu⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv y₀ (integralH1.map T.exteriorInclusion x)
  rw [← hρ x, ← hu]
  exact congrArg Multiplicative.toAdd (hδ u.toMul)

/-- The diffeomorphism of a pair of tubes with the same exterior restricts to a homeomorphism of
the exteriors which takes meridian classes to meridian classes, so it carries the class which is
one on every meridian to the same class. -/
theorem SameExterior.exists_homeomorph {L' : Link (𝓡 3) S3 m} {T : Tube L} {T' : Tube L'}
    (h : T.SameExterior T') :
    ∃ (e : Fin m ≃ Fin n) (f : ↥T.exterior ≃ₜ ↥T'.exterior),
      (∀ i, integralH1.map (f : C(↥T.exterior, ↥T'.exterior)) (T.meridianH1 (e i)) =
        T'.meridianH1 i) ∧
      ∀ {G : Type} [AddCommGroup G] (a : G) (c : integralH1 ↥T.exterior →+ G)
        (c' : integralH1 ↥T'.exterior →+ G),
        (∀ i, c (T.meridianH1 i) = a) → (∀ i, c' (T'.meridianH1 i) = a) →
        c'.comp (integralH1.map (f : C(↥T.exterior, ↥T'.exterior))).toAddMonoidHom = c := by
  obtain ⟨e, Φ, -, hext, -, hmer⟩ := h.exists_diffeomorph
  let f : ↥T.exterior ≃ₜ ↥T'.exterior :=
    (Φ.toHomeomorph.image T.exterior).trans (Homeomorph.setCongr hext)
  have hf : ∀ i, integralH1.map (f : C(↥T.exterior, ↥T'.exterior)) (T.meridianH1 (e i)) =
      T'.meridianH1 i := fun i => by
    have hcomp : (f : C(↥T.exterior, ↥T'.exterior)).comp (T.exteriorMeridian (e i)) =
        T'.exteriorMeridian i :=
      ContinuousMap.ext fun z => Subtype.ext (hmer i _ (Circle.norm_coe z).le)
    rw [meridianH1, ← integralH1.map_comp_apply, hcomp]
    rfl
  refine ⟨e, f, hf, fun a c c' hc hc' => ?_⟩
  refine (T.existsUnique_hom_meridianH1 fun _ => a).unique (fun i => ?_) hc
  obtain ⟨j, rfl⟩ := e.surjective i
  show c' (integralH1.map (f : C(↥T.exterior, ↥T'.exterior)) (T.meridianH1 (e j))) = a
  rw [hf, hc']

end Knot.Tube

end

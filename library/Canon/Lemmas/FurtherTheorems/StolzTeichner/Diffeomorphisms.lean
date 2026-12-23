/-
Topological field theories of dimension 0|1 and all morphisms of families.
-/
import Canon.Lemmas.Supergeometry.ConnectedValues
import Canon.Lemmas.Supergeometry.OddTangentUniversal
import Canon.FurtherTheorems.StolzTeichner.TopologicalTheory

/-!
# Topological field theories and families without a Euclidean structure

A morphism from the family `T × ℝ^{0|1}` to `S × ℝ^{0|1}` over a map `f : T → S` of the parameters
sends the odd coordinate `θ` to `η + θ a`, for an odd function `η` and an even function `a` on `T`.
It is invertible on the fibres if `a` is invertible, and an isometry if moreover `a ^ 2 = 1`.

## Main results

* `FurtherTheorems.StolzTeichner.exists_topologicalTheory_onPath_iff`: the values of topological field
  theories are the functions of families that are natural for all these morphisms.
-/

open CategoryTheory Supermanifold TopologicalSpace
open SuperCommAlgebra (ThetaPair OddIsometry)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.StolzTeichner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S T : Supermanifold.{u}}

/-- A family of odd paths after the morphism of odd lines that sends `θ` to `y`. -/
theorem comp_toOddLine (P : OddPath I X S) (f : Supermanifold.Hom T S)
    (y : ((oddLine T).functions ⊤).oddPart)
    (h₀ : (T.functions ⊤).parity (ThetaPair.const y.1) = -ThetaPair.const y.1)
    (h₁ : (T.functions ⊤).parity (ThetaPair.coeff y.1) = ThetaPair.coeff y.1) :
    ((SheafMap.ofOddPath P).comp (toOddLine (f.comp (oddLineProj T)) y)).toOddPath =
      dilate ((P.comp f).reparam (.ofParts 1 (ThetaPair.const y.1) (map_one _) (one_mul 1) h₀))
        (ThetaPair.coeff y.1) h₁ := by
  refine OddPath.ext_pullback rfl (heq_of_eq (funext fun V => AlgHom.ext fun φ => ?_))
  refine ThetaPair.ext rfl ?_
  let W := Opens.comap (P.comp f).toContinuousMap V
  let d : T.functions W := f.pullback _ (ThetaPair.coeff (P.pullback V φ))
  let r (z : T.functions ⊤) : T.functions W := T.restrict le_top z
  change 0 + (r (ThetaPair.coeff y.1) * d + (T.functions W).parity (r (ThetaPair.const y.1)) * 0) =
    r (ThetaPair.coeff y.1) * (r 1 * d)
  rw [show r 1 = 1 from map_one (T.restrict _).toAlgHom, mul_zero, add_zero, zero_add, one_mul]

/-- A morphism of odd lines over `f` that sends `θ` to `η + θ a` changes a family of odd paths to
the one pulled back along `f`, moved by `η` and dilated by `a`. -/
theorem comp_eq_dilate (P : OddPath I X S) {f : Supermanifold.Hom T S}
    {h : Supermanifold.Hom (oddLine T) (oddLine S)} {a : T.functions ⊤}
    (hf : (oddLineProj S).comp h = f.comp (oddLineProj T))
    (ha : ThetaPair.coeff (h.onGlobal (oddTheta ⊤)) = a) :
    ∃ (g : OddIsometry (T.functions ⊤)) (ha : (T.functions ⊤).parity a = a), g.sign = 1 ∧
      ((SheafMap.ofOddPath P).comp h).toOddPath = dilate ((P.comp f).reparam g) a ha := by
  subst ha
  let x := h.onGlobal (oddTheta ⊤)
  have hx : ((oddLine T).functions ⊤).parity x = -x :=
    (h.onGlobal.map_parity _).symm.trans ((congrArg h.onGlobal (oddTheta_mem ⊤)).trans
      (map_neg h.onGlobal.toAlgHom _))
  have h₀ : (T.functions ⊤).parity (ThetaPair.const x) = -ThetaPair.const x :=
    congrArg ThetaPair.const hx
  have h₁ : (T.functions ⊤).parity (ThetaPair.coeff x) = ThetaPair.coeff x :=
    neg_injective (congrArg ThetaPair.coeff hx)
  have hh : h = toOddLine (f.comp (oddLineProj T)) ⟨x, hx⟩ :=
    oddLine_hom_ext (hf.trans (oddLineProj_comp_toOddLine _ _).symm)
      (toOddLine_onGlobal _ ⟨x, hx⟩).symm
  exact ⟨.ofParts 1 (ThetaPair.const x) (map_one _) (one_mul 1) h₀, h₁, rfl,
    (congrArg (fun k => ((SheafMap.ofOddPath P).comp k).toOddPath) hh).trans
      (comp_toOddLine P f ⟨x, hx⟩ h₀ h₁)⟩

/-- **Topological field theories do not need a Euclidean structure**: functions `v P` on the
parameters of the families `P : S × ℝ^{0|1} → X` are the values of a topological field theory of
degree `n` exactly when they are natural for all morphisms of families that are invertible on the
fibres, and not for isometries only.  A morphism over `f` that sends `θ` to `η + θ a` multiplies
them by `a ^ n`. -/
theorem exists_topologicalTheory_onPath_iff {n : ℤ}
    (v : ∀ {S : Supermanifold.{u}}, OddPath I X S → S.functions ⊤) :
    (∃ Φ : TopologicalTheory n I X, ∀ {S : Supermanifold.{u}} (P : OddPath I X S),
      Φ.onPath P = v P) ↔
      ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S)
        (h : Supermanifold.Hom (oddLine T) (oddLine S)) (a : (T.functions ⊤)ˣ),
        (oddLineProj S).comp h = f.comp (oddLineProj T) →
        ThetaPair.coeff (h.onGlobal (oddTheta ⊤)) = (a : T.functions ⊤) →
          v ((SheafMap.ofOddPath P).comp h).toOddPath =
            (a ^ n : (T.functions ⊤)ˣ) * f.onGlobal (v P) := by
  refine ⟨fun ⟨Φ, hΦ⟩ S T P f h a hf ha => ?_, fun hv => ?_⟩
  · obtain ⟨g, ha, hg, e⟩ := comp_eq_dilate P hf ha
    rw [e, ← hΦ, ← hΦ, Φ.value_dilate T _ a ha, Φ.onPath_comp_reparam P f g, hg, one_pow, one_mul]
  have hr : ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S)
      (g : OddIsometry (T.functions ⊤)),
      v ((P.comp f).reparam g) = g.sign ^ n.natAbs * f.onGlobal (v P) := by
    intro S T P f g
    let a : (T.functions ⊤)ˣ := ⟨g.sign, g.sign, g.sign_mul_sign, g.sign_mul_sign⟩
    have hn : (a ^ n : (T.functions ⊤)ˣ) = a ^ n.natAbs := by
      rcases Int.natAbs_eq n with h | h
      · conv_lhs => rw [h, zpow_natCast]
      · conv_lhs => rw [h, zpow_neg, zpow_natCast, ← inv_pow]
        rfl
    refine (hv P f (oddLineMap f g) a (oddLineProj_comp_map f g)
      (congrArg ThetaPair.coeff (oddLineMap_onGlobal f g))).trans ?_
    rw [hn, Units.val_pow_eq_pow_val]
  have hc : ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S),
      v (P.comp f) = f.onGlobal (v P) := by
    intro S T P f
    have h := hr P f 1
    rwa [OddPath.reparam_one, OddIsometry.sign_one, one_pow, one_mul] at h
  have hi : ∀ {S : Supermanifold.{u}} (P : OddPath I X S) (g : OddIsometry (S.functions ⊤)),
      v (P.reparam g) = g.sign ^ n.natAbs * v P := fun {S} P g =>
    (hr P (.id S) g).trans (congrArg (_ * ·) (S.restrict_refl _ _))
  have ho : ∀ {S : Supermanifold.{u}} (P : OddPath I X S),
      (EuclideanFieldTheory.ofConnected n v hc hi).onPath P = v P :=
    fun P => EuclideanFieldTheory.ofConnected_onPath hc hi P
  refine ⟨⟨.ofConnected n v hc hi, fun S P a ha => ?_⟩, ho⟩
  have h₀ : (S.functions ⊤).parity 0 = -0 := (map_zero _).trans neg_zero.symm
  let y : ((oddLine S).functions ⊤).oddPart :=
    ⟨ThetaPair.mk 0 (a : S.functions ⊤), ThetaPair.ext h₀ (congrArg Neg.neg ha)⟩
  have e : dilate P (a : S.functions ⊤) ha = ((SheafMap.ofOddPath P).comp
      (toOddLine ((Supermanifold.Hom.id S).comp (oddLineProj S)) y)).toOddPath := by
    refine Eq.trans ?_ (comp_toOddLine P (.id S) y h₀ ha).symm
    exact congrArg (fun Q => dilate Q (a : S.functions ⊤) ha) P.reparam_one.symm
  rw [ho, ho, e]
  refine (hv P (.id S) _ a (oddLineProj_comp_toOddLine _ _)
    (congrArg ThetaPair.coeff (toOddLine_onGlobal _ y))).trans ?_
  exact congrArg (_ * ·) (S.restrict_refl _ _)

end FurtherTheorems.StolzTeichner

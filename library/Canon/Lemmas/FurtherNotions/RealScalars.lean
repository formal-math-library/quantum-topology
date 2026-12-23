import Canon.Lemmas.Supergeometry.FreeGenerator
import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars

/-!
# Families of real vector spaces

Over the real numbers the tensor products and the free families of `FurtherNotions.Scalars` are those of
the families of real vector spaces.

## Main results

* `FurtherNotions.Scalars.isTensor_real_iff`: tensor products.
* `FurtherNotions.Scalars.isFreeOn_real_iff`: families that are free on one section.
-/

open TopologicalSpace Supermanifold ModuleSheaf

noncomputable section

universe u

namespace FurtherNotions.Scalars

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S} {s : Scalars ℝ V} {s' : Scalars ℝ V'}
  {t : Scalars ℝ W} {m : Bilinear V V' W} {e : V.sections ⊤}

instance : Subsingleton (Scalars ℝ V) :=
  ⟨fun _ _ => Scalars.ext (funext fun _ => Subsingleton.elim _ _)⟩

theorem isLinear_real (L : Operator V W) : s.IsLinear t L := fun U c x => by
  rw [s.app_real, t.app_real, map_smul]

theorem isBilinear_real (b : Bilinear V V' W) : s.IsBilinear s' t b := fun U c x y =>
  ⟨by rw [s.app_real, t.app_real, map_smul, LinearMap.smul_apply], act_real b s' t U x c y⟩

theorem isTensor_real_iff : s.IsTensor s' t m ↔ m.IsTensor := by
  refine ⟨fun h W' b => ?_, fun h => ⟨isBilinear_real m, fun W' t' b _ => ?_⟩⟩
  · simpa only [isLinear_real, true_and] using h.2 W' (.real W') b (isBilinear_real b)
  · simpa only [isLinear_real, true_and] using h W' b

theorem IsTensor.real (h : s.IsTensor s' t m) : m.IsTensor :=
  isTensor_real_iff.1 h

theorem IsTensor.of_real (h : m.IsTensor) : s.IsTensor s' t m :=
  isTensor_real_iff.2 h

theorem IsFreeOn.of_real (h : V.IsFreeOn e) (hp : V.parity ⊤ e = e) : s.IsFreeOn e :=
  ⟨hp, fun W t w hw => by
    simp only [isLinear_real, true_and]
    exact ⟨h.lift hp hw, h.lift_self hp hw, fun L hL =>
      h.operator_ext (hL.trans (h.lift_self hp hw).symm)⟩⟩

theorem IsFreeOn.real (h : s.IsFreeOn e) : V.IsFreeOn e := fun U => by
  let := functionsTopology S U
  have key {W : ModuleSheaf S} {w : W.sections ⊤} (hw : W.parity ⊤ w = w) :
      ∃! L : Operator V W, L.app ⊤ e = w := by
    simpa only [isLinear_real, true_and] using h.2 W (.real W) w hw
  obtain ⟨L, hL₁, -⟩ := key (W := functionsSheaf S) (map_one (S.functions ⊤).parity)
  have h₁ : (smulOperator V e h.1).comp L = .id V := (key h.1).unique
    ((congrArg ((smulOperator V e h.1).app ⊤) hL₁).trans (smulOperator_one h.1)) rfl
  have h₂ (a : S.functions U) : L.app U (a • V.restrict le_top e) = a := by
    refine (L.map_smul U a _).trans ((congrArg (a • ·) ((L.natural le_top e).trans
      (congrArg ((functionsSheaf S).restrict le_top) hL₁))).trans ?_)
    exact (congrArg (a * ·) (map_one (S.restrict le_top).toAlgHom)).trans (mul_one a)
  exact (Homeomorph.mk ⟨_, L.app U, h₂, fun x =>
      congrArg (fun L : Operator V V => L.app U x) h₁⟩
    ((V.continuous_smul U).comp (continuous_id.prodMk continuous_const))
      (L.continuous U)).isHomeomorph

theorem isFreeOn_real_iff : s.IsFreeOn e ↔ V.parity ⊤ e = e ∧ V.IsFreeOn e :=
  ⟨fun h => ⟨h.1, h.real⟩, fun h => .of_real h.2 h.1⟩

end FurtherNotions.Scalars

end

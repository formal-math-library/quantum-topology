import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars

/-!
# Conjugate complex structures

A family of complex vector spaces has a conjugate: numbers multiply its sections as their conjugates
did.  Tensor products of conjugates are conjugate to the tensor product, and the conjugate of a free
family is free.

## Main definitions

* `FurtherNotions.Scalars.conj`: the multiplication by the conjugate numbers.
-/

open TopologicalSpace Supermanifold ModuleSheaf

noncomputable section

universe u

namespace FurtherNotions.Scalars

variable {𝕜 : Type} [RCLike 𝕜] {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}

/-- The multiplication by the conjugate numbers. -/
def conj (s : Scalars 𝕜 V) : Scalars 𝕜 V where
  app U := (s.app U).comp RCLike.conjAe.toAlgHom
  continuous U _ := s.continuous U _
  natural h _ := s.natural h _
  app_smul U _ := s.app_smul U _
  app_parity U _ := s.app_parity U _

theorem conj_app (s : Scalars 𝕜 V) (U c x) : s.conj.app U c x = s.app U (starRingEnd 𝕜 c) x :=
  rfl

/-- Operators from a conjugate family are linear if they are so into the conjugate of the target. -/
theorem isLinear_conj {s : Scalars 𝕜 V} {t : Scalars 𝕜 W} {L : Operator V W} :
    s.conj.IsLinear t L ↔ s.IsLinear t.conj L := by
  refine ⟨fun h U c x => ?_, fun h U c x => ?_⟩
  · simpa only [conj_app, RCLike.conj_conj] using h U (starRingEnd 𝕜 c) x
  · simpa only [conj_app, RCLike.conj_conj] using h U (starRingEnd 𝕜 c) x

theorem IsTensor.conj {s : Scalars 𝕜 V} {s' : Scalars 𝕜 V'} {t : Scalars 𝕜 W}
    {m : Bilinear V V' W} (h : s.IsTensor s' t m) : s.conj.IsTensor s'.conj t.conj m := by
  refine ⟨fun U c => h.1 U _, fun W' t' b hb => ?_⟩
  simp only [isLinear_conj]
  exact h.2 W' t'.conj b fun U c x y => by
    simpa only [conj_app, RCLike.conj_conj] using hb U (starRingEnd 𝕜 c) x y

theorem IsFreeOn.conj {s : Scalars 𝕜 V} {e : V.sections ⊤} (h : s.IsFreeOn e) :
    s.conj.IsFreeOn e :=
  ⟨h.1, fun W t w hw => by
    simp only [isLinear_conj]
    exact h.2 W t.conj w hw⟩

end FurtherNotions.Scalars

end

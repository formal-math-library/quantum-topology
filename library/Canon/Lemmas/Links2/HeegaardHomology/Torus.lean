/-
The first homology of Heegaard diagrams on the torus.
-/
import Canon.Lemmas.Links2.HeegaardHomology.CurveClass
import Mathlib.Data.ZMod.Basic

/-!
# Heegaard diagrams on the torus

The quotient of the first homology of the torus by the classes of closed curves, in terms of the
winding numbers of the curves.

## Main results

* `Published2.HeegaardHomology.nonempty_torusQuotient_equiv`
* `Published2.HeegaardHomology.nonempty_quotient_equiv_zmod`
-/

noncomputable section

open Set FundamentalGroup

namespace Published2.HeegaardHomology

/-- The quotient by the classes of curves on the torus, by winding numbers. -/
theorem nonempty_torusQuotient_equiv {ι : Type*} (γ : ι → C(Circle, Circle × Circle))
    (v : ι → ℤ × ℤ) (h : ∀ k, Torus.loopClass (γ k) = ![(v k).1, (v k).2]) :
    Nonempty ((H1 (Circle × Circle) ⧸ AddSubgroup.closure (range fun k =>
      (Homology.hurewiczMap (γ k 1) (fromPath (.mk (circleLoop (γ k))))).toAdd)) ≃+
        (ℤ × ℤ) ⧸ AddSubgroup.closure (range v)) := by
  obtain ⟨E, hE⟩ := exists_torusHomologyEquiv
  refine ⟨QuotientAddGroup.congr _ _ E ?_⟩
  rw [AddMonoidHom.map_closure, ← range_comp]
  refine congrArg AddSubgroup.closure (congrArg range (funext fun k => (hE _).trans ?_))
  rw [h]
  rfl

/-- The quotient of `ℤ × ℤ` by `(1, 0)` and `(p, q)`. -/
theorem nonempty_quotient_equiv_zmod {ι : Type*} (v : ι → ℤ × ℤ) (p q : ℤ)
    (h : range v = {(1, 0), (p, q)}) :
    Nonempty ((ℤ × ℤ) ⧸ AddSubgroup.closure (range v) ≃+ ZMod q.natAbs) := by
  let f : ℤ × ℤ →+ ZMod q.natAbs := (Int.castAddHom _).comp (AddMonoidHom.snd ℤ ℤ)
  have hf : Function.Surjective f :=
    (ZMod.intCast_surjective (n := q.natAbs)).comp Prod.snd_surjective
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ?_).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩
  rw [h]
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) fun x hx => ?_
  · rintro _ (rfl | rfl) <;> simp [f, AddMonoidHom.mem_ker, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · obtain ⟨k, hk⟩ : q ∣ x.2 := by
      simpa [f, AddMonoidHom.mem_ker, ZMod.intCast_zmod_eq_zero_iff_dvd] using hx
    have hx : x = (x.1 - k * p) • ((1 : ℤ), (0 : ℤ)) + k • (p, q) :=
      Prod.ext (by simp) (by simp [hk, mul_comm])
    rw [hx]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)

end Published2.HeegaardHomology

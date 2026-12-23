import Canon.Bridge.Proofs.Knot.Menasco.UnknotOfLongitude
import Canon.Manifold3.TorusDecomposition.Proofs.LoopClass

/-!
# Curves on the boundary of a solid torus

## Main results

* `FurtherTheorems.ZeroSurgery.nullhomotopic_or_winds_once`: a simple closed curve that is
  null-homologous off the core is trivial or runs once along the core.
-/

noncomputable section

open Set Function Topology Canon

namespace FurtherTheorems.ZeroSurgery

/-- A simple closed curve on the boundary of a solid torus in the sphere that is null-homologous off
the core is null-homotopic on the torus or runs once along the core. -/
theorem nullhomotopic_or_winds_once {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (α : C(Circle, Torus)) (hα : Injective α)
    (hnull : IsNullHomologousCurve (hτ.torusToCompl.comp α)) :
    α.Nullhomotopic ∨ ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (ContinuousMap.fst.comp α).Homotopic ⟨(· ^ n), continuous_zpow n⟩ := by
  obtain ⟨p, q, hpq⟩ := exists_homotopic_torusCurve α
  obtain ⟨k, hk⟩ := hτ.exists_isNullHomologousCurve_torusCurve
  let f : FundamentalGroup Torus 1 →*
      Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1)) :=
    Abelianization.of.comp (FundamentalGroup.mapOfEq hτ.torusToCompl rfl)
  have key (a b : ℤ) : IsNullHomologousCurve (hτ.torusToCompl.comp (torusCurve a b)) ↔
      f (torusBaseClass a b) = 1 := by
    have hb : hτ.torusToCompl (torusCurve a b 1) = hτ.torusToCompl 1 :=
      congrArg hτ.torusToCompl (by simp [torusCurve, Prod.ext_iff])
    have e := mapOfEq_torusBaseClass hτ.torusToCompl (hτ.torusToCompl.comp (torusCurve a b))
      a b (fun _ => rfl) hb.symm
    have h (y) (hy : hτ.torusToCompl 1 = y) : Abelianization.of
        (FundamentalGroup.mapOfEq hτ.torusToCompl hy (torusBaseClass a b)) = 1 ↔
          f (torusBaseClass a b) = 1 := by subst hy; rfl
    rw [← h _ hb.symm, e]
    rfl
  have hpk : p = q * k := by
    by_contra hne
    refine hτ.not_isNullHomologousCurve_meridianPower (sub_ne_zero.2 hne) ?_
    have h0 : f (torusBaseClass (p - q * k) 0) = 1 := by
      rw [show torusBaseClass (p - q * k) 0 = torusBaseClass p q * torusBaseClass k 1 ^ (-q) by
        rw [torusBaseClass_zpow, torusBaseClass_mul]; congr 1 <;> ring, map_mul, map_zpow,
        (key k 1).1 hk, (key p q).1 (hnull.of_homotopic
          ((ContinuousMap.Homotopic.refl _).comp hpq)), one_zpow, one_mul]
    convert (key _ _).2 h0 using 1
    exact ContinuousMap.ext fun z => by simp [IsTube.meridianPower, torusCurve]
  by_cases h1 : curveClass α = 1
  · exact .inl (nullhomotopic_of_curveClass_eq_one α h1)
  refine .inr ⟨q, ?_, (ContinuousMap.Homotopic.refl _).comp hpq⟩
  obtain ⟨P, hP⟩ := exists_mulEquiv_of_homotopic hpq.symm (x := (1 : Circle)) (y := (1 : Torus))
    (by simp [torusCurve, Prod.ext_iff]) rfl
  refine curveClass_torus_primitive α hα h1
    (FundamentalGroup.fundamentalGroupMulEquivOfPath P (torusBaseClass k 1)) q ?_
  rw [← map_zpow, torusBaseClass_zpow, mul_one, ← hpk]
  refine (hP (FundamentalGroup.fromPath ⟦circlePath⟧)).trans ?_
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

end FurtherTheorems.ZeroSurgery

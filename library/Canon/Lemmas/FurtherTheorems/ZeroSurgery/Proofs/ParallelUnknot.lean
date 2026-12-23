import Canon.Bridge.Proofs.Knot.ExteriorInjective

/-!
# Null-homotopic parallels of a knot

A parallel of a knot that is null-homotopic off another parallel bounds a disc there, so the knot is
an unknot: its longitude dies in the fundamental group of the exterior.

## Main results

* `FurtherTheorems.ZeroSurgery.isUnknotInSphere_of_nullhomotopic_parallel`
-/

noncomputable section

open Set Metric Topology Canon Canon.SolidTorus

namespace FurtherTheorems.ZeroSurgery

/-- If a parallel of the core of an open solid torus in the sphere is null-homotopic off another
parallel, the core is an unknot. -/
theorem isUnknotInSphere_of_nullhomotopic_parallel {f : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) {w : ℂ} (hw : w ≠ 0) {A : Set SphereThree}
    (hA : ∀ z, f (z, w) ∉ A) (c : C(Circle, A)) (hc : ∀ z, (c z : SphereThree) = f (z, w / 2))
    (hnull : c.Nullhomotopic) : IsUnknotInSphere (range fun z => f (z, 0)) := by
  -- a tube about the second parallel with the first one on its boundary
  have hg : IsOpenEmbedding fun p : Circle × ℂ => f (p.1, w + w / 2 * p.2) :=
    hf.comp ((Homeomorph.refl Circle).prodCongr ((Homeomorph.mulLeft₀ (w / 2)
      (div_ne_zero hw two_ne_zero)).trans (Homeomorph.addLeft w))).isOpenEmbedding
  let σ : SolidTorus → SphereThree := fun p => f (p.1, w + w / 2 * p.2)
  have hσ : IsTube σ := ⟨_, hg, fun _ => rfl⟩
  have hcore : tubeCore σ = range fun z => f (z, w) := by
    simp only [tubeCore, σ, Function.comp_def, SolidTorus.core, mul_zero, add_zero]
  -- the core is isotopic to the second parallel
  have hR : IsOpenEmbedding fun p : Circle × ℂ => f (p.1, w * p.2) :=
    hf.comp ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ w hw)).isOpenEmbedding
  have hiso := areAmbientIsotopic_core_section hR (ContinuousMap.const Circle 1) (by simp)
  simp only [mul_zero, ContinuousMap.const_apply, mul_one] at hiso
  by_contra hU
  have hU' : ¬ IsUnknotInSphere (tubeCore σ) := fun h => hU (AreAmbientIsotopic.trans h (by
    rw [hcore]; exact hiso.symm))
  let γ : C(Circle, Torus) := ⟨fun z => (z, Circle.exp Real.pi), by fun_prop⟩
  have hγ : γ.Nullhomotopic := nullhomotopic_of_injective hσ.torusToCompl γ
    (Knot.injective_map_boundaryTorus_compl hσ hU' _ (fun _ => rfl) _) (by
      have hsub : A ⊆ (tubeCore σ)ᶜ := fun x hx ⟨z, hz⟩ => hA z (by
        rw [show f (z, w) = x by simpa [σ, SolidTorus.core] using hz]
        exact hx)
      convert hnull.comp_right (ContinuousMap.inclusion hsub) using 1
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      refine Eq.trans ?_ (hc z).symm
      show f (z, w + w / 2 * ((Circle.exp Real.pi : Circle) : ℂ)) = f (z, w / 2)
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
      congr 2
      ring)
  exact one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (fun z => by simp [γ])
    (hγ.comp_right ContinuousMap.fst))

end FurtherTheorems.ZeroSurgery

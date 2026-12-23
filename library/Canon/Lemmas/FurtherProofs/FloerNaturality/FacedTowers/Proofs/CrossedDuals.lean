/-
Dual circles of crossed circles that bound in one handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongOrders
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.DualsInBodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Dual circles of crossed circles

Let two circles of a surface be dual to each other. A circle that is dual to the first one and off
the second one may bound in a handlebody with one more handle at the second circle. Then it is, in
the handlebody without the handle, near the second circle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsCrossed.near`.
-/

noncomputable section

open Set Canon FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- Diffeomorphisms are injective on loops. -/
theorem BasedSurface.Diffeo.loops_injective {F F' : BasedSurface} (g : Diffeo F F') :
    Function.Injective g.loops :=
  Function.LeftInverse.injective (g := g.symm.loops) (DFunLike.congr_fun g.loops_symm_comp)

variable {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base}

/-- **Dual circles of crossed circles** that bound in one handlebody. -/
theorem Cut.IsCrossed.near (hθ : K.IsCrossed L θ) {X : Body K.base} (hX : X.Normal) {e : K.Dual}
    {d : L.Dual} (he : Disjoint e.curve.range L.curve.range)
    (hd : (L.addDual d (X.map θ.loops)).Bounds e.curve) : e.Near X hθ.dual := by
  have hY : (X.map θ.loops).Normal := hX.map _ θ.loops_surjective
  have hk : (QuotientGroup.mk' (X.map θ.loops)).ker = X.map θ.loops := QuotientGroup.ker_mk' _
  obtain ⟨ρ, hρ, hρK⟩ := hθ.symm.dual.exists_lifts (QuotientGroup.mk' (X.map θ.loops))
  obtain ⟨ε, -, hε⟩ := L.exists_curve he
  have hρe : Body.Bounds ρ.ker e.curve := (hρ.bounds_iff he hε.symm).1
    ((Cut.bounds_of_bounds_add (some d) hY he hε.symm hd).mono hk.ge)
  obtain ⟨φ, hφ⟩ := K.exists_lifts (ρ := ρ) hρK
  have key : φ = (QuotientGroup.mk' (X.map θ.loops)).comp θ.loops := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off hθ.dual finite_empty (notMem_empty _) x
    have hpL : ∀ t, p t ∉ L.curve.range := fun t ht => hp t (.inr ht)
    rw [← hφ.apply_eq p q (fun t ht => hp t (.inl ht)) hq, MonoidHom.comp_apply,
      hθ.loops_eq hp hq (q' := L.loop p hpL) fun _ => rfl]
    exact hρ.apply_eq p _ hpL fun _ => rfl
  have hker : φ.ker = X := by
    rw [key, ← MonoidHom.comap_ker, hk]
    exact Subgroup.comap_map_eq_self_of_injective θ.loops_injective X
  have hA := hφ.adds
  rw [hker] at hA
  exact hA.near inferInstance hρe hρ.bounds

end FurtherProofs.FloerNaturality

end

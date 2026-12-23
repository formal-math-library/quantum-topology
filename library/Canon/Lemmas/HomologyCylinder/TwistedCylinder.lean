/-
The pinched cylinder of a twist of the holed torus.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.HomologyCylinder.PinchedCylinder
import Canon.Lemmas.HomologyCylinder.TwistExample

/-!
# The cylinder of a twist

The two ends of the pinched cylinder of a twist of the holed torus are told apart by a
homomorphism of its fundamental group to `ℤ`.

## Main results

* `HomologyCylinder.exists_twistedCylinder`: that cylinder.
* `HomologyCylinder.exists_topMatchedPair`: it agrees with the straight cylinder at the top only.
-/

open AlgebraicTopology CategoryTheory TopManifold Set
open scoped unitInterval

noncomputable section

namespace HomologyCylinder

/-- There are a twist `φ` of the holed torus, its pinched cylinder, a loop and a homomorphism to
`ℤ` with different values at the images of the loop under the two ends. -/
theorem exists_twistedCylinder : ∃ (S : Surface.OneBoundary 1) (φ : S.homeoGroup)
    (M : HomologyCylinder S) (q : C(S.carrier × I, M.carrier)),
    Function.Surjective q ∧
    (∀ x y s t, q (x, s) = q (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary)) ∧
    (∀ x, M.plus x = q ((φ : S.carrier ≃ₜ S.carrier) x, 1)) ∧ (∀ x, M.minus x = q (x, 0)) ∧
    ∃ (x : FundamentalGroup S.carrier S.basepoint)
      (f : FundamentalGroup M.carrier (M.plus S.basepoint) →* Multiplicative ℤ),
      f (FundamentalGroup.map M.plus S.basepoint x) ≠ f (FundamentalGroup.mapOfEq M.minus
        (M.eq_on_boundary S.basepoint S.basepoint_mem).symm x) := by
  obtain ⟨S, φ, x, h, hxh⟩ := Surface.OneBoundary.exists_twist_hom
  obtain ⟨M, q, hs, hq, hp, hm⟩ := exists_pinchedCylinder φ
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  obtain ⟨r, hr⟩ := exists_pinchedProjection hs hq
  have hz : r (M.plus S.basepoint) = S.basepoint := by
    rw [hp, hr]
    exact φ.2.1 S.basepoint S.basepoint_mem
  refine ⟨S, φ, M, q, hs, hq, hp, hm, x, h.comp (FundamentalGroup.mapOfEq r hz), fun e => ?_⟩
  rw [← FundamentalGroup.mapOfEq_rfl_apply, MonoidHom.comp_apply, MonoidHom.comp_apply] at e
  have h₁ : (FundamentalGroup.mapOfEq r hz).comp
      (FundamentalGroup.mapOfEq M.plus (rfl : M.plus S.basepoint = M.plus S.basepoint)) =
        S.loopMap φ := by
    rw [FundamentalGroup.mapOfEq_comp M.plus r rfl hz hz]
    have h' : r.comp M.plus = ((φ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier)) :=
      ContinuousMap.ext fun y => by
        show r (M.plus y) = _
        rw [hp, hr]
        rfl
    simp only [h', Surface.OneBoundary.loopMap]
  have hmz : (r.comp M.minus) S.basepoint = S.basepoint := by
    show r (M.minus S.basepoint) = _
    rw [hm, hr]
  have h₂ : (FundamentalGroup.mapOfEq r hz).comp (FundamentalGroup.mapOfEq M.minus
      (M.eq_on_boundary S.basepoint S.basepoint_mem).symm) = MonoidHom.id _ := by
    rw [FundamentalGroup.mapOfEq_comp M.minus r _ hz hmz]
    exact FundamentalGroup.mapOfEq_eq_id_of_homotopicRel
      (by
        rw [show r.comp M.minus = ContinuousMap.id S.carrier from ContinuousMap.ext fun y => by
          show r (M.minus y) = _
          rw [hm, hr]
          rfl]
        exact ContinuousMap.HomotopicRel.refl _) hmz
  have a₁ := DFunLike.congr_fun h₁ x
  have a₂ := DFunLike.congr_fun h₂ x
  rw [MonoidHom.comp_apply] at a₁ a₂
  rw [a₁, a₂, MonoidHom.id_apply, hxh] at e
  exact one_ne_zero (ofAdd_eq_one.1 (mul_eq_left.1 e))

/-- The cylinder of a twist and the straight one are related by a homeomorphism which matches
their tops and carries the bottom onto the bottom, and by none which matches both ends. -/
theorem exists_topMatchedPair : ∃ (S : Surface.OneBoundary 1) (M N : HomologyCylinder S)
    (h : M.carrier ≃ₜ N.carrier), (∀ x, h (M.plus x) = N.plus x) ∧
      h '' range M.minus = range N.minus ∧
      ¬∃ e : M.carrier ≃ₜ N.carrier,
        (∀ x, e (M.plus x) = N.plus x) ∧ ∀ x, e (M.minus x) = N.minus x := by
  obtain ⟨S, φ, M, q, hs, hq, hp, hm, x, f, hf⟩ := exists_twistedCylinder
  obtain ⟨E, q', hs', hq', hp', hm'⟩ := exists_pinchedCylinder (1 : S.homeoGroup)
  have := M.compactSpace
  have := E.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := E.isTopologicalManifold.t2Space
  have := S.isOfType.compactSpace
  set ψ : S.carrier ≃ₜ S.carrier := (φ : S.carrier ≃ₜ S.carrier) with hψ
  have hone : ∀ y, ((1 : S.homeoGroup) : S.carrier ≃ₜ S.carrier) y = y := fun _ => rfl
  obtain ⟨h, hh⟩ := exists_homeomorph_of_eq_iff (q' := fun a => q' (ψ.symm a.1, a.2)) q.continuous
    (by fun_prop) hs
    (fun z => (hs' z).elim fun a ha => ⟨(ψ a.1, a.2), by simpa using ha⟩)
    (fun a b => by
      rw [hq a.1 b.1 a.2 b.2, hq' (ψ.symm a.1) (ψ.symm b.1) a.2 b.2]
      refine and_congr ⟨fun e => congrArg ψ.symm e, fun e => ψ.symm.injective e⟩
        (or_congr Iff.rfl ?_)
      exact ⟨fun e => by rwa [show ψ.symm a.1 = a.1 from
          ψ.injective ((ψ.apply_symm_apply _).trans (φ.2.1 a.1 e).symm)],
        fun e => by
          have := (apply_mem_boundary_iff φ.2.1).2 e
          rwa [← hψ, ψ.apply_symm_apply] at this⟩)
  have hP : ∀ y, h (M.plus y) = E.plus y := fun y => by
    rw [hp, hp', hh, hone]
    exact congrArg (fun z => q' (z, (1 : unitInterval))) (ψ.symm_apply_apply y)
  have hM : ∀ y, h (M.minus y) = E.minus (ψ.symm y) := fun y => by rw [hm, hm', hh]
  have hr : h '' range M.minus = range E.minus := by
    rw [← range_comp]
    exact (congrArg range (funext hM)).trans (ψ.symm.surjective.range_comp _)
  refine ⟨S, M, E, h, hP, hr, ?_⟩
  rintro ⟨e, he, he'⟩
  -- a homeomorphism matching both ends pulls the product homotopy back
  have hH : ContinuousMap.HomotopicRel M.plus M.minus {S.basepoint} :=
    ContinuousMap.HomotopicRel.symm ⟨{
      toFun := fun p => e.symm (q' (p.2, p.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by
        show e.symm (q' (y, 0)) = M.minus y
        rw [← hm', ← he', e.symm_apply_apply]
      map_one_left := fun y => by
        show e.symm (q' (y, 1)) = M.plus y
        rw [← e.symm_apply_apply (M.plus y), he, hp', hone]
      prop' := fun t y hy => by
        obtain rfl : y = S.basepoint := hy
        show e.symm (q' (S.basepoint, t)) = M.minus S.basepoint
        rw [(hq' _ _ t 0).2 ⟨rfl, Or.inr S.basepoint_mem⟩, ← hm', ← he', e.symm_apply_apply] }⟩
  refine hf (congrArg f ?_)
  rw [← FundamentalGroup.mapOfEq_rfl_apply]
  exact DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel hH rfl _) x

end HomologyCylinder

end

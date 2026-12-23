/-
The knot group and the fundamental quandle: connectedness, the enveloping group, the trefoil.
-/
import Canon.Lemmas.Knot.KnotGroupPresentation
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Lemmas.Knot.Quandle.PeripheralAugmentation
import Canon.Lemmas.Knot.TrefoilExteriorConjugates
import Canon.Lemmas.Quandle.AugmentedQuandle
import Canon.Lemmas.Quandle.BraidPresentation
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.TorusGenerators

/-!
# The knot group and the fundamental quandle

* `Knot.IsOrientedNeighbourhood.normalClosure_isTube_meridian`: the meridian normally generates
  the knot group.
* `Knot.IsOrientedNeighbourhood.exists_envelAction_eq`: the fundamental quandle is connected.
* `Knot.IsOrientedNeighbourhood.exists_envelGroupEquiv_of_link`: for a smooth knot its enveloping
  group is the knot group.
* `Knot.exists_trefoil_quandle_presentation`: the fundamental quandle of a trefoil has two
  generators `a`, `b` and the relations `a ◃ (b ◃ a) = b`, `b ◃ (a ◃ b) = a`.
-/

open Metric Set Topology unitInterval
open scoped Quandles Manifold

noncomputable section

namespace Knot

namespace IsOrientedNeighbourhood

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The meridian of the tube of an oriented neighbourhood normally generates the knot group. -/
theorem normalClosure_isTube_meridian (h : IsOrientedNeighbourhood k ν) :
    Subgroup.normalClosure {h.isTube.meridian (1, 1)} = ⊤ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact (Subgroup.eq_top_iff' _).2 fun g => (QuotientGroup.eq_one_iff g).1
    (h.isTube.map_eq_one_of_map_meridian (1, 1)
      (QuotientGroup.mk' (Subgroup.normalClosure {h.isTube.meridian (1, 1)}))
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)) g)

/-- The fundamental quandle is connected: any element is carried to any other by a composite of
the maps `x ↦ y ◃ x` and their inverses. -/
theorem exists_envelAction_eq (h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν)
    (a b : FundamentalQuandle h p) :
    ∃ w : Rack.EnvelGroup (FundamentalQuandle h p), Rack.envelAction w a = b := by
  obtain ⟨act, c, x, _, hact, heq, hc, -⟩ := h.exists_augmentation p
  obtain ⟨π, hs, -, hπ, -⟩ := Quandle.exists_envelGroupHom hact heq (q₀ := x)
    (by rw [hc]; exact h.normalClosure_isTube_meridian)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq
    (FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1))) a b
  obtain ⟨w, rfl⟩ := hs g
  exact ⟨w, hπ w a⟩

/-- For a smooth knot the enveloping group of the fundamental quandle is the knot group, each
generator going to a conjugate of the meridian. -/
theorem exists_envelGroupEquiv_of_link (h : IsOrientedNeighbourhood k ν)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : K.carrier = range k)
    (p : neighbourhoodExterior ν) :
    ∃ π : Rack.EnvelGroup (FundamentalQuandle h p) ≃*
        FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)),
      ∀ a, IsConj (h.isTube.meridian (1, 1)) (π (Rack.toEnvelGroup _ a)) := by
  obtain ⟨act, c, x, _, hact, heq, hc, -⟩ := h.exists_augmentation p
  have he : (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = (range k)ᶜ := by
    rw [← hK]; rfl
  let E : ↥K.complement ≃ₜ ↥(range k)ᶜ := Homeomorph.setCongr he
  obtain ⟨n, r, ⟨f⟩⟩ :=
    Link.exists_deficiency_one_presentation K (E.symm (h.isTube.boundaryTorus (1, 1)))
  have hb : E (E.symm (h.isTube.boundaryTorus (1, 1))) = h.isTube.boundaryTorus (1, 1) :=
    E.apply_symm_apply _
  have hbij : Function.Bijective (FundamentalGroup.mapOfEq
      (E : C(↥K.complement, ↥(range k)ᶜ)) hb) :=
    FundamentalGroup.bijective_mapOfEq_of_homotopicRel _
      (E.symm : C(↥(range k)ᶜ, ↥K.complement)) hb rfl
      (by rw [Homeomorph.symm_comp_toContinuousMap]; exact .refl _)
      (by rw [Homeomorph.toContinuousMap_comp_symm]; exact .refl _)
  -- the degree
  let m := Abelianization.of (h.isTube.meridian (1, 1))
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hbij' : Function.Bijective (zpowersHom _ m) := by
    refine ⟨fun a b hab => Multiplicative.toAdd.injective
      (h.isTube.zpow_abelianization_meridian_injective (1, 1) hab), fun a => ?_⟩
    obtain ⟨j, hj⟩ : a ∈ Subgroup.zpowers m := by
      rw [h.isTube.zpowers_abelianization_meridian (1, 1)]
      exact Subgroup.mem_top _
    exact ⟨Multiplicative.ofAdd j, hj⟩
  let χ := (MulEquiv.ofBijective _ hbij').symm.toMonoidHom.comp Abelianization.of
  have hχ : χ (c x) = Multiplicative.ofAdd 1 := by
    rw [hc]
    exact (MulEquiv.ofBijective _ hbij').symm_apply_eq.2 (by simp [m])
  obtain ⟨π, hπ, -⟩ := Quandle.exists_envelGroupEquiv hact heq (q₀ := x)
    (by rw [hc]; exact h.normalClosure_isTube_meridian) χ hχ r
    (f.trans (MulEquiv.ofBijective _ hbij))
  refine ⟨π, fun a => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq
    (FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1))) x a
  exact isConj_iff.2 ⟨g, by rw [hπ, heq, hc]⟩

end IsOrientedNeighbourhood

/-- The parallel and the meridian of a tube generate the image of the group of its boundary
torus. -/
theorem IsTube.range_map_boundaryTorus_eq {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : IsTube K ν) :
    (FundamentalGroup.map h.boundaryTorus (1, 1)).range =
      Subgroup.closure {h.meridian (1, 1), h.parallel (1, 1)} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
  · have hl : FundamentalGroup.map h.boundaryTorus (1, 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1)))) ∈
        Subgroup.closure {h.meridian (1, 1), h.parallel (1, 1)} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have hm : FundamentalGroup.map h.boundaryTorus (1, 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1)))) ∈
        Subgroup.closure {h.meridian (1, 1), h.parallel (1, 1)} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    rintro _ ⟨α, rfl⟩
    obtain ⟨i, j, rfl⟩ := FundamentalGroup.torus_exists_eq_zpow_mul_zpow (1 : Circle) 1
      (torusParallelLoop (1, 1)) (torusMeridianLoop (1, 1)) (fun _ => rfl) (fun _ => rfl) α
    rw [map_mul, map_zpow, map_zpow]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hl i) (Subgroup.zpow_mem _ hm j)
  · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The fundamental quandle of the trefoil `T(2, 3)` is generated by two elements `a`, `b` with
the defining relations `a ◃ (b ◃ a) = b` and `b ◃ (a ◃ b) = a`. -/
theorem exists_trefoil_quandle_presentation :
    ∃ (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood
        (fun z : Circle => torusKnot 2 3 (by decide) 0 (Complex.arg (z : ℂ))) ν)
      (p : neighbourhoodExterior ν) (a b : FundamentalQuandle h p),
      a ◃ (b ◃ a) = b ∧ b ◃ (a ◃ b) = a ∧
        ∀ (R : Type) [Quandle R] (a' b' : R), a' ◃ (b' ◃ a') = b' → b' ◃ (a' ◃ b') = a' →
          ∃! F : FundamentalQuandle h p →◃ R, F a = a' ∧ F b = b' := by
  have h23 : Int.gcd 2 3 = 1 := by decide
  let T := TorusKnotTube.tube 2 3 h23 (-6)
  let ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => T 0 (Complex.arg (p.1 : ℂ), p.2)
  let k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => torusKnot 2 3 h23 0 (Complex.arg (z : ℂ))
  have h : IsOrientedNeighbourhood k ν := ⟨T.isOpenEmbedding_apply_arg, fun _ => T.core 0 _,
    T.preservesOrientation_apply_arg (TorusKnotTube.preservesOrientation_tube 2 3 h23 (-6))⟩
  have hk : (range k)ᶜ = (range (torusKnot 2 3 h23 0))ᶜ := by
    refine congrArg compl (subset_antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_)
    rintro _ ⟨t, rfl⟩
    refine ⟨Circle.exp t, ?_⟩
    show torusKnot 2 3 h23 0 _ = _
    rw [← T.core 0, ← T.core 0, T.apply_arg_exp]
  let E : ↥(range k)ᶜ ≃ₜ ↥(range (torusKnot 2 3 h23 0))ᶜ := Homeomorph.setCongr hk
  let e : FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)) ≃*
      FundamentalGroup ↥(range (torusKnot 2 3 h23 0))ᶜ (E (h.isTube.boundaryTorus (1, 1))) :=
    MulEquiv.ofBijective (FundamentalGroup.map (E : C(↥(range k)ᶜ,
      ↥(range (torusKnot 2 3 h23 0))ᶜ)) _) (FundamentalGroup.map_homeomorph_bijective E _)
  have hν : ∀ (θ : ℝ) (w : ℂ), ((ν (Circle.exp θ, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = TorusKnotTube.tubeFun 2 3 (-6) (θ, w) := fun θ w => by
    show ((T 0 (Complex.arg (Circle.exp θ : ℂ), w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [T.apply_arg_exp, TorusKnotTube.coe_tube]
  have h0 := TorusKnotTube.exists_braid_generators_two_three h23
    (((torusMeridianLoop (1, 1)).map h.isTube.boundaryTorus.continuous).map E.continuous)
    (((torusParallelLoop (1, 1)).map h.isTube.boundaryTorus.continuous).map E.continuous)
    (fun s => by
      show ((ν (1, ((1 * Circle.exp (2 * Real.pi * s) : Circle) : ℂ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [one_mul, ← Circle.exp_zero, hν, Circle.coe_exp]
      push_cast
      rfl)
    (fun s => by
      show ((ν ((1 * Circle.exp (2 * Real.pi * s) : Circle), ((1 : Circle) : ℂ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [one_mul, hν, Circle.coe_one])
  obtain ⟨x, y, hbr, huniv, hx, hl⟩ := TrefoilMeridian.exists_braid_generators_map e.symm
    (μ' := h.isTube.meridian (1, 1)) (ℓ' := h.isTube.parallel (1, 1))
    (e.symm_apply_eq.2 rfl) (e.symm_apply_eq.2 rfl) h0
  let p : neighbourhoodExterior ν := (h.boundaryPoint (1, 1)).1
  obtain ⟨act, c, q, _, hact, heq, hc, hstab⟩ := h.exists_augmentation p
  obtain ⟨b, h1, h2, huq⟩ := Quandle.exists_braid_presentation hact heq hbr huniv (a := q)
    (hc.trans hx) fun g => by rw [hstab g, h.isTube.range_map_boundaryTorus_eq, hx, hl]
  exact ⟨ν, h, p, q, b, h1, h2, huq⟩

end Knot

end

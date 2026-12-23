/-
A proper curve with nodes is covered by two affine open sets.
-/
import Canon.Lemmas.AlgebraicGeometry.QuasiFiniteFibres
import Canon.Lemmas.GromovWitten.PointSurface.Degree
import Canon.Lemmas.GromovWitten.PointSurface.LineCoordinate
import Canon.Lemmas.GromovWitten.PointSurface.LineMap

/-!
# Affine open sets of a curve with nodes

A morphism from a proper curve with at most nodes to the projective line is finite if it is not
constant on any component.  Hence the curve is covered by two affine open sets, one of which
contains the nodes.

## Main results

* `GromovWitten.IsPointSurface.isFinite_left`: finite morphisms to the projective line.
* `GromovWitten.LineCoordinate.exists_sphereMap`: a coordinate as a map to the sphere.
* `GromovWitten.IsPointSurface.exists_isAffineOpen_cover`: the two affine open sets.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- **A morphism to the projective line that is not constant on any component is finite.** -/
theorem IsPointSurface.isFinite_left [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
    (hf : ∀ x, toHom (lineSphere (f x)) = toHom (q x) ≫ φ.left)
    (hc : ∀ x, ∃ y ∈ connectedComponent x, f y ≠ f x) : IsFinite φ.left := by
  have := ChartedSpace.locallyConnectedSpace ℂ N.carrier
  have : IsProper (φ.left ≫ (projectiveLine ℂ).hom) := by rwa [Over.w φ]
  have : IsProper φ.left := .of_comp φ.left (projectiveLine ℂ).hom
  -- the fibres of the map of the surface
  have hfin (z : OnePoint ℂ) : (f ⁻¹' {z}).Finite := by
    obtain ⟨W, hW⟩ := exists_pointsIn_eq_compl (X := projectiveLine ℂ)
      (finite_singleton (lineSphere z))
    have hmem (x) : q x ∉ pointsIn (φ.left ⁻¹ᵁ W) ↔ f x = z := by
      rw [mem_pointsIn_preimage_iff (hf x), hW, mem_compl_iff, not_not, mem_singleton_iff,
        lineSphere.injective.eq_iff]
    have := isCompact_univ.induction_on (p := fun s => (s ∩ f ⁻¹' {z}).Finite) (by simp)
      (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
      (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht)
      fun x _ => ⟨connectedComponent x, mem_nhdsWithin_of_mem_nhds
        (isOpen_connectedComponent.mem_nhds mem_connectedComponent), ?_⟩
    · rwa [univ_inter] at this
    obtain ⟨y, hy, hyz⟩ : ∃ y ∈ connectedComponent x, f y ≠ z := by
      by_cases hx : f x = z
      · exact hx ▸ hc x
      · exact ⟨x, mem_connectedComponent, hx⟩
    refine ((h.isOpen_preimage_and_finite hX (φ.left ⁻¹ᵁ W)).2 y
      (not_not.1 (mt (hmem y).1 hyz))).subset fun x' hx' => ⟨?_, (hmem x').2 hx'.2⟩
    exact connectedComponent_eq hy ▸ hx'.1
  have : LocallyQuasiFinite φ.left := by
    refine (locallyQuasiFinite_iff_finite_rationalPoints φ).2 fun y => ?_
    -- the points of the surface over the rational points
    have hq (x : {x : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ X // x ≫ φ = y}) :
        ∃ w, toHom (q w) = x.1.left := by
      obtain ⟨w, hw⟩ := h.surjective ⟨x.1.left, by simp [Over.w x.1]⟩
      exact ⟨w, congrArg toHom hw⟩
    choose w hw using hq
    obtain h0 | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty {x : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ X // x ≫ φ = y}
    · infer_instance
    have hwy (x) : toHom (lineSphere (f (w x))) = y.left := by
      rw [hf, hw, ← Over.comp_left, x.2]
    have := (hfin (f (w x₀))).to_subtype
    refine Finite.of_injective (β := f ⁻¹' {f (w x₀)}) (fun x => ⟨w x, lineSphere.injective
      (toHom_injective ((hwy x).trans (hwy x₀).symm))⟩) fun x x' hx => Subtype.ext
        (Over.OverMorphism.ext ((hw x).symm.trans (Eq.trans ?_ (hw x'))))
    exact congrArg (fun w => toHom (q w)) (congrArg Subtype.val hx)
  exact .of_isProper_of_locallyQuasiFinite φ.left

/-- A coordinate of a nodal Riemann surface is a holomorphic map to the sphere. -/
theorem LineCoordinate.exists_sphereMap (c : LineCoordinate N) : ∃ f : N.carrier → OnePoint ℂ,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ (∀ x ∉ c.part 0, f x = ∞) ∧
      ∀ x ∉ c.part 1, f x = ((0 : ℂ) : OnePoint ℂ) := by
  classical
  let f (x : N.carrier) : OnePoint ℂ := if x ∈ c.part 0 then c.coord 0 x else ∞
  have hf0 {x} (hx : x ∈ c.part 0) : f x = c.coord 0 x := if_pos hx
  have hz {i x} (hx : x ∉ c.part (i + 1)) : x ∈ c.part i ∧ c.coord i x = 0 :=
    have h0 := c.order_pos_iff.2 hx
    ⟨h0.le, apply_eq_zero_of_order_pos (c.mdifferentiableAt h0.le) h0⟩
  have hf1 {x} (hx : x ∈ c.part 1) : f x = sphereInv (c.coord 1 x) := by
    by_cases h0 : x ∈ c.part 0
    · have h1 := c.mul_eq_one (x := x) (Fin.forall_fin_two.2 ⟨h0, hx⟩)
      rw [hf0 h0, sphereInv_coe_of_ne (right_ne_zero_of_mul_eq_one h1),
        eq_inv_of_mul_eq_one_left h1]
    · rw [(hz (i := 1) h0).2, sphereInv_zero]
      exact if_neg h0
  have key {i x} (hx : x ∈ c.part i) {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
      (he : e ∈ atlas ℂ (OnePoint ℂ)) (ht : e.target = univ)
      (hfe : ∀ {y}, y ∈ c.part i → f y = e.symm (c.coord i y)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
    refine ((mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) he (ht.ge trivial)).comp x
      (c.mdifferentiableAt hx)).congr_of_eventuallyEq ?_
    filter_upwards [(c.meromorphicOn i).finite_setOf_order_neg.isClosed.isOpen_compl.mem_nhds
      (show ¬ RiemannSurface.order (c.coord i) x < 0 from not_lt.2 hx)] with y hy
    exact hfe (not_lt.1 hy : 0 ≤ RiemannSurface.order (c.coord i) y)
  refine ⟨f, fun x => ?_, fun x hx => if_neg hx, fun x hx => ?_⟩
  · by_cases hx : x ∈ c.part 0
    · exact key hx chartZero_mem_atlas chartZero_target hf0
    · exact key (hz (i := 1) hx).1 chartInfty_mem_atlas chartInfty_target hf1
  · rw [hf0 (hz (i := 0) hx).1, (hz (i := 0) hx).2]

/-- **A proper curve with nodes is covered by two affine open sets**, one of which contains the
nodes. -/
theorem IsPointSurface.exists_isAffineOpen_cover [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) : ∃ U V : X.left.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      ∀ x ∈ N.branchSet, q x ∈ pointsIn V := by
  obtain ⟨c⟩ := nonempty_lineCoordinate N
  obtain ⟨f, hf, hf0, hf1⟩ := c.exists_sphereMap
  have hb {x} (hx : x ∈ N.branchSet) := hf1 x ((c.order_pos_iff (i := 0)).1 (c.order_pos hx))
  obtain ⟨φ, hφ⟩ := h.exists_lineMap hX hf fun k =>
    (hb ⟨(k, false), rfl⟩).trans (hb ⟨(k, true), rfl⟩).symm
  have := h.isFinite_left hX hφ fun x => by
    by_cases hx : f x = ∞
    · obtain ⟨y, hy, hy'⟩ := c.exists_order_neg 1 x
      exact ⟨y, hy, by rw [hx, hf1 y hy'.not_ge]; exact OnePoint.coe_ne_infty 0⟩
    · obtain ⟨y, hy, hy'⟩ := c.exists_order_neg 0 x
      exact ⟨y, hy, fun h => hx (h.symm.trans (hf0 y hy'.not_ge))⟩
  refine ⟨φ.left ⁻¹ᵁ lineChart 1, φ.left ⁻¹ᵁ lineChart 0,
    (isAffineOpen_lineChart 1).preimage φ.left, (isAffineOpen_lineChart 0).preimage φ.left,
    top_unique fun x _ => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin 2, φ.left x ∈ lineChart i := TopologicalSpace.Opens.mem_iSup.1
      ((projectiveSpaceChartData 1 ℂ).iSup_chart.ge (trivial : φ.left x ∈ ⊤))
    fin_cases i
    exacts [.inr hi, .inl hi]
  · rw [mem_pointsIn_preimage_iff (hφ x), hb hx, lineSphere_coe]
    exact ((lineHomeomorph 0).symm 0).2

end GromovWitten

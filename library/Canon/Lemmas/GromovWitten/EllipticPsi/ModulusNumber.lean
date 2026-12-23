/-
The cycle of triangles of tori with one mark is 24 times the integral.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.ModulusValue
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# The integral over the space of tori with one mark

The triangle of quadratic forms covers the space of tori with one mark three times, and a generic
torus with one mark has two automorphisms.  So the value of a class on the triangle is six times
its integral, and that on the cycle of four triangles is `24` times the integral.

## Main definitions

* `GromovWitten.modulusCycle`: the cycle.

## Main results

* `GromovWitten.exists_pointClass_value`, `GromovWitten.evalCycle_modulusCycle`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Filter Topology
open StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace GromovWitten

variable {f : C(stdSimplex ℝ (Fin 3), StableNodalCurve.Moduli 1 1)}
  [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  {weight : StableNodalCurve.Moduli 1 1 → ℕ}
  {chart : StableNodalCurve.Moduli 1 1 → OrbifoldChart 1 (StableNodalCurve.Moduli 1 1)}

/-- Four times the triangle `f`, with folded triangles of a side.  This chain is a cycle when `f` is
the triangle of tori with one mark, as in `exists_push_modulusCycle_eq`. -/
def modulusCycle (f : C(stdSimplex ℝ (Fin 3), StableNodalCurve.Moduli 1 1)) :
    singularChain (StableNodalCurve.Moduli 1 1) 2 :=
  triangleCycle (SingularSimplex.ofMap f) (SingularSimplex.ofMap f)
    (SingularSimplex.reindex ![0, 2] (SingularSimplex.ofMap f))

/-- **The class of a point** and its value on the cycle. -/
theorem exists_pointClass_value (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve 1 1, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x))
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0]) :
    ∃ u : singularCocyclesB ℂ (StableNodalCurve.Moduli 1 1) ℂ 2,
      h.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) * 2 = 1 ∧
        Finsupp.linearCombination ℤ u.1 (modulusCycle f) = 12 := by
  obtain ⟨τ₁, hgen, him, hre, hre', hx⟩ := exists_generic_modulus (f (stdSimplex.vertex 2))
  obtain ⟨κ, hκ, hα, hα1⟩ := exists_isPositiveTriangle_coneValue him hre hre'
  obtain ⟨r, hr, hφ, hcount⟩ := ((eventually_value_cone_eq hf hgen him hre hre' hx hκ hα hα1).and
    (countsPoint_torusClass_one h hweight hlift (two_pos.trans him) hgen)).exists
  have hp := isPositiveSimplexAtZero_triangle hα hα1
  obtain ⟨s, hs⟩ := exists_isAffineSimplex hφ.continuous hp
  obtain ⟨u, hu, hu1⟩ := h.exists_pointCocycle one_ne_zero hφ hp hs
  refine ⟨u, (hcount _ hp s hs u hu).trans hu1, ?_⟩
  have h0 : torusClass (τ₁ + (r : ℂ) * (0 : Fin 1 → ℂ) 0) ![0] = torusClass τ₁ ![0] := by simp
  have hv : IsVanishingOn u.1 {torusClass τ₁ ![0]}ᶜ :=
    h0 ▸ mem_relativeCochains_iff_isVanishingOn.1 hu
  have hT : IsRelCocycleOn {torusClass τ₁ ![0]} univ u.1 :=
    ⟨hv.mono fun y hy => hy.2, isVanishingOn_univ_iff.2 (mem_singularCocycles_iff.1 u.2)⟩
  -- the simplices on the sides
  have hside : ∀ g : Fin 3 → Fin 2, u.1 (SingularSimplex.reindex g
      (SingularSimplex.reindex ![0, 2] (SingularSimplex.ofMap f))) = 0 := fun g => by
    refine hv _ fun t ht => ?_
    rw [SingularSimplex.reindex_reindex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap] at ht
    refine (pos_of_apply_eq hf him hre hre' hx ht 1).ne' ?_
    exact stdSimplex_map_apply_eq_zero _ t 1 fun j =>
      (by decide : ∀ k : Fin 2, (![0, 2] : Fin 2 → Fin 3) k ≠ 1) (g j)
  have hσ := hr u.1 hT s fun w => toMap_eq_of_isAffineSimplex hs
    (fun w => ⟨fun _ => SingularSimplex.affine (fun i => κ * Complex.I * coneValue τ₁ i) w,
      mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun _ => norm_affine_triangle_lt_one hα1 w)⟩)
    (fun w => funext fun _ => by
      simp only [SingularSimplex.affine_apply, Finset.sum_apply, Pi.smul_apply]) w
  have h3 := value_eq_three_mul hT f (apply_map_finRotate hf)
    (σ := SingularSimplex.ofMap (f.comp (simplexMap coneVertex)))
    (fun w => by rw [SingularSimplex.toMap_ofMap]; rfl) fun w ⟨i, hi⟩ hw => ?_
  · rw [hσ, hu1] at h3
    rw [modulusCycle, value_triangleCycle, hside, hside, h3]
    norm_num
  · rw [SingularSimplex.toMap_ofMap] at hw
    obtain ⟨c, hc, hc0⟩ := hα.exists_affine_eq_zero_iff hα1
    have := (hc0 w).1 (affine_coneValue_eq_zero hf him hre hre' hx κ hw)
    rw [this] at hi
    exact (hc i).ne' hi

/-- **The cycle is 24 times the integral.** -/
theorem evalCycle_modulusCycle (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve 1 1, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x))
    (hf : ∀ t : stdSimplex ℝ (Fin 3), 0 < formDet t → f t = torusClass (formModulus t) ![0])
    (hcyc : singularChainBoundary _ 2 (modulusCycle f) = 0)
    (c : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 1) ℂ 2) :
    evalCycle (modulusCycle f) hcyc (ComplexCohomology.of 2 c) =
      24 * h.integral (ComplexCohomology.of 2 c) := by
  have := StableMappingClass.Recon.connectedSpace_moduli (g := 1) (n := 1) (by norm_num)
  obtain ⟨P, hP, hP1⟩ : ∃ P : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 1) ℂ 2,
      h.integral (ComplexCohomology.of 2 P) * 2 = 1 ∧
        evalCycle (modulusCycle f) hcyc (ComplexCohomology.of 2 P) = 12 := by
    obtain ⟨u, hu, hu1⟩ := exists_pointClass_value h hweight hlift hf
    exact ⟨Submodule.Quotient.mk u, hu, (evalCycle_of_mk _ _ _).trans hu1⟩
  have hc : c = (2 * h.integral (ComplexCohomology.of 2 c)) • P := by
    rw [← sub_eq_zero]
    refine h.eq_zero_of_forall_integral_mul_eq_zero one_ne_zero (k := 0) rfl fun b => ?_
    obtain ⟨t, ht⟩ := h.exists_eq_smul_one b
    rw [ht, smul_mul_assoc, one_mul, map_smul, map_sub, map_smul, map_sub, map_smul, smul_eq_mul,
      smul_eq_mul]
    linear_combination (-t * h.integral (ComplexCohomology.of 2 c)) * hP
  rw [hc, map_smul, map_smul, map_smul, hP1, smul_eq_mul, smul_eq_mul]
  linear_combination (-24 * h.integral (ComplexCohomology.of 2 c)) * hP

end GromovWitten

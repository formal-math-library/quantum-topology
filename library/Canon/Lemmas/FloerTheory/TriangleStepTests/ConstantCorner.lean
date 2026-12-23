/-
The one holomorphic triangle at the common point of three lines.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.ConstantTriangle

/-!
# Triangles at a triple point of lines

For the horizontal, the vertical and the diagonal line the only holomorphic triangle at the origin
is the constant one, whatever its class, and no class there has index zero.  So it is a triangle
that a count of classes of index zero leaves out and a count of all classes takes.

## Main results

* `FloerTheory.TriangleStepTests.eq_constantTriangle`: uniqueness in all classes.
-/

open Complex Metric Set
open HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel
open FloerAnalysis.ConstantTriangle
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TriangleStepTests

/-- **Uniqueness in all classes** at the triple point. -/
theorem eq_constantTriangle
    {ψ : TriangleClass (torus (single PlaneTriangle.horizontal))
      (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ) : u = constantTriangle := by
  obtain ⟨h, -, hsm, hhol⟩ := hu
  obtain ⟨g, rfl⟩ := exists_eq_symDisk u
  set G : ℂ → ℂ := diskExtension g
  have hGc : ContinuousOn G (closedBall 0 1) := MaslovTransport.continuousOn_diskExtension g
  have hGd : DifferentiableOn ℂ G (ball 0 1) := fun y hy => by
    have hy' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (diskExtension (symDisk g)) y :=
      mdifferentiableAt_iff_target.2
        ⟨(MultiplicityUnique.continuousOn_diskExtension _).continuousAt
            (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall),
          mdifferentiableAt_iff_differentiableAt.2
            (StandardDisk.differentiableAt_chartAt_comp ⟨hsm, hhol⟩ hy (mem_chart_source _ _))⟩
    have h1 := (planeSym.symm.mdifferentiable one_ne_zero _).comp y hy'
    have h2 : (planeSym.symm ∘ diskExtension (symDisk g)) = fun t _ => G t := by
      funext t k
      rw [Function.comp_apply, symDisk, MaslovTransport.diskExtension_comp,
        diskExtension_planeDisk]
      exact congrFun (planeSym.symm_apply_apply (fun _ => G t)) k
    rw [h2, mdifferentiableAt_iff_differentiableAt] at h1
    exact (differentiableAt_pi.1 h1 0).differentiableWithinAt
  have hGe : ∀ t : closedBall (0 : ℂ) 1, G t = g t := fun t => dif_pos t.2
  set A : Set ℂ := {p | p.im = 0 ∨ p.re = 0 ∨ p.re = p.im} with hA
  have hmem : ∀ (B : Set ℂ) (t : closedBall (0 : ℂ) 1), symDisk g t ∈ torus (single B) → g t ∈ B :=
    fun B t hB => (mk_mem_torus_single_iff _).1 (symDisk_apply g t ▸ hB)
  have hedge : ∀ t : ℂ, ‖t‖ = 1 → G t ∈ A := fun t ht => by
    have htb : t ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ht.le
    rw [hGe ⟨t, htb⟩]
    rcases le_total 0 t.re with h1 | h1
    · exact Or.inl (hmem _ _ (h.2.2.2.1 ⟨t, htb⟩ ht h1))
    rcases le_total t.im 0 with h2 | h2
    · exact Or.inr (Or.inl (hmem _ _ (h.2.2.2.2.1 ⟨t, htb⟩ ht h1 h2)))
    · exact Or.inr (Or.inr (hmem _ _ (h.2.2.2.2.2 ⟨t, htb⟩ ht h1 h2)))
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    hGc).isBounded.exists_norm_le
  -- from a point off the lines a ray leaves every ball
  have hoff : G '' closedBall 0 1 ⊆ A := by
    rintro p hp
    by_contra hpA
    have hp0 : p ≠ 0 := fun e => hpA (Or.inl (by simp [e]))
    refine Set.disjoint_left.1 (disjoint_image_of_escape (C := (fun r : ℝ => (r : ℂ) * p) '' Ici 1)
      hGc hGd hedge (isPreconnected_Ici.image _ (by fun_prop)) ?_ ?_) ⟨1, self_mem_Ici, by simp⟩ hp
    · rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hm
      have hr0 : (r : ℝ) ≠ 0 := (zero_lt_one.trans_le hr).ne'
      exact hpA (by simpa [hA, hr0] using hm)
    · obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 1 ≤ r ∧ R < r * ‖p‖ := by
        refine ⟨max 1 ((|R| + 1) / ‖p‖), le_max_left _ _, ?_⟩
        have := (div_le_iff₀ (norm_pos_iff.2 hp0)).1 (le_max_right 1 ((|R| + 1) / ‖p‖))
        linarith [le_abs_self R]
      refine ⟨(r : ℂ) * p, ⟨r, hr, rfl⟩, fun hq => (hR _ hq).not_gt ?_⟩
      rwa [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hr)]
  -- so the triangle is constant
  have hI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h0 : G (-I) = 0 := by
    rw [hGe ⟨-I, hI⟩]
    have := h.1 ⟨-I, hI⟩ rfl
    rw [symDisk_apply] at this
    exact congrFun (TorusModel.mk_injective this) 0
  have hconst : ∀ t ∈ closedBall (0 : ℂ) 1, G t = 0 := by
    rcases (hGd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    · have he := EqOn.of_subset_closure (g := fun _ => w) hw hGc continuousOn_const
        ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
      intro t ht
      rw [he ht, ← he hI, h0]
    · exfalso
      have hop := ho _ Subset.rfl isOpen_ball
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop (G 0) ⟨0, mem_ball_self one_pos, rfl⟩
      have hin : ∀ q : ℂ, ‖q‖ < ε → G 0 + q ∈ A := fun q hq =>
        hoff (image_mono ball_subset_closedBall (hsub (by simpa [dist_eq_norm] using hq)))
      -- four points on a short segment cannot all lie on three lines across it
      set v : ℂ := ⟨1, 2⟩
      have hv : 0 < ‖v‖ := norm_pos_iff.2 fun e => by
        simpa [v] using congrArg Complex.re e
      set δ : ℝ := ε / (4 * ‖v‖) with hδ
      have hδ0 : 0 < δ := by positivity
      have hk : ∀ k : ℕ, k ≤ 3 → G 0 + ((k * δ : ℝ) : ℂ) * v ∈ A := fun k hk => hin _ (by
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hδ]
        have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
        calc (k : ℝ) * (ε / (4 * ‖v‖)) * ‖v‖ = k * ε / 4 := by field_simp
          _ < ε := by nlinarith)
      have e0 := hk 0 (by norm_num)
      have e1 := hk 1 (by norm_num)
      have e2 := hk 2 (by norm_num)
      have e3 := hk 3 le_rfl
      simp [hA, v] at e0 e1 e2 e3
      rcases e0 with a | a | a <;> rcases e1 with b | b | b <;> rcases e2 with c | c | c <;>
        rcases e3 with e | e | e <;> linarith
  refine ContinuousMap.ext fun z => ?_
  rw [constantTriangle, symDisk_apply, symDisk_apply, ← hGe z, hconst z z.2]
  rfl

end FloerTheory.TriangleStepTests

end

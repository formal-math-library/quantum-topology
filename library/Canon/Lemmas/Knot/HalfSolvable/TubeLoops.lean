/-
Cocycles of a solid torus without its core: they are read off a meridian and a longitude.
-/
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding

/-!
# Cocycles of the punctured open solid torus

An integral cochain of `S¹ × ℂ` which is a cocycle off the core `S¹ × {0}` and vanishes on the
meridian `z ↦ (1, z)` and on the longitude `z ↦ (z, 1)` is a coboundary off the core.

## Main results

* `Knot.HalfSolvable.exists_coboundary_of_longitude_meridian`.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex
open scoped unitInterval

noncomputable section

namespace Knot.HalfSolvable

/-- The solid torus without its core. -/
def offCore : Set (Circle × ℂ) := {p | p.2 ≠ 0}

/-- The meridian of the solid torus. -/
def meridianMap : C(Circle, Circle × ℂ) := ⟨fun z => (1, (z : ℂ)), by fun_prop⟩

/-- The longitude of the solid torus. -/
def longitudeMap : C(Circle, Circle × ℂ) := ⟨fun z => (z, 1), by fun_prop⟩

/-- The unit torus, parametrised by the plane with period `1`. -/
def torusPlane (x : ℝ × ℝ) : Circle × ℂ :=
  (Circle.exp (2 * Real.pi * x.1), (Circle.exp (2 * Real.pi * x.2) : ℂ))

/-- The parametrisation of the torus is continuous. -/
theorem continuous_torusPlane : Continuous torusPlane := by unfold torusPlane; fun_prop

/-- The torus lies off the core. -/
theorem torusPlane_mem (x : ℝ × ℝ) : torusPlane x ∈ offCore := Circle.coe_ne_zero _

/-- The parametrisation of the torus is periodic. -/
theorem torusPlane_add_int (x : ℝ × ℝ) (p q : ℤ) :
    torusPlane (x + ((p : ℝ), (q : ℝ))) = torusPlane x := by
  have h : ∀ (u : ℝ) (n : ℤ), Circle.exp (2 * Real.pi * (u + n)) = Circle.exp (2 * Real.pi * u) :=
    fun u n => by
      rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (n : ℝ), Circle.exp_int_mul_two_pi,
        mul_one]
  simp only [torusPlane, Prod.fst_add, Prod.snd_add, h]

/-- A lift of a closed path of the circle, with period `1`. -/
theorem exists_unit_lift (c : C(I, Circle)) (hc : c 0 = c 1) :
    ∃ (L : C(I, ℝ)) (n : ℤ), (∀ s, Circle.exp (2 * Real.pi * L s) = c s) ∧ L 1 = L 0 + n := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, Circle.exp e = c 0 := ⟨_, Circle.exp_arg (c 0)⟩
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts c e he.symm
  have hΓ' : ∀ s, Circle.exp (Γ s) = c s := congrFun hΓ
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hΓ' 1).trans (hc.symm.trans (hΓ' 0).symm))
  refine ⟨⟨fun s => Γ s / (2 * Real.pi), by fun_prop⟩, n, fun s => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hΓ']
  · simp only [ContinuousMap.coe_mk]
    rw [hn, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

/-- **A cocycle off the core without periods.**  A cochain which is a cocycle off the core and
vanishes on the meridian and on the longitude is a coboundary off the core. -/
theorem exists_coboundary_of_longitude_meridian {φ : singularCochain (Circle × ℂ) ℤ 1}
    (hφ : IsVanishingOn (singularCoboundary ℤ (Circle × ℂ) ℤ 1 φ) offCore)
    (hl : φ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) = 0)
    (hm : φ (ofPath ((Circle.loop 0 1).map meridianMap.continuous)) = 0) :
    ∃ χ : singularCochain (Circle × ℂ) ℤ 0,
      IsVanishingOn (φ - singularCoboundary ℤ (Circle × ℂ) ℤ 0 χ) offCore := by
  refine exists_isVanishingOn_sub_coboundary_of_loops hφ fun x γ hγ => ?_
  have hne : ∀ s, (γ s).2 ≠ 0 := hγ
  -- two lifts of the angles
  obtain ⟨L₁, n, hL₁, hn⟩ := exists_unit_lift ⟨fun s => (γ s).1, by fun_prop⟩
    (by simp [γ.source, γ.target])
  obtain ⟨L₂, m, hL₂, hm'⟩ := exists_unit_lift
    ⟨fun s => ⟨(γ s).2 / (‖(γ s).2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hne s])⟩,
      Continuous.subtype_mk ((continuous_snd.comp γ.continuous).div
        (Complex.continuous_ofReal.comp (continuous_snd.comp γ.continuous).norm)
        fun s => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne s))) _⟩
    (Circle.ext (show (γ 0).2 / (‖(γ 0).2‖ : ℂ) = (γ 1).2 / (‖(γ 1).2‖ : ℂ) by
      rw [γ.source, γ.target]))
  have hL₁' : ∀ s, Circle.exp (2 * Real.pi * L₁ s) = (γ s).1 := hL₁
  have hL₂' : ∀ s, (Circle.exp (2 * Real.pi * L₂ s) : ℂ) = (γ s).2 / (‖(γ s).2‖ : ℂ) := fun s =>
    congrArg Subtype.val (hL₂ s)
  -- radially onto the torus
  let A : C(I × I, Circle × ℂ) :=
    ⟨fun q => ((γ q.2).1, (((1 - (q.1 : ℝ)) + (q.1 : ℝ) / ‖(γ q.2).2‖ : ℝ) : ℂ) * (γ q.2).2), by
      refine Continuous.prodMk (by fun_prop) ((Complex.continuous_ofReal.comp ?_).mul (by fun_prop))
      exact (by fun_prop : Continuous fun q : I × I => 1 - (q.1 : ℝ)).add
        ((by fun_prop : Continuous fun q : I × I => (q.1 : ℝ)).div₀ (by fun_prop)
          fun q => norm_ne_zero_iff.2 (hne q.2))⟩
  have hA : ∀ q, A q ∈ offCore := fun q => mul_ne_zero (Complex.ofReal_ne_zero.2 (by
    have h := norm_pos_iff.2 (hne q.2)
    rcases q.1.2.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2) (div_pos h0 h)))) (hne q.2)
  let B : C(I × I, Circle × ℂ) := ⟨fun q => torusPlane
    ((1 - (q.1 : ℝ)) * L₁ q.2 + q.1 * ((q.2 : ℝ) * n),
      (1 - (q.1 : ℝ)) * L₂ q.2 + q.1 * ((q.2 : ℝ) * m)),
    continuous_torusPlane.comp (by fun_prop)⟩
  have hB : ∀ r, B (r, 0) = B (r, 1) := fun r => by
    simp only [B, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, mul_zero,
      add_zero, one_mul, hn, hm']
    rw [← torusPlane_add_int _ n m]
    congr 1
    ext <;> simp <;> ring
  have hAB : ∀ s, A (1, s) = B (0, s) := fun s => by
    simp only [A, B, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, torusPlane,
      sub_zero, one_mul, zero_mul, add_zero, hL₁', hL₂', sub_self, zero_add]
    push_cast
    ring_nf
  let β : Path (B (0, 0)) (B (0, 0)) := ⟨⟨fun s => B (0, s), by fun_prop⟩, rfl, (hB 0).symm⟩
  let β' : Path (torusPlane (0, 0)) (torusPlane (0, 0)) :=
    ⟨⟨fun s => B (1, s), by fun_prop⟩, by simp [B], by
      simp only [B, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rw [← torusPlane_add_int (0, 0) n m]
      simp⟩
  rw [apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn hφ A hA
      (fun r => by simp [A, γ.source, γ.target]) γ β (fun s => by simp [A]) (fun s => (hAB s).symm),
    apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn hφ B (fun q => torusPlane_mem _) hB β β'
      (fun _ => rfl) (fun _ => rfl)]
  -- the straight loop, in the subspace
  let F : ℝ × ℝ → offCore := fun x => ⟨torusPlane x, torusPlane_mem x⟩
  have hF : Continuous F := continuous_torusPlane.subtype_mk _
  have hF0 : ∀ p q : ℤ, F ((p : ℝ), (q : ℝ)) = F (0, 0) := fun p q => Subtype.ext (by
    have h := torusPlane_add_int (0, 0) p q
    simpa using h)
  let s₁ := FundamentalGroup.planePath hF (FundamentalGroup.planeSegment (0, 0) ((n : ℝ), 0))
    rfl (by simpa using hF0 n 0)
  let s₂ := FundamentalGroup.planePath hF
    (FundamentalGroup.planeSegment ((n : ℝ), 0) ((n : ℝ), (m : ℝ)))
    (by simpa using hF0 n 0) (hF0 n m)
  let s₃ := FundamentalGroup.planePath hF (FundamentalGroup.planeSegment (0, 0) ((n : ℝ), (m : ℝ)))
    rfl (hF0 n m)
  have hφ' : singularCochainMap ℤ ℤ 1 ((ContinuousMap.id _).restrict offCore) φ ∈
      SingularCochain.oneCocycles offCore ℤ := by
    have h := singularCochainMap_restrict_mem_cocycles hφ
    rw [singularCocycles_one_eq] at h
    exact h
  have h3 : s₃.Homotopic (s₁.trans s₂) := by
    have h := FundamentalGroup.planePath_homotopic hF
      (FundamentalGroup.planeSegment ((0 : ℝ), (0 : ℝ)) ((n : ℝ), (m : ℝ)))
      ((FundamentalGroup.planeSegment ((0 : ℝ), (0 : ℝ)) ((n : ℝ), (0 : ℝ))).trans
        (FundamentalGroup.planeSegment ((n : ℝ), (0 : ℝ)) ((n : ℝ), (m : ℝ))))
      (y := F (0, 0)) (y' := F (0, 0)) rfl (hF0 n m)
    rwa [FundamentalGroup.planePath_trans] at h
  have hval := SingularCochain.map_ofPath_eq_of_homotopic hφ' h3
  rw [SingularCochain.map_ofPath_trans hφ'] at hval
  simp only [singularCochainMap_restrict_ofPath] at hval
  rw [ofPath_eq_ofPath_of_forall β' (s₃.map continuous_subtype_val) (fun s => by
    simp [β', B, s₃, F, FundamentalGroup.planeSegment, smul_eq_mul]), hval]
  -- the two sides run on the longitude and on the meridian
  have hlon : ∀ {z : Circle} (η : Path z z), φ (ofPath (η.map longitudeMap.continuous)) = 0 :=
    fun η => apply_ofPath_map_circle_eq_zero hφ _ (fun z => (one_ne_zero : (1 : ℂ) ≠ 0)) hl η
  have hmer : ∀ {z : Circle} (η : Path z z), φ (ofPath (η.map meridianMap.continuous)) = 0 :=
    fun η => apply_ofPath_map_circle_eq_zero hφ _ (fun z => Circle.coe_ne_zero z) hm η
  rw [ofPath_eq_ofPath_of_forall (s₁.map continuous_subtype_val)
      ((Circle.loop 0 n).map longitudeMap.continuous) (fun s => ?_),
    hlon, ofPath_eq_ofPath_of_forall (s₂.map continuous_subtype_val)
      ((Circle.loop 0 m).map meridianMap.continuous) (fun s => ?_), hmer, add_zero]
  · simp only [s₂, F, Path.map_coe, Function.comp_apply, FundamentalGroup.planePath_apply]
    refine Prod.ext ?_ ?_
    · simp [torusPlane, FundamentalGroup.planeSegment, meridianMap, mul_comm (2 * Real.pi)]
    · refine congrArg (fun z : Circle => (z : ℂ)) (congrArg Circle.exp ?_)
      simp [FundamentalGroup.planeSegment]; ring
  · simp only [s₁, F, Path.map_coe, Function.comp_apply, FundamentalGroup.planePath_apply]
    refine Prod.ext (congrArg Circle.exp ?_) ?_
    · simp [FundamentalGroup.planeSegment]; ring
    · simp [torusPlane, FundamentalGroup.planeSegment, longitudeMap]

end Knot.HalfSolvable

/-
Primitives of closed forms on the open stars of the triangulated sphere.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarPrimitives
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The open stars of the sphere triangulated by the boundary of a simplex

The open star of a face `s` of the boundary of the simplex with the vertices `-(e₀ + ⋯ + eₙ)`,
`e₀, …, eₙ`, projected to the unit sphere, is the trace on the sphere of an open cone that is
star-convex about the sum of the vertices in `s`.  A closed form on it pulls back along the
radial projection to a closed form on the cone, which has a primitive; the restriction of the
primitive to the sphere is a primitive of the form.

## Main result

* `Gauge.IsReidemeisterTorsion.hasStarPrimitives_sphereTriangulation`.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Metric

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

variable {n : ℕ}

/-- The open cone over the open star of the vertices `s`: the vectors whose coordinates in the
vertices, the coefficient of the vertex `0` being `0`, are not minimal at the vertices of `s`. -/
def starCone (s : Finset (Fin (n + 2))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | ∀ v ∈ s, ∃ w, (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) w <
    (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) v}

/-- The cone is open. -/
theorem isOpen_starCone (s : Finset (Fin (n + 2))) : IsOpen (starCone s) := by
  have hc : ∀ w : Fin (n + 2), Continuous fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) w := by
    intro w
    refine Fin.cases ?_ (fun k => ?_) w
    · simpa using continuous_const
    · simpa [Function.comp_def] using (continuous_apply k).comp (PiLp.continuous_ofLp 2 fun _ : Fin (n + 1) => ℝ)
  have hset : starCone s = ⋂ v ∈ s, ⋃ w, {z : EuclideanSpace ℝ (Fin (n + 1)) |
      (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) w <
        (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) v} := by
    ext z
    simp [starCone]
  rw [hset]
  exact isOpen_biInter_finset fun v _ => isOpen_iUnion fun w => isOpen_lt (hc w) (hc v)

/-- The coordinates are linear. -/
theorem cons_zero_add_smul (a b : ℝ) (x y : EuclideanSpace ℝ (Fin (n + 1))) (w : Fin (n + 2)) :
    (Fin.cons 0 fun k => (a • x + b • y) k : Fin (n + 2) → ℝ) w =
      a * (Fin.cons 0 fun k => x k : Fin (n + 2) → ℝ) w +
        b * (Fin.cons 0 fun k => y k : Fin (n + 2) → ℝ) w := by
  refine Fin.cases ?_ (fun k => ?_) w <;> simp

/-- For a face `s` the cone is star-convex about the sum of the vertices in `s`. -/
theorem starConvex_starCone {s : Finset (Fin (n + 2))} (hs : s ≠ Finset.univ) :
    StarConvex ℝ (∑ i, (if i ∈ s then (1 : ℝ) else 0) • Manifold.simplexVertex n i)
      (starCone s) := by
  set y : Fin (n + 2) → ℝ := fun i => if i ∈ s then 1 else 0 with hy
  set p := ∑ i, y i • Manifold.simplexVertex n i with hp
  have hc : ∀ w, (Fin.cons 0 fun k => p k : Fin (n + 2) → ℝ) w = y w - y 0 := by
    intro w
    refine Fin.cases ?_ (fun k => ?_) w
    · simp
    · rw [Fin.cons_succ, hp]
      exact Manifold.sum_smul_simplexVertex_apply n y k
  intro z hz a b ha hb hab v hv
  simp only [cons_zero_add_smul, hc]
  rcases hb.eq_or_lt with rfl | hb'
  · obtain ⟨w, hw⟩ : ∃ w, w ∉ s := by
      by_contra hcon
      exact hs (Finset.eq_univ_iff_forall.2 fun w => by_contra fun hw => hcon ⟨w, hw⟩)
    refine ⟨w, ?_⟩
    simp [hy, hv, hw, show a = 1 by linarith]
  · obtain ⟨w, -, hw⟩ := Finset.exists_min_image Finset.univ
      (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) Finset.univ_nonempty
    obtain ⟨w', hw'⟩ := hz v hv
    refine ⟨w, ?_⟩
    have h1 : (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) w <
        (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) v :=
      lt_of_le_of_lt (hw w' (Finset.mem_univ _)) hw'
    have h2 : y w ≤ y v := by
      simp only [hy, if_pos hv]
      split_ifs <;> norm_num
    nlinarith [mul_lt_mul_of_pos_left h1 hb', mul_le_mul_of_nonneg_left h2 ha]

/-- A cone over a non-empty set of vertices misses the origin and contains the radial
projections of its points. -/
theorem starCone_radial {s : Finset (Fin (n + 2))} (hs : s.Nonempty)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ starCone s) :
    z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ starCone s := by
  have h0 : z ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hs
    obtain ⟨w, hw⟩ := hz v hv
    revert hw
    refine Fin.cases ?_ (fun k => ?_) v <;> refine Fin.cases ?_ (fun k => ?_) w <;> simp
  refine ⟨h0, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := hz v hv
  refine ⟨w, ?_⟩
  have h1 : ∀ w, (Fin.cons 0 fun k => (‖z‖⁻¹ • z) k : Fin (n + 2) → ℝ) w =
      ‖z‖⁻¹ * (Fin.cons 0 fun k => z k : Fin (n + 2) → ℝ) w := fun w => by
    refine Fin.cases ?_ (fun k => ?_) w <;> simp
  rw [h1, h1]
  exact mul_lt_mul_of_pos_left hw (inv_pos.2 (norm_pos_iff.2 h0))

/-- The open star of a set of vertices is the trace of the cone on the sphere. -/
theorem mem_openStarB_sphereTriangulation_iff (s : Finset (Fin (n + 2)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    u ∈ openStarB (Manifold.sphereTriangulation n) s ↔
      (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ starCone s := by
  obtain ⟨y, rfl⟩ := (Manifold.simplexBoundaryHomeomorphSphere n).surjective u
  have hiff : Manifold.simplexBoundaryHomeomorphSphere n y ∈
      openStarB (Manifold.sphereTriangulation n) s ↔ ∀ v ∈ s, y.1 v ≠ 0 := by
    change Manifold.simplexBoundaryHomeomorphSphere n y ∈
      Manifold.simplexBoundaryHomeomorphSphere n '' {x | ∀ v ∈ s, x.1 v ≠ 0} ↔ _
    rw [(Manifold.simplexBoundaryHomeomorphSphere n).injective.mem_set_image]
    rfl
  rw [hiff]
  obtain ⟨hy, i, hi⟩ := Manifold.mem_realization_simplexBoundary_iff.1 y.2
  set N := ‖∑ j, y.1 j • Manifold.simplexVertex n j‖ with hN
  have hNpos : 0 < N := norm_pos_iff.2 (Manifold.sum_smul_simplexVertex_ne_zero y.2)
  have hc : ∀ w, (Fin.cons 0 fun k => (Manifold.simplexBoundaryHomeomorphSphere n y :
      EuclideanSpace ℝ (Fin (n + 1))) k : Fin (n + 2) → ℝ) w = N⁻¹ * (y.1 w - y.1 0) := by
    intro w
    refine Fin.cases ?_ (fun k => ?_) w
    · simp
    · rw [Fin.cons_succ, Manifold.coe_simplexBoundaryHomeomorphSphere]
      simp only [PiLp.smul_apply, Manifold.sum_smul_simplexVertex_apply, smul_eq_mul, hN]
  simp only [starCone, Set.mem_ofPred_eq, hc]
  refine forall₂_congr fun v _ => ⟨fun hne => ⟨i, ?_⟩, fun ⟨w, hw⟩ => ?_⟩
  · refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 hNpos)
    rw [hi]
    linarith [lt_of_le_of_ne (hy.1 v) (Ne.symm hne)]
  · intro hv
    have h1 := lt_of_mul_lt_mul_left hw (inv_nonneg.2 hNpos.le)
    linarith [hy.1 w]

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}

/-- A closed form with values in the Lie algebra on the trace on the sphere of an open cone,
star-convex about a point, is the exterior derivative of such a form there. -/
theorem exists_extDeriv_eq_of_cone {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} (hU : IsOpen U) (hc : StarConvex ℝ c U)
    (hray : ∀ z ∈ U, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ U) {W : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hW : ∀ u, u ∈ W ↔ (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ U) (hne : W.Nonempty) {p : ℕ}
    {η : (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) x [⋀^Fin (p + 1)]→L[ℝ] 𝔸}
    (hη : IsLieForm G W η) (hd : ∀ x ∈ W, Manifold.extDeriv (𝓡 n) η x = 0) :
    ∃ θ : (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] 𝔸,
      IsLieForm G W θ ∧ ∀ x ∈ W, Manifold.extDeriv (𝓡 n) θ x = η x := by
  let F := EuclideanSpace ℝ (Fin (n + 1))
  have : Fact (Module.finrank ℝ F = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨v₀, -⟩ := hne
  set ρ : F → sphere (0 : F) 1 := Manifold.SphereCone.radial v₀ with hρ
  have hρW : ∀ z ∈ U, ρ z ∈ W := fun z hz => by
    rw [hW, hρ, Manifold.SphereCone.coe_radial v₀ (hray z hz).1]
    exact (hray z hz).2
  have hρs : ∀ z ∈ U, ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, F) (𝓡 n) ∞ ρ z' := fun z hz => by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    exact (Manifold.SphereCone.contMDiffOn_radial (n := n) v₀).contMDiffAt
      (isOpen_ne.mem_nhds (hray z' hz').1)
  set β : F → F [⋀^Fin (p + 1)]→L[ℝ] 𝔸 := Manifold.pullback 𝓘(ℝ, F) (𝓡 n) ρ η with hβ
  have hβs : ContDiffOn ℝ ∞ β U := fun z hz => by
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, F)) (hρs z hz)
      (hη _ (hρW z hz)).1
    rw [Manifold.formInChart_modelSpace] at h1
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe_symm] at h1
    exact h1.mono (subset_univ _)
  have hβd : ∀ z ∈ U, _root_.extDeriv β z = 0 := fun z hz => by
    rw [← Manifold.extDeriv_self β]
    refine (Manifold.extDeriv_pullback_apply (hρs z hz)
      ((hη _ (hρW z hz)).1.differentiableWithinAt (by simp))).trans ?_
    ext v
    rw [Manifold.pullback_apply, hd _ (hρW z hz)]
    rfl
  obtain ⟨θ₁, hθ₁, hθ₁d⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex hU hc hβs hβd
  obtain ⟨P₀, hP₀⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (Submodule.span ℝ (lieAlgebra G))
  set P : 𝔸 →L[ℝ] 𝔸 := (Submodule.span ℝ (lieAlgebra G)).subtypeL.comp P₀ with hP
  set θ₂ : F → F [⋀^Fin p]→L[ℝ] 𝔸 := fun z => P.compContinuousAlternatingMap (θ₁ z) with hθ₂
  have hchart : ∀ z ∈ U, ∀ θ : F → F [⋀^Fin p]→L[ℝ] 𝔸, ContDiffWithinAt ℝ ∞ θ univ z →
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB 𝓘(ℝ, F) z θ) (range 𝓘(ℝ, F))
        (extChartAt 𝓘(ℝ, F) z z) := fun z _ θ hθ => by
    have h := Manifold.formInChart_modelSpace 𝓘(ℝ, F) (V := 𝔸) (k := p) z θ
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_
      (Filter.Eventually.of_forall fun y => congrFun h y) (congrFun h _)
    simpa [chartAt_self_eq] using hθ
  have hθ₁at : ∀ z ∈ U, ContDiffWithinAt ℝ ∞ θ₁ univ z := fun z hz =>
    (hθ₁.contDiffAt (hU.mem_nhds hz)).contDiffWithinAt
  have hθ₂at : ∀ z ∈ U, ContDiffWithinAt ℝ ∞ θ₂ univ z := fun z hz =>
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ F 𝔸 𝔸 (Fin p) P).contDiff
      |>.comp_contDiffWithinAt (hθ₁at z hz)
  have hθ₂d : ∀ z ∈ U, Manifold.extDeriv 𝓘(ℝ, F) (M := F) θ₂ z = β z := fun z hz => by
    refine (extDeriv_clm_comp_form_apply (I := 𝓘(ℝ, F)) (θ := θ₁) P
      ((hchart z hz θ₁ (hθ₁at z hz)).differentiableWithinAt (by simp))).trans ?_
    rw [Manifold.extDeriv_self θ₁, hθ₁d z hz]
    ext v
    exact congrArg Subtype.val (hP₀ ⟨_, (hη _ (hρW z hz)).2 _⟩)
  refine ⟨Manifold.pullback (𝓡 n) 𝓘(ℝ, F) (fun x => (x : F)) θ₂, fun x hx => ⟨?_, fun v => ?_⟩,
    fun x hx => ?_⟩
  · exact Manifold.contDiffWithinAt_formInChart_pullback (I' := 𝓘(ℝ, F))
      (Filter.Eventually.of_forall fun x' => contMDiff_coe_sphere x')
      (hchart _ ((hW x).1 hx) θ₂ (hθ₂at _ ((hW x).1 hx)))
  · exact (P₀ _).2
  · rw [Manifold.extDeriv_pullback_apply (I' := 𝓘(ℝ, F))
      (Filter.Eventually.of_forall fun x' => contMDiff_coe_sphere x')
      ((hchart _ ((hW x).1 hx) θ₂ (hθ₂at _ ((hW x).1 hx))).differentiableWithinAt (by simp))]
    ext v
    rw [Manifold.pullback_apply, hθ₂d _ ((hW x).1 hx), hβ, Manifold.pullback_apply]
    have hid : ρ ∘ (fun x : sphere (0 : F) 1 => (x : F)) = id :=
      funext (Manifold.SphereCone.radial_coe v₀)
    have hcomp : mfderiv (𝓡 n) (𝓡 n) (ρ ∘ fun x : sphere (0 : F) 1 => (x : F)) x =
        (mfderiv 𝓘(ℝ, F) (𝓡 n) ρ (x : F)).comp
          (mfderiv (𝓡 n) 𝓘(ℝ, F) (fun x : sphere (0 : F) 1 => (x : F)) x) :=
      mfderiv_comp x ((hρs _ ((hW x).1 hx)).self_of_nhds.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (m := ∞) x).mdifferentiableAt (by simp))
    rw [hid, mfderiv_id] at hcomp
    have key : ∀ (y : sphere (0 : F) 1), y = x → ∀ w : Fin (p + 1) → EuclideanSpace ℝ (Fin n),
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p + 1)]→L[ℝ] 𝔸 from η y) w = η x w := by
      rintro y rfl w
      rfl
    refine (key _ (Manifold.SphereCone.radial_coe v₀ x) _).trans (congrArg (η x) (funext fun i => ?_))
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L (v i))
      hcomp).symm

/-- **The triangulated sphere has primitives on its open stars.** -/
theorem hasStarPrimitives_sphereTriangulation (n : ℕ) (G : Submonoid 𝔸) :
    HasStarPrimitives (𝓡 n) G (Manifold.sphereTriangulation n) := by
  intro p s hs η hη hd
  have h : s.Nonempty ∧ s ≠ Finset.univ := mem_faces.1 hs
  exact exists_extDeriv_eq_of_cone (isOpen_starCone s) (starConvex_starCone h.2)
    (fun z hz => starCone_radial h.1 hz) (mem_openStarB_sphereTriangulation_iff s)
    (openStar_nonempty _ hs) hη hd

end IsReidemeisterTorsion

end Gauge

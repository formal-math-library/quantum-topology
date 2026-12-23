/-
Charts of the diagonal in the cotangent bundle with different polarisations.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Cotangent

/-!
# Charts with different polarisations

The zero section and the diagonal `p = q` of `T*ℂⁿ` have a chart for every linear polarisation
`(q, p) ↦ q + t p` with `t ≠ -1`.  These charts form a holomorphic family.

## Main definitions

* `FurtherTheory.LagrangianFloer.Cotangent.scaledSquares n a`: the function `a (q₁² + ⋯ + qₙ²)`.
* `FurtherTheory.LagrangianFloer.Cotangent.diagonal n`: the function with the diagonal as the graph
  of its differential.
* `FurtherTheory.LagrangianFloer.Cotangent.shearFamily`: the family of charts.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.Cotangent

variable {n : ℕ}

/-- The function `a (q₁² + ⋯ + qₙ²)`. -/
def scaledSquares (n : ℕ) (a : ℂ) (q : Coord n) : ℂ :=
  a * ∑ i, q i ^ 2

/-- The function is holomorphic. -/
theorem analyticAt_scaledSquares (a : ℂ) (q : Coord n) : AnalyticAt ℂ (scaledSquares n a) q :=
  contDiff_omega_iff_analyticOnNhd.1 (by unfold scaledSquares; fun_prop) q trivial

/-- Its differential. -/
theorem differential_scaledSquares (a : ℂ) (q : Coord n) :
    differential (scaledSquares n a) q = (2 * a) • q := by
  have h := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt (x := q)).pow 2)
    ).const_mul a
  funext i
  refine (congrArg (fun f : Coord n →L[ℂ] ℂ => f (Pi.single i 1)) h.fderiv).trans ?_
  simp [Pi.single_apply]
  ring

/-- The function `(q₁² + ⋯ + qₙ²) / 2`; the graph of its differential is the diagonal of `T*ℂⁿ`. -/
def diagonal (n : ℕ) : HolomorphicOn (⊤ : Opens (Coord n)) :=
  ⟨scaledSquares n 2⁻¹, fun q _ => analyticAt_scaledSquares _ q⟩

/-- The graph is the diagonal. -/
theorem mem_graph_diagonal {x : Coord n × Coord n} : x ∈ graph (diagonal n) ↔ x.2 = x.1 := by
  refine (and_iff_right (Opens.mem_top _)).trans ?_
  rw [show (fun i => fderiv ℂ (diagonal n).1 x.1 (Pi.single i 1)) = x.1 from
    (differential_scaledSquares 2⁻¹ x.1).trans (by simp)]

/-- The linear isomorphism `(q, p) ↦ (q + t p, p)`, which is empty for `t = -1`. -/
def shear (n : ℕ) (t : ℂ) : OpenPartialHomeomorph (Coord n × Coord n) (Coord n × Coord n) where
  toFun x := (x.1 + t • x.2, x.2)
  invFun x := (x.1 - t • x.2, x.2)
  source := {_x | 1 + t ≠ 0}
  target := {_x | 1 + t ≠ 0}
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := by simp
  right_inv' _ _ := by simp
  open_source := isOpen_const
  open_target := isOpen_const
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- The vector space has a point. -/
theorem nonempty_top : Nonempty (⊤ : Opens (Coord n)) := ⟨⟨0, trivial⟩⟩

attribute [local instance] nonempty_top graphChartedSpace graph_isManifold

variable (S₀ : CanonicalRoot n (graph (zeroOn (⊤ : Opens (Coord n)))))
  (S₁ : CanonicalRoot n (graph (diagonal n)))

/-- The polarisation `(q, p) ↦ q + t p` gives a chart with the function
`(q₁² + ⋯ + qₙ²) / 2 (1 + t)`. -/
def shearChart (t : ℂ) : LZeroChart (pair (diagonal n) S₀ S₁) where
  iso := shear n t
  potential := scaledSquares n (2 * (1 + t))⁻¹
  iso_mem_maximalAtlas := by
    refine (contDiffGroupoid ω 𝓘(ℂ, Coord n × Coord n)).mem_maximalAtlas_of_mem_groupoid ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨(by fun_prop : ContDiff ℂ ω fun x : Coord n × Coord n =>
        (x.1 + t • x.2, x.2)).contDiffOn,
      (by fun_prop : ContDiff ℂ ω fun x : Coord n × Coord n => (x.1 - t • x.2, x.2)).contDiffOn⟩
  iso_form_eq x _ v w := by
    let A : Coord n × Coord n →L[ℂ] Coord n × Coord n := ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℂ _ _ + t • ContinuousLinearMap.snd ℂ _ _)
      (ContinuousLinearMap.snd ℂ _ _)
    have h : HasFDerivAt (shear n t) A x := A.hasFDerivAt
    rw [mfderiv_eq_fderiv, h.fderiv]
    refine Eq.trans (b := ∑ i, (v.2 i * w.1 i - w.2 i * v.1 i)) rfl
      (Finset.sum_congr rfl fun i _ => ?_)
    exact (by ring : v.2 i * w.1 i - w.2 i * v.1 i =
      v.2 i * (w.1 i + t * w.2 i) - w.2 i * (v.1 i + t * v.2 i))
  iso_zero_mem _ h := h
  iso_analyticOn q _ := analyticAt_scaledSquares _ q
  iso_graph_mem _ h := h
  iso_mem_fst_iff x _ := mem_graph_zeroOn.trans (and_iff_right (Opens.mem_top _))
  iso_mem_snd_iff x h := by
    have h' : 1 + t ≠ 0 := h
    rw [differential_scaledSquares, show 2 * (2 * (1 + t))⁻¹ = (1 + t)⁻¹ by field_simp]
    refine (mem_graph_diagonal.trans ?_).trans (eq_inv_smul_iff₀ h').symm
    exact (add_left_inj (t • x.2)).symm.trans (by rw [add_smul, one_smul]; rfl)

/-- The function of the chart vanishes at its critical points. -/
theorem shearChart_toChart (t : ℂ) : (shearChart S₀ S₁ t).toChart = shear n t :=
  (shearChart S₀ S₁ t).toChart_eq_iso fun q h h0 => by
    have h' : 1 + t ≠ 0 := h
    have h1 : differential (scaledSquares n (2 * (1 + t))⁻¹) q = 0 := h0
    rw [differential_scaledSquares, smul_eq_zero] at h1
    show scaledSquares n (2 * (1 + t))⁻¹ q = 0
    rw [h1.resolve_left (by simp [h'])]
    simp [scaledSquares]

/-- The charts form a holomorphic family. -/
def shearFamily : LZeroChartFamily (pair (diagonal n) S₀ S₁) 1 :=
  ⟨fun t => shearChart S₀ S₁ (t 0), by
    have h : ∀ t : ℂ, (shearChart S₀ S₁ t).toChart.target = {_x | 1 + t ≠ 0} := fun t => by
      rw [shearChart_toChart]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [h]
      exact isOpen_ne_fun (f := fun x : Coord 1 × Coord n × Coord n => 1 + x.1 0) (by fun_prop)
        continuous_const
    · exact (by fun_prop : ContDiff ℂ ω fun x : Coord 1 × Coord n × Coord n =>
        (x.2.1 - x.1 0 • x.2.2, x.2.2)).contMDiff.contMDiffOn
    · exact fun z hz => ((contDiff_omega_iff_analyticOnNhd.1 (by fun_prop :
        ContDiff ℂ ω fun z : Coord 1 × Coord n => 2 * (1 + z.1 0)) z trivial).inv
          (mul_ne_zero two_ne_zero hz.1)).mul (contDiff_omega_iff_analyticOnNhd.1 (by fun_prop :
            ContDiff ℂ ω fun z : Coord 1 × Coord n => ∑ i, z.2 i ^ 2) z trivial)⟩

end FurtherTheory.LagrangianFloer.Cotangent

end

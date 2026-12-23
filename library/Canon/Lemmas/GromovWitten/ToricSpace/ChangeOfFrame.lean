/-
The changes of frames of the tangent bundle of a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.TangentAction

/-!
# The changes of frames of a toric threefold

The tangent bundle of the toric threefold of a triangulation has a frame on the chart of every
triangle.  The charts are monomials in each other, and so are the changes of frames.  Along a curve
that leaves the chart of a triangle at a point, its frame is meromorphic there.

## Main definitions

* `GromovWitten.ToricTriangulation.triangleAt`: a triangle whose chart contains a given point.

## Main results

* `GromovWitten.ToricTriangulation.changeOfFrame_changeOfFrame`: the cocycle rule.
* `GromovWitten.ToricTriangulation.changeOfFrame_apply`: the changes of frames by monomials.
* `GromovWitten.ToricTriangulation.meromorphicAt_changeOfFrame`: their poles along a curve.
-/

open Filter Set Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {σ τ ρ : Fin X.numTriangles} {x : X.ComplexPoints}

/-- A triangle whose chart contains a given point. -/
def triangleAt (x : X.ComplexPoints) : Fin X.numTriangles :=
  (exists_mem_piece x).choose

theorem mem_source_triangleAt (x : X.ComplexPoints) : x ∈ (chart (triangleAt x)).source :=
  mem_chart_source _ x

/-- **The cocycle rule** for the changes of frames. -/
theorem changeOfFrame_changeOfFrame (hσ : x ∈ (chart σ).source) (hτ : x ∈ (chart τ).source)
    (hρ : x ∈ (chart ρ).source) (w : Fin 3 → ℂ) :
    changeOfFrame τ ρ x (changeOfFrame σ τ x w) = changeOfFrame σ ρ x w := by
  have hx : (chart τ ∘ X.chartMap σ) (chart σ x) = chart τ x :=
    congrArg (chart τ) ((chart σ).left_inv hσ)
  have h1 := fderiv_comp (chart σ x)
    (by rw [hx]; exact (contDiffAt_chart_chartMap hτ hρ).differentiableAt (by simp))
    ((contDiffAt_chart_chartMap hσ hτ).differentiableAt (by simp))
  rw [hx] at h1
  have h2 : (chart ρ ∘ X.chartMap τ) ∘ chart τ ∘ X.chartMap σ =ᶠ[𝓝 (chart σ x)]
      chart ρ ∘ X.chartMap σ := by
    filter_upwards [((chart σ).isOpen_inter_preimage_symm (chart τ).open_source).mem_nhds
      ⟨(chart σ).map_source hσ, by rwa [mem_preimage, (chart σ).left_inv hσ]⟩] with p hp
    exact congrArg (chart ρ) ((chart τ).left_inv hp.2)
  rw [h2.fderiv_eq] at h1
  exact (DFunLike.congr_fun h1 w).symm

/-- **The changes of frames** are given by the derivatives of monomials. -/
theorem changeOfFrame_apply (hσ : x ∈ (chart σ).source) (hτ : x ∈ (chart τ).source)
    (w : Fin 3 → ℂ) (i : Fin 3) : changeOfFrame σ τ x w i =
      ∑ l, (∏ j ∈ Finset.univ.erase l, chart σ x j ^ X.bary τ i (X.vertex σ j)) *
        (X.bary τ i (X.vertex σ l) * chart σ x l ^ (X.bary τ i (X.vertex σ l) - 1) * w l) := by
  have hx : X.chartMap σ (chart σ x) = x := (chart σ).left_inv hσ
  have h0 : ∀ j, X.vertex σ j ∉ range (X.vertex τ) → chart σ x j ≠ 0 := by
    rw [chart_source, ← hx] at hτ
    exact chartMap_mem_piece.1 hτ
  have h1 : ∀ j, chart σ x j ≠ 0 ∨ 0 ≤ X.bary τ i (X.vertex σ j) := fun j => by
    by_cases hj : X.vertex σ j ∈ range (X.vertex τ)
    · obtain ⟨k, hk⟩ := hj
      rw [← hk, bary_vertex]
      right
      split_ifs <;> simp
    · exact .inl (h0 j hj)
  have hd : ∀ j, HasFDerivAt (fun u : Fin 3 → ℂ => u j ^ X.bary τ i (X.vertex σ j))
      (((X.bary τ i (X.vertex σ j) : ℂ) * chart σ x j ^ (X.bary τ i (X.vertex σ j) - 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) (chart σ x) := fun j =>
    HasDerivAt.comp_hasFDerivAt (h₂ := fun z : ℂ => z ^ X.bary τ i (X.vertex σ j)) (chart σ x)
      (hasDerivAt_zpow _ _ (h1 j)) (hasFDerivAt_apply j _)
  have h2 := HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => hd j
  have h3 := ((contDiffAt_chart_chartMap hσ hτ).differentiableAt (by simp)).hasFDerivAt
  have h4 := hasFDerivAt_pi'.1 h3 i
  have h5 : (fun u => (chart τ ∘ X.chartMap σ) u i) =ᶠ[𝓝 (chart σ x)]
      fun u => ∏ j, u j ^ X.bary τ i (X.vertex σ j) := by
    filter_upwards [((chart σ).isOpen_inter_preimage_symm (chart τ).open_source).mem_nhds
      ⟨(chart σ).map_source hσ, by rwa [mem_preimage, (chart σ).left_inv hσ]⟩] with p hp
    have h6 : X.chartMap σ p ∈ (chart τ).source := hp.2
    rw [chart_source] at h6
    exact chart_chartMap_apply (chartMap_mem_piece.1 h6) i
  refine (DFunLike.congr_fun ((h4.congr_of_eventuallyEq h5.symm).unique h2) w).trans ?_
  simp [mul_assoc]

/-- The coordinates in one chart are monomials in those in another. -/
theorem chart_apply_eq_prod (hσ : x ∈ (chart σ).source) (hτ : x ∈ (chart τ).source) (i : Fin 3) :
    chart τ x i = ∏ j, chart σ x j ^ X.bary τ i (X.vertex σ j) := by
  have hx : X.chartMap σ (chart σ x) = x := (chart σ).left_inv hσ
  rw [chart_source, ← hx] at hτ
  nth_rw 1 [← hx]
  exact chart_chartMap_apply (chartMap_mem_piece.1 hτ) i

/-! ### Along a curve -/

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → X.ComplexPoints} {y : Y}

/-- The coordinates of a curve are meromorphic next to a point where it leaves the chart. -/
theorem meromorphicAt_chart_comp (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (h : ∀ᶠ z in 𝓝[≠] chartAt ℂ y y, f ((chartAt ℂ y).symm z) ∈ (chart σ).source) (i : Fin 3) :
    MeromorphicAt (fun z => chart σ (f ((chartAt ℂ y).symm z)) i) (chartAt ℂ y y) := by
  obtain ⟨τ, hτ⟩ := exists_mem_piece (f y)
  rw [← chart_source] at hτ
  have h1 : ∀ j, MeromorphicAt (fun z => chart τ (f ((chartAt ℂ y).symm z)) j) (chartAt ℂ y y) :=
    fun j => (analyticAt_comp_symm (f := fun x => chart τ (f x) j) ⟨_, chart_mem_atlas ℂ y⟩
      (mem_chart_target ℂ y) (by
      rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
      filter_upwards [eventually_mem_source hf.continuous hτ] with x hx
      exact mdifferentiableAt_chart_comp hf hx j)).meromorphicAt
  refine (MeromorphicAt.fun_prod fun j _ =>
    (h1 j).zpow (X.bary σ i (X.vertex τ j)) : MeromorphicAt (fun z => ∏ j, _) _).congr ?_
  filter_upwards [h, (tendsto_chartAt_symm_punctured y).eventually (mem_nhdsWithin_of_mem_nhds
    (eventually_mem_source hf.continuous hτ))] with z h2 h3
  exact (chart_apply_eq_prod h3 h2 i).symm

/-- **The changes of frames along a curve** are meromorphic. -/
theorem meromorphicAt_changeOfFrame (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hσ : ∀ᶠ z in 𝓝[≠] chartAt ℂ y y, f ((chartAt ℂ y).symm z) ∈ (chart σ).source)
    (hτ : ∀ᶠ z in 𝓝[≠] chartAt ℂ y y, f ((chartAt ℂ y).symm z) ∈ (chart τ).source)
    {w : Fin 3 → ℂ → ℂ} (hw : ∀ i, MeromorphicAt (w i) (chartAt ℂ y y)) (i : Fin 3) :
    MeromorphicAt (fun z => changeOfFrame σ τ (f ((chartAt ℂ y).symm z)) (w · z) i)
      (chartAt ℂ y y) := by
  have h1 := meromorphicAt_chart_comp hf hσ
  refine MeromorphicAt.congr (f := fun z => ∑ l, (∏ j ∈ Finset.univ.erase l,
    chart σ (f ((chartAt ℂ y).symm z)) j ^ X.bary τ i (X.vertex σ j)) *
      (X.bary τ i (X.vertex σ l) * chart σ (f ((chartAt ℂ y).symm z)) l ^
        (X.bary τ i (X.vertex σ l) - 1) * w l z)) (.fun_sum fun l _ => .mul
          (.fun_prod fun j _ => (h1 j).zpow _) (((MeromorphicAt.const _ _).mul
            ((h1 l).zpow _)).mul (hw l))) ?_
  filter_upwards [hσ, hτ] with z h2 h3
  exact (changeOfFrame_apply h2 h3 _ i).symm

end GromovWitten.ToricTriangulation

import Canon.Lemmas.Links2.CoherentDiagram.Cube
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The simplex of a chain of paths in the cube

A chain `I₀ ⊆ … ⊆ Iₙ` of paths from `i` to `j` in a linear order, that is of subsets of `[i, j]`
with both ends, is an `n`-simplex of the cube of functions on `[i, j]`: the point with the
barycentric coordinates `x₀, …, xₙ` is the sum of the `x_r` times the indicator function of `I_r`.

* `Cube.ofChain σ x`: this point.
* `chainMap i j`: the map of simplicial sets from the nerve of the paths to the singular simplices
  of the cube.
-/

universe v

open CategoryTheory Opposite

namespace Published2.TopologicalThickening

variable {J : Type v} [LinearOrder J]

open scoped Classical in
/-- The point with barycentric coordinates `x` in the simplex of a chain of paths. -/
noncomputable def Cube.ofChain {i j : J} {n : ℕ} (σ : ComposableArrows (SimplicialThickening.Path i j) n)
    (x : stdSimplex ℝ (Fin (n + 1))) : Cube i j :=
  ⟨fun k => ⟨∑ r with k ∈ (σ.obj r).I, x r, Finset.sum_nonneg fun r _ => stdSimplex.zero_le x r,
      (Finset.sum_le_univ_sum_of_nonneg fun r => stdSimplex.zero_le x r).trans
        (stdSimplex.sum_eq_one x).le⟩,
    Subtype.ext (by simp [(σ.obj _).left]), Subtype.ext (by simp [(σ.obj _).right]), fun k h => by
      obtain ⟨r, hr⟩ : ∃ r, k ∈ (σ.obj r).I := by
        by_contra! hc
        exact h (Subtype.ext (by simp [hc]))
      exact ⟨(σ.obj r).left_le k hr, (σ.obj r).le_right k hr⟩⟩

namespace Cube

variable {i j k : J} {n : ℕ}

open scoped Classical in
theorem coe_ofChain (σ : ComposableArrows (SimplicialThickening.Path i j) n)
    (x : stdSimplex ℝ (Fin (n + 1))) (k : J) :
    ((ofChain σ x).1 k : ℝ) = ∑ r with k ∈ (σ.obj r).I, x r :=
  rfl

theorem continuous_ofChain (σ : ComposableArrows (SimplicialThickening.Path i j) n) :
    Continuous (ofChain σ) := by
  classical
  refine Continuous.subtype_mk (continuous_pi fun k => Continuous.subtype_mk
    (continuous_finsetSum _ fun r _ => ?_) _) _
  exact (_root_.continuous_apply r).comp continuous_subtype_val

open scoped Classical in
/-- The point of a path is its indicator function. -/
theorem ofChain_zero (σ : ComposableArrows (SimplicialThickening.Path i j) 0)
    (x : stdSimplex ℝ (Fin 1)) (k : J) :
    (ofChain σ x).1 k = if k ∈ (σ.obj 0).I then 1 else 0 := by
  refine Subtype.ext ((coe_ofChain σ x k).trans ?_)
  split_ifs with hk
  · rw [Finset.filter_true_of_mem fun r _ => Fin.fin_one_eq_zero r ▸ hk]
    exact stdSimplex.sum_eq_one x
  · rw [Finset.filter_false_of_mem fun r _ => Fin.fin_one_eq_zero r ▸ hk, Finset.sum_empty]
    rfl

/-- A reparametrised chain has the points with the pushed forward coordinates. -/
theorem ofChain_map {m : ℕ} (σ : ComposableArrows (SimplicialThickening.Path i j) n)
    (σ' : ComposableArrows (SimplicialThickening.Path i j) m) (f : Fin (m + 1) → Fin (n + 1))
    (h : ∀ r, σ'.obj r = σ.obj (f r)) (x : stdSimplex ℝ (Fin (m + 1))) :
    ofChain σ' x = ofChain σ (stdSimplex.map f x) := by
  classical
  refine Subtype.ext (funext fun k => Subtype.ext ?_)
  simp only [coe_ofChain, h, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

/-- The union of two chains has the composite of their points. -/
theorem ofChain_comp (σ : ComposableArrows (SimplicialThickening.Path i j) n)
    (τ : ComposableArrows (SimplicialThickening.Path j k) n)
    (ρ : ComposableArrows (SimplicialThickening.Path i k) n)
    (h : ∀ r, (ρ.obj r).I = (σ.obj r).I ∪ (τ.obj r).I) (x : stdSimplex ℝ (Fin (n + 1))) :
    ofChain ρ x = (ofChain σ x).comp (ofChain τ x) := by
  classical
  refine Subtype.ext (funext fun l => Subtype.ext ?_)
  change _ = max ((ofChain σ x).1 l : ℝ) ((ofChain τ x).1 l)
  have hσ : j < l → ∀ r, l ∉ (σ.obj r).I := fun hl r hr => hl.not_ge ((σ.obj r).le_right l hr)
  have hτ : l < j → ∀ r, l ∉ (τ.obj r).I := fun hl r hr => hl.not_ge ((τ.obj r).left_le l hr)
  rcases lt_trichotomy l j with hl | rfl | hl
  · simp [coe_ofChain, h, hτ hl, Finset.sum_nonneg, stdSimplex.zero_le]
  · simp [coe_ofChain, h, (σ.obj _).right, (τ.obj _).left]
  · simp [coe_ofChain, h, hσ hl, Finset.sum_nonneg, stdSimplex.zero_le]

/-- The image of a chain has the images of its points. -/
theorem ofChain_image {K : Type v} [LinearOrder K] (f : J →o K) (hf : ∀ k, (f ⁻¹' {k}).Finite)
    (σ : ComposableArrows (SimplicialThickening.Path i j) n)
    (τ : ComposableArrows (SimplicialThickening.Path (f i) (f j)) n)
    (h : ∀ r, (τ.obj r).I = f '' (σ.obj r).I) (x : stdSimplex ℝ (Fin (n + 1))) :
    ofChain τ x = map f hf (ofChain σ x) := by
  classical
  have hle : ∀ l, (∀ r, f l ∈ f '' (σ.obj r).I → l ∈ (σ.obj r).I) →
      (ofChain τ x).1 (f l) ≤ (ofChain σ x).1 l := fun l hl => by
    refine Subtype.coe_le_coe.1 ((coe_ofChain τ x _).trans_le (le_of_le_of_eq ?_ (coe_ofChain σ x l).symm))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => stdSimplex.zero_le x r
    exact Finset.mem_filter.2 ⟨Finset.mem_univ r, hl r (h r ▸ (Finset.mem_filter.1 hr).2)⟩
  refine Subtype.ext (funext fun k => le_antisymm ?_ (Finset.sup_le fun l hl => ?_))
  · by_cases hk : ∃ r, k ∈ f '' (σ.obj r).I
    · obtain ⟨l, hl, rfl⟩ := Fin.find_spec hk
      refine (hle l fun r hr => ?_).trans (Finset.le_sup (f := (ofChain σ x).1) (b := l) (by simp))
      exact (σ.map (homOfLE (Fin.find_le_of_pos hk hr))).1.1.1 hl
    · refine (le_of_eq (Subtype.ext ?_)).trans bot_le
      rw [coe_ofChain, Finset.filter_false_of_mem fun r _ hr => hk ⟨r, h r ▸ hr⟩, Finset.sum_empty]
      rfl
  · obtain rfl : f l = k := by simpa using hl
    refine Subtype.coe_le_coe.1 ((coe_ofChain σ x l).trans_le (le_of_le_of_eq ?_ (coe_ofChain τ x _).symm))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => stdSimplex.zero_le x r
    exact Finset.mem_filter.2 ⟨Finset.mem_univ r, h r ▸ Set.mem_image_of_mem f (Finset.mem_filter.1 hr).2⟩

end Cube

/-- The map that sends a chain of paths from `i` to `j` to its simplex in the cube. -/
noncomputable def chainMap (i j : SimplicialThickening J) :
    (i ⟶[SSet.{v}] j) ⟶ TopCat.toSSet.obj (TopCat.of (Cube i.as j.as)) where
  app n := ↾fun σ => (TopCat.toSSetObjEquiv _ n).symm ⟨Cube.ofChain σ, Cube.continuous_ofChain σ⟩
  naturality n m f := by
    ext σ
    refine (TopCat.toSSetObjEquiv _ m).injective (ContinuousMap.ext fun x => ?_)
    exact Cube.ofChain_map σ ((i ⟶[SSet] j).map f σ) f.unop (fun _ => rfl) x

end Published2.TopologicalThickening

/-
Symmetric operators with a bijective shift are self-adjoint.
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Symmetric operators with a bijective shift

An unbounded operator in a Hilbert space is given by bounded operators `j` and `T` from a normed
space, as the operator with the graph of all `(j x, T x)`.

## Main result

* `FurtherNotions.OrientationTransport.isSelfAdjoint_of_bijective`: if it is symmetric and a real shift
  of it is bijective, then it is self-adjoint.
-/

open scoped RealInnerProductSpace

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- A symmetric operator of which some real shift is bijective is self-adjoint. -/
theorem FurtherNotions.OrientationTransport.isSelfAdjoint_of_bijective (hj : Function.Injective j)
    (hT : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {c : ℝ} (hc : Function.Bijective (T - c • j)) :
    IsSelfAdjoint (LinearMap.range ((j : X →ₗ[ℝ] 𝓗).prod (T : X →ₗ[ℝ] 𝓗))).toLinearPMap := by
  set g := LinearMap.range ((j : X →ₗ[ℝ] 𝓗).prod (T : X →ₗ[ℝ] 𝓗))
  have hs : ∀ a b, ⟪(T - c • j) a, j b⟫ = ⟪j a, (T - c • j) b⟫ := fun a b => by
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hT]
  have h1 : g.toLinearPMap.graph = g := g.toLinearPMap_graph_eq fun x hx hx0 => by
    obtain ⟨a, rfl⟩ := hx
    have h2 : a = 0 := hj (hx0.trans (map_zero j).symm)
    rw [h2, map_zero, Prod.snd_zero]
  have hd : Dense (g.toLinearPMap.domain : Set 𝓗) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨b, rfl⟩ := hc.2 y
    have h2 : j b = 0 := by
      obtain ⟨a, ha⟩ := hc.2 (j b)
      have h3 : ⟪(T - c • j) a, j b⟫ = 0 := by
        rw [hs]
        exact (Submodule.mem_orthogonal _ _).1 hy _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [ha] at h3
      exact inner_self_eq_zero.1 h3
    rw [hj (h2.trans (map_zero j).symm), map_zero]
  refine LinearPMap.isSelfAdjoint_def.2 (LinearPMap.eq_of_eq_graph ?_)
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, h1]
  ext ⟨y, z⟩
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hc.2 (z - c • y)
    have h2 : j a = y := ext_inner_left ℝ fun w => by
      obtain ⟨x, rfl⟩ := hc.2 w
      have h3 : ⟪T x, y⟫ = ⟪j x, z⟫ := sub_eq_zero.1 (h _ _ ⟨x, rfl⟩)
      rw [hs, ha, inner_sub_right, inner_smul_right, ← h3]
      simp [inner_sub_left, inner_smul_left]
    refine ⟨a, Prod.ext h2 ?_⟩
    have h3 : T a - c • j a = z - c • y := ha
    rw [h2] at h3
    exact sub_left_inj.1 h3
  · rintro ⟨a, ha⟩ _ _ ⟨x, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ha
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    exact sub_eq_zero.2 (hT x a)

/-
The tangent planes of a surface under maps.
-/
import Canon.Lasagna.Filling

/-!
# Tangent planes of surfaces

* `Lasagna.Surface.proj_snd_eq_of_mem_frames`: the two vectors of a positive basis have the same
  foot.
* `Lasagna.tangentMap_notMem_span_of_injective`: maps with injective differential keep a vector out
  of a plane.
-/

open scoped Manifold ContDiff
open Function

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The two vectors of a positive basis have the same foot. -/
theorem Surface.proj_snd_eq_of_mem_frames [T2Space M] (S : Surface I M)
    {p : TangentBundle I M × TangentBundle I M} (hp : p ∈ S.frames) : p.2.proj = p.1.proj := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, -, -, hfr, -⟩ := S.exists_parametrization'
  rw [hfr] at hp
  obtain ⟨s, b, -, rfl⟩ := hp
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [IsManifold I ∞ M] in
/-- An injective differential keeps a vector out of the span of two others. -/
theorem tangentMap_notMem_span_of_injective (f : M → N) {v a b : TangentBundle I M}
    (ha : a.proj = v.proj) (hb : b.proj = v.proj) (hf : Injective (mfderiv I I' f v.proj))
    (h : (v.snd : E) ∉ Submodule.span ℝ ({(a.snd : E), (b.snd : E)} : Set E)) :
    ((tangentMap I I' f v).snd : E') ∉ Submodule.span ℝ
      ({((tangentMap I I' f a).snd : E'), ((tangentMap I I' f b).snd : E')} : Set E') := by
  obtain ⟨x, v⟩ := v
  obtain ⟨x₁, a⟩ := a
  obtain ⟨x₂, b⟩ := b
  change x₁ = x at ha
  change x₂ = x at hb
  subst x₁ x₂
  let D : E →L[ℝ] E' := mfderiv I I' f x
  show D v ∉ Submodule.span ℝ ({D a, D b} : Set E')
  intro hm
  obtain ⟨α, β, he⟩ := Submodule.mem_span_pair.1 hm
  refine h ((Submodule.mem_span_pair (R := ℝ) (M := E)).2 ⟨α, β, hf ?_⟩)
  exact ((D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul α _) (D.map_smul β _))).trans he

end Lasagna

/-
Isomorphisms of bundles over four-dimensional orbifolds from local ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueConjugations

/-!
# Local isomorphisms glue over four-dimensional orbifolds

Let two bundles of quaternion algebras over a four-dimensional orbifold be isomorphic near each
point.  The obstructions to an isomorphism are the zeros of a section, which can be moved into an
open set.  So the bundles are isomorphic off this set, by a given isomorphism off a compact set.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_off`
-/

open scoped Manifold Topology Quaternion
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}

/-- **Local isomorphisms glue** off an open set `Q` which meets all parts of the singular set and of
its complement.  They are conjugations by unit quaternions over the set `V`, whose complement does
not separate, and the ratios of these are continuous there.  Where the function `χ` is positive, the
isomorphism is `g k₀` up to a compact set. -/
theorem QuaternionBundle.exists_isConjugation_off (h : IsLocallyDouble I X) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'} {V : Set X}
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ j.source ∩ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {κ : Type*} {A : κ → Set X}
    {hA : ∀ k, IsOpen (A k)} {g : κ → X → ℍ[ℝ]} (hAj : ⋃ k, A k = j.source)
    (hg : ∀ k, F.IsConjugation F' (j.restrOpen (A k) (hA k)) V (g k))
    (hgg : ∀ k l, ContinuousOn (fun x => (g k x)⁻¹ * g l x) (A k ∩ A l ∩ V)) {Q : Set X}
    (hQ : IsOpen Q) (hQS : ∀ x ∈ j.source, ∃ C ⊆ j.source, IsPreconnected C ∧ x ∈ C ∧
      (C ∩ Q).Nonempty ∧ ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X) {k₀ : κ} {χ : X → ℝ}
    (hχ : IsSmoothFunction I χ) (hχA : ∀ x ∉ A k₀, χ =ᶠ[𝓝 x] 0) {K : Set X} (hK : IsCompact K)
    (hKj : K ⊆ j.source) (hχK : ∀ x ∈ j.source, χ x = 0 → x ∈ K ∪ Q) :
    ∃ (O : Set X) (hO : IsOpen O) (f : X → ℍ[ℝ]), j.source \ Q ⊆ O ∧
      F.IsConjugation F' (j.restrOpen O hO) V f ∧
      (∀ k, ContinuousOn (fun x => (g k x)⁻¹ * f x) (A k ∩ O ∩ V)) ∧
      ∃ C, IsCompact C ∧ ∀ x ∈ V, x ∉ C → 0 < χ x → f x = g k₀ x := by
  classical
  obtain ⟨g', hg1, hgV, hgs, h1⟩ := F.exists_forall_isConjugation h F' hV hVr hF
    (fun k => hAj ▸ subset_iUnion A k) hg hgg
  have hg0 (k : κ) (x : X) : g' k x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1])
  -- a section with zeros in `K` and `Q`
  let f₀ (x : X) : ℍ[ℝ] := if x ∈ j.source then χ x • g' k₀ x else 1
  have hf₀ {x : X} (hx : x ∈ j.source) : f₀ x = χ x • g' k₀ x := if_pos hx
  have h2 (k : κ) (x : X) (hx : x ∈ A k) : F.IsSmoothAt (fun y => (g' k y)⁻¹ * f₀ y) x := by
    have hxj : ∀ᶠ y in 𝓝 x, y ∈ j.source :=
      j.open_source.mem_nhds (hAj ▸ mem_iUnion_of_mem k hx)
    by_cases hx0 : x ∈ A k₀
    · refine (MetricBundle.IsSmoothAt.smul (hχ.isSmoothFunctionAt x)
        (hgs k k₀ x ⟨hx, hx0⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hxj] with y hy
      rw [hf₀ hy, mul_smul_comm]
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [hxj, hχA x hx0] with y hy hy0
      rw [hf₀ hy, hy0]
      simp
  -- all zeros are moved to `Q`
  obtain ⟨f, hf, ⟨C, -, hC, hfC⟩, hf0⟩ := F.exists_forall_zero_mem_of_iUnion hA
    (fun _ x _ => h.isDoubleAt (lift x)) (g := fun k x => (g' k x)⁻¹)
    (fun k x => inv_ne_zero (hg0 k x)) (by simpa only [inv_inv] using hgs) hQ (hAj ▸ hQS) h2 hK
    (hAj ▸ hKj) fun x hx hx0 => by
      by_cases hxj : x ∈ j.source
      · rw [hf₀ hxj, smul_eq_zero_iff_left (hg0 k₀ x)] at hx0
        exact (hχK x hxj hx0).resolve_left hx
      · exact absurd ((if_neg hxj).symm.trans hx0) one_ne_zero
  obtain ⟨hO, u, hfu, hu, huc⟩ := h1 f hf
  refine ⟨_, hO, u, fun x hx => ⟨hAj.superset hx.1, fun hx0 => hx.2 (hf0 x hx0)⟩, hu, huc, C, hC,
    fun x hxV hxC hx => ?_⟩
  have hxA : x ∈ A k₀ := by_contra fun hxA => hx.ne' (hχA x hxA).self_of_nhds
  have h3 : f x = χ x • g' k₀ x := (hfC hxC).trans (hf₀ (hAj ▸ mem_iUnion_of_mem k₀ hxA))
  rw [hfu x (h3 ▸ smul_ne_zero hx.ne' (hg0 k₀ x)), h3, norm_smul, hg1, mul_one,
    Real.norm_of_nonneg hx.le, inv_smul_smul₀ hx.ne', hgV k₀ hxV]

end FurtherProofs.Orbifold

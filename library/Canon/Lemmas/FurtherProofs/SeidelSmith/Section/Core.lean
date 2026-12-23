/-
The core of two subsets, in which the holomorphic discs between them lie.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.NormalMaps

/-!
# Cores

Two subsets `Tα` and `Tβ` of a manifold may be bundles over subsets of a submanifold of codimension
two, which meet in this submanifold alone.  Let a function `a` be real on both, with equal values
only there, and a product of two holomorphic normal coordinates near the submanifold.  Then the
holomorphic discs between common points lie in the submanifold.

## Main definitions and results

* `SeidelSmith.IsCoreRetraction`, `SeidelSmith.IsCoreFor`: the submanifold, and structures that it
  carries.
* `SeidelSmith.IsCoreFor.mem_range_of_disc`: discs lie in the core.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis Manifold
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable (m d) in
/-- The map `π`, smooth on the open set `V`, is a retraction to the submanifold `j` that carries
`Tα` and `Tβ` into themselves; the function `a` is real on them, and where its values on the two
subsets are equal, the points lie in the submanifold. -/
structure IsCoreRetraction (j : C(Z, X)) (π : X → Z) (a : X → ℂ) (V Tα Tβ : Set X) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j
  isOpen : IsOpen V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ π V
  apply_section : ∀ ζ, j ζ ∈ V → π (j ζ) = ζ
  subset_fst : Tα ⊆ V
  subset_snd : Tβ ⊆ V
  mapsTo_fst : MapsTo (j ∘ π) Tα Tα
  mapsTo_snd : MapsTo (j ∘ π) Tβ Tβ
  im_fst : ∀ x ∈ Tα, (a x).im = 0
  im_snd : ∀ x ∈ Tβ, (a x).im = 0
  mem_range : ∀ x ∈ Tα, ∀ y ∈ Tβ, a x = a y → x ∈ range j ∧ y ∈ range j

/-- The product of the first component with the second one. -/
def mulForm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearComp (ContinuousLinearMap.fst ℂ ℂ ℂ)
    (ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- The submanifold `j` carries the path `J'` of structures to `J`, for which `a` is holomorphic,
and near it the product of two normal coordinates. -/
structure IsCoreFor (J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (j : C(Z, X)) (π : X → Z) (a : X → ℂ)
    (V Tα Tβ : Set X) : Prop extends IsCoreRetraction m d j π a V Tα Tβ where
  intertwinesPaths : IntertwinesPaths j J' J
  isHolomorphicForOn : IsHolomorphicForOn J a V
  exists_isNormalMap : ∀ ζ, j ζ ∈ V →
    ∃ (f : X → ℂ × ℂ) (N : Set X), j ζ ∈ N ∧ IsNormalMap m J j Tα mulForm a f N

variable {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V Tα Tβ : Set X}

/-- The submanifold is closed in the set that retracts to it. -/
theorem IsCoreRetraction.isClosed_union [T2Space X] (h : IsCoreRetraction m d j π a V Tα Tβ) :
    IsClosed (range j ∪ Vᶜ) := by
  have h1 : V ∩ {x | j (π x) ≠ x} = (range j ∪ Vᶜ)ᶜ := by
    ext x
    rw [compl_union, compl_compl, inter_comm]
    refine and_congr_left fun hx => not_congr ⟨fun hjx => ⟨π x, hjx⟩, ?_⟩
    rintro ⟨ζ, rfl⟩
    rw [h.apply_section ζ hx]
  rw [← isOpen_compl_iff, ← h1]
  exact (((j.continuous.comp_continuousOn h.contMDiffOn.continuousOn).prodMk
    continuousOn_id).isOpen_inter_preimage h.isOpen isClosed_diagonal.isOpen_compl)

/-- The derivative of the retraction. -/
theorem IsCoreRetraction.mfderiv_mfderiv (h : IsCoreRetraction m d j π a V Tα Tβ) {ζ : Z}
    (hζ : j ζ ∈ V) (w : Fin m → ℂ) : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ w) : Fin m → ℂ) = w := by
  have hV := h.isOpen.mem_nhds hζ
  have h1 : π ∘ j =ᶠ[𝓝 ζ] id := by
    filter_upwards [j.continuous.continuousAt.preimage_mem_nhds hV] with ζ' hζ'
      using h.apply_section ζ' hζ'
  have hπ := ((h.contMDiffOn.contMDiffAt hV).mdifferentiableAt (by simp)).hasMFDerivAt
  have hj := ((h.isSmoothEmbedding.contMDiff ζ).mdifferentiableAt (by simp)).hasMFDerivAt
  exact ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique
    ((hπ.comp ζ hj).congr_of_eventuallyEq h1.symm) (hasMFDerivAt_id ζ)) w

namespace IsCoreFor

variable (h : IsCoreFor J' J j π a V Tα Tβ)
include h

/-- **Discs lie in the core.** -/
theorem mem_range_of_disc [T2Space X] {x y : X} (hx : x ∈ Tα ∩ Tβ)
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hV : ∀ z, u z ∈ V) (z : closedBall (0 : ℂ) 1) :
    u z ∈ range j := by
  have ha := apply_eq_of_im_eq_zero h.isHolomorphicForOn h.im_fst h.im_snd hw hu hV
  refine (mem_of_isHolomorphicDisk (V := ℂ × ℂ) (Z := V) h.isClosed_union ?_ hu hV (fun z hz => ?_)
    z).resolve_right (not_not.2 (hV z))
  · rintro _ ⟨hpS | hpS, hpV⟩
    · obtain ⟨ζ, rfl⟩ := hpS
      obtain ⟨f, N, hN, hf⟩ := h.exists_isNormalMap ζ hpV
      refine ⟨N, hf.isOpen.mem_nhds hN, f, hf.isHolomorphicForOn, fun q hq => ?_⟩
      rw [← hf.mem_range_iff q hq.1]
      exact or_iff_left (not_not.2 hq.2)
    · exact absurd hpV hpS
  · rcases le_total 0 (z : ℂ).re with h0 | h0
    · exact .inl (h.mem_range _ (hw.2.2.1 _ hz h0) _ hx.2 (ha z)).1
    · exact .inl (h.mem_range _ hx.1 _ (hw.2.2.2 _ hz h0) (ha z).symm).2

end IsCoreFor

end SeidelSmith

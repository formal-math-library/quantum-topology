/-
Neighbourhoods of the points of disjoint circles.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SameCircles
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Short arcs of disjoint circles

Near a point of one of several disjoint circles the circles consist of a short arc around this
point. Smooth circles stay regular when their base point moves.

## Main results

* `eventually_mem_arc`: near a point of disjoint circles there is only a short arc of them.
* `isBasedCircle_mul`: a smooth circle is regular for every base point.
-/

open Set Filter Topology Manifold
open scoped ContDiff Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Near the base point of one of several disjoint circles there is only a short arc of them. -/
theorem eventually_mem_arc {g : ℕ} {c : Fin g → Circle → M} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i i' => Disjoint (range (c i)) (range (c i'))) {i₀ : Fin g} {γ : Circle → M}
    (hγ : IsEmbedding γ) (hr : range γ = range (c i₀)) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ x in 𝓝 (γ 1), ∀ i w, c i w = x → i = i₀ ∧ ∃ t : ℝ, |t| < R ∧ γ (Circle.exp t) = x := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    have hK : IsClosed (γ '' (Circle.exp '' Ioo (-R) R)ᶜ) :=
      ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).isClosed_compl.isCompact.image
        hγ.continuous).isClosed
    have h0 : γ 1 ∉ γ '' (Circle.exp '' Ioo (-R) R)ᶜ := by
      rintro ⟨w, hw, e⟩
      obtain rfl := hγ.injective e
      exact hw ⟨0, ⟨neg_lt_zero.2 hR, hR⟩, Circle.exp_zero⟩
    filter_upwards [hK.isOpen_compl.mem_nhds h0] with x hx w hw
    obtain ⟨w', rfl⟩ : x ∈ range γ := hr ▸ ⟨w, hw⟩
    refine ⟨rfl, ?_⟩
    by_contra h1
    exact hx ⟨w', fun ⟨t, ht, e⟩ => h1 ⟨t, abs_lt.2 ht, congrArg γ e⟩, rfl⟩
  · have h0 : γ 1 ∉ range (c i) := fun h => disjoint_left.1 (hd hi) h (hr ▸ mem_range_self 1)
    filter_upwards [(isCompact_range (hc i).continuous).isClosed.isOpen_compl.mem_nhds h0]
      with x hx w hw using (hx ⟨w, hw⟩).elim

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [T2Space M] in
/-- The velocity of a curve with an affine change of the time. -/
theorem mfderiv_comp_affine {c : ℝ → M} {s ε τ s' : ℝ} (hs : s + ε * τ = s')
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c s') {V : EuclideanSpace ℝ (Fin 3)}
    (hV : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s' (1 : ℝ) = V) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (s + ε * t)) τ (1 : ℝ) = ε • V := by
  subst hs
  have h1 : HasDerivAt (fun t : ℝ => s + ε * t) ε τ := by
    simpa using ((hasDerivAt_id τ).const_mul ε).const_add s
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => s + ε * t) τ
      (ContinuousLinearMap.toSpanSingleton ℝ ε) := h1.hasFDerivAt.hasMFDerivAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (s + ε * τ)
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (s + ε * t)) τ (1 : ℝ) =
      L (ContinuousLinearMap.toSpanSingleton ℝ ε (1 : ℝ)) :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (HasMFDerivAt.comp (g := c) τ hc.hasMFDerivAt h2).mfderiv
  refine h3.trans ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, ← hV]
  exact (congrArg L (by simp : ε = ε • (1 : ℝ))).trans (L.map_smul ε 1)

omit [T2Space M] in
/-- A smoothly embedded circle is regular for every base point. -/
theorem isBasedCircle_mul [IsManifold (𝓡 3) ∞ M] {c : Circle → M}
    (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c) (u : Circle) :
    IsBasedCircle (𝓡 3) fun w => c (u * w) := by
  obtain ⟨h1, -, h2, -⟩ := hc.comp_circleExp (by simp)
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = u := ⟨_, Circle.exp_arg u⟩
  have h3 : (fun t : ℝ => c (Circle.exp s * Circle.exp t)) =
      fun t => (c ∘ Circle.exp) (s + 1 * t) := by
    funext t
    rw [Function.comp_apply, Circle.exp_add, one_mul]
  refine ⟨hc.isEmbedding.comp (Homeomorph.mulLeft (Circle.exp s)).isEmbedding, ?_, fun τ _ => ?_⟩
  · rw [h3]
    exact h1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  · rw [h3]
    refine fun h0 => h2 (s + 1 * τ) ?_
    have h4 := (mfderiv_comp_affine (c := c ∘ Circle.exp) (s := s) (ε := 1) (τ := τ) rfl
      (h1.mdifferentiableAt (by simp)) rfl).symm.trans h0
    exact ContinuousLinearMap.ext_ring ((one_smul ℝ _).symm.trans h4)

end FurtherProofs.KuperbergFramed

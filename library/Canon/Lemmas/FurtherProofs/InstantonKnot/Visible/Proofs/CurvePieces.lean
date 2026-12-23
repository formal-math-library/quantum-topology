/-
Closed curves made of pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LocalCurves
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LocalCurves.ContMDiffAt

/-!
# Closed curves made of pieces

Disjoint closed curves are one closed curve together, and local diffeomorphisms take closed curves
to closed curves.  A set that next to each point is the image of a curve under a local
diffeomorphism is a closed curve.

## Main definitions and results

* `FurtherProofs.InstantonKnot.IsCurveAt`
* `FurtherProofs.InstantonKnot.exists_isCircles_of_isCurveAt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

section Local

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {w v : Set M} {w' : Set M'} {x : M}

/-- Next to the point `x` the set `w` is empty or the zero set of a submersion to the plane. -/
def IsCurveAt (w : Set M) (x : M) : Prop :=
  (∀ᶠ y in 𝓝 x, y ∉ w) ∨ ∃ f : M → ℝ × ℝ, ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ f x ∧
    Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) f x) ∧ ∀ᶠ y in 𝓝 x, y ∈ w ↔ f y = 0

variable {I}

theorem IsCurveAt.congr (h : IsCurveAt I w x) (hv : ∀ᶠ y in 𝓝 x, y ∈ v ↔ y ∈ w) :
    IsCurveAt I v x := by
  refine h.imp (fun h => ?_) fun ⟨f, h1, h2, h3⟩ => ⟨f, h1, h2, ?_⟩
  · filter_upwards [h, hv] with y h h'
    rwa [h']
  · filter_upwards [h3, hv] with y h h'
    rw [h', h]

/-- A local diffeomorphism takes curves to curves. -/
theorem IsCurveAt.of_isLocalDiffeomorphAt {φ : M → M'} (h : IsCurveAt I w x)
    (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) (hw : ∀ᶠ y in 𝓝 x, φ y ∈ w' ↔ y ∈ w) :
    IsCurveAt I' w' (φ x) := by
  have h1 : Tendsto hφ.localInverse (𝓝 (φ x)) (𝓝 x) := by
    have := hφ.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [hφ.localInverse_left_inv hφ.localInverse_mem_target] at this
  have h2 := h1.eventually hw
  have h3 := hφ.localInverse_eventuallyEq_right
  rcases h with h | ⟨f, hf, hf', h⟩
  · left
    filter_upwards [h1.eventually h, h2, h3] with y h h2 h3
    rwa [show φ (hφ.localInverse y) = y from h3, iff_false_right h] at h2
  · right
    have hx : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
    refine ⟨f ∘ hφ.localInverse, ContMDiffAt.comp _ (by rwa [hx]) hφ.localInverse_contMDiffAt, ?_,
      ?_⟩
    · rw [mfderiv_comp _ (by rw [hx]; exact hf.mdifferentiableAt (by simp))
        (hφ.localInverse_mdifferentiableAt (by simp))]
      rw [hx]
      exact hf'.comp (hφ.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
        (by simp)).surjective
    · filter_upwards [h1.eventually h, h2, h3] with y h h2 h3
      rw [show φ (hφ.localInverse y) = y from h3] at h2
      rw [h2, h]
      rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The curve of the straight lines over finitely many points. -/
theorem isCurveAt_prod [IsManifold (𝓡 2) ∞ S] [T1Space S] {F : Set S} (hF : F.Finite) (p : S × ℝ) :
    IsCurveAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F ×ˢ univ) p := by
  by_cases hp : p.1 ∈ F
  · right
    let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
    let φ := chartAt (EuclideanSpace ℝ (Fin 2)) p.1
    have hφ : p.1 ∈ φ.source := mem_chart_source _ _
    have h1 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : S × ℝ => φ q.1) p := (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p.1) hφ).comp p contMDiffAt_fst
    have h2 : ∀ v, HasFDerivAt (fun v => A v - A (φ p.1)) (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
      v := fun v => A.hasFDerivAt.sub_const _
    have h3 : Surjective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun q : S × ℝ => φ q.1) p) := by
      have : IsManifold (𝓡 2) 1 S := .of_le (n := ∞) (by simp)
      have h4 := mdifferentiable_chart (I := 𝓡 2) p.1
      have h5 := mfderiv_comp p (h4.mdifferentiableAt hφ)
        (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))
      rw [mfderiv_fst] at h5
      exact h5 ▸ (h4.mfderiv_surjective hφ).comp Prod.fst_surjective
    refine ⟨fun q => A (φ q.1) - A (φ p.1), ?_, ?_, ?_⟩
    · exact (A.contDiff.sub contDiff_const).contMDiff.contMDiffAt.comp p h1
    · have h4 := mfderiv_comp p (h2 (φ p.1)).differentiableAt.mdifferentiableAt
        (h1.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, (h2 _).fderiv] at h4
      exact h4 ▸ A.surjective.comp h3
    · have h1 : ∀ᶠ s in 𝓝 p.1, s ∈ F ↔ s = p.1 := by
        filter_upwards [(hF.subset sdiff_subset : (F \ {p.1}).Finite).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 rfl] with s hs
        exact ⟨fun h => by_contra fun h' => hs ⟨h, h'⟩, fun h => h ▸ hp⟩
      filter_upwards [continuous_fst.continuousAt.eventually (h1.and (φ.open_source.mem_nhds hφ))]
        with q hq
      rw [mem_prod, hq.1, sub_eq_zero, A.injective.eq_iff, φ.injOn.eq_iff hq.2 hφ]
      simp
  · left
    filter_upwards [continuous_fst.continuousAt.eventually (hF.isClosed.isOpen_compl.mem_nhds hp)]
      with q hq h
    exact hq h.1

end Local

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- **Closed curves are what next to each point is a curve.** -/
theorem exists_isCircles_of_isCurveAt [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (h : ∀ x, IsCurveAt (𝓡 3) w x) :
    ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles w c := by
  refine exists_isCircles_iff.2 ⟨(isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx =>
    ?_)).isCompact, fun x hx => (h x).resolve_left fun h => h.self_of_nhds hx⟩
  rcases h x with h | ⟨f, hf, -, h⟩
  · exact h
  · have h1 : f x ≠ 0 := fun h0 => hx (h.self_of_nhds.2 h0)
    filter_upwards [h, hf.continuousAt.eventually_ne h1] with y h2 h3 h4
    exact h3 (h2.1 h4)

theorem IsCircles.isCurveAt [IsManifold (𝓡 3) ∞ N] [T2Space N] (hc : IsCircles w c) (x : N) :
    IsCurveAt (𝓡 3) w x := by
  by_cases hx : x ∈ w
  · exact .inr (hc.isLocalCurve x hx)
  · exact .inl (hc.isCompact.isClosed.isOpen_compl.mem_nhds hx)

/-- The velocity of a curve with another parameter. -/
theorem mfderiv_comp_one {γ : ℝ → N} {τ : ℝ → ℝ} {t a : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ (τ t)) (hτ : HasDerivAt τ a t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ ∘ τ) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      a • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (τ t) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (τ t)
  rw [mfderiv_comp t hγ hτ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hτ.hasFDerivAt.fderiv]
  exact (congrArg A (by rw [smul_eq_mul, mul_one]; exact one_smul ℝ a)).trans (A.map_smul a 1)

/-- The circle `c`, run through backwards. -/
def reverseCircle (c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯ :=
  ⟨fun z => c z⁻¹, c.contMDiff.comp (contMDiff_inv (𝓡 1) ∞)⟩

theorem reverseCircle_exp (c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) :
    (fun s : ℝ => reverseCircle c (Circle.exp s)) = (fun s => c (Circle.exp s)) ∘ Neg.neg :=
  funext fun s => congrArg c (Circle.exp_neg s).symm

/-- Circles can be run through backwards. -/
theorem IsCircles.reverse (hc : IsCircles w c) : IsCircles w fun k => reverseCircle (c k) := by
  have h1 : ∀ k, range (reverseCircle (c k)) = range (c k) := fun k =>
    (Equiv.inv Circle).surjective.range_comp (c k)
  refine ⟨fun k => (hc.isEmbedding k).comp (Homeomorph.inv Circle).isEmbedding, fun k l hkl => ?_,
    ?_, fun k t h => hc.mfderiv_ne_zero k (-t) ?_⟩
  · show Disjoint (range (reverseCircle (c k))) (range (reverseCircle (c l)))
    rw [h1, h1]
    exact hc.pairwise_disjoint hkl
  · rw [hc.eq_iUnion]
    exact iUnion_congr fun k => (h1 k).symm
  · have h2 := mfderiv_comp_one (((c k).contMDiff.comp contMDiff_circleExp).mdifferentiable
      (by simp) (-t)) (hasDerivAt_neg t)
    have h3 := neg_one_smul ℝ (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c k ∘ Circle.exp) (-t) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))
    exact neg_eq_zero.1 (h3.symm.trans (h2.symm.trans (h ▸ reverseCircle_exp (c k) ▸ rfl)))

end FurtherProofs.InstantonKnot

end

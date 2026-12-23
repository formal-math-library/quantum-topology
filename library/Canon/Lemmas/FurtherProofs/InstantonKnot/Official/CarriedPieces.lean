/-
Integrals over moduli spaces of trajectories under isomorphisms of marked bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ModuliIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.OneBundle

/-!
# Integrals on one bundle

Orientation data may be carried to one bundle by isomorphisms of marked bundles.  These carry the
parametrised pieces of the moduli spaces of trajectories, so the integrals over the moduli spaces do
not change.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsCarried.isParametrisation`: the pieces.
* `FurtherProofs.InstantonKnot.Official.IsCarried.isClassIntegral`: the integrals of classes.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking InstantonFloer.Admissible MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Official.IsCarried

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}
  {d d' : OrientationData a} {τ : a.CriticalClass → FrameZeroForm a.atlas} (h : IsCarried d d' τ)
  {x y : a.CriticalClass} {k : ℕ}

include h

/-- **A parametrised piece of a moduli space** is carried to one. -/
theorem isParametrisation {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
    {v : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas}
    {σ : EuclideanSpace ℝ (Fin k) → ℤ} (hφ : d.IsParametrisation x y V φ v σ) :
    d'.IsParametrisation x y V (fun s t => carriedForm (τ x) (φ s t))
      (fun s j => InstantonFloer.Admissible.conjugate (τ x) (v s j)) σ := by
  obtain ⟨hV, hi, hs, hv⟩ := OrientationData.isParametrisation_iff.1 hφ
  have hB {s} (hs : s ∈ V) := isConnection_of_mem hφ hs
  have hτ := (h.isIso x).1
  refine OrientationData.isParametrisation_iff.2 ⟨hV, fun s hs s' hs' e => hi hs hs' ?_,
    fun i μ => ?_, fun s hs =>
    ⟨h.mem_trajectories (hv s hs).1, h.isFrameSign (hv s hs).2.1, fun j => ?_⟩⟩
  · rw [← h.carriedForm_star (hB hs), ← h.carriedForm_star (hB hs')]
    exact funext fun t => congrArg _ (congrFun e t)
  · have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Coord 3 => τ x i q.2.2)
        (V ×ˢ univ ×ˢ a.atlas.domain i) :=
      (hτ.1 i).comp (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq.2.2
    have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Coord 3 =>
        pderiv μ (τ x i) q.2.2) (V ×ˢ univ ×ˢ a.atlas.domain i) :=
      (((hτ.1 i).fderiv_of_isOpen (a.atlas.isOpen_domain i) (m := ∞) le_rfl).clm_apply
        contDiffOn_const).comp (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq.2.2
    exact (((h1.mul (hs i μ)).sub h2).mul
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn h1)).congr fun q hq => if_pos hq.2.2
  · obtain ⟨ξ, h3, h4, h5⟩ := (hv s hs).2.2 j
    refine ⟨fun t => conjSection (τ x) (ξ t), fun t => isZeroForm_conjSection hτ (h3 t),
      fun i => ?_, fun t i r hr => ⟨?_, fun μ => ?_⟩⟩
    · have h6 : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => τ x i q.2) (univ ×ˢ a.atlas.domain i) :=
        (hτ.1 i).comp contDiff_snd.contDiffOn fun q hq => hq.2
      exact (h6.mul (h4 i)).mul ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn h6)
    · have h6 : DifferentiableAt ℝ (fun t' => ξ t' i r) t :=
        (((h4 i).contDiffAt ((isOpen_univ.prod (a.atlas.isOpen_domain i)).mem_nhds
          (mk_mem_prod (mem_univ t) hr))).comp t
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      exact (congrArg (τ x i r * · * star (τ x i r)) (h5 t i r hr).1).trans
        (((h6.hasDerivAt.const_mul _).mul_const _).deriv).symm
    · have h6 := (contDiffAt_piece hφ hs t hr μ).differentiableAt (by simp)
      have h7 : fderiv ℝ (fun s' => carriedForm (τ x) (φ s' t) i r μ) s
          (EuclideanSpace.single j 1) = τ x i r * fderiv ℝ (fun s' => φ s' t i r μ) s
            (EuclideanSpace.single j 1) * star (τ x i r) := by
        simp only [carriedForm, if_pos hr]
        exact congrArg (fun L : _ →L[ℝ] End3 => L (EuclideanSpace.single j 1))
          (((h6.hasFDerivAt.const_mul (τ x i r)).sub_const _).mul_const' (star (τ x i r))).fderiv
      rw [h7, covDeriv_conj hτ (carries_carriedForm hτ) (h3 t) hr, ← add_mul, ← mul_add,
        ← (h5 t i r hr).2 μ]
      rfl

/-- **The integral of a class over a moduli space** does not change. -/
theorem isClassIntegral {V V' : FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop}
    (hV : ∀ B b r, V' B b r → V (carriedForm (fun i r => star (τ x i r)) B)
      (fun l => conjForm (fun i r => star (τ x i r)) (b l)) r) {r : ℝ}
    (hr : d.IsClassIntegral x y V r) : d'.IsClassIntegral x y V' r := by
  obtain ⟨Ω, hΩ, W, K, φ, v, σ, h1, h2, h3, h4, rfl⟩ := hr
  let Ω' : TrajectoryForm a.atlas k := fun B =>
    (Ω fun t => carriedForm (fun i r => star (τ x i r)) (B t)).compLinearMap
      (conjugateEquiv (h.isRotation x)).symm.toLinearMap
  have h5 (n s) (hs : s ∈ K n) : Ω' (fun t => carriedForm (τ x) (φ n s t))
      (fun j => InstantonFloer.Admissible.conjugate (τ x) (v n s j)) = Ω (φ n s) (v n s) :=
    congrArg₂ (fun B v => Ω B v) (h.carriedForm_star (isConnection_of_mem (h1 n).1 ((h1 n).2.1 hs)))
      (funext fun j => (conjugateEquiv (h.isRotation x)).symm_apply_apply (v n s j))
  have h6 (n s) (hs : s ∈ K n) : (σ n s : ℝ) * Ω' (fun t => carriedForm (τ x) (φ n s t))
      (fun j => InstantonFloer.Admissible.conjugate (τ x) (v n s j)) =
        σ n s * Ω (φ n s) (v n s) := congrArg _ (h5 n s hs)
  refine ⟨Ω', fun B v f hf => hΩ _ _ f (hV _ _ f hf), W, K,
    fun n s t => carriedForm (τ x) (φ n s t),
    fun n s j => InstantonFloer.Admissible.conjugate (τ x) (v n s j), σ,
    fun n => ⟨h.isParametrisation (h1 n).1, (h1 n).2⟩, fun B hB => ?_, fun n =>
      (h3 n).congr_fun (fun s hs => (h6 n s hs).symm) (h1 n).2.2, ?_, ?_⟩
  · have h5 := h.symm.mem_trajectories hB
    have h6 : ∀ t, (d'.rep x).bundle.IsConnection (B t) := by
      obtain ⟨σ, β, -, h6, -⟩ := hB
      exact h6.1
    have h7 := h.symm.carriedForm_star h6
    simp only [star_star] at h7
    obtain ⟨p, ⟨hp, hp'⟩, hu⟩ := h2 _ h5
    refine ⟨p, ⟨hp, (congrArg (fun (C : ℝ → FrameOneForm a.atlas) t => carriedForm (τ x) (C t))
      hp').trans h7⟩, fun q hq => hu q ⟨hq.1, ?_⟩⟩
    rw [← hq.2]
    exact (h.carriedForm_star (isConnection_of_mem (h1 q.1).1 ((h1 q.1).2.1 hq.1))).symm
  · exact h4.congr fun n => setIntegral_congr_fun (h1 n).2.2 fun s hs =>
      congrArg abs (h6 n s hs).symm
  · exact tsum_congr fun n => setIntegral_congr_fun (h1 n).2.2 fun s hs => (h6 n s hs).symm

end FurtherProofs.InstantonKnot.Official.IsCarried

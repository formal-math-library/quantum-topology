/-
An isometry of hyperbolic space that covers a homeomorphism of hyperbolic manifolds.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.RiemannianCover
import Canon.Riemannian.Isometry

/-!
# Descending an isometry along developing covers

* `Hyperbolic.HyperboloidCoord.IsModel.exists_contDiff_apply`: an isometry of a model of hyperbolic
  space is in coordinates a smooth map that preserves the metric of the hyperboloid.
* `Hyperbolic.IsDevelopingCover.exists_diffeomorph_isIsometry`: a homeomorphism covered by an
  isometry of the model is an isometric diffeomorphism.
-/

open Set Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace Hyperbolic

open HyperboloidCoord (IsModel lift linearMotion contDiff_linearMotion
  metric_fderiv_linearMotion)

/-- **An isometry in coordinates** is smooth and preserves the metric of the hyperboloid. -/
theorem HyperboloidCoord.IsModel.exists_contDiff_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {X : Type*} [MetricSpace X]
    {c : X → E} (hm : IsModel c) (G : X ≃ᵢ X) :
    ∃ Γ : E → E, ContDiff ℝ ∞ Γ ∧ (∀ x, Γ (c x) = c (G x)) ∧
      ∀ v a b, HyperboloidCoord.metric (Γ v) (fderiv ℝ Γ v a) (fderiv ℝ Γ v b) =
        HyperboloidCoord.metric v a b := by
  obtain ⟨p⟩ : Nonempty X := ⟨(hm.surjective 0).choose⟩
  obtain ⟨T, hT, hTG⟩ := hm.exists_linearEquiv_lift_eqOn isOpen_univ ⟨p, mem_univ p⟩ (φ := G)
    fun a _ b _ => G.dist_eq a b
  have hx : ∀ x, linearMotion T (c x) = c (G x) := fun x => congrArg Prod.snd (hTG x (mem_univ x))
  refine ⟨linearMotion T, contDiff_linearMotion T, hx, fun v a b =>
    metric_fderiv_linearMotion T hT (.of_forall fun w => ?_) a b⟩
  obtain ⟨x, rfl⟩ := hm.surjective w
  rw [hTG x (mem_univ x), hx]

variable {n : ℕ} {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}
  {hm : IsModel c}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : EuclideanSpace ℝ (Fin n) → M} {Ψ : EuclideanSpace ℝ (Fin n) → N}

namespace IsDevelopingCover

/-- A map covered by a smooth map through developing covers is smooth. -/
theorem contMDiff_of_comp_eq (hΦ : IsDevelopingCover hm g Φ) (hΨ : IsDevelopingCover hm h Ψ)
    {f : M → N} {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΓ : ContDiff ℝ ∞ Γ)
    (hf : ∀ v, f (Φ v) = Ψ (Γ v)) : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  intro x
  obtain ⟨v, rfl⟩ := hΦ.surjective x
  obtain ⟨s, hs, hsv⟩ := hΦ.exists_localInverse v
  refine ((hΨ.contMDiff.comp hΓ.contMDiff).contMDiffAt.comp _ hs).congr_of_eventuallyEq ?_
  filter_upwards [hΦ.isCoveringMap.isOpenMap.image_mem_nhds hsv] with a ha
  obtain ⟨w, hw, rfl⟩ := ha
  show f (Φ w) = Ψ (Γ (s (Φ w)))
  rw [show s (Φ w) = w from hw, hf]

/-- **A homeomorphism covered by an isometry of the model** through developing covers is an
isometric diffeomorphism. -/
theorem exists_diffeomorph_isIsometry [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hΦ : IsDevelopingCover hm g Φ) (hΨ : IsDevelopingCover hm h Ψ) (G : X ≃ᵢ X) (f : M ≃ₜ N)
    (hf : ∀ p, f (Φ (c p)) = Ψ (c (G p))) :
    ∃ F : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, Riemannian.IsIsometry g h F ∧ ∀ x, F x = f x := by
  obtain ⟨Γ, hΓ, hΓc, hΓm⟩ := hm.exists_contDiff_apply G
  obtain ⟨Γ', hΓ', hΓ'c, -⟩ := hm.exists_contDiff_apply G.symm
  have hfv : ∀ v, f (Φ v) = Ψ (Γ v) := fun v => by
    obtain ⟨p, rfl⟩ := hm.surjective v
    rw [hf, hΓc]
  have hfv' : ∀ v, f.symm (Ψ v) = Φ (Γ' v) := fun v => by
    obtain ⟨p, rfl⟩ := hm.surjective v
    rw [f.symm_apply_eq, hΓ'c, hf, G.apply_symm_apply]
  have hsmooth := hΦ.contMDiff_of_comp_eq hΨ hΓ hfv
  refine ⟨⟨f.toEquiv, hsmooth, hΨ.contMDiff_of_comp_eq hΦ hΓ' hfv'⟩, fun x a b => ?_,
    fun _ => rfl⟩
  show h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x a) (mfderiv (𝓡 n) (𝓡 n) f x b) = g.inner x a b
  obtain ⟨v, rfl⟩ := hΦ.surjective x
  obtain ⟨s, hs, hsv⟩ := hΦ.exists_localInverse v
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) Φ v
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) s (Φ v)
  have hdΦ := (hΦ.contMDiff v).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ _ := by
    refine (mfderiv_comp v (hs.mdifferentiableAt (by simp)) hdΦ).symm.trans ?_
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := s ∘ Φ) (f := id) hsv, mfderiv_id]
    rfl
  have hA : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap) fun u w huw =>
      (congrArg (fun L : _ →L[ℝ] _ => L u) hBA).symm.trans
        ((congrArg B huw).trans (congrArg (fun L : _ →L[ℝ] _ => L w) hBA))
  obtain ⟨a, rfl⟩ := hA a
  obtain ⟨b, rfl⟩ := hA b
  have hchain : ∀ u, mfderiv (𝓡 n) (𝓡 n) f (Φ v) (A u) =
      mfderiv (𝓡 n) (𝓡 n) Ψ (Γ v) (fderiv ℝ Γ v u) := fun u => by
    have h1 := mfderiv_comp v ((hsmooth _).mdifferentiableAt (by simp)) hdΦ
    have h2 := mfderiv_comp v ((hΨ.contMDiff (Γ v)).mdifferentiableAt (by simp))
      (hΓ.contMDiff.mdifferentiableAt (x := v) (by simp))
    rw [show (⇑f ∘ Φ) = Ψ ∘ Γ from funext hfv, h2, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
      h1).symm
  have hpt : ∀ y : N, y = f (Φ v) → ∀ u w : EuclideanSpace ℝ (Fin n),
      h.inner y u w = h.inner (f (Φ v)) u w := by
    rintro _ rfl u w
    rfl
  rw [hchain, hchain]
  exact (hpt _ (hfv v).symm _ _).symm.trans
    (((hΨ.metric_eq _ _ _).trans (hΓm v a b)).trans (hΦ.metric_eq v a b).symm)

end IsDevelopingCover

end Hyperbolic

end

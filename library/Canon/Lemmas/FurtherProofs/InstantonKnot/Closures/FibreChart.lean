/-
Charts of the regular fibres of maps to the circle.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.RegularLevelTopology
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Fold
import Canon.Manifold.Period

/-!
# Charts of regular fibres

A regular fibre of a smooth map to the circle is a topological manifold.  So by the invariance of
domain it has no edge.

## Main results

* `InstantonKnot.exists_chart_fibre`: the charts.
* `InstantonKnot.frequently_notMem_image`: a regular fibre in a 3-manifold has no edge.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M] {e : M → ℂ}

/-- **A regular fibre of a map to the circle has charts.** -/
theorem exists_chart_fibre (he : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℂ) ∞ e) (hn : ∀ p, ‖e p‖ = 1)
    (hr : ∀ p, e p = 1 → mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℂ) e p ≠ 0) (p : {p | e p = 1}) :
    ∃ Φ : OpenPartialHomeomorph {p | e p = 1} (EuclideanSpace ℝ (Fin m)), p ∈ Φ.source := by
  -- the fibre is the zero set of the imaginary part where the real part is positive
  let U : TopologicalSpace.Opens M :=
    ⟨{p | 0 < (e p).re}, isOpen_lt continuous_const (Complex.continuous_re.comp he.continuous)⟩
  have h1 : ∀ p, (0 < (e p).re ∧ (e p).im = 0) ↔ e p = 1 := fun p => by
    refine ⟨fun h => Complex.ext ?_ h.2, fun h => by simp [h]⟩
    have h2 := hn p
    rwa [Complex.norm_def, Complex.normSq_apply, h.2, mul_zero, add_zero,
      Real.sqrt_mul_self h.1.le] at h2
  have hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ fun p : U => (e p).im :=
    Complex.imCLM.contDiff.contMDiff.comp (he.comp contMDiff_subtype_val)
  have hreg : ∀ p : U, (e p).im = 0 →
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (fun p : U => (e p).im) p ≠ 0 := fun p hp h0 => by
    have h3 : e p = 1 := (h1 p).1 ⟨p.2, hp⟩
    have h4 : HasMFDerivAt (𝓡 (m + 1)) 𝓘(ℝ, ℂ) e p (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℂ) e p) :=
      (he.mdifferentiableAt (by simp)).hasMFDerivAt
    refine hr p h3 (ContinuousLinearMap.ext fun v => Complex.ext ?_ ?_)
    · have h5 := PropertyP.re_conj_mul_eq_zero hn h4 v
      rwa [h3, map_one, one_mul] at h5
    · have h5 := ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) (Subtype.val : U → M) p).hasMFDerivAt
      rw [Manifold.mfderiv_opens_subtype_val] at h5
      exact DFunLike.congr_fun
        ((Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp p (h4.comp p h5)).mfderiv.symm.trans h0) v
  let k : {p | e p = 1} ≃ₜ {p : U | (e p).im = 0} :=
    { toFun := fun p => ⟨⟨p, ((h1 p).2 p.2).1⟩, ((h1 p).2 p.2).2⟩
      invFun := fun p => ⟨p.1.1, (h1 p.1.1).1 ⟨p.1.2, p.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_chart_regularLevel hH hreg (k p)
  exact ⟨k.toOpenPartialHomeomorph.trans Φ, trivial, hΦ⟩

end

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {θ : Y → ℂ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **A regular fibre has no edge**: near a point of a regular fibre in a 3-manifold the fibre is
not covered by an injective image of a compact set in the plane, if the point comes from the
frontier of that set. -/
theorem frequently_notMem_image (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hn : ∀ y, ‖θ y‖ = 1)
    (hr : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) (hE : Module.finrank ℝ E = 2)
    {K : Set E} (hK : IsCompact K) {k : E → Y} (hk : ContinuousOn k K) (hi : InjOn k K) {p : E}
    (hp : p ∈ K) (hpi : p ∉ interior K) (h1 : θ (k p) = 1) :
    ∃ᶠ y in 𝓝 (k p), θ y = 1 ∧ y ∉ k '' K := fun hev => by
  obtain ⟨Φ, hΦ⟩ := exists_chart_fibre (m := 2) hθ hn (fun y hy h0 => hr y hy (by
    have h2 : ∀ c : ℂ, c = 0 → (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ y) * c).im = 0 := by simp
    exact ContinuousAlternatingMap.ext fun v => h2 _ (DFunLike.congr_fun h0 (v 0)))) ⟨k p, h1⟩
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hev
  let g : EuclideanSpace ℝ (Fin 2) → Y := fun v => Φ.symm v
  let V : Set (EuclideanSpace ℝ (Fin 2)) := Φ.target ∩ Φ.symm ⁻¹' (Subtype.val ⁻¹' N)
  have hV : IsOpen V := Φ.symm.isOpen_inter_preimage (hNo.preimage continuous_subtype_val)
  have hg : ∀ v ∈ V, g v ∈ k '' K := fun v hv => by
    by_contra h
    exact hN _ hv.2 ⟨(Φ.symm v).2, h⟩
  let f : EuclideanSpace ℝ (Fin 2) → E := fun v => Function.invFunOn k K (g v)
  have hf : ∀ v ∈ V, f v ∈ K ∧ k (f v) = g v := fun v hv => Function.invFunOn_pos (hg v hv)
  have hfc : ContinuousOn f V := by
    have := isCompact_iff_compactSpace.1 hK
    have hκ : IsEmbedding (K.domRestrict k) :=
      (hk.domRestrict.isClosedEmbedding hi.injective).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : Continuous fun v : V => (⟨f v, (hf v v.2).1⟩ : K) := by
      rw [hκ.continuous_iff]
      refine Continuous.congr ?_ fun v : V => (hf v v.2).2.symm
      exact continuous_subtype_val.comp
        (Φ.symm.continuousOn.mono inter_subset_left).domRestrict
    exact continuous_subtype_val.comp hh
  have hfi : InjOn f V := fun v hv v' hv' h => Φ.symm.injOn hv.1 hv'.1 (Subtype.ext
    ((hf v hv).2.symm.trans ((congrArg k h).trans (hf v' hv').2)))
  have hv₀ : Φ ⟨k p, h1⟩ ∈ V := ⟨Φ.map_source hΦ, by simpa [Φ.left_inv hΦ] using hpN⟩
  have hfp : f (Φ ⟨k p, h1⟩) = p := hi (hf _ hv₀).1 hp ((hf _ hv₀).2.trans
    (congrArg Subtype.val (Φ.left_inv hΦ)))
  refine hpi (mem_interior.2 ⟨f '' V, ?_, Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [hE]) hV hfc hfi, ⟨_, hv₀, hfp⟩⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact (hf v hv).1

end FurtherProofs.InstantonKnot

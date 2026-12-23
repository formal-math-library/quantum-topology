/-
A field tangent to a curve slides the curve along itself.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.LineFlow
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.GermIsotopy
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Curves that slide along themselves

On a closed manifold let a field that depends on the time be tangent to a regular curve and vanish
at the ends of an arc of it.  Its flow slides the arc along itself: a point of the curve moves as a
point of the line does under the flow of the coefficient of the field.

## Main results

* `ContactClass.exists_slide`: the motion on the line.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A field tangent to a curve slides the curve along itself.**  The maps `ρ t` of the line are
increasing and fix the ends of the arc. -/
theorem exists_slide {V : ℝ → M → E}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hV0 : ∀ t ∉ Icc (0 : ℝ) 1, ∀ x, V t x = 0) {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ᶠ u in 𝓝ˢ (Icc a b), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ u ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ) ≠ 0)
    (hVγ : ∀ u ∈ Icc a b, ∀ t, ∃ c : ℝ,
      V t (γ u) = c • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ) : E))
    (hγab : ∀ u, u = a ∨ u = b → ∀ t, V t (γ u) = 0) :
    ∃ ρ : ℝ → ℝ → ℝ,
      (∀ t, ContDiff ℝ ∞ (ρ t) ∧ (∀ u, 0 < deriv (ρ t) u) ∧ ρ t a = a ∧ ρ t b = b) ∧
      ∀ u ∈ Icc a b, ∀ c : ℝ → M, c 0 = γ u → (∀ s ∈ Ioo (-1 : ℝ) 2,
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (c s)))) →
          ∀ t ∈ Icc (0 : ℝ) 1, c t = γ (ρ t u) := by
  obtain ⟨n, e, he, -, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨O, hO, habO, hOγ⟩ := mem_nhdsSet_iff_exists.1 hγ
  have hγO : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ O := fun u hu => (hOγ hu).1.contMDiffWithinAt
  -- the curve and the field in the Euclidean space
  set f : ℝ → EuclideanSpace ℝ (Fin n) := fun u => e (γ u)
  have hf : ContDiffOn ℝ ∞ (deriv f) O :=
    (he.comp_contMDiffOn hγO).contDiffOn.deriv_of_isOpen hO (by simp)
  have hfd : ∀ u ∈ O, deriv f u = mfderiv 𝓘(ℝ, E) (𝓡 n) e (γ u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ)) := fun u hu => by
    have h1 := mfderiv_comp_apply u (he.mdifferentiableAt (by simp) (x := γ u))
      ((hOγ hu).1.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h1
    exact fderiv_apply_one_eq_deriv.symm.trans h1
  have hf0 : ∀ u ∈ O, deriv f u ≠ 0 := fun u hu h0 => (hOγ hu).2 <| hde (γ u) <|
    (hfd u hu).symm.trans (h0.trans (map_zero _).symm)
  let W : ℝ × M → EuclideanSpace ℝ (Fin n) := fun p => mfderiv 𝓘(ℝ, E) (𝓡 n) e p.2 (V p.1 p.2)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓡 n) ∞ W :=
    (contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin n)) (𝓡 n)).comp
      ((he.contMDiff_tangentMap le_rfl).comp hV)
  have hW0 : ∀ t u, V t (γ u) = 0 → W (t, γ u) = 0 := fun t u h0 =>
    (congrArg (mfderiv 𝓘(ℝ, E) (𝓡 n) e (γ u)) h0).trans (map_zero _)
  -- the coefficient of the field
  let c : ℝ × ℝ → ℝ := fun p => ⟪W (p.1, γ p.2), deriv f p.2⟫ / ‖deriv f p.2‖ ^ 2
  have hc0 : ∀ t u, V t (γ u) = 0 → c (t, u) = 0 := fun t u h0 => by
    simp only [c, hW0 t u h0, inner_zero_left, zero_div]
  have hU : IsOpen ((univ : Set ℝ) ×ˢ O) := isOpen_univ.prod hO
  have hc : ContDiffOn ℝ ∞ c (univ ×ˢ O) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv f p.2) (univ ×ˢ O) :=
      hf.comp contDiffOn_snd fun p hp => hp.2
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W (p.1, γ p.2)) (univ ×ˢ O) :=
      (hW.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hγO.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))).contDiffOn
    exact (h2.inner ℝ h1).div (h1.norm_sq ℝ) fun p hp => by
      have := hf0 p.2 hp.2
      positivity
  have hVc : ∀ u ∈ Icc a b, ∀ t,
      V t (γ u) = c (t, u) • (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ) : E) := fun u hu t => by
    obtain ⟨r, hr⟩ := hVγ u hu t
    have h1 : W (t, γ u) = r • deriv f u := by
      rw [hfd u (habO hu)]
      exact (congrArg (mfderiv 𝓘(ℝ, E) (𝓡 n) e (γ u)) hr).trans (map_smul _ r _)
    have h2 : c (t, u) = r := by
      have h3 := hf0 u (habO hu)
      simp only [c, h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [h2, hr]
  obtain ⟨χ, hχ, hχc, hχO, -, N, hN, habN, hχN⟩ :=
    DiracSystem.exists_cutoff (isCompact_Icc (a := a) (b := b)) hO habO
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.2 • c p :=
    DiracSystem.contDiff_smul_of_contDiffOn hU (hχ.comp contDiff_snd)
      ((tsupport_comp_subset_preimage χ continuous_snd).trans fun p hp => ⟨mem_univ _, hχO hp⟩) hc
  obtain ⟨Φ, hΦ, h0, hd, hpos, hfix⟩ := SmoothFlow.exists_lineFlow hv
    (HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hχc) fun p hp => by
      by_cases h1 : p.1 ∈ Icc (0 : ℝ) 1
      · rw [image_eq_zero_of_notMem_tsupport fun h2 => hp ⟨h1, h2⟩, zero_smul]
      · rw [hc0 p.1 p.2 (hV0 _ h1 _), smul_zero])
  have hend : ∀ u, u = a ∨ u = b → ∀ t, Φ t u = u := fun u hu =>
    hfix u fun t => by rw [hc0 t u (hγab u hu t), smul_zero]
  refine ⟨Φ, fun t => ⟨hΦ.comp (contDiff_const.prodMk contDiff_id), hpos t, hend a (.inl rfl) t,
    hend b (.inr rfl) t⟩, fun u hu c' hc'0 hc' t ht => ?_⟩
  refine Manifold.eqOn_of_velocity hV (a := -1) (b := 2) (t₀ := 0) (by norm_num) hc'
    (c' := fun s => γ (Φ s u)) (fun s hs => ?_) (by rw [hc'0, h0])
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := (strictMono_of_deriv_pos (hpos s)).monotone
  have h2 : Φ s u ∈ Icc a b := ⟨(hend a (.inl rfl) s).ge.trans (h1 hu.1),
    (h1 hu.2).trans (hend b (.inr rfl) s).le⟩
  refine (((hOγ (habO h2)).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    (hd s u).hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  rw [hχN _ (habN h2), one_smul]
  have h3 : ∀ (L : ℝ →L[ℝ] E) (r : ℝ) (v : E), v = r • L 1 → L ((1 : ℝ) • r) = (1 : ℝ) • v :=
    fun L r v hv => by rw [hv, ← map_smul, one_smul, one_smul, smul_eq_mul, mul_one]
  exact h3 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Φ s u)) _ _ (hVc _ h2 s)

end ContactClass

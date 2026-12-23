/-
The zero section of the resolved conifold, pushed off a four-chain.
-/
import Canon.Lemmas.BareCurves.Path.CayleyNear
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.LevelTransverse
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Admissible
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.RegularOffset
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Shift
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.SmallMotion
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass

/-!
# The zero section is pushed off the four-chain of a brane

The complex structure of the resolved conifold is carried by a short motion of the fibres to one
whose zero section is transverse to a given four-chain.  It is the complex structure of another
embedding of the same manifold.

## Main results

* `FurtherProofs.OoguriVafa.exists_pushOff`: the motion.
-/

open ConifoldTransition Filter Function JHolomorphic Module Set SkeinCount Topology
open SkeinCount.ConifoldProduct
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {e : X → Coord}

/-- The points over a ball of quaternions form a compact set. -/
theorem isCompact_fibreBall (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) (b : ℝ) :
    IsCompact {x | ‖(readQuaternion (e x)).2‖ ≤ b} := by
  obtain ⟨r, hR⟩ := (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
    (isCompact_closedBall (0 : Fin 2 → ℂ) b)).image
      contDiff_joinQuaternion.continuous).isBounded.subset_closedBall 0
  refine (isCompact_preimage_closedBall he hr r).of_isClosed_subset (isClosed_le
    ((continuous_snd.comp readQuaternion.continuous).comp he.isEmbedding.continuous).norm
      continuous_const) fun x hx => hR ⟨readQuaternion (e x), ⟨?_, by simpa using hx⟩,
        joinQuaternion_readQuaternion (hr ▸ mem_range_self x)⟩
  obtain ⟨y, hy⟩ : e x ∈ range embed := range_embed ▸ hr ▸ mem_range_self x
  rw [← hy, readQuaternion_embed]
  exact Metric.sphere_subset_closedBall y.1.2

/-- A closed set off the zero section keeps a distance from it. -/
theorem exists_lt_norm (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) {L : Set X} (hL : IsClosed L)
    (h0 : ∀ x ∈ L, e x ∉ zeroSection) : ∃ b > 0, ∀ x ∈ L, b < ‖(readQuaternion (e x)).2‖ := by
  have hc : Continuous fun x => ‖(readQuaternion (e x)).2‖ :=
    ((continuous_snd.comp readQuaternion.continuous).comp he.isEmbedding.continuous).norm
  have hK := ((isCompact_fibreBall he hr 1).inter_right hL).image hc
  have h1 : (0 : ℝ) ∉ (fun x => ‖(readQuaternion (e x)).2‖) ''
      ({x | ‖(readQuaternion (e x)).2‖ ≤ 1} ∩ L) := by
    rintro ⟨x, ⟨-, hx⟩, h⟩
    exact h0 x hx ((mem_zeroSection_iff (hr ▸ mem_range_self x)).2 (norm_eq_zero.1 h))
  obtain ⟨r, hr0, hr1⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h1
  refine ⟨min (r / 2) (1 / 2), by positivity, fun x hx => ?_⟩
  by_cases h : ‖(readQuaternion (e x)).2‖ ≤ 1
  · have h2 : r ≤ ‖(readQuaternion (e x)).2‖ := by
      by_contra h3
      refine hr1 (mem_ball_zero_iff.2 ?_) ⟨x, ⟨h, hx⟩, rfl⟩
      simpa using h3
    exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}

/-- The threefold that bounds a four-chain is closed. -/
theorem isClosed_range (C : FourChain J i o v) : IsClosed (range i) := by
  have h := C.isFourChain.isProperMap.isClosedMap _
    ((𝓡∂ 4).isClosed_boundary (M := C.carrier) (n := ∞) (by simp))
  rw [← C.isFourChain.isBoundary.2.2.1, ← range_comp,
    show C.toFun ∘ C.edge = i ∘ Sum.elim id id from funext C.isFourChain.apply_edge] at h
  rwa [← Surjective.range_comp (fun m => ⟨.inl m, rfl⟩ : Surjective (Sum.elim id id)) i]

/-- The domain of a four-chain is a countable union of compact sets. -/
theorem sigmaCompactSpace_carrier (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) (C : FourChain J i o v) : SigmaCompactSpace C.carrier := by
  refine ⟨⟨fun n => C.toFun ⁻¹' (e ⁻¹' Metric.closedBall 0 n), fun n =>
    C.isFourChain.isProperMap.isCompact_preimage (isCompact_preimage_closedBall he hr n),
    iUnion_eq_univ_iff.2 fun w => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖e (C.toFun w)‖
  exact ⟨n, by simpa using hn⟩

/-- The embedding of the resolved conifold, moved by a diffeomorphism. -/
theorem isSmoothEmbedding_comp (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e ∘ φ) := by
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) (he.contMDiff.comp φ.contMDiff)
    fun x => ?_, he.isEmbedding.comp φ.toHomeomorph.isEmbedding⟩
  rw [mfderiv_comp x (he.contMDiff.mdifferentiable (by simp) _)
    (φ.contMDiff.mdifferentiable (by simp) x)]
  exact (he.isImmersion.injective_mfderiv (by simp) _).comp
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

variable {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **The zero section is pushed off the chain.** Let `C` be a four-chain whose threefold `L` misses
the zero section.  Then the manifold has another embedding onto the resolved conifold, the same off
a compact set that misses `L`.  Its complex structure is tame and as near to the old one as wished,
and its zero section has the old class and is transverse to `C`. -/
theorem exists_pushOff (hX : IsResolvedConifold η e σ) (h : IsComplexConifold e J)
    (C : FourChain J i o v) (hL : ∀ m, e (i m) ∉ zeroSection) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e' : X → Coord) (J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (K : Set X), IsComplexConifold e' J' ∧ IsCompact K ∧ Disjoint K (range i) ∧
      (∀ x ∉ K, e' x = e x ∧ J' x = J x) ∧ (∀ x, IsWithin σ J ε x (J' x) (J x)) ∧ σ.IsTamed J' ∧
      (∀ P P' : OnePoint ℂ → X, Continuous P → (∀ z, e' (P' z) = e (P z)) →
        sphereClass P' = sphereClass P) ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (u : S → X),
        (𝓡∂ 2).boundary S = ∅ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u →
        (∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p)) → (∀ p, e' (u p) ∈ zeroSection) →
        C.IsTransverse u := by
  have hJ := h.mfderiv_apply
  have he := hX.isSmoothEmbedding
  have hr := hX.range_eq
  have := he.isEmbedding.t2Space
  have hs := he.contMDiff
  have hx : ∀ x, e x ∈ resolvedConifold := fun x => hr ▸ mem_range_self x
  obtain ⟨b, hb, hbL⟩ := exists_lt_norm he hr (isClosed_range C) (forall_mem_range.2 hL)
  let t : X → Fin 2 → ℂ := fun x => (readQuaternion (e x)).2
  let K : Set X := {x | ‖t x‖ ≤ b}
  have hKc : IsCompact K := isCompact_fibreBall he hr b
  have htJ := (h.isConifoldStructure hX).isTamed
  obtain ⟨r, hr0, -, hpos⟩ :=
    BareCurves.exists_forall_isWithin_pos h.toIsAlmostComplexStructure htJ hKc
  have ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin 2 → ℂ) ∞ t :=
    (contDiff_snd.comp readQuaternion.contDiff).contMDiff.comp hs
  let χ : ContDiffBump (0 : Fin 2 → ℂ) := ⟨b / 2, b, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_shift hχ χ.hasCompactSupport
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1
    (eventually_pairing_le hX.isKahlerForm hχ b (show 0 < min ε (4 * r) by positivity))
  have := sigmaCompactSpace_carrier he hr C
  have hV : finrank ℝ (Fin 2 → ℂ) = 4 := by
    simp [finrank_pi_fintype, Complex.finrank_real_complex]
  obtain ⟨τ, hτ, hreg⟩ := exists_regularOffset (I := 𝓡∂ 4) (M := C.carrier)
    (by rw [hV, finrank_euclideanSpace_fin]) (ht.comp C.isFourChain.contMDiff)
    (show 0 < min (min δ₁ δ₂) (b / 2) by positivity)
  obtain ⟨hτ', hτb⟩ := lt_min_iff.1 hτ
  obtain ⟨hτ₁, hτ₂⟩ := lt_min_iff.1 hτ'
  obtain ⟨g, hg⟩ := h1 τ hτ₁
  obtain ⟨φ, hφ⟩ := exists_fibreMotion he hr g
  rw [show ⇑g = fun q => q + χ q • τ from funext hg] at hφ
  -- the motion is the identity off the compact set
  have hout : ∀ x ∉ K, φ x = x := fun x hK => he.isEmbedding.injective (by
    rw [hφ, moveFibre, χ.zero_of_le_dist (by simpa using (not_le.1 hK).le), zero_smul, add_zero]
    exact joinQuaternion_readQuaternion (hx x))
  have hsymm : ∀ x ∉ K, φ.symm x = x := fun x hK => by
    conv_lhs => rw [← hout x hK]
    exact φ.symm_apply_apply x
  -- the structure of the moved embedding
  have he' := isSmoothEmbedding_comp he φ.symm
  have hr' : range (e ∘ φ.symm) = resolvedConifold := by
    rw [← hr]
    exact φ.symm.surjective.range_comp e
  obtain ⟨J', hJ', hJe⟩ := exists_isAlmostComplexStructure he' hr' (A := complexLinear)
    (fun _ _ => contDiff_complexLinear.contDiffAt) (fun _ _ hv => complexStructure_mem_tangent hv)
    fun _ _ hv => complexLinear_complexLinear hv
  have hJout : ∀ x ∉ K, J' x = J x := fun x hK => by
    have hev : e ∘ φ.symm =ᶠ[𝓝 x] e := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hK] with y hy
      exact congrArg e (hsymm y hy)
    refine ContinuousLinearMap.ext fun w => he.isImmersion.injective_mfderiv (by simp) x ?_
    have h3 := hJe x w
    rw [hev.mfderiv_eq] at h3
    exact h3.trans ((congrArg (fun y => complexLinear y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w))
      (congrArg e (hsymm x hK))).trans (hJ x w).symm)
  -- the homotopy
  have hlift : ∀ q : X × unitInterval, ∃ z, e z = joinQuaternion ((readQuaternion (e q.1)).1,
      t q.1 + (q.2 * χ (t q.1) : ℝ) • τ) := fun q => hr.ge (joinQuaternion_mem (hx q.1) _)
  choose H hH using hlift
  have hHc : Continuous H := he.isEmbedding.continuous_iff.2 (by
    rw [show e ∘ H = _ from funext hH]
    have h4 : Continuous fun q : X × unitInterval => readQuaternion (e q.1) :=
      readQuaternion.continuous.comp (hs.continuous.comp continuous_fst)
    exact contDiff_joinQuaternion.continuous.comp ((continuous_fst.comp h4).prodMk
      ((continuous_snd.comp h4).add (((continuous_subtype_val.comp continuous_snd).mul
        (hχ.continuous.comp (continuous_snd.comp h4))).smul continuous_const))))
  -- the two structures are near
  have hnear : ∀ x, IsWithin σ J (min ε (4 * r)) x (J' x) (J x) := by
    intro x w
    by_cases hxK : φ.symm x ∈ K
    · have hy : e x = moveFibre (fun q => q + χ q • τ) (e (φ.symm x)) := by
        rw [← hφ, φ.apply_symm_apply]
      have hG : ContDiff ℝ ∞ (moveFibre fun q => q + χ q • τ) :=
        contDiff_moveFibre (contDiff_id.add (hχ.smul contDiff_const))
      have hd : ∀ w, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w =
          fderiv ℝ (moveFibre fun q => q + χ q • τ) (e (φ.symm x))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) (e ∘ φ.symm) x w) := fun w => by
        have h3 := mfderiv_comp x (hG.contMDiff.mdifferentiable (by simp) ((e ∘ φ.symm) x))
          (he'.contMDiff.mdifferentiable (by simp) x)
        rw [show moveFibre (fun q => q + χ q • τ) ∘ e ∘ φ.symm = e from funext fun z => by
          rw [comp_apply, comp_apply, ← hφ, φ.apply_symm_apply], mfderiv_eq_fderiv] at h3
        exact DFunLike.congr_fun h3 w
      have h4 := h2 (by simpa using hτ₂) (e (φ.symm x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) (e ∘ φ.symm) x w) hxK
        ((range_mfderiv_eq he' hr' x).le (mem_range_self w))
      have h5 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x ((J' x - J x) w) = motionError χ τ (e (φ.symm x))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) (e ∘ φ.symm) x w) := by
        refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ((hd _).trans (congrArg _ (hJe x w))) ?_)
        rw [← hy, ← hd]
        exact hJ x w
      have h6 : ∀ u, σ.toFun x ![u, J x u] = pairing η (moveFibre (fun q => q + χ q • τ)
          (e (φ.symm x))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x u)
            (complexLinear (moveFibre (fun q => q + χ q • τ) (e (φ.symm x)))
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x u)) := fun u => by
        rw [hX.form_apply, ← hy]
        exact (congrArg (fun a : Coord => η (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x u, a])
          (hJ x u)).trans (pairing_apply η (e x) _ _).symm
      rw [h6, h6, h5, hd w]
      exact h4
    · have h3 := hout _ hxK
      rw [φ.apply_symm_apply] at h3
      rw [hJout x (h3 ▸ hxK)]
      exact isWithin_self htJ _ x (J x) w
  have hmono {δ : ℝ} (hδ : min ε (4 * r) ≤ δ) (x : X) : IsWithin σ J δ x (J' x) (J x) := fun v =>
    (hnear x v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ 2)
      (nonneg_of_isTamed htJ x v))
  refine ⟨e ∘ φ.symm, J', K, ⟨hJ', he', hr', hJe⟩, hKc, disjoint_right.2 ?_,
    fun x hK => ⟨congrArg e (hsymm x hK), hJout x hK⟩, hmono (min_le_left _ _),
    ⟨hJ', fun x v hv => ?_⟩, fun P P' hP hPP' => ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact not_le.2 (hbL _ (mem_range_self m))
  · by_cases hxK : x ∈ K
    · exact hpos x hxK _ (hmono (min_le_right _ _) x) v hv
    · rw [hJout x hxK]
      exact htJ x v hv
  · have h3 : ∀ z, P' z = φ (P z) := fun z => by
      rw [← he.isEmbedding.injective (hPP' z), φ.apply_symm_apply]
    have h4 := sphereClass_eq_of_homotopy (H := fun s z => H (P z, s))
      (hHc.comp ((hP.comp continuous_snd).prodMk continuous_fst))
    rw [show (fun z => H (P z, 0)) = P from funext fun z => he.isEmbedding.injective
      ((hH _).trans (by simpa using joinQuaternion_readQuaternion (hx (P z)))),
      show (fun z => H (P z, 1)) = P' from funext fun z => he.isEmbedding.injective
        ((hH _).trans (by rw [h3, hφ]; simp [moveFibre, t]))] at h4
    exact h4.symm
  · intro S _ _ _ u hS hu hd hz
    refine isTransverse_of_level C (finrank_eq_six he hr) hV ht hreg (fun m hm => ?_) hS hu hd
      fun p => ?_
    · have h5 := hbL _ (mem_range_self m)
      rw [show (readQuaternion (e (i m))).2 = τ from hm] at h5
      linarith
    · have h6 : t (φ.symm (u p)) = 0 := (mem_zeroSection_iff (hx _)).1 (hz p)
      have h7 := hφ (φ.symm (u p))
      rw [φ.apply_symm_apply] at h7
      show (readQuaternion (e (u p))).2 = τ
      rw [h7, moveFibre, readQuaternion_joinQuaternion]
      show t (φ.symm (u p)) + χ (t (φ.symm (u p))) • τ = τ
      rw [h6, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul, zero_add]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

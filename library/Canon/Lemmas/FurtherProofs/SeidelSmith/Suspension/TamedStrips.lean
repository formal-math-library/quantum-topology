/-
Rigid strips of tamed structures.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection

/-!
# Strips of tamed structures

Two exact submanifolds with a tamed structure are a confined pair, if their strips stay in a compact
subset.  The strips between compact submanifolds stay in a ball.  So regular strips between compact
graded submanifolds are, if they are rigid, finitely many.

## Main results

* `SeidelSmith.IsTamedStructure.exists_isConfinedPair`: the confined pair.
* `SeidelSmith.IsTamedStructure.exists_isConfinedPair_of_isCompact`: compact submanifolds.
* `SeidelSmith.IsTamedStructure.finite_rigidStrips_of_isCompact`: finitely many rigid strips.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis
open FurtherTheory.SymplecticKhovanov (exists_norm_holomorphicDisk_le)
open SeidelSmith.StripIndex (IsPhasedPair)
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E} {C K L₀ L₁ : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedStructure ι C J)
  (hs : IsStraightPair (d := d) L₀ L₁) (h₀ : IsExactSubset (d := d) ι L₀)
  (h₁ : IsExactSubset (d := d) ι L₁)

include hι hJ hs h₀ h₁

/-- **Exact submanifolds whose strips stay in a compact subset are a confined pair.** -/
theorem IsTamedStructure.exists_isConfinedPair (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (hfin : (L₀ ∩ L₁).Finite) (hK : IsCompact K)
    (hdisc : ∀ x y u, IsDiscBetween L₀ L₁ J x y u → ∀ z, u z ∈ K) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (e : M → W) (θ : W → W →L[ℝ] ℝ) (gα gβ : W → ℝ), IsConfinedPair L₀ L₁ J e θ gα gβ K := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hJt : Orientation.IsTamedPath L₀ L₁ J := hJ.isTamedPath hι
    (h₀.inducedForm_eq_zero hι hs.flattened_fst) (h₁.inducedForm_eq_zero hι hs.flattened_snd)
  obtain ⟨k₀, hk₀, hk₀L⟩ := h₀
  obtain ⟨k₁, hk₁, hk₁L⟩ := h₁
  let θ : E →L[ℝ] E →L[ℝ] ℝ := (1 / 2 : ℝ) • imInner E
  have hθ (y v : E) : θ y v = liouvilleForm y v := by
    rw [smul_apply, smul_apply, imInner_apply, smul_eq_mul, one_div_mul_eq_div]
    rfl
  have h0 (x : M) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
      (0 : E →L[ℝ] ℝ) (derivAt ι x v) = derivAt (fun _ : M => (0 : ℝ)) x v := by
    rw [derivAt, derivAt, mfderiv_const]
    rfl
  have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : M) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
      (hv : v ≠ 0) : 0 < taming ι θ (J s x) v := by
    refine (hJ.pos s hs x v hv).trans_eq ?_
    rw [taming, curl, θ.fderiv, hθ, hθ, liouvilleForm, liouvilleForm, symplecticForm,
      symplecticForm, im_inner_symm (derivAt ι x v)]
    change (⟪derivAt ι x v, derivAt ι x (J s x v)⟫_ℂ).im = _
    ring
  have h3 (s : ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
      0 ≤ taming ι (fun _ => 0) (J s x) v := by
    rw [taming, curl, fderiv_fun_const]
    simp
  obtain ⟨e', θ₀, gα, gβ, h⟩ := exists_isConfinedPair_of_primitives (θ := θ) (θ' := fun _ => 0) hs
    hJt hc₀ hc₁ hfin hι.1.contMDiff ⟨hι.1.isEmbedding, hι.2.1⟩
    (injective_mfderiv_of_isKahlerEmbedding hι) θ.contDiff contDiff_const hk₀
    (contMDiff_const (c := (0 : ℝ))) hk₁ (contMDiff_const (c := (0 : ℝ)))
    (fun x hx v hv => ⟨(hθ _ _).trans (hk₀L x hx v hv), h0 x v⟩)
    (fun x hx v hv => ⟨(hθ _ _).trans (hk₁L x hx v hv), h0 x v⟩) hK
    (fun s _ x _ v => h3 s x v) (fun s hs x _ v hv _ => h2 s hs x v hv)
    fun x hx y hy u hu hol => hdisc x y u ⟨hx, hy, hu, hol⟩
  exact ⟨_, _, _, inferInstance, e', θ₀, gα, gβ, h⟩

/-- **Compact exact submanifolds are a confined pair.** -/
theorem IsTamedStructure.exists_isConfinedPair_of_isCompact (hC : IsCompact C)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) :
    ∃ (K : Set M) (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (e : M → W) (θ : W → W →L[ℝ] ℝ) (gα gβ : W → ℝ),
      IsConfinedPair L₀ L₁ J e θ gα gβ K := by
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  obtain ⟨R, hR⟩ := exists_norm_holomorphicDisk_le hι hC hJ.eq_complexStructure
    ((hc₀.union hc₁).image hιc.continuous).isBounded
  refine ⟨_, hJ.exists_isConfinedPair hι hs h₀ h₁ hc₀.isClosed hc₁.isClosed
    (hs.finite_inter (hc₀.inter_right hc₁.isClosed))
    (hιc.isCompact_preimage (isCompact_closedBall 0 R)) fun x y u hu z => ?_⟩
  exact mem_closedBall_zero_iff.2 (hR u hu.isHolomorphicDisk (fun w hw => mem_image_of_mem ι
    ((le_total 0 (w : ℂ).re).imp (hu.isWhitneyDisk.2.2.1 w hw) (hu.isWhitneyDisk.2.2.2 w hw))) z)

variable {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ g₁ : M → ℝ} {deg : M → ℤ}
  (hph : IsPhasedPair ν L₀ L₁ g₀ g₁) (hd : HasDegrees (d := d) L₀ L₁ g₀ g₁ deg)
  (hr : IsRegularFor J L₀ L₁) {x y : M} (hx : x ∈ L₀ ∩ L₁) (hy : y ∈ L₀ ∩ L₁)

include hph hd hr hx hy

/-- **There are finitely many rigid strips between compact submanifolds.** -/
theorem IsTamedStructure.finite_rigidStrips_of_isCompact (hC : IsCompact C) (hc₀ : IsCompact L₀)
    (hc₁ : IsCompact L₁) : (rigidStrips J L₀ L₁ x y).Finite := by
  obtain ⟨K, W, _, _, _, e, θ, gα, gβ, h⟩ :=
    hJ.exists_isConfinedPair_of_isCompact hι hs h₀ h₁ hC hc₀ hc₁
  have hI := isAlmostComplexPath_complexStructurePath hι
  exact h.finite_rigidStrips_of_hasIndices (hs.hasIndices h.tamedPath hI hph hd hr) hI hx hy

end SeidelSmith

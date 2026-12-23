/-
The degrees of the common points of a resolution and the lines.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Resolved
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Vertices

/-!
# Degrees of a resolution

A resolution lies over the diagonals near the origins of the planes and over the axes far out.  The
lines `x + y = 0` meet it over the origins, and the shifted one over the vertices.  There the
degrees are those of the manifold, and each plane adds one.

## Main results

* `SymplecticKhovanov.IsResolution.hasDegrees`: the degrees over the origins.
* `SymplecticKhovanov.IsResolution.hasDegrees_vertex`: the degrees over the vertices.
-/

open Set Filter EmbeddedKahler HeegaardFloer SeidelSmith FloerAnalysis FarFloer.Signs Function
open FloerAnalysis.Orientation (IsGeneric isUnit_endRotation commute_endRotation)
open SeidelSmith.StripIndex (IsEndBasis degree)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### Resolutions near a point of the planes -/

section Local

variable {d N : ℕ}

/-- A property of tuples which asks of each coordinate to lie in a subset. -/
theorem iff_of_forall_update {Q : (Fin N → ℂ) → Prop} {O P : Fin N → Set ℂ}
    (h : ∀ ζ, Q ζ → ∀ k, ζ k ∈ O k → ζ k ∈ P k ∧ ∀ z ∈ O k ∩ P k, Q (update ζ k z))
    {ζ₀ ζ : Fin N → ℂ} (h₀ : ∀ k, ζ₀ k ∈ O k ∩ P k) (hζ : ∀ k, ζ k ∈ O k) :
    Q ζ ↔ Q ζ₀ ∧ ∀ k, ζ k ∈ P k := by
  have key (ξ ξ' : Fin N → ℂ) (hξ : Q ξ) (hO : ∀ k, ξ k ∈ O k) (h' : ∀ k, ξ' k ∈ O k ∩ P k) :
      Q ξ' := by
    have h1 (s : Finset (Fin N)) : Q (s.piecewise ξ' ξ) := by
      induction s using Finset.induction_on with
      | empty => simpa using hξ
      | insert k s hk ih =>
        rw [Finset.piecewise_insert]
        refine (h _ ih k ?_).2 _ (h' k)
        rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
        exact hO k
    simpa using h1 Finset.univ
  exact ⟨fun hQ => ⟨key ζ ζ₀ hQ hζ h₀, fun k => (h ζ hQ k (hζ k)).1⟩,
    fun hQ => key ζ₀ ζ hQ.1 (fun k => (h₀ k).1) fun k => ⟨hζ k, hQ.2 k⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Set E}
  {L : (Fin N → Bool) → Set E} {V : Set (PlaneSpace E N)} {r : ℝ} (h : IsTrace d K L V r)

include h

/-- Near the origins of the planes a resolution is the product with the diagonals. -/
theorem IsTrace.exists_mem_iff : ∃ ρ > 0, ∀ (y : E) (ζ : Fin N → ℂ), (∀ k, ‖ζ k‖ ≤ ρ) →
    (planePoint y ζ ∈ V ↔ y ∈ K ∧ ∀ k, (ζ k).re = (ζ k).im) := by
  obtain ⟨ρ, hρ, h1⟩ := h.exists_diagonal
  refine ⟨ρ, hρ, fun y ζ hζ => ?_⟩
  rw [← h.mem_zero_iff]
  refine iff_of_forall_update (Q := fun ζ => planePoint y ζ ∈ V) (O := fun _ => {z | ‖z‖ ≤ ρ})
    (P := fun _ => {z | z.re = z.im}) (fun ξ hξ k hk => ?_) (fun _ => ?_) hζ
  · obtain ⟨h2, h3⟩ := h1 _ hξ k hk
    refine ⟨h2, fun z hz => ?_⟩
    have h4 : (z.re : ℂ) * (1 + Complex.I) = z := by
      apply Complex.ext
      · simp
      · simpa using hz.2
    have h5 := h3 z.re (by rw [h4]; exact hz.1)
    rwa [h4] at h5
  · simp [hρ.le]

/-- Far out a resolution is the product with the axes. -/
theorem IsTrace.mem_iff_mem_axes {S : Fin N → Bool} {y : E} {ζ : Fin N → ℂ}
    (hζ : ∀ k, r ≤ ‖ζ k‖ ∧ 0 < if S k then (ζ k).re else (ζ k).im) :
    planePoint y ζ ∈ V ↔ y ∈ L S ∧ ζ ∈ axes S := by
  rw [← h.mem_corner_iff]
  refine iff_of_forall_update (Q := fun ζ => planePoint y ζ ∈ V)
    (O := fun k => {z | r ≤ ‖z‖ ∧ 0 < if S k then z.re else z.im})
    (P := fun k => {z | if S k then z.im = 0 else z.re = 0}) (fun ξ hξ k hk => ?_) (fun k => ?_) hζ
  · have h1 := h.mem_axes _ hξ k hk.1
    have h2 := h.update_mem _ hξ k hk.1
    have h3 := hk.2
    simp only [mem_ofPred_eq, mem_inter_iff] at h3 ⊢
    have h4 {z : ℂ} (hz : r ≤ ‖z‖) (c : ℝ) (hc : (c : ℂ) * ξ k = z) :
        planePoint y (update ξ k z) ∈ V := by
      rw [← hc] at hz ⊢
      exact h2 c hz
    split_ifs at h3 ⊢ with hS
    · have h5 : (ξ k).im = 0 := h1.resolve_left h3.ne'
      refine ⟨h5, fun z hz => h4 hz.1.1 (z.re / (ξ k).re) (Complex.ext ?_ ?_)⟩
      · rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ h3.ne']
      · rw [Complex.im_ofReal_mul, h5, mul_zero, hz.2]
    · have h5 : (ξ k).re = 0 := h1.resolve_right h3.ne'
      refine ⟨h5, fun z hz => h4 hz.1.1 (z.im / (ξ k).im) (Complex.ext ?_ ?_)⟩
      · rw [Complex.re_ofReal_mul, h5, mul_zero, hz.2]
      · rw [Complex.im_ofReal_mul, div_mul_cancel₀ _ h3.ne']
  · have h1 := h.pos
    simp only [mem_ofPred_eq, mem_inter_iff, corner]
    split_ifs <;> simp [h1, abs_of_pos]

end Local

/-! ### Gradings far out -/

section Grading

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y K : Set E} {a : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}

/-- Two numbers with the same line through `exp (πi x)` differ by an integer. -/
theorem exists_int_of_mul_exp_eq {x y c c' : ℝ} (hc : c ≠ 0)
    (h : c * Complex.exp ((Real.pi * x : ℝ) * Complex.I) =
      c' * Complex.exp ((Real.pi * y : ℝ) * Complex.I)) : ∃ n : ℤ, (n : ℝ) = x - y := by
  have h1 : (c : ℂ) * Complex.exp ((Real.pi * (x - y) : ℝ) * Complex.I) = c' := by
    have h2 : ((Real.pi * (x - y) : ℝ) : ℂ) * Complex.I =
        (Real.pi * x : ℝ) * Complex.I + -((Real.pi * y : ℝ) * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.exp_add, ← mul_assoc, h, mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one]
  have h2 := congrArg Complex.im h1
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h2
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left hc)
  exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))⟩

/-- The coordinates of a corner. -/
theorem corner_coordinate (t : ℝ) (S : Fin N → Bool) (k : Fin N) :
    (if S k then (corner t S k).re else (corner t S k).im) = t := by
  simp only [corner]
  split_ifs <;> simp

/-- The corners lie on the axes. -/
theorem corner_mem_axes (t : ℝ) (S : Fin N → Bool) : corner t S ∈ axes S := fun k => by
  simp only [corner]
  split_ifs <;> simp

/-- Far out the tangent spaces of a resolution do not change along the axes. -/
theorem IsTrace.tangent_le (h : IsTrace d K L V r) {S : Fin N → Bool} {y : E} {t t' : ℝ}
    (ht : r < t) (ht' : r < t') :
    tangent V (planePoint y (corner t S)) ≤ tangent V (planePoint y (corner t' S)) := by
  let c (k : Fin N) (p : PlaneSpace E N) : ℝ := if S k then (p.snd k).re else (p.snd k).im
  have hc : ∀ k, Continuous (c k) := fun k => by
    simp only [c]
    split_ifs <;> fun_prop
  have hcn (k : Fin N) (p : PlaneSpace E N) : c k p ≤ ‖p.snd k‖ := by
    simp only [c]
    split_ifs
    exacts [(le_abs_self _).trans (Complex.abs_re_le_norm _),
      (le_abs_self _).trans (Complex.abs_im_le_norm _)]
  set x := planePoint y (corner t S)
  set e : PlaneSpace E N := planePoint 0 (corner (t' - t) S)
  have hxe : x + e = planePoint y (corner t' S) := by
    refine WithLp.ofLp_injective 2 (Prod.ext (add_zero y) (WithLp.ofLp_injective 2
      (funext fun k => ?_)))
    show corner t S k + corner (t' - t) S k = corner t' S k
    unfold corner
    split_ifs <;> push_cast <;> ring
  let U : Set (PlaneSpace E N) := {p | ∀ k, r < c k p ∧ r < c k (p + e)}
  have hU : U ∈ 𝓝 x := by
    refine eventually_all.2 fun k => ((hc k).continuousAt.eventually (lt_mem_nhds ?_)).and
      (((hc k).comp (continuous_id.add continuous_const)).continuousAt.eventually (lt_mem_nhds ?_))
    · exact ht.trans_eq (corner_coordinate t S k).symm
    · show r < c k (x + e)
      rw [hxe]
      exact ht'.trans_eq (corner_coordinate t' S k).symm
  have hmem : ∀ p : PlaneSpace E N, (∀ k, r < c k p) →
      (p ∈ V ↔ p.fst ∈ L S ∧ p.snd.ofLp ∈ axes S) := fun p hp =>
    h.mem_iff_mem_axes (ζ := p.snd.ofLp) fun k =>
      ⟨(hp k).le.trans (hcn k p), h.pos.trans (hp k)⟩
  refine Submodule.span_mono fun v hv => ?_
  rw [← tangentConeAt_inter_nhds hU] at hv
  have h1 := (((hasFDerivAt_id (𝕜 := ℝ) x).add_const e).hasFDerivWithinAt
    (s := V ∩ U)).mapsTo_tangent_cone hv
  rw [id, hxe] at h1
  refine tangentConeAt_mono ?_ h1
  rintro _ ⟨p, ⟨hp, hpU⟩, rfl⟩
  have h2 := (hmem p fun k => (hpU k).1).1 hp
  refine (hmem _ fun k => (hpU k).2).2 ⟨?_, (axes S).add_mem h2.2 (corner_mem_axes _ S)⟩
  exact (congrArg (· ∈ L S) (add_zero p.fst)).mpr h2.1

/-- **Far out the grading of a resolution is constant** along the axes. -/
theorem IsResolution.grading_corner_eq (h : IsResolution Y η K a L b V θ r) {S : Fin N → Bool}
    {y : E} (hy : y ∈ L S) {t : ℝ} (ht : r ≤ t) :
    θ (planePoint y (corner t S)) = θ (planePoint y (corner r S)) := by
  obtain ⟨-, -, -, -, hθ, hp⟩ := h.isGradedLagrangian
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  have hV : ∀ s ∈ Ici r, planePoint y (corner s S) ∈ V := fun s hs => by
    have h1 : 0 < s := h.pos.trans_le hs
    refine (h.toIsTrace.mem_iff_mem_axes fun k => ⟨?_, ?_⟩).2 ⟨hy, corner_mem_axes s S⟩
    · simp only [corner]
      split_ifs <;> simpa [abs_of_pos h1] using hs
    · rwa [corner_coordinate]
  have hf : ContinuousOn (fun s => θ (planePoint y (corner s S))) (Ici r) := by
    refine hθ.comp (Continuous.continuousOn ?_) hV
    refine (WithLp.prod_continuous_toLp 2 E (EuclideanSpace ℂ (Fin N))).comp
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)))
    simp only [corner]
    split_ifs <;> fun_prop
  have hint : ∀ s ∈ Ioi r, ∃ n : ℤ, (n : ℝ) =
      θ (planePoint y (corner s S)) - θ (planePoint y (corner t S)) := fun s hs => by
    have h1 := hp _ (hV s (mem_Ici.2 (le_of_lt hs)))
    obtain ⟨c, hc⟩ := exists_eq_mul_exp_of_hasSquaredPhase h1 fun i => (h1.choose i).2
    obtain ⟨c', hc'⟩ := exists_eq_mul_exp_of_hasSquaredPhase (hp _ (hV t ht.le)) fun i =>
      h.toIsTrace.tangent_le hs ht (h1.choose i).2
    refine exists_int_of_mul_exp_eq (fun h2 => h1.choose_spec.1 ?_) (hc.symm.trans hc')
    rw [hc, h2, Complex.ofReal_zero, zero_mul]
  have hconst : ∀ s ∈ Ioi r,
      θ (planePoint y (corner s S)) = θ (planePoint y (corner t S)) := fun s hs => by
    have h1 := isPreconnected_Ioi.constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
      ((hf.mono Ioi_subset_Ici_self).sub continuousOn_const) (fun s hs => hint s hs) hs ht
    simpa [sub_eq_zero] using h1
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
    (hconst s hs).symm)) ((hf r self_mem_Ici).mono Ioi_subset_Ici_self)

end Grading

/-! ### Bases at the common points -/

section Basis

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {L₀ L₁ : Set M}
  {m : M} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}

/-- The vectors of the lines through a point in a subset are tangent vectors. -/
theorem mem_tangentVectors_of_forall {A : Set (Fin N → ℂ)} {ζ v : Fin N → ℂ}
    (h : ∀ t : ℝ, ζ + t • v ∈ A) : v ∈ tangentVectors (d := N) A ζ := by
  refine ⟨fun t : ℝ => ζ + t • v, contMDiff_iff_contDiff.2 (by fun_prop), ?_, by simp, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact h t
  · have h : HasFDerivAt (fun t : ℝ => ζ + t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
    exact (DFunLike.congr_fun h.hasMFDerivAt.mfderiv (1 : ℝ)).trans (one_smul ℝ v)

/-- A complex basis for two subsets of the manifold gives one for their products with the lines
`x + y = 0` and with other lines. -/
theorem isEndBasis_antidiagonal (h : IsEndBasis L₀ L₁ m B φ) {A : Set (Fin N → ℂ)}
    {T : Set (M × (Fin N → ℂ))} {ζ : Fin N → ℂ} {ψ χ : Fin N → ℝ} (hψ : IsGeneric ψ)
    (hsum : ∀ k, χ k + ψ k = 3 / 4 * Real.pi) (hζ : ζ ∈ antidiagonal N)
    (hA : ∀ v : Fin N → ℝ, (fun k => ζ k + v k * Complex.exp (χ k * Complex.I)) ∈ A)
    (hT : ∀ᶠ q in 𝓝 (m, ζ), q ∈ T ↔ q ∈ L₁ ×ˢ A) :
    IsEndBasis (d := d + N) (L₀ ×ˢ antidiagonal N) T (m, ζ)
      (blockMap (joinSplitting d N) B (TR.endRotation χ 1)) (Fin.append φ ψ) where
  isUnit := (inverse_blockMap h.isUnit (isUnit_endRotation χ 1)).1
  commute := by
    rw [← blockMap_mulI (joinSplitting d N), Commute, SemiconjBy, blockMap_mul, blockMap_mul,
      h.commute.eq, (commute_endRotation χ 1).eq]
  isGeneric := by
    refine Fin.addCases (fun k => ?_) fun k => ?_
    · rw [Fin.append_left]
      exact h.isGeneric k
    · rw [Fin.append_right]
      exact hψ k
  snd v hv := by
    obtain ⟨h1, h2⟩ := (joinSplitting d N).fst_snd_mem_realVectors hv
    rw [tangentVectors_congr hT, tangentVectors_prod, blockMap_eq_join]
    refine mem_image_of_mem _ ⟨h.snd _ h1, mem_tangentVectors_of_forall fun t => ?_⟩
    convert hA fun k => t * ((joinSplitting d N).snd v k).re using 2 with k
    have h3 : (((joinSplitting d N).snd v k).re : ℂ) = (joinSplitting d N).snd v k :=
      Complex.ext rfl (h2 k).symm
    rw [Complex.ofReal_mul, h3, TR.endRotation_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_one, mul_one]
    ring
  fst v hv := by
    obtain ⟨h1, h2⟩ := (joinSplitting d N).fst_snd_mem_realVectors hv
    have h3 : (joinSplitting d N).fst (TR.endRotation (Fin.append φ ψ) 1 v) =
        TR.endRotation φ 1 ((joinSplitting d N).fst v) := funext fun k =>
      congrArg (fun a : ℝ => Complex.exp (a * Complex.I * (1 : ℝ)) * v (Fin.castAdd N k))
        (Fin.append_left φ ψ k)
    have h4 : (joinSplitting d N).snd (TR.endRotation (Fin.append φ ψ) 1 v) =
        TR.endRotation ψ 1 ((joinSplitting d N).snd v) := funext fun k =>
      congrArg (fun a : ℝ => Complex.exp (a * Complex.I * (1 : ℝ)) * v (Fin.natAdd d k))
        (Fin.append_right φ ψ k)
    rw [tangentVectors_prod, blockMap_eq_join, h3, h4]
    refine mem_image_of_mem _ ⟨h.fst _ h1, mem_tangentVectors_of_forall fun t k => ?_⟩
    have h5 : (((joinSplitting d N).snd v k).re : ℂ) = (joinSplitting d N).snd v k :=
      Complex.ext rfl (h2 k).symm
    have h6 : (ζ + t • TR.endRotation χ 1 (TR.endRotation ψ 1 ((joinSplitting d N).snd v))) k =
        ζ k + (t * ((joinSplitting d N).snd v k).re : ℝ) *
          Complex.exp ((3 / 4 * Real.pi : ℝ) * Complex.I) := by
      rw [← hsum k, Complex.ofReal_mul, h5, Complex.ofReal_add, add_mul, Complex.exp_add,
        TR.endRotation_apply, TR.endRotation_apply]
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_one, mul_one]
      ring
    have h7 : Real.cos (3 / 4 * Real.pi) + Real.sin (3 / 4 * Real.pi) = 0 := by
      rw [show 3 / 4 * Real.pi = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have h8 := hζ k
    rw [h6, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination h8 + t * ((joinSplitting d N).snd v k).re * h7

end Basis

/-! ### The degrees -/

variable {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {K T : Set E} {a g : E → ℝ} {L : (Fin N → Bool) → Set E} {b : (Fin N → Bool) → E → ℝ}
  {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r s : ℝ}

/-- The fractional part of a positive multiple of `π` below it. -/
theorem fract_mul_pi_div {t : ℝ} (h : t ∈ Ico (0 : ℝ) 1) :
    Int.fract (t * Real.pi / Real.pi) = t := by
  rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.fract_eq_self.2 h]

/-- Proper parts of `π` are no multiples of it. -/
theorem ne_mul_pi {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (n : ℤ) : t * Real.pi ≠ n * Real.pi := by
  intro h1
  have h2 := mul_right_cancel₀ Real.pi_ne_zero h1
  rw [h2] at h
  have h3 : (0 : ℤ) < n := mod_cast h.1
  have h4 : n < (1 : ℤ) := mod_cast h.2
  omega

/-- **The degrees over the origin.** -/
theorem IsResolution.hasDegrees (h : IsResolution (range ι) η K a L b V θ r) (hs : 0 < s)
    {deg : M → ℤ} (hd : HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' K) (g ∘ ι) (a ∘ ι) deg) :
    HasDegrees (d := d + N) ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V)
      (fun p => g (ι p.1) - N / 4) (θ ∘ planesEmbedding s N ι) fun p => deg p.1 + N := by
  rintro ⟨m, ζ⟩ ⟨⟨hm, hζ⟩, hV⟩
  obtain rfl : ζ = 0 := funext fun k => by
    have h1 : 0 ≤ (s • ζ k).re * (s • ζ k).im := h.mem_quadrants _ hV k
    have h2 := hζ k
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul] at h1
    have h3 : 0 ≤ (ζ k).re * (ζ k).im := by
      have h4 : s * (ζ k).re * (s * (ζ k).im) = s ^ 2 * ((ζ k).re * (ζ k).im) := by ring
      exact nonneg_of_mul_nonneg_right (h1.trans_eq h4) (pow_pos hs 2)
    have h4 : (ζ k).re = -(ζ k).im := eq_neg_of_add_eq_zero_left h2
    rw [h4] at h3
    have h5 : (ζ k).im = 0 := by nlinarith
    exact Complex.ext (by simpa [h5] using h4) h5
  have hp : planesEmbedding s N ι (m, 0) = planePoint (ι m) 0 := by
    rw [planesEmbedding, smul_zero]
  have hK : ι m ∈ K := (h.mem_zero_iff _).1 (hp ▸ hV)
  obtain ⟨B, φ, hB, hdeg⟩ := hd m ⟨hm, hK⟩
  obtain ⟨ρ, hρ, h1⟩ := h.toIsTrace.exists_mem_iff
  refine ⟨_, _, isEndBasis_antidiagonal hB (A := {w | ∀ k, (w k).re = (w k).im})
    (ψ := fun _ => 1 / 2 * Real.pi) (χ := fun _ => 1 / 4 * Real.pi)
    (fun _ => ne_mul_pi (by norm_num)) (fun _ => by ring) hζ (fun v k => ?_) ?_, ?_⟩
  · have h2 : Real.cos (1 / 4 * Real.pi) = Real.sin (1 / 4 * Real.pi) := by
      rw [one_div_mul_eq_div, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Pi.zero_apply, zero_add, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h2]
  · have h2 : ∀ᶠ q : M × (Fin N → ℂ) in 𝓝 (m, 0), ∀ k, ‖s • q.2 k‖ ≤ ρ :=
      eventually_all.2 fun k => by
        have h3 : Continuous fun q : M × (Fin N → ℂ) => ‖s • q.2 k‖ := by fun_prop
        exact h3.continuousAt.eventually (Iic_mem_nhds (by simpa using hρ))
    filter_upwards [h2] with q hq
    refine (h1 (ι q.1) (s • q.2) hq).trans (and_congr_right fun _ => forall_congr' fun k => ?_)
    rw [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    exact mul_right_inj' hs.ne'
  · have h2 := h.grading_zero _ hK
    simp only [degree, comp_apply, hp, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right] at hdeg ⊢
    rw [fract_mul_pi_div (by norm_num), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Int.cast_add, Int.cast_natCast, ← hdeg, h2]
    ring

/-- **The degrees over the vertices.** -/
theorem IsResolution.hasDegrees_vertex [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [FiniteDimensional ℂ E]
    (hι : IsKahlerEmbedding (d := d) ι) (h : IsResolution (range ι) η K a L b V θ r)
    {deg : (Fin N → Bool) → M → ℤ}
    (hd : ∀ S, HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' L S) (g ∘ ι) (b S ∘ ι) (deg S))
    {g' : M × (Fin N → ℂ) → ℝ}
    (hg : ∀ S m, ι m ∈ L S → g' (m, vertex S) = θ (planesEmbedding (2 * r) N ι (m, corner 2 S)))
    {deg' : M × (Fin N → ℂ) → ℤ} (hdeg : ∀ S m, deg' (m, vertex S) = deg S m + N) :
    HasDegrees (d := d + N) ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V))
      (fun p => g (ι p.1) - N / 4) g' deg' := by
  intro p hp
  have hV := h.isResolved hι
  rw [hV.inter_shift] at hp
  obtain ⟨m, ζ⟩ := p
  obtain ⟨S, rfl : ζ = vertex S, hm⟩ := hp
  obtain ⟨B, φ, hB, hdeg₀⟩ := hd S m hm
  refine ⟨_, _, isEndBasis_antidiagonal hB (A := {w | w - vertex S ∈ axes S})
    (ψ := fun k => (if S k then 3 / 4 else 1 / 4) * Real.pi)
    (χ := fun k => (if S k then 0 else 1 / 2) * Real.pi)
    (fun k => ne_mul_pi (by split_ifs <;> norm_num)) (fun k => ?_) (fun k => ?_) (fun v k => ?_) ?_,
      ?_⟩
  · split_ifs <;> ring
  · rw [vertex_apply, corner]
    split_ifs <;> simp <;> norm_num
  · simp only [Pi.sub_apply, add_sub_cancel_left, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    split_ifs
    · simp
    · rw [one_div_mul_eq_div, Real.cos_pi_div_two, mul_zero]
  · have h2 : ∀ᶠ q : M × (Fin N → ℂ) in 𝓝 (m, vertex S), ∀ k, ‖q.2 k - vertex S k‖ ≤ 1 / 4 :=
      eventually_all.2 fun k => by
        have h3 : Continuous fun q : M × (Fin N → ℂ) => ‖q.2 k - vertex S k‖ := by fun_prop
        exact h3.continuousAt.eventually (Iic_mem_nhds (by simp))
    filter_upwards [h2] with q hq
    exact hV.mem_shift_iff hq
  · have h2 := h.grading_corner S _ hm.2
    have h3 : planesEmbedding (2 * r) N ι (m, corner 2 S) = planePoint (ι m) (corner (4 * r) S) :=
      congrArg (planePoint (ι m)) (funext fun k => by
        simp only [Pi.smul_apply, corner, Complex.real_smul]
        split_ifs <;> push_cast <;> ring)
    have h4 : (N : ℝ) = ∑ k : Fin N, ((if S k then 3 / 4 else 1 / 4 : ℝ) +
        (if S k then 0 else 1 / 2) + 1 / 4) := by
      have h5 : ∀ k, (if S k then 3 / 4 else 1 / 4 : ℝ) + (if S k then 0 else 1 / 2) + 1 / 4 = 1 :=
        fun k => by split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun k _ => h5 k]
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h4
    simp only [degree, comp_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hdeg₀ ⊢
    rw [Finset.sum_congr rfl fun k _ => fract_mul_pi_div (by split_ifs <;> norm_num), hdeg,
      Int.cast_add, Int.cast_natCast, ← hdeg₀, hg S m hm.2, h3, h.grading_corner_eq hm.2
        (by linarith [h.pos]), h2]
    linear_combination -h4

end SymplecticKhovanov

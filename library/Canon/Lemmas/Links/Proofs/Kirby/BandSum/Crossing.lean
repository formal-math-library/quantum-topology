import Canon.Lemmas.Links.Proofs.Kirby.BandSum

/-!
# Band sums that cross a side of their band

In `Canon.IsBandSum` the sum is only asked to lie in the plane of the band, so it may cross the
sides of the band. Two knots that have a band sum have such a sum too, and it is no band sum in the
sense of `Kirby.IsBandSum` along any band: the part of the first knot that it misses is not
connected.

## Main results

* `Published.Links.BandSum.exists_crossing`
-/

noncomputable section

open Set Filter Function Canon Kirby
open scoped Topology ContDiff Manifold Real

namespace Published.Links.BandSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Shear

variable (χ : ℝ → ℝ)

/-- The shear of space that moves the plane at height `y` by `χ y` to the left. -/
def shear (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 - χ (q 1), q 1, q 2]

variable {χ}

/-- A shear is injective. -/
theorem shear_injective : Injective (shear χ) := fun p q e ↦ by
  have h₀ := congrArg (fun v : E3 ↦ v 0) e
  have h₁ := congrArg (fun v : E3 ↦ v 1) e
  have h₂ := congrArg (fun v : E3 ↦ v 2) e
  simp [shear] at h₀ h₁ h₂
  rw [h₁] at h₀
  ext k
  fin_cases k
  exacts [by simpa using h₀, h₁, h₂]

/-- A smooth shear is smooth. -/
theorem contDiff_shear (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (shear χ) := by
  have hp (k : Fin 3) : ContDiff ℝ ∞ fun q : E3 ↦ q k := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine contDiff_euclidean.2 fun k ↦ ?_
  fin_cases k
  exacts [(hp 0).sub (hχ.comp (hp 1)), hp 1, hp 2]

/-- The differential of a shear is injective. -/
theorem injective_fderiv_shear (hχ : ContDiff ℝ ∞ χ) (q : E3) :
    Injective (fderiv ℝ (shear χ) q) := by
  -- the opposite shear undoes it
  have h : HasFDerivAt (shear (-χ) ∘ shear χ)
      ((fderiv ℝ (shear (-χ)) (shear χ q)).comp (fderiv ℝ (shear χ) q)) q :=
    ((contDiff_shear (χ := -χ) hχ.neg).differentiable (by simp) _).hasFDerivAt.comp q
      ((contDiff_shear hχ).differentiable (by simp) q).hasFDerivAt
  have hid : shear (-χ) ∘ shear χ = id := by
    funext p
    ext k
    fin_cases k <;> simp [shear]
  rw [hid] at h
  exact LeftInverse.injective (g := fderiv ℝ (shear (-χ)) (shear χ q))
    fun v ↦ DFunLike.congr_fun (h.unique (hasFDerivAt_id q)) v

end Shear

open Classical in
/-- The shear of the cube of a chart, and the identity outside the cube.  It is not continuous at the
faces of the cube where `χ` is not zero; the band sums below leave the cube where `χ` is zero. -/
def cubeShear (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (χ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if x ∈ φ '' bandCube then φ (shear χ (invFun φ x)) else x

section Push

variable {φ F : E3 → E3} {χ : ℝ → ℝ} {m : ℝ} {γ₁ γ₂ γ u₁ u₂ : ℝ → E3}

/-- The shear of the cube at a point of the cube. -/
theorem cubeShear_apply (hφ : IsBandChart φ) {q : E3} (hq : q ∈ bandCube) :
    cubeShear φ χ (φ q) = φ (shear χ q) := by
  rw [cubeShear, if_pos ⟨q, hq, rfl⟩, leftInverse_invFun hφ.injective]

/-- The shear of the cube at a point outside the cube. -/
theorem cubeShear_of_notMem {x : E3} (hx : x ∉ φ '' bandCube) : cubeShear φ χ x = x :=
  if_neg hx

/-- A point of the band sum in the cube stays in the cube. -/
theorem shear_mem_cube (hst : StaysBetween φ (range γ)) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {q : E3}
    (hq : q ∈ bandCube) (hqγ : φ q ∈ range γ) : shear χ q ∈ bandCube := fun k ↦ by
  have h₀ : |q 0| ≤ 1 := (hst q hq hqγ).elim le_of_lt fun h ↦ h.1.le
  obtain ⟨h₁, h₂⟩ := abs_le.1 h₀
  obtain ⟨h₃, h₄⟩ := hχ (q 1)
  fin_cases k
  · exact abs_le.2 ⟨by simp [shear]; linarith, by simp [shear]; linarith⟩
  · simpa [shear] using hq 1
  · simpa [shear] using hq 2

/-- Near a parameter the sheared sum is the sum itself or its image under the smooth shear. -/
theorem eventually_cubeShear (H : Canon.IsBandSum φ γ₁ u₁ γ₂ u₂ γ fun t ↦ F (γ t))
    (hst : StaysBetween φ (range γ)) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hm : -2 < m)
    (hχ₀ : ∀ z ∉ Icc m 0, χ z = 0) (t : ℝ) :
    (∀ᶠ s in 𝓝 t, cubeShear φ χ (γ s) = γ s) ∨
      ∀ᶠ s in 𝓝 t, ∃ q ∈ bandCube, q 2 = 0 ∧ shear χ q ∈ bandCube ∧ γ s = φ q ∧
        cubeShear φ χ (γ s) = φ (shear χ q) := by
  have hφ := H.chart
  have hγ := H.loop.smooth.continuous
  by_cases ht : γ t ∈ φ '' bandCube
  · obtain ⟨q, hq, e⟩ := ht
    have hinv : ContinuousAt (fun s ↦ invFun φ (γ s)) t :=
      ContinuousAt.comp (g := invFun φ) (e ▸ hφ.continuous_invFun q) hγ.continuousAt
    have hinvt : invFun φ (γ t) = q := by rw [← e, leftInverse_invFun hφ.injective]
    by_cases hm' : q 1 ∈ Icc m 0
    · -- the point is an inner point of the cube
      right
      have hqγ : φ q ∈ range γ := ⟨t, e.symm⟩
      have h₂ : q 2 = 0 := H.inside ⟨hqγ, hq⟩
      have h₁ : |q 1| < 2 := abs_lt.2 ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
      have h₀ : |q 0| < 1 := (hst q hq hqγ).resolve_right fun h ↦ h₁.ne h.2
      have hin : ∀ᶠ s in 𝓝 t, ∀ k, |invFun φ (γ s) k| < 2 := by
        refine eventually_all.2 fun k ↦ ?_
        have hk : ContinuousAt (fun s ↦ |invFun φ (γ s) k|) t :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp hinv).abs
        refine hk.eventually_lt continuousAt_const ?_
        simp only [hinvt]
        fin_cases k
        exacts [h₀.trans one_lt_two, h₁, by simp [h₂]]
      filter_upwards [hin, hγ.continuousAt.eventually
        (hφ.isOpen_range.mem_nhds (e ▸ mem_range_self q))] with s hs ⟨p, hp⟩
      rw [← hp, leftInverse_invFun hφ.injective] at hs
      have hpc : p ∈ bandCube := fun k ↦ (hs k).le
      have hpγ : φ p ∈ range γ := ⟨s, hp.symm⟩
      exact ⟨p, hpc, H.inside ⟨hpγ, hpc⟩, shear_mem_cube hst hχ hpc hpγ, hp.symm,
        hp ▸ cubeShear_apply hφ hpc⟩
    · left
      have hk : ContinuousAt (fun s ↦ invFun φ (γ s) 1) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp hinv
      have hout : ∀ᶠ s in 𝓝 t, invFun φ (γ s) 1 ∈ (Icc m 0)ᶜ :=
        hk.eventually (isClosed_Icc.isOpen_compl.mem_nhds (by
          change invFun φ (γ t) 1 ∉ Icc m 0
          rwa [hinvt]))
      filter_upwards [hout] with s hs
      by_cases h : γ s ∈ φ '' bandCube
      · obtain ⟨p, hp, hps⟩ := h
        rw [← hps, leftInverse_invFun hφ.injective] at hs
        rw [← hps, cubeShear_apply hφ hp]
        congr 1
        ext k
        fin_cases k <;> simp [shear, hχ₀ _ hs]
      · exact cubeShear_of_notMem h
  · left
    have hcl : IsClosed (φ '' bandCube) :=
      (isCompact_bandCube.image hφ.smooth.continuous).isClosed
    filter_upwards [hγ.continuousAt.eventually (hcl.isOpen_compl.mem_nhds ht)] with s hs
    exact cubeShear_of_notMem hs

/-- The shear of the cube is injective on a band sum. -/
theorem injOn_cubeShear (hφ : IsBandChart φ) (hst : StaysBetween φ (range γ))
    (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) : InjOn (cubeShear φ χ) (range γ) := by
  intro x hx y hy e
  have hmem {z : E3} (hz : z ∈ range γ) :
      z ∈ φ '' bandCube ↔ cubeShear φ χ z ∈ φ '' bandCube := by
    refine ⟨?_, fun h ↦ by_contra fun h' ↦ h' (cubeShear_of_notMem h' ▸ h)⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨_, shear_mem_cube hst hχ hq hz, (cubeShear_apply hφ hq).symm⟩
  by_cases h : x ∈ φ '' bandCube
  · obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨q, hq, rfl⟩ := (hmem hy).2 (e ▸ (hmem hx).1 ⟨p, hp, rfl⟩)
    rw [cubeShear_apply hφ hp, cubeShear_apply hφ hq] at e
    rw [shear_injective (hφ.injective e)]
  · have h' : y ∉ φ '' bandCube := fun h' ↦ h ((hmem hx).2 (e ▸ (hmem hy).1 h'))
    rwa [cubeShear_of_notMem h, cubeShear_of_notMem h'] at e

/-- **Shearing a band sum.** The image of a band sum under a shear of the cube is a band sum of the
same summands in the sense of `Canon.IsBandSum`. -/
theorem isBandSum_cubeShear
    (H : Canon.IsBandSum φ γ₁ (fun t ↦ F (γ₁ t)) γ₂ (fun t ↦ F (γ₂ t)) γ fun t ↦ F (γ t))
    (hF : ∀ q ∈ bandCube, F (φ q) = H.chart.vertical q) (hst : StaysBetween φ (range γ))
    (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hm : -2 < m)
    (hχ₀ : ∀ z ∉ Icc m 0, χ z = 0) :
    Canon.IsBandSum φ γ₁ (fun t ↦ F (γ₁ t)) γ₂ (fun t ↦ F (γ₂ t)) (fun t ↦ cubeShear φ χ (γ t))
      fun t ↦ F (cubeShear φ χ (γ t)) := by
  have hφ := H.chart
  have hloc := eventually_cubeShear H hst hχ hm hχ₀
  have hgood (t : ℝ) : ContDiffAt ℝ ∞ (fun t ↦ cubeShear φ χ (γ t)) t ∧
      deriv (fun t ↦ cubeShear φ χ (γ t)) t ≠ 0 := by
    rcases hloc t with h | h
    · exact ⟨H.loop.smooth.contDiffAt.congr_of_eventuallyEq h, by
        rw [EventuallyEq.deriv_eq h]; exact H.loop.deriv_ne_zero t⟩
    · obtain ⟨q, -, -, -, e, -⟩ := h.self_of_nhds
      have hp : ContDiffAt ℝ ∞ (fun s ↦ invFun φ (γ s)) t :=
        (e ▸ hφ.contDiffAt_invFun q).comp t H.loop.smooth.contDiffAt
      have hpd := (hp.differentiableAt (by simp)).hasDerivAt
      have hev : (fun s ↦ cubeShear φ χ (γ s)) =ᶠ[𝓝 t] fun s ↦ φ (shear χ (invFun φ (γ s))) := by
        filter_upwards [h] with s ⟨q', _, _, _, h₁, h₂⟩
        rw [h₂, h₁, leftInverse_invFun hφ.injective]
      refine ⟨((hφ.smooth.comp (contDiff_shear hχs)).contDiffAt.comp t hp).congr_of_eventuallyEq
        hev, fun h0 ↦ H.loop.deriv_ne_zero t ?_⟩
      have hd₁ := ((hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (((contDiff_shear hχs).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpd))
      have hd₂ := (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpd
      have h₃ : deriv (fun s ↦ invFun φ (γ s)) t = 0 := by
        have h₄ := hd₁.deriv.symm.trans (hev.deriv_eq.symm.trans h0)
        exact injective_fderiv_shear hχs _
          ((hφ.deriv_injective _ (h₄.trans (map_zero _).symm)).trans (map_zero _).symm)
      rw [h₃, map_zero] at hd₂
      refine (hd₂.congr_of_eventuallyEq ?_).deriv
      filter_upwards [h] with s ⟨q', _, _, _, h₁, _⟩
      simp [h₁, leftInverse_invFun hφ.injective q']
  have hs : ContDiff ℝ ∞ fun t ↦ cubeShear φ χ (γ t) :=
    contDiff_iff_contDiffAt.2 fun t ↦ (hgood t).1
  have hframe (t : ℝ) : ContDiffAt ℝ ∞ (fun t ↦ F (cubeShear φ χ (γ t))) t ∧
      ∀ r : ℝ, F (cubeShear φ χ (γ t)) ≠ r • deriv (fun t ↦ cubeShear φ χ (γ t)) t := by
    rcases hloc t with h | h
    · refine ⟨H.loop.isFraming.smooth.contDiffAt.congr_of_eventuallyEq
        (h.mono fun s hs ↦ congrArg F hs), ?_⟩
      rw [h.self_of_nhds, EventuallyEq.deriv_eq h]
      exact H.loop.isFraming.ne_smul_deriv t
    · refine framing_of_flat hφ hs (h.mono fun s ⟨q, _, h₁, h₂, _, h₃⟩ ↦
        ⟨shear χ q, by simpa [shear] using h₁, h₃, ?_⟩)
      rw [h₃, hF _ h₂]
  have hrange {x : E3} (hx : x ∈ range fun t ↦ cubeShear φ χ (γ t)) :
      x ∉ φ '' bandCube ∧ x ∈ range γ ∨ ∃ q ∈ bandCube, φ q ∈ range γ ∧ x = φ (shear χ q) := by
    obtain ⟨t, rfl⟩ := hx
    by_cases h : γ t ∈ φ '' bandCube
    · obtain ⟨q, hq, e⟩ := h
      exact .inr ⟨q, hq, ⟨t, e.symm⟩, by simp only [← e, cubeShear_apply hφ hq]⟩
    · simp only [cubeShear_of_notMem h]
      exact .inl ⟨h, t, rfl⟩
  refine ⟨hφ, H.loop₁, H.loop₂, ⟨⟨hs.continuous, fun t ↦ ?_, fun s t e ↦ ?_⟩, hs,
    fun t ↦ (hgood t).2, contDiff_iff_contDiffAt.2 fun t ↦ (hframe t).1, fun t ↦ ?_,
    fun t ↦ (hframe t).2⟩, H.side₁, H.side₂, H.disjoint, ?_, ?_, H.vertical₁, H.vertical₂, ?_,
    fun t s _ e ↦ congrArg F e, fun t s _ e ↦ congrArg F e⟩
  · simp only [H.loop.simple.periodic t]
  · exact H.loop.simple.eq_imp s t
      (injOn_cubeShear hφ hst hχ (mem_range_self s) (mem_range_self t) e)
  · simp only [H.loop.simple.periodic t]
  · rintro q ⟨hq, hqc⟩
    rcases hrange hq with ⟨h, -⟩ | ⟨p, hp, hpγ, e⟩
    · exact absurd ⟨q, hqc, rfl⟩ h
    · rw [hφ.injective e]
      simpa [shear] using H.inside ⟨hpγ, hp⟩
  · rw [← H.outside]
    ext x
    refine and_congr_left fun hx ↦ ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
    · rcases hrange h with h | ⟨p, hp, hpγ, rfl⟩
      · exact h.2
      · exact absurd ⟨_, shear_mem_cube hst hχ hp hpγ, rfl⟩ hx
    · simp only [ht, cubeShear_of_notMem hx]
  · rintro t q hq e
    rw [← e, hF q hq.1]

end Push

/-- A shear of the cube pushes the beginning of an arc of the band sum across the side of the band
where it starts. -/
theorem exists_shear_crossing {γ β C : ℝ → E3} {b : ℝ × ℝ → E3} {S : Set E3}
    (B : BandSides γ β C b S) (hB : BandCurves γ β C b) (hst : StaysBetween B.ψ (range C)) :
    ∃ (m : ℝ) (χ : ℝ → ℝ) (y : ℝ), ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ -2 < m ∧
      (∀ z ∉ Ioo m 0, χ z = 0) ∧ y ∈ Ioo m 0 ∧
      B.ψ !₂[-1, y, 0] ∈ range fun t ↦ cubeShear B.ψ χ (C t) := by
  have hψ := B.chart
  have hδ := B.δ_pos
  set c : ℝ → E3 := fun t ↦ C (B.g.toFun t)
  have hc : IsEmbeddedLoop c := hB.sum.reparam _
  set p : ℝ → E3 := fun t ↦ invFun B.ψ (c t)
  -- before the corner the sum runs up the side
  have hbefore (t : ℝ) (ht : t ∈ Icc (13 / 30 - B.δ / 2) (13 / 30)) :
      c t = B.ψ !₂[-1, 30 * t - 15, 0] := by
    have h₁ := B.δ_le
    have h₂ : c t = γ (B.ga.toFun (15 / 8 * t - 13 / 16 + 1)) := by
      rw [show 15 / 8 * t - 13 / 16 + 1 = 15 / 8 * t + 3 / 16 by ring]
      exact B.sum_left t ⟨by linarith [ht.1], ht.2⟩
    rw [h₂, B.ga.map_add_one, hB.left.periodic, B.side_a _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring_nf
  -- the window after the corner lies in the square
  have hmid (t : ℝ) (ht : t ∈ Icc (13 / 30 : ℝ) (16 / 30)) :
      p t ∈ bandCube ∧ p t 2 = 0 ∧ c t = B.ψ (p t) := by
    obtain ⟨x, y, hx, hy, e⟩ := B.sum_middle t (.inl ht)
    have hp : p t = !₂[x, y, 0] := by
      simp only [p, c, e, leftInverse_invFun hψ.injective _]
    rw [hp]
    refine ⟨fun k ↦ ?_, by simp, e⟩
    fin_cases k
    exacts [hx.trans one_le_two, hy, by simp]
  have hp₀ : p (13 / 30) = !₂[-1, -2, 0] := by
    simp only [p, hbefore _ ⟨by linarith, le_rfl⟩, leftInverse_invFun hψ.injective _]
    norm_num
  have hpc (t : ℝ) (ht : t ∈ Icc (13 / 30 : ℝ) (16 / 30)) : ContDiffAt ℝ ∞ p t :=
    ((hmid t ht).2.2 ▸ hψ.contDiffAt_invFun (p t)).comp t hc.smooth.contDiffAt
  have hcoord (k : Fin 3) (t : ℝ) (ht : t ∈ Icc (13 / 30 : ℝ) (16 / 30)) :
      ContinuousAt (fun s ↦ p s k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp (hpc t ht).continuousAt
  have ht₀ : (13 / 30 : ℝ) ∈ Icc (13 / 30 : ℝ) (16 / 30) := ⟨le_rfl, by norm_num⟩
  -- after the corner the height keeps growing
  have hup : ∀ᶠ t in 𝓝[>] (13 / 30 : ℝ), -2 < p t 1 := by
    have hd : HasDerivAt (fun t ↦ p t 1) 30 (13 / 30) := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp _
        (hpc _ ht₀)).differentiableAt (by simp)
      have hl : HasDerivWithinAt (fun t ↦ p t 1) 30 (Icc (13 / 30 - B.δ / 2) (13 / 30)) (13 / 30) :=
        ((((hasDerivAt_id' _).const_mul 30).sub_const 15).congr_deriv
          (by norm_num)).hasDerivWithinAt.congr_of_mem (fun t ht ↦ by
            simp [p, hbefore t ht, leftInverse_invFun hψ.injective _]) ⟨by linarith, le_rfl⟩
      exact h.hasDerivAt.congr_deriv ((uniqueDiffOn_Icc (by linarith) _
        ⟨by linarith, le_rfl⟩).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hl)
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE _)).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 30)), self_mem_nhdsWithin] with t ht ht'
    simpa [hp₀] using (slope_pos_iff_of_le (le_of_lt ht')).1 ht
  have hnear : ∀ᶠ t in 𝓝[>] (13 / 30 : ℝ), t ≤ 16 / 30 ∧ p t 0 < 0 ∧ p t 1 < -1 :=
    nhdsWithin_le_nhds ((eventually_le_nhds (by norm_num)).and
      (((hcoord 0 _ ht₀).eventually_lt continuousAt_const (by simp [hp₀])).and
        ((hcoord 1 _ ht₀).eventually_lt continuousAt_const (by simp [hp₀]))))
  obtain ⟨t₁, ht₁, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hup.and hnear)
  have ht₁' : (13 / 30 : ℝ) < t₁ := ht₁
  obtain ⟨h₁, h₂, h₀, h₃⟩ := hI ⟨ht₁', le_rfl⟩
  obtain ⟨t₂, h₄, h₅, h₆⟩ : ∃ t, p t 1 < p t₁ 1 ∧ 13 / 30 < t ∧ t < t₁ :=
    ((((hcoord 1 _ ht₀).eventually_lt continuousAt_const (by simpa [hp₀] using h₁)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht₁')).exists
  have h₇ : -2 < p t₂ 1 := (hI ⟨h₅, h₆.le⟩).1
  -- a bump at the height of the later point that vanishes at the height of the earlier one
  let χ : ContDiffBump (p t₁ 1) :=
    ⟨(p t₁ 1 - p t₂ 1) / 2, p t₁ 1 - p t₂ 1, by linarith, by linarith⟩
  have hχ₀ (z : ℝ) (hz : z ∉ Ioo (p t₂ 1) 0) : χ z = 0 := by
    refine χ.zero_of_le_dist (le_of_not_gt fun h ↦ hz ?_)
    have h := abs_lt.1 (Real.dist_eq z _ ▸ h)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hside {t : ℝ} (ht : t ∈ Ioc (13 / 30) t₁) : |p t 0| < 1 := by
    obtain ⟨h, h', -, h''⟩ := hI ⟨ht.1, ht.2⟩
    obtain ⟨hq, -, e⟩ := hmid t ⟨ht.1.le, h'⟩
    exact (hst _ hq (e ▸ mem_range_self _)).resolve_right fun h₃ ↦
      (abs_lt.2 ⟨h, by linarith⟩ : |p t 1| < 2).ne h₃.2
  -- the shear moves one point of the arc across the side and leaves another one between the sides
  obtain ⟨t₃, ht₃, h₈⟩ : ∃ t ∈ Icc t₂ t₁, p t 0 - χ (p t 1) = -1 := by
    refine intermediate_value_Icc' h₆.le (fun t ht ↦ ?_) ⟨?_, ?_⟩
    · have ht' : t ∈ Icc (13 / 30 : ℝ) (16 / 30) := ⟨h₅.le.trans ht.1, ht.2.trans h₂⟩
      exact ((hcoord 0 t ht').sub
        (χ.continuous.continuousAt.comp (hcoord 1 t ht'))).continuousWithinAt
    · have h : χ (p t₁ 1) = 1 := χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le])
      simp only [h]
      linarith
    · simp only [hχ₀ (p t₂ 1) fun h ↦ h.1.false, sub_zero]
      exact (abs_lt.1 (hside ⟨h₅, h₆.le⟩)).1.le
  have ht₃' : t₃ ∈ Ioc (13 / 30) t₁ := ⟨h₅.trans_le ht₃.1, ht₃.2⟩
  obtain ⟨hq, hq', e⟩ := hmid t₃ ⟨ht₃'.1.le, ht₃'.2.trans h₂⟩
  refine ⟨p t₂ 1, χ, p t₃ 1, χ.contDiff, fun z ↦ ⟨χ.nonneg, χ.le_one⟩, h₇, hχ₀,
    by_contra fun h ↦ ?_, B.g.toFun t₃, ?_⟩
  · rw [hχ₀ _ h, sub_zero] at h₈
    exact absurd (hside ht₃') (by simp [h₈])
  · change cubeShear B.ψ χ (c t₃) = _
    rw [e, cubeShear_apply hψ hq, shear, h₈, hq']

/-- **A band sum misses one arc of a summand.** Let the knot `K₁` run through the cube of a chart
along a side of the band. A knot that contains `K₁` outside the cube and some point of the side, but
misses a point of the side on either hand of it, is no band sum with the summand `K₁`. -/
theorem not_isBandSum {φ : E3 → E3} (hφ : IsBandChart φ) {K₁ K₂ K : Knot.Link (𝓡 3) E3 1}
    (hside : φ ⁻¹' K₁.carrier ∩ bandCube = bandSide (-1))
    (hout : K₁.carrier \ φ '' bandCube ⊆ K.carrier) {y₁ y₂ y₃ : ℝ} (h₁ : |y₁| ≤ 2) (h₃ : |y₃| ≤ 2)
    (h₂ : y₂ ∈ Icc y₁ y₃) (hn₁ : φ !₂[-1, y₁, 0] ∉ K.carrier) (hn₃ : φ !₂[-1, y₃, 0] ∉ K.carrier)
    (hy : φ !₂[-1, y₂, 0] ∈ K.carrier) (b : ℝ × ℝ → E3) : ¬ Kirby.IsBandSum b K₁ K₂ K := by
  rintro ⟨⟨hb, -, -, hl, -⟩, -, -, hleft, -, hav⟩
  set A : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1}
  -- the missing part of the summand is an open edge of the band, and this is connected
  have hA : IsPreconnected (b '' A) := by
    have h : A = (fun y ↦ ((0 : ℝ), y)) '' Ioo 0 1 := by
      ext ⟨x, y⟩
      simp [A, eq_comm, and_comm]
    rw [h]
    exact (isPreconnected_Ioo.image _ (by fun_prop)).image _ hb.continuous.continuousOn
  have hK {x : E3} (hx : x ∈ b '' A) : x ∉ K.carrier := fun h ↦ by
    obtain ⟨p, hp, rfl⟩ := hx
    exact disjoint_left.1 hav h ⟨p, ⟨.inl hp.1, hp.2⟩, rfl⟩
  have hmem {y : ℝ} (hy : |y| ≤ 2) (hn : φ !₂[-1, y, 0] ∉ K.carrier) :
      φ !₂[-1, y, 0] ∈ b '' A := by
    have h : !₂[-1, y, 0] ∈ φ ⁻¹' K₁.carrier ∩ bandCube :=
      hside ▸ ⟨by simp, by simpa using hy, by simp⟩
    exact by_contra fun h' ↦ hn (hleft ⟨h.1, h'⟩)
  have hcube {x : E3} (hx : x ∈ b '' A) : ∃ q ∈ bandSide (-1), φ q = x := by
    have hx₁ : x ∈ K₁.carrier := by
      obtain ⟨p, hp, rfl⟩ := hx
      exact (hl p ⟨⟨hp.1.ge, hp.2.1.le⟩, hp.1.le.trans zero_le_one, hp.2.2.le⟩).2 hp.1
    obtain ⟨q, hq, rfl⟩ : x ∈ φ '' bandCube := by_contra fun h ↦ hK hx (hout ⟨hx₁, h⟩)
    exact ⟨q, hside ▸ ⟨hx₁, hq⟩, rfl⟩
  have hcont : ContinuousOn (fun x ↦ invFun φ x 1) (b '' A) := fun x hx ↦ by
    obtain ⟨q, -, rfl⟩ := hcube hx
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
      (hφ.continuous_invFun q)).continuousWithinAt
  obtain ⟨x, hx, e⟩ := hA.intermediate_value (hmem h₁ hn₁) (hmem h₃ hn₃) hcont
    (by simpa [leftInverse_invFun hφ.injective _] using h₂)
  obtain ⟨q, hq, rfl⟩ := hcube hx
  have hq' : q = !₂[-1, y₂, 0] := by
    simp only [leftInverse_invFun hφ.injective q] at e
    ext k
    fin_cases k
    exacts [hq.1, e, hq.2.2]
  exact hK hx (hq' ▸ hy)

/-- **A band sum that crosses a side of its band.** Two knots in space that have a band sum have a
band sum in the sense of `Canon.IsBandSum` that is no band sum of them in the sense of
`Kirby.IsBandSum`, along any band. -/
theorem exists_crossing {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : Kirby.IsBandSum b K₁ K₂ K) :
    ∃ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∃ φ u₁ u₂ u, Canon.IsBandSum φ (loop K₁) u₁ (loop K₂) u₂ (loop K') u) ∧
        ∀ b', ¬ Kirby.IsBandSum b' K₁ K₂ K' := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hB, hav⟩ := exists_bandCurves h
  obtain ⟨B⟩ := hB.exists_sides isClosed_empty fun _ _ ↦ notMem_empty _
  obtain ⟨F, hF, hFB⟩ := exists_field B hB
  have hst : StaysBetween B.ψ (range (loop K)) := fun q hq hqK ↦ lt_one_or_end B hB hav hq hqK
  obtain ⟨m, χ, y, hχs, hχ, hm, hχ₀, hy, hcross⟩ := exists_shear_crossing B hB hst
  have H := isBandSum_of_comp_sign hr₁ hr₂ (isBandSum_cubeShear hFB hF hst hχs hχ hm
    fun z hz ↦ hχ₀ z fun h ↦ hz ⟨h.1.le, h.2.le⟩)
  have hloop : IsEmbeddedLoop fun t ↦ cubeShear B.ψ χ (loop K t) :=
    ⟨H.loop.smooth, H.loop.simple.periodic, H.loop.deriv_ne_zero, H.loop.simple.eq_imp⟩
  set K' : Knot.Link (𝓡 3) E3 1 := Knot.Link.ofPeriodOne hloop.toLink (Equiv.refl _)
  have hK' : loop K' = fun t ↦ cubeShear B.ψ χ (loop K t) := by
    funext t
    change cubeShear B.ψ χ (loop K ((2 * π)⁻¹ * (2 * π * t))) = _
    rw [inv_mul_cancel_left₀ (by positivity)]
  refine ⟨K', ⟨B.ψ, _, _, _, hK' ▸ H⟩, fun b' ↦ ?_⟩
  -- the crossing sum misses the points of the side that the shear fixes
  have hmiss {z : ℝ} (hz : |z| < 2) (hz₀ : χ z = 0) : B.ψ !₂[-1, z, 0] ∉ K'.carrier := by
    rw [← range_loop, hK']
    rintro ⟨t, ht⟩
    have hc : !₂[-1, z, 0] ∈ bandCube := fun k ↦ by
      fin_cases k
      exacts [by simp, hz.le, by simp]
    by_cases ht' : loop K t ∈ B.ψ '' bandCube
    · obtain ⟨q, hq, e⟩ := ht'
      simp only [← e, cubeShear_apply B.chart hq] at ht
      have h := B.chart.injective ht
      have h₁ : q 1 = z := congrArg (fun v : E3 ↦ v 1) h
      have h₀ : q 0 - χ (q 1) = -1 := congrArg (fun v : E3 ↦ v 0) h
      rw [h₁, hz₀, sub_zero] at h₀
      rcases hst q hq ⟨t, e.symm⟩ with h' | h'
      · simp [h₀] at h'
      · exact hz.ne (h₁ ▸ h'.2)
    · simp only [cubeShear_of_notMem ht'] at ht
      exact ht' ⟨_, hc, ht.symm⟩
  have hm₀ : m < 0 := hy.1.trans hy.2
  refine not_isBandSum B.chart (y₁ := (m - 2) / 2) (y₂ := y) (y₃ := 0) (range_loop K₁ ▸ H.side₁)
    (fun x hx ↦ ?_) (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) ⟨by linarith [hy.1], hy.2.le⟩
    (hmiss (abs_lt.2 ⟨by linarith, by linarith⟩) (hχ₀ _ fun h ↦ by linarith [h.1]))
    (hmiss (by simp) (hχ₀ _ fun h ↦ h.2.false)) (range_loop K' ▸ hK' ▸ hcross) b'
  have h : x ∈ (range (loop K₁) ∪ range (loop K₂)) \ B.ψ '' bandCube :=
    ⟨.inl (range_loop K₁ ▸ hx.1), hx.2⟩
  rw [← H.outside, ← hK', range_loop] at h
  exact h.1

end Published.Links.BandSum

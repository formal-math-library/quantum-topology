/-
Every almost complex structure on a cobordism of links has an orthogonal part.
-/
import Canon.Lemmas.InstantonFloer.CollarStructure
import Canon.Lemmas.InstantonFloer.CoverLift
import Canon.Lemmas.InstantonFloer.CurveSigns

/-!
# The orthogonal part of an almost complex structure on a cobordism

Let `j` be an almost complex structure on a cobordism of links, for which the surface is a complex
curve.  The orthogonal structure that belongs to `j` for the orbifold metric of the data is defined
off the surface.  It extends to an almost complex structure of the orbifold: it is Lipschitz on the
double covers branched along the surface, and it has limits on the tangent planes of the surface.

## Main results

* `AlmostComplexStructure.exists_isOrthogonalPart`
-/

open Matrix Filter Topology Metric
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace SingularInstanton

namespace AlmostComplexStructure

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S U : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {j : AlmostComplexStructure S J₁ J₀}
  {t : ℝ} {x : ℍ[ℝ]} {ζ : ℝ → ℍ[ℝ] → ℂ} {p : ℝ × ℍ[ℝ]}

/-- On the two ends the time is tangent to the surface. -/
theorem surfaceDeriv_time (j : AlmostComplexStructure S J₁ J₀) (hζ : IsSurfaceFunctionOn S U ζ)
    (hp : p ∈ S ∩ U) (ht : p.1 < 0 ∨ 1 < p.1) : surfaceDeriv ζ p (Pi.single 0 1) = 0 := by
  have hn := j.isAlmostComplex.isSurface.1 p hp.1
  have h1 : ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ S := by
    rcases ht with ht | ht
    · filter_upwards [eventually_lt_nhds ht] with s hs
      exact (Set.ext_iff.1 ((j.surface_ends.1 p.1 ht.le).trans (j.surface_ends.1 s hs.le).symm)
        p.2).1 hp.1
    · filter_upwards [eventually_gt_nhds ht] with s hs
      exact (Set.ext_iff.1 ((j.surface_ends.2 p.1 ht.le).trans (j.surface_ends.2 s hs.le).symm)
        p.2).1 hp.1
  have h2 : (fun s => ζ s p.2) =ᶠ[𝓝 p.1] fun _ => 0 := by
    have h3 : ContinuousAt (fun s => (s, p.2)) p.1 := by fun_prop
    filter_upwards [h1, h3.preimage_mem_nhds (hζ.1.mem_nhds hp.2)] with s hs hs'
    exact (hζ.2.2.1 s p.2 hn hs').2 hs
  simp [surfaceDeriv, h2.deriv_eq]

/-- The structure, brought to the vector fields, preserves the tangent planes of the surface. -/
theorem surfaceDeriv_collar (j : AlmostComplexStructure S J₁ J₀) (hζ : IsSurfaceFunctionOn S U ζ)
    (hp : p ∈ S ∩ U) {e : Fin 4 → ℝ} (he : surfaceDeriv ζ p e = 0) :
    surfaceDeriv ζ p (j.collar p.1 p.2 *ᵥ e) = 0 := by
  have hT (e : Fin 4 → ℝ) (he : surfaceDeriv ζ p e = 0) :
      surfaceDeriv ζ p (j.toFun p.1 p.2 *ᵥ e) = 0 := j.isAlmostComplex.tangent U ζ hζ p hp e he
  obtain ⟨b, v, -, -, h, h1⟩ := j.exists_collar_eq p.1 (j.isAlmostComplex.isSurface.1 p hp.1)
  rw [h, add_mulVec, smul_mulVec, smul_mulVec, surfaceDeriv_add_right, surfaceDeriv_smul_right,
    hT e he, smul_zero, zero_add, surfaceDeriv_smul_right]
  by_cases hb : b = 0
  · rw [hb, zero_smul]
  · obtain ⟨ht, r, hr, hv⟩ := h1 hb
    have h2 := surfaceDeriv_time j hζ hp ht
    rw [timeTo, vecMulVec_mulVec, op_smul_eq_smul, surfaceDeriv_smul_right,
      surfaceDeriv_vecCons h2 (hT _ h2) hr.ne' hv, smul_zero, smul_zero]

/-- **The orthogonal structure near a point of the surface** has a locally Lipschitz lift to a
double cover, and limits on the tangent planes of the surface. -/
theorem exists_lift_orthogonal (c : CobordismData S a₁ a₀) (j : AlmostComplexStructure S J₁ J₀)
    (hp : p ∈ S) :
    ∃ (O : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ)
      (L : ℝ × ℍ[ℝ] × ℂ → ((ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ))),
      p ∈ O ∧ IsSurfaceFunctionOn S O ζ ∧ LocallyLipschitzOn (doubleCover O ζ) L ∧
      (∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover O ζ → w ≠ 0 →
        ∀ (e : Fin 4 → ℝ) (z : ℂ), 2 * w * z = surfaceDeriv ζ (t, x) e →
          ∃ z' : ℂ, 2 * w * z' = surfaceDeriv ζ (t, x) (j.orthogonal c.metric t x *ᵥ e) ∧
            L (t, x, w) (liftVector x e z) =
              liftVector x (j.orthogonal c.metric t x *ᵥ e) z') ∧
      ∀ p ∈ S ∩ O, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A * A = -1 ∧
        ∀ e, surfaceDeriv ζ p e = 0 → surfaceDeriv ζ p (A *ᵥ e) = 0 ∧
          Tendsto (fun p => j.orthogonal c.metric p.1 p.2 *ᵥ e) (𝓝[{p | ‖p.2‖ = 1 ∧ p ∉ S}] p)
            (𝓝 (A *ᵥ e)) ∧
          ∀ z, ∃ z', L (p.1, p.2, 0) (liftVector p.2 e z) = liftVector p.2 (A *ᵥ e) z' := by
  have hn := j.isAlmostComplex.isSurface.1
  obtain ⟨U, ζ, Q, hU, hζ, hQ, hQ1, hQ2, hQ3⟩ := c.isOrbifoldMetricAlong.2 p.1 p.2 (hn p hp)
  obtain ⟨b, v, hb, hb1, h, h1⟩ := j.exists_collar_eq p.1 (hn p hp)
  obtain ⟨s₀, s₁, σ, hs, hσ, h2⟩ := exists_surfaceCoframe_sign hζ ⟨hp, hU⟩
    (j.isAlmostComplex.mul_self p.1 p.2 (hn p hp)) (j.isAlmostComplex.isPositive p.1 p.2 (hn p hp))
    (j.isAlmostComplex.tangent U ζ hζ p ⟨hp, hU⟩) (sub_nonneg.2 hb1) hb (by simp) (v := v)
    fun hb => ⟨surfaceDeriv_time j hζ ⟨hp, hU⟩ (h1 hb).1, (h1 hb).2⟩
  obtain ⟨h3, h4, h5⟩ := h2 _ rfl
  rw [← h] at h3 h4 h5
  obtain ⟨O, L, hO, hζO, hL, hL1, hL2⟩ := exists_lift_of_coverField hζ ⟨hp, hU⟩ (hn p hp) hs
    (fun t x hx hS => orthogonal_mul_self c j hx hS)
    (isBigO_sub_coverField ⟨hQ, hQ1, fun {t x w} e hx hw => hQ2 t x w hx hw e,
      fun {t x w e z} hx h h' => hQ3 t x w hx e z h h'⟩
      (fun t x hx hS => c.isOrbifoldMetricAlong.posDef hx hS) hζ ⟨hp, hU⟩ (hn p hp)
      j.contDiffOn_collar (fun p hp _ e he => surfaceDeriv_collar j hζ hp he) hs hσ rfl h3 h4 h5)
  exact ⟨O, ζ, L, hO, hζO, hL, hL1, fun p hp => hL2 p hp (hn p hp.1)⟩

/-- **Every almost complex structure on a cobordism** has an orthogonal part: the orthogonal
structure that belongs to it extends to an almost complex structure of the orbifold. -/
theorem exists_isOrthogonalPart (j : AlmostComplexStructure S J₁ J₀) (c : CobordismData S a₁ a₀) :
    ∃ J, j.IsOrthogonalPart c J := by
  have hn := j.isAlmostComplex.isSurface.1
  -- the values at the points of the surface
  have h (p : S) : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A * A = -1 ∧ ∀ (U : Set (ℝ × ℍ[ℝ]))
      (ζ : ℝ → ℍ[ℝ] → ℂ), IsSurfaceFunctionOn S U ζ → p.1 ∈ U → ∀ e, surfaceDeriv ζ p e = 0 →
        Tendsto (fun p => j.orthogonal c.metric p.1 p.2 *ᵥ e) (𝓝[{p | ‖p.2‖ = 1 ∧ p ∉ S}] p.1)
          (𝓝 (A *ᵥ e)) := by
    obtain ⟨O, ζ, L, hO, hζ, -, -, h⟩ := exists_lift_orthogonal c j p.2
    obtain ⟨A, hA, h1⟩ := h p ⟨p.2, hO⟩
    exact ⟨A, hA, fun U ζ' hζ' hU e he =>
      (h1 e (hζ'.surfaceDeriv_eq_zero hζ (hn _ p.2) p.2 hU hO he)).2.1⟩
  choose A hA hA' using h
  classical
  let J : Gram4 := fun t x => if h : (t, x) ∈ S then A ⟨_, h⟩ else j.orthogonal c.metric t x
  have hJ {t : ℝ} {x : ℍ[ℝ]} (h : (t, x) ∉ S) : J t x = j.orthogonal c.metric t x := dif_neg h
  have hJ' {p : ℝ × ℍ[ℝ]} (h : p ∈ S) : J p.1 p.2 = A ⟨_, h⟩ := dif_pos h
  have hJs (μ ν : Fin 4) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν)
      {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ S} :=
    (contDiffOn_orthogonal_compl c j μ ν).congr fun p hp => by rw [hJ hp.2]
  have hiso {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) :
      (J t x)ᵀ * c.metric t x * J t x = c.metric t x := by
    rw [hJ hS]
    exact (isSelfDual_orthogonal c j hx hS).isometry (c.isOrbifoldMetricAlong.posDef hx hS)
      (orthogonal_mul_self c j hx hS)
  have hpos {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) : IsPositive (J t x) := by
    rw [hJ hS]
    exact fun w => (isSelfDual_orthogonal c j hx hS).det_planes_nonneg
      (c.isOrbifoldMetricAlong.posDef hx hS) (orthogonal_mul_self c j hx hS) _ w
  have hsq {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : J t x * J t x = -1 := by
    by_cases hS : (t, x) ∈ S
    · rw [hJ' (p := (t, x)) hS, hA]
    · rw [hJ hS, orthogonal_mul_self c j hx hS]
  have hend {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t, x) ∉ S) {g : Gram}
      (hG : c.metric t x = productGram (g x)) {v : Fin 3 → ℍ[ℝ] → ℝ}
      (hv : j.collar t x = timeTo (v · x)) (u : Pair) :
      (applyMatrix (fun y => -(J t y)ᵀ) u).1 x = (complexStructure g (unitField g v) u).1 x ∧
        ∀ k, (applyMatrix (fun y => -(J t y)ᵀ) u).2 k x =
          (complexStructure g (unitField g v) u).2 k x := by
    have h1 := c.isOrbifoldMetricAlong.posDef hx hS
    have h2 := selfDualEnd_collar_ne_zero c j hx hS
    rw [hG, hv] at h2
    obtain ⟨r, hr, h3⟩ := exists_orthogonalPart_timeTo (hG ▸ h1) h2
    refine applyMatrix_eq_complexStructure (v := v) (hG ▸ h1) (hsq hx) (hpos hx hS)
      (hG ▸ hiso hx hS) hr (fun k => ?_) u
    rw [hJ hS, ← h3, ← hG, ← hv]
    rfl
  refine ⟨J, ⟨hJs, fun t x => hsq, fun t x => hpos, fun t x hx => ?_⟩, fun t x => hiso,
    fun t ht x hx hK => ?_, fun t ht x hx hK => ?_, fun t x hx hS => (hJ hS).symm⟩
  · by_cases hS : (t, x) ∈ S
    · obtain ⟨O, ζ, L, hO, hζ, hL, h1, h2⟩ := exists_lift_orthogonal c j hS
      refine ⟨O, ζ, L, hO, hζ, hL, fun t x w hq e z hz => ?_⟩
      obtain rfl | hw := eq_or_ne w 0
      · have hp : (t, x) ∈ S := (hζ.2.2.1 t x hq.1 hq.2.1).1 (by simpa using hq.2.2.symm)
        have he : surfaceDeriv ζ (t, x) e = 0 := by simpa using hz.symm
        obtain ⟨B, -, hB⟩ := h2 (t, x) ⟨hp, hq.2.1⟩
        obtain ⟨h3, h4, h5⟩ := hB e he
        have := neBot_nhdsWithin_compl hζ ⟨hp, hq.2.1⟩ hq.1
        have h6 : J t x *ᵥ e = B *ᵥ e := by
          rw [hJ' (p := (t, x)) hp]
          exact tendsto_nhds_unique (hA' ⟨(t, x), hp⟩ O ζ hζ hq.2.1 e he) h4
        obtain ⟨z', hz'⟩ := h5 z
        exact ⟨z', by rw [h6, h3]; simp, by rw [h6, hz']⟩
      · have hp : (t, x) ∉ S := fun h => hw (by
          have := hq.2.2
          rw [(hζ.2.2.1 t x hq.1 hq.2.1).2 h] at this
          simpa using this)
        rw [hJ hp]
        exact h1 t x w hq hw e z hz
    · obtain ⟨U, hU, hSU, hζ⟩ := j.isAlmostComplex.isSurface.exists_isSurfaceFunctionOn_one hx hS
      obtain ⟨L, hL⟩ := exists_lift_of_surfaceDeriv hζ (J := J) (fun μ ν => (hJs μ ν).mono
        fun p hp => ⟨hp.1, fun h => hSU.subset ⟨h, hp.2⟩⟩) fun p hp => by simp [hSU] at hp
      exact ⟨U, _, L, hU, hζ, hL⟩
  · refine hend hx (fun h => ?_) (c.metric_ends.1 t (by linarith) x hx hK) ?_
    · obtain ⟨i, θ, e⟩ := (c.mem_iff_of_nonpos t (by linarith) x).1 h
      exact hK i θ e
    · rw [collar, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 0 - t),
        Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
      simp
  · refine hend hx (fun h => ?_) (c.metric_ends.2 t (by linarith) x hx hK) ?_
    · obtain ⟨i, θ, e⟩ := (c.mem_iff_of_one_le t (by linarith) x).1 h
      exact hK i θ e
    · rw [collar, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1),
        Real.smoothTransition.zero_of_nonpos (by linarith : 0 - t ≤ 0)]
      simp

end AlmostComplexStructure

end SingularInstanton

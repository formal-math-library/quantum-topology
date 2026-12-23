/-
A level-preserving diffeomorphism that makes a surface with edge a product near a transverse
level.
-/
import Canon.Lemmas.Knot.LevelField
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Analysis.FlowInvariance

/-!
# Flow box of a surface with edge at a transverse level

Let `F` be a subset of `ℝ³` that is a smooth surface with boundary curve `C` in a slab around
the plane `x = a`, and let the plane be transverse to `F` and to `C`.  This file straightens `F`
near the plane: a diffeomorphism `Φ` of `ℝ³` that preserves the coordinate `x`, fixes the plane
`x = a` and everything outside the slab, carries `F` and `C` onto sets which in a thinner slab
are the products of an interval with the sections `F ∩ {x = a}` and `C ∩ {x = a}`.

The proof flows along the tangent field `V = e₀ + W` of `Knot.exists_levelField`.  Its flow `Θ`
is smooth and complete (`SmoothFlow.exists_contDiff_flow_of_bounded`), shifts the levels by the
time, and preserves `F` and `C` inside the slab, because a closed set to which a Lipschitz field
is subtangent is invariant (`FlowInvariance.mem_of_subtangent`).  The straightening map is
`Φ p = Θ (-lam (p 0)) p + lam (p 0) • e₀`, where `lam x = x - a` near `a` and `lam = 0` far
from `a`.

## Main statements

* `Knot.flow_mem_of_slab`: invariance of a surface piece under the flow of a tangent field.
* `Knot.exists_diffeomorph_product_of_transverse`: the flow box, for sets with charts and
  velocities across the level.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Metric Filter

namespace Knot

/-- A curve whose velocity at its start has first coordinate of the sign of `σ` moves, for a short
time, in the direction of that sign along the first axis. -/
theorem eventually_pos_of_hasDerivWithinAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
    (hγ : HasDerivWithinAt γ w (Ici 0) 0) (hw : 0 < σ * w 0) :
    ∀ᶠ s in 𝓝[>] 0, 0 < σ * (γ s 0 - γ 0 0) := by
  have h1 : HasDerivWithinAt (fun s => γ s 0) (w 0) (Ici 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hγ
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h1
  have h3 := (h1.const_mul σ).eventually (lt_mem_nhds hw)
  filter_upwards [h3, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  rw [slope_def_field, sub_zero, ← mul_div_assoc] at hs
  exact (div_pos_iff_of_pos_right hs0').1 hs

/-- **Invariance of a surface piece under a tangent field that crosses the levels.**  Let `v` be
a Lipschitz vector field on `ℝ³` whose first coordinate is the constant sign `σ`, and let `G` be
a set, closed in the slab `|x - a| ≤ r`, at whose points in the slab the field is a velocity of
`G`.  Then a solution of the field that starts at a point of `G` in the slab stays in `G` until
it leaves the slab. -/
theorem mem_of_isVelocityIn_of_slab {G : Set (EuclideanSpace ℝ (Fin 3))} {a r σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K : ℝ≥0} (hK : LipschitzWith K v)
    (hv0 : ∀ q, v q 0 = σ)
    (hGc : IsClosed (G ∩ {q | |q 0 - a| ≤ r}))
    (hvel : ∀ q ∈ G, |q 0 - a| ≤ r → IsVelocityIn G q (v q))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ} (hxc : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t)) (Ici t) t)
    (h0 : x 0 ∈ G) (h0' : |x 0 0 - a| ≤ r) :
    ∀ t ∈ Icc 0 T, σ * (x t 0 - a) < r → x t ∈ G := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    (G ∩ {q | |q 0 - a| ≤ r}) ∪ {q | r ≤ σ * (q 0 - a)} with hS
  have hcoord : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hSc : IsClosed S :=
    hGc.union (isClosed_le continuous_const (continuous_const.mul (hcoord.sub continuous_const)))
  have htan : ∀ q ∈ S, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = q ∧ (∀ᶠ s in 𝓝[>] 0, γ s ∈ S) ∧
      HasDerivWithinAt γ (v q) (Ici 0) 0 := by
    rintro q (⟨hqG, hq⟩ | hq)
    · have hq' : |q 0 - a| ≤ r := hq
      obtain ⟨γ, hγ0, hγG, hγ⟩ := hvel q hqG hq'
      refine ⟨γ, hγ0, ?_, hγ⟩
      have hpos : 0 < σ * v q 0 := by rw [hv0, hσ2]; exact one_pos
      filter_upwards [eventually_pos_of_hasDerivWithinAt hγ hpos, self_mem_nhdsWithin]
        with s hs hs0
      rw [hγ0] at hs
      have hsG : γ s ∈ G := hγG s (le_of_lt hs0)
      by_cases hle : r ≤ σ * (γ s 0 - a)
      · exact Or.inr hle
      · refine Or.inl ⟨hsG, ?_⟩
        show |γ s 0 - a| ≤ r
        rw [abs_le] at hq' ⊢
        rcases hσ with h | h <;> rw [h] at hs hle <;> constructor <;> linarith
    · have hq' : r ≤ σ * (q 0 - a) := hq
      refine ⟨fun s => q + s • v q, by simp, ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        refine Or.inr ?_
        show r ≤ σ * ((q + s • v q) 0 - a)
        have : (q + s • v q) 0 = q 0 + s * σ := by simp [hv0]
        rw [this]
        nlinarith
      · have := ((hasDerivAt_id (0 : ℝ)).smul_const (v q)).const_add q
        simpa using this.hasDerivWithinAt
  intro t ht hlt
  rcases FlowInvariance.mem_of_subtangent hK hSc htan hxc hx (Or.inl ⟨h0, h0'⟩) t ht with h | h
  · exact h.1
  · exact absurd (show r ≤ σ * (x t 0 - a) from h) (not_le.2 hlt)

/-- The flow of a vector field whose first coordinate is `1` shifts the first coordinate by the
time. -/
theorem flow_apply_zero {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV0 : ∀ q, V q 0 = 1)
    (h0 : ∀ x, Θ 0 x = x) (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : Θ t q 0 = q 0 + t := by
  have hd : ∀ s, HasDerivAt (fun s => Θ s q 0 - s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Θ s q 0) (V (Θ s q) 0) s :=
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hΘ s q)
    have h2 := h1.sub (hasDerivAt_id s)
    rw [hV0, sub_self] at h2
    exact h2
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [h0, sub_zero] at hconst
  linarith

/-- **Invariance under the flow.**  Let `Θ` be the flow of a Lipschitz field `V` with first
coordinate `1`, and let `G` be a set, closed in the slab `|x - a| ≤ r`, at whose points in the
slab all multiples of `V` are velocities of `G`.  Then the flow carries a point of `G` in the
slab to a point of `G`, for every time, positive or negative, at which it has not left the open
slab. -/
theorem flow_mem_of_slab {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K : ℝ≥0} (hK : LipschitzWith K V)
    (hV0 : ∀ q, V q 0 = 1) (h0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t) {G : Set (EuclideanSpace ℝ (Fin 3))}
    {a r : ℝ}
    (hGc : IsClosed (G ∩ {q | |q 0 - a| ≤ r}))
    (hvel : ∀ q ∈ G, |q 0 - a| ≤ r → ∀ c : ℝ, IsVelocityIn G q (c • V q))
    {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ G) (hqa : |q 0 - a| ≤ r) {t : ℝ} (ht : |q 0 + t - a| < r) : Θ t q ∈ G := by
  rcases le_total 0 t with h | h
  · have hxc : ContinuousOn (fun s => Θ s q) (Icc 0 t) :=
      (continuous_iff_continuousAt.2 fun s => (hΘ s q).continuousAt).continuousOn
    refine mem_of_isVelocityIn_of_slab (σ := 1) (Or.inl rfl) hK hV0 hGc
      (fun p hp hpa => by simpa using hvel p hp hpa 1) hxc
      (fun s _ => (hΘ s q).hasDerivWithinAt) (by simpa [h0] using hq) (by simpa [h0] using hqa)
      t ⟨h, le_rfl⟩ ?_
    rw [one_mul, flow_apply_zero hV0 h0 hΘ]
    exact (abs_lt.1 ht).2
  · have hd : ∀ s, HasDerivAt (fun s => Θ (-s) q) (-V (Θ (-s) q)) s := by
      intro s
      have h1 : HasDerivAt (fun s => Θ (-s) q) ((-1 : ℝ) • V (Θ (-s) q)) s :=
        (hΘ (-s) q).scomp s (hasDerivAt_neg s)
      rwa [neg_one_smul] at h1
    have hxc : ContinuousOn (fun s => Θ (-s) q) (Icc 0 (-t)) :=
      (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn
    have hmem := mem_of_isVelocityIn_of_slab (σ := -1) (v := fun p => -V p) (Or.inr rfl) hK.neg
      (fun p => by simp [hV0]) hGc
      (fun p hp hpa => by simpa using hvel p hp hpa (-1)) hxc
      (fun s _ => (hd s).hasDerivWithinAt) (by simpa [h0] using hq) (by simpa [h0] using hqa)
      (-t) ⟨neg_nonneg.2 h, le_rfl⟩ ?_
    · simpa using hmem
    · simp only [neg_neg]
      rw [flow_apply_zero hV0 h0 hΘ]
      linarith [(abs_lt.1 ht).1]

/-- **The shear of a flow that shifts the levels.**  Let `Θ` be a smooth one-parameter group of
maps of `ℝ³` that shifts the first coordinate by the time, and let `lam` be a smooth function of
the first coordinate.  Then `p ↦ Θ (-lam (p 0)) p + lam (p 0) • e₀` is a diffeomorphism of `ℝ³`,
with inverse `p ↦ Θ (lam (p 0)) (p - lam (p 0) • e₀)`. -/
theorem exists_diffeomorph_of_levelFlow
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hlev : ∀ t x, Θ t x 0 = x 0 + t)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ p, Φ p = Θ (-lam (p 0)) p + lam (p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      ∀ p, Φ.symm p =
        Θ (lam (p 0)) (p - lam (p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  have hcoord : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hl : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => lam (p 0) := hlam.comp hcoord
  set Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => Θ (-lam (p 0)) p + lam (p 0) • e0 with hΦ
  set Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => Θ (lam (p 0)) (p - lam (p 0) • e0) with hΨ
  have hΦs : ContDiff ℝ ∞ Φ :=
    (hΘs.comp (hl.neg.prodMk contDiff_id)).add (hl.smul contDiff_const)
  have hΨs : ContDiff ℝ ∞ Ψ :=
    hΘs.comp (hl.prodMk (contDiff_id.sub (hl.smul contDiff_const)))
  have hΦ0 : ∀ p, Φ p 0 = p 0 := fun p => by
    simp only [hΦ, PiLp.add_apply, PiLp.smul_apply, hlev, he0]
    simp
  have hΨ0 : ∀ p, Ψ p 0 = p 0 := fun p => by
    simp only [hΨ, hlev, PiLp.sub_apply, PiLp.smul_apply, he0]
    simp
  have hleft : ∀ p, Ψ (Φ p) = p := fun p => by
    show Θ (lam (Φ p 0)) (Φ p - lam (Φ p 0) • e0) = p
    rw [hΦ0]
    show Θ (lam (p 0)) (Θ (-lam (p 0)) p + lam (p 0) • e0 - lam (p 0) • e0) = p
    rw [add_sub_cancel_right, ← hadd, add_neg_cancel, h0]
  have hright : ∀ p, Φ (Ψ p) = p := fun p => by
    show Θ (-lam (Ψ p 0)) (Ψ p) + lam (Ψ p 0) • e0 = p
    rw [hΨ0]
    show Θ (-lam (p 0)) (Θ (lam (p 0)) (p - lam (p 0) • e0)) + lam (p 0) • e0 = p
    rw [← hadd, neg_add_cancel, h0, sub_add_cancel]
  exact ⟨⟨⟨Φ, Ψ, hleft, hright⟩, contMDiff_iff_contDiff.2 hΦs, contMDiff_iff_contDiff.2 hΨs⟩,
    fun p => rfl, fun p => rfl⟩

/-- **Flow box at a transverse level.**  Let `F` be a subset of `ℝ³` which in the slab
`|x - a| < η` is a smooth surface with boundary curve `C`, compact in the closed slab, and let
the plane `x = a` be transverse to the surface and to the curve: at every point of the level
some velocity of `F` (off the curve), resp. of `C`, has non-zero first coordinate.  Then there
are `ε` with `0 < ε < η` and a diffeomorphism `Φ` of `ℝ³` that preserves the first coordinate,
fixes the plane `x = a` and everything outside the slab, and after which the surface and the
curve are products in the slab `|x - a| < ε`: a point `p` of that slab lies in `Φ '' F` exactly
when its projection `(a, p 1, p 2)` to the plane lies in `F`, and likewise for `C`. -/
theorem exists_diffeomorph_product_of_transverse {F C : Set (EuclideanSpace ℝ (Fin 3))} {a η : ℝ}
    (hη : 0 < η)
    (hFc : IsCompact (F ∩ {p | |p 0 - a| ≤ η})) (hCc : IsClosed C) (hCF : C ⊆ F)
    (h1 : ∀ p ∈ F \ C, |p 0 - a| < η → IsSurfaceAt F p)
    (h2 : ∀ p ∈ C, |p 0 - a| < η → IsSurfaceWithEdgeAt F C p)
    (hF : ∀ p ∈ F \ C, p 0 = a → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0)
    (hC : ∀ p ∈ C, p 0 = a → ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∃ ε > 0, ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      ε < η ∧ (∀ p, Φ p 0 = p 0) ∧
      (∀ p, p 0 = a → Φ p = p) ∧ (∀ p, η ≤ |p 0 - a| → Φ p = p) ∧
      Φ '' F ∩ {p | |p 0 - a| < ε} = {p | |p 0 - a| < ε ∧ !₂[a, p 1, p 2] ∈ F} ∧
      Φ '' C ∩ {p | |p 0 - a| < ε} = {p | |p 0 - a| < ε ∧ !₂[a, p 1, p 2] ∈ C} := by
  obtain ⟨ε, hε, hεη, W, hWs, hWc, hW0, hWF, hWC⟩ :=
    exists_levelField hη hFc hCF hCc h1 h2 hF hC
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  set V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => e0 + W q with hV
  have hVs : ContDiff ℝ ∞ V := contDiff_const.add hWs
  obtain ⟨K, B, hK, hB⟩ := SmoothFlow.exists_lipschitzWith_bound (hWs.of_le (by simp)) hWc
  have hVK : LipschitzWith K V := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [hV, dist_add_left] using hK.dist_le_mul x y
  have hVB : ∀ x, ‖V x‖ ≤ ((1 + B : ℝ≥0) : ℝ) := fun x => by
    have h1 : ‖e0‖ = 1 := by simp [he0]
    calc ‖V x‖ ≤ ‖e0‖ + ‖W x‖ := norm_add_le _ _
      _ ≤ 1 + B := by rw [h1]; exact add_le_add le_rfl (hB x)
      _ = ((1 + B : ℝ≥0) : ℝ) := by push_cast; ring
  have hV0 : ∀ q, V q 0 = 1 := fun q => by simp [hV, he0, hW0]
  obtain ⟨Θ, hΘs, h0, hΘ, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hVs hVK hVB
  have hlev := flow_apply_zero hV0 h0 hΘ
  -- the cut-off
  let χ : ContDiffBump (a : ℝ) := ⟨ε, 2 * ε, hε, by linarith⟩
  set lam : ℝ → ℝ := fun x => χ x * (x - a) with hlam
  have hlams : ContDiff ℝ ∞ lam := χ.contDiff.mul (contDiff_id.sub contDiff_const)
  have hlam1 : ∀ x, |x - a| ≤ ε → lam x = x - a := fun x hx => by
    have : χ x = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq]; exact hx)
    simp [hlam, this]
  have hlam0 : ∀ x, 2 * ε ≤ |x - a| → lam x = 0 := fun x hx => by
    have : χ x = 0 := χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hx)
    simp [hlam, this]
  obtain ⟨Φ, hΦ, hΦsymm⟩ := exists_diffeomorph_of_levelFlow hΘs h0 hadd hlev hlams
  have hΦlev : ∀ p, Φ p 0 = p 0 := fun p => by
    rw [hΦ]
    simp [hlev]
  have hcoord : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - a| :=
    (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.sub continuous_const))
  have hFcl : IsClosed (F ∩ {q | |q 0 - a| ≤ 2 * ε}) := by
    have h : F ∩ {q | |q 0 - a| ≤ 2 * ε} =
        (F ∩ {p | |p 0 - a| ≤ η}) ∩ {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ 2 * ε} := by
      ext p
      constructor
      · rintro ⟨hpF, hp⟩
        have hp' : |p 0 - a| ≤ 2 * ε := hp
        exact ⟨⟨hpF, by show |p 0 - a| ≤ η; linarith⟩, hp⟩
      · rintro ⟨⟨hpF, -⟩, hp⟩
        exact ⟨hpF, hp⟩
    rw [h]
    exact (hFc.inter_right (isClosed_le hcoord continuous_const)).isClosed
  have hCcl : IsClosed (C ∩ {q | |q 0 - a| ≤ 2 * ε}) :=
    hCc.inter (isClosed_le hcoord continuous_const)
  have hprod : ∀ G : Set (EuclideanSpace ℝ (Fin 3)), IsClosed (G ∩ {q | |q 0 - a| ≤ 2 * ε}) →
      (∀ q ∈ G, |q 0 - a| ≤ 2 * ε → ∀ c : ℝ, IsVelocityIn G q (c • V q)) →
      Φ '' G ∩ {p | |p 0 - a| < ε} = {p | |p 0 - a| < ε ∧ !₂[a, p 1, p 2] ∈ G} := by
    intro G hGc hGv
    have hflow : ∀ q ∈ G, |q 0 - a| ≤ 2 * ε → ∀ t, |q 0 + t - a| < 2 * ε → Θ t q ∈ G :=
      fun q hq hqa t ht => flow_mem_of_slab hVK hV0 h0 hΘ hGc hGv hq hqa ht
    ext p
    constructor
    · rintro ⟨⟨q, hqG, rfl⟩, hp⟩
      have hp' : |Φ q 0 - a| < ε := hp
      rw [hΦlev] at hp'
      refine ⟨hp, ?_⟩
      have hkey : !₂[a, Φ q 1, Φ q 2] = Θ (-(q 0 - a)) q := by
        rw [hΦ, hlam1 _ hp'.le]
        ext i
        fin_cases i
        · simp [hlev]
        · simp
        · simp
      show !₂[a, Φ q 1, Φ q 2] ∈ G
      rw [hkey]
      refine hflow q hqG (by linarith) _ ?_
      rw [show q 0 + -(q 0 - a) - a = 0 by ring, abs_zero]
      linarith
    · rintro ⟨hp, hpG⟩
      have hp' : |p 0 - a| < ε := hp
      refine ⟨⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩, hp⟩
      rw [hΦsymm, hlam1 _ hp'.le]
      have hkey : p - (p 0 - a) • e0 = !₂[a, p 1, p 2] := by
        ext i
        fin_cases i <;> simp [he0]
      rw [hkey]
      have h00 : (!₂[a, p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0 = a := by simp
      refine hflow _ hpG ?_ _ ?_
      · rw [h00, sub_self, abs_zero]
        positivity
      · rw [h00, show a + (p 0 - a) - a = p 0 - a by ring]
        linarith
  refine ⟨ε, hε, Φ, by linarith, hΦlev, ?_, ?_, hprod F hFcl hWF, hprod C hCcl hWC⟩
  · intro p hp
    rw [hΦ, hlam1 _ (by rw [hp, sub_self, abs_zero]; exact hε.le), hp, sub_self, neg_zero, h0,
      zero_smul, add_zero]
  · intro p hp
    rw [hΦ, hlam0 _ (by linarith), neg_zero, h0, zero_smul, add_zero]

end Knot

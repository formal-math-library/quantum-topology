/-
Flat stretches of a drawn link and the chart of the sphere over them.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.GenericRecord
import Canon.Lemmas.Lasagna.Twist.Saddle.Basic
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The chart over a flat stretch of a diagram

Near a point of the plane where a diagram has no crossing the diagram is a line in coordinates
given by the curve and a constant normal vector.  Vertical shifts of the link over one such
stretch on each component make it horizontal there, keep the diagram and are the end of an isotopy
of the sphere which carries the vertical mirrors into each other, point by point.  In the chart
`flatChart P h` the mirror is then the real axis of the slice, and a closed curve of the slice off
this axis is added to the drawn link without new crossings.

## Main definitions and results

* `Lasagna.Saddle.flatChart P h`: the chart at height `h` over the coordinates `P` of the plane.
* `Lasagna.Saddle.exists_flat_stretch`: coordinates over a flat stretch.
* `Lasagna.Saddle.exists_flat_strands`: a drawn link moved to have flat stretches.
* `Lasagna.Saddle.exists_union_curve`: the drawn link with a curve of the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.Saddle

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The chart of the sphere over the coordinates `P` of the plane whose level `0` is the plane at
height `h`, mirrored. -/
def flatChart (P : ℂ → ℝ × ℝ) (h : ℝ) : Slice → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  fun p => Knot.stereoInv (Knot.mirrorMap !₂[(P p.1).1, (P p.1).2, h - p.2])

/-- A point of the plane and a height as a point of space. -/
private def spaceL : (ℝ × ℝ) × ℝ →L[ℝ] E3 :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The projection of space to the plane. -/
private def planeL : E3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

private theorem planeL_apply (x : E3) : planeL x = (x 0, x 1) := rfl

private theorem spaceL_apply (q : (ℝ × ℝ) × ℝ) : spaceL q = !₂[q.1.1, q.1.2, q.2] := by
  ext i
  fin_cases i <;> simp [spaceL]

private theorem planeL_spaceL (q : (ℝ × ℝ) × ℝ) : planeL (spaceL q) = q.1 := by
  simp [planeL_apply, spaceL_apply]

private theorem spaceL_two (q : (ℝ × ℝ) × ℝ) : spaceL q 2 = q.2 := by simp [spaceL_apply]

private theorem spaceL_eta (x : E3) : spaceL (planeL x, x 2) = x := by
  ext i
  fin_cases i <;> simp [planeL_apply, spaceL_apply]

private theorem spaceL_injective : Injective spaceL := fun q r e =>
  Prod.ext (by simpa [planeL_spaceL] using congrArg planeL e)
    (by simpa [spaceL_two] using congrArg (fun x : E3 => x 2) e)

private theorem mirrorMap_spaceL (a : ℝ × ℝ) (z : ℝ) :
    Knot.mirrorMap (spaceL (a, z)) = spaceL (a, -z) := by
  ext i
  fin_cases i <;> simp [Knot.mirrorMap_apply, spaceL_apply]

private theorem spaceL_up : spaceL (((0 : ℝ × ℝ), (1 : ℝ))) = EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [spaceL_apply]

/-- Two points of space lie over each other if their coordinates in the plane agree. -/
private theorem vertProj_eq_iff {x y : E3} :
    Diagram.vertProj x = Diagram.vertProj y ↔ planeL x = planeL y := by
  simp only [planeL_apply, Prod.mk.injEq, Diagram.vertProj]
  constructor
  · exact fun e => ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e⟩
  · rintro ⟨e0, e1⟩
    rw [e0, e1]

private theorem vertProj_eq_zero_iff {x : E3} : Diagram.vertProj x = 0 ↔ planeL x = 0 := by
  rw [show (0 : EuclideanSpace ℝ (Fin 2)) = Diagram.vertProj 0 from
    (map_zero Diagram.vertProjL).symm, vertProj_eq_iff, map_zero]

/-- The point of the chart. -/
private def flatPoint (P : ℂ → ℝ × ℝ) (h : ℝ) (p : Slice) : E3 := spaceL (P p.1, p.2 - h)

private theorem flatChart_eq (P : ℂ → ℝ × ℝ) (h : ℝ) :
    flatChart P h = Knot.stereoInv ∘ flatPoint P h := by
  funext p
  refine congrArg Knot.stereoInv ?_
  rw [flatPoint, ← neg_sub h p.2, ← mirrorMap_spaceL, spaceL_apply]

section Chart

variable {P : ℂ → ℝ × ℝ} {h : ℝ} {U : Set ℂ}

private theorem contDiffOn_flatPoint (hP : ContDiffOn ℝ ∞ P U) :
    ContDiffOn ℝ ∞ (flatPoint P h) {p : Slice | p.1 ∈ U} :=
  spaceL.contDiff.comp_contDiffOn
    ((hP.comp contDiff_fst.contDiffOn fun _ hp => hp).prodMk
      (contDiff_snd.sub contDiff_const).contDiffOn)

private theorem hasFDerivAt_flatPoint {p : Slice} (hd : DifferentiableAt ℝ P p.1) :
    HasFDerivAt (flatPoint P h) (spaceL.comp
      ((fderiv ℝ P p.1).prodMap (ContinuousLinearMap.id ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun q : Slice => (P q.1, q.2 - h))
      ((fderiv ℝ P p.1).prodMap (ContinuousLinearMap.id ℝ ℝ)) p := by
    have := (hd.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const h)
    exact this
  exact spaceL.hasFDerivAt.comp p h1

/-- The chart is smooth. -/
theorem contMDiffOn_flatChart (hP : ContDiffOn ℝ ∞ P U) :
    ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ (flatChart P h) {p | p.1 ∈ U} := by
  rw [flatChart_eq]
  exact Knot.contMDiff_stereoInv.comp_contMDiffOn (contDiffOn_flatPoint hP).contMDiffOn

/-- The chart is injective. -/
theorem injOn_flatChart (hinj : InjOn P U) : InjOn (flatChart P h) {p | p.1 ∈ U} := by
  rw [flatChart_eq]
  intro p hp q hq e
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ spaceL_injective (Knot.stereoInv_injective e)
  exact Prod.ext (hinj hp hq e1) (by linarith)

/-- The differential of the chart. -/
private theorem tangentMap_flatChart {p : Slice} (hd : DifferentiableAt ℝ P p.1) (v : Slice) :
    tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
        (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      spaceVec (flatPoint P h p) (spaceL (fderiv ℝ P p.1 v.1, v.2)) := by
  have hp := hasFDerivAt_flatPoint (h := h) hd
  rw [flatChart_eq, tangentMap_comp_at _ (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    hp.differentiableAt.mdifferentiableAt, spaceVec]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, Slice) (𝓡 3) (flatPoint P h) p v = _
  rw [mfderiv_eq_fderiv, hp.fderiv]
  rfl

/-- The chart is an immersion. -/
theorem mfderiv_flatChart_injective (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U)
    (hi : ∀ w ∈ U, Injective (fderiv ℝ P w)) :
    ∀ p ∈ {p : Slice | p.1 ∈ U}, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h) p) := by
  intro p hp (v : Slice) (v' : Slice) e
  have hd : DifferentiableAt ℝ P p.1 :=
    (hP.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)
  have h0 : ∀ v : Slice, tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
        ⟨flatChart P h p, mfderiv 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h) p v⟩ := fun _ => rfl
  have h1 := (tangentMap_flatChart (h := h) hd v).symm.trans
    (((h0 v).trans (congrArg _ e)).trans ((h0 v').symm.trans (tangentMap_flatChart hd v')))
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ spaceL_injective (spaceVec_injective h1).2
  exact Prod.ext (hi _ hp e1) e2

end Chart

/-! ### Vertical mirrors -/

section Mirror

variable {n m : ℕ} {K : SphereLink} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

private theorem deriv_mirror (L : Knot.Link (𝓡 3) E3 n) (i : Fin n) (t : ℝ) :
    deriv (L.mirror i) t = Knot.mirrorMap (deriv (L i) t) :=
  (Knot.mirrorMap.hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv

/-- A mirrored velocity that is not vertical has no vertical multiple but zero. -/
private theorem single_ne_smul_mirror {v : E3} (hv : Diagram.vertProj v ≠ 0) (c : ℝ) :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ c • Knot.mirrorMap v := fun e => by
  rw [← spaceL_eta v, mirrorMap_spaceL, ← map_smul, ← spaceL_up] at e
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ spaceL_injective e
  rcases smul_eq_zero.1 e1.symm with rfl | h0
  · simp at e2
  · exact hv (vertProj_eq_zero_iff.2 h0)

/-- The mirror of a link with the vertical field. -/
private def verticalFramed (L : Knot.Link (𝓡 3) E3 n)
    (himm : ∀ i t, Diagram.vertProj (deriv (L i) t) ≠ 0) : Knot.FramedLink E3 n where
  toLink := L.mirror
  framing _ _ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  contDiff_framing' _ := contDiff_const
  periodic_framing' _ _ := rfl
  not_tangent' i t c := by
    rw [deriv_mirror]
    exact single_ne_smul_mirror (himm i t) c

private theorem isSphereImage_verticalFramed
    (himm : ∀ i t, Diagram.vertProj (deriv (L i) t) ≠ 0) :
    IsSphereImage K (verticalFramed L himm) ↔ IsVerticalMirror K L := by
  simp only [IsSphereImage, IsVerticalMirror, toSphere_velocity]
  rfl

private theorem exists_verticalMirror (himm : ∀ i t, Diagram.vertProj (deriv (L i) t) ≠ 0) :
    ∃ K, IsVerticalMirror K L :=
  (exists_isSphereImage (verticalFramed L himm)).imp fun _ =>
    (isSphereImage_verticalFramed himm).1

private theorem mem_tangents_mirror (hK : IsVerticalMirror K L)
    {v : TangentBundle (𝓡 3) S3} :
    v ∈ K.tangents ↔ ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = spaceVec (Knot.mirrorMap (L i t)) (a • Knot.mirrorMap (deriv (L i) t)) := by
  rw [hK.1]
  simp only [toSphere_velocity, deriv_mirror]
  rfl

private theorem mem_framing_mirror (hK : IsVerticalMirror K L)
    {v : TangentBundle (𝓡 3) S3} :
    v ∈ K.framing ↔ ∃ i t,
      v = spaceVec (Knot.mirrorMap (L i t)) (EuclideanSpace.single 2 1) := by
  rw [hK.2]
  rfl

/-- The vertical mirror does not see the numbering of the components. -/
private theorem isVerticalMirror_reindex (hK : IsVerticalMirror K L)
    {L' : Knot.Link (𝓡 3) E3 m} (σ : Fin n ≃ Fin m) (hσ : ∀ i s, L i s = L' (σ i) s) :
    IsVerticalMirror K L' := by
  have hf : ∀ i, L.mirror i = L'.mirror (σ i) := fun i =>
    funext fun s => congrArg Knot.mirrorMap (hσ i s)
  constructor
  · rw [hK.1]
    simp only [toSphere_velocity]
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨σ i, t, a, ha, by rw [hf]⟩
    · rintro ⟨j, t, a, ha, rfl⟩
      exact ⟨σ.symm j, t, a, ha, by rw [hf, σ.apply_symm_apply]⟩
  · rw [hK.2]
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨σ i, t, by rw [hf]⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨σ.symm j, t, by rw [hf, σ.apply_symm_apply]⟩

end Mirror

/-! ### The stretch of the diagram -/

/-- The strand `γ` near the parameter `t₀` with its normal there, in units of `ε`. -/
private def strandMap (γ : ℝ → ℝ × ℝ) (t₀ ε : ℝ) (w : ℂ) : ℝ × ℝ :=
  γ (t₀ + ε * w.re) + (ε * w.im) • (-(deriv γ t₀).2, (deriv γ t₀).1)

/-- The square about the stretch. -/
private def box : Set ℂ := Ioo (-3 : ℝ) 3 ×ℂ Ioo (-21 : ℝ) 21

section Strand

variable {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}

private theorem contDiff_strandMap (hγ : ContDiff ℝ ∞ γ) (ε : ℝ) :
    ContDiff ℝ ∞ (strandMap γ t₀ ε) :=
  (hγ.comp (contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff))).add
    ((contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const)

private theorem fderiv_strandMap (hγ : ContDiff ℝ ∞ γ) (ε : ℝ) (w u : ℂ) :
    fderiv ℝ (strandMap γ t₀ ε) w u = (ε * u.re) • deriv γ (t₀ + ε * w.re) +
      (ε * u.im) • (-(deriv γ t₀).2, (deriv γ t₀).1) := by
  have hr : HasFDerivAt (fun z : ℂ => t₀ + ε * z.re) (ε • Complex.reCLM) w :=
    (Complex.reCLM.hasFDerivAt.const_mul ε).const_add t₀
  have hi : HasFDerivAt (fun z : ℂ => ε * z.im) (ε • Complex.imCLM) w :=
    Complex.imCLM.hasFDerivAt.const_mul ε
  have h : HasFDerivAt (strandMap γ t₀ ε) _ w :=
    ((hγ.differentiable (by simp) _).hasFDerivAt.comp w hr).add
      (hi.smul_const (-(deriv γ t₀).2, (deriv γ t₀).1))
  rw [h.fderiv]
  simp [smul_smul]

/-- Two vectors of the plane with nonzero determinant are independent. -/
private theorem eq_zero_of_combination {a b : ℝ × ℝ} (h : a.1 * b.2 - a.2 * b.1 ≠ 0) {x y : ℝ}
    (e : x • a + y • b = 0) : x = 0 ∧ y = 0 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination b.2 * e.1 - b.1 * e.2
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination a.1 * e.2 - a.2 * e.1

/-- **Coordinates along a simple stretch.** -/
private theorem exists_strand_chart (hγ : ContDiff ℝ ∞ γ) (hper : Periodic γ (2 * π))
    (hd : deriv γ t₀ ≠ 0) (h0 : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t - t₀ = k * (2 * π))
    {δ : ℝ} (hδ : 0 < δ) {S : Set (ℝ × ℝ)} (hS : IsClosed S) (h0S : γ t₀ ∉ S) :
    ∃ ε : ℝ, 0 < ε ∧ 3 * ε < δ ∧ InjOn (strandMap γ t₀ ε) box ∧
      (∀ w ∈ box, Injective (fderiv ℝ (strandMap γ t₀ ε) w)) ∧
      (∀ w ∈ box, strandMap γ t₀ ε w ∉ S) ∧
      ∀ t, ∀ w ∈ box, γ t = strandMap γ t₀ ε w →
        w.im = 0 ∧ ∃ k : ℤ, t = t₀ + ε * w.re + k * (2 * π) := by
  set e := deriv γ t₀ with he
  set Φ := strandMap γ t₀ 1 with hΦ
  have hscale : ∀ (ε : ℝ) (w : ℂ), strandMap γ t₀ ε w = Φ ((ε : ℂ) * w) := fun ε w => by
    simp [hΦ, strandMap]
  -- the determinant along the strand
  set D : ℝ → ℝ := fun s => (deriv γ (t₀ + s)).1 * e.1 + (deriv γ (t₀ + s)).2 * e.2 with hD
  have hDc : Continuous D := by
    have := hγ.continuous_deriv (by simp)
    fun_prop
  have hD0 : 0 < D 0 := by
    have : 0 < e.1 * e.1 + e.2 * e.2 := by
      rcases not_and_or.1 (fun h : e.1 = 0 ∧ e.2 = 0 => hd (Prod.ext h.1 h.2)) with h | h
      · have := mul_self_pos.2 h
        nlinarith [mul_self_nonneg e.2]
      · have := mul_self_pos.2 h
        nlinarith [mul_self_nonneg e.1]
    simpa [hD, he] using this
  have hinjd : ∀ (ε : ℝ) (w : ℂ), ε ≠ 0 → 0 < D (ε * w.re) →
      Injective (fderiv ℝ (strandMap γ t₀ ε) w) := fun ε w hε hw =>
    (injective_iff_map_eq_zero _).2 fun u hu => by
      rw [fderiv_strandMap hγ] at hu
      obtain ⟨h1, h2⟩ := eq_zero_of_combination
        (by simp only [hD, he] at hw; intro h; nlinarith) hu
      exact Complex.ext ((mul_eq_zero.1 h1).resolve_left hε) ((mul_eq_zero.1 h2).resolve_left hε)
  -- the inverse near the point
  have hbij : Injective (fderiv ℝ Φ 0) := hinjd 1 0 one_ne_zero (by simpa using hD0)
  let A : ℂ ≃L[ℝ] ℝ × ℝ :=
    ((fderiv ℝ Φ 0).toLinearMap.linearEquivOfInjective hbij
      (by simp)).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt Φ (A : ℂ →L[ℝ] ℝ × ℝ) 0 := by
    have := ((contDiff_strandMap (t₀ := t₀) hγ 1).contDiffAt
      (x := (0 : ℂ))).hasStrictFDerivAt (by simp)
    rwa [show (A : ℂ →L[ℝ] ℝ × ℝ) = fderiv ℝ Φ 0 from ContinuousLinearMap.ext fun _ => rfl]
  set ψ := hstrict.toOpenPartialHomeomorph Φ with hψ
  have hinj : InjOn Φ ψ.source := by
    have := ψ.injOn
    rwa [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
  obtain ⟨η₁, hη₁, hsrc⟩ := Metric.mem_nhds_iff.1
    (ψ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
  -- the rest of the curve stays away
  set T : Set ℝ := Icc (t₀ - π) (t₀ + π) ∩ {t | η₁ ≤ |t - t₀|} with hT
  have hTc : IsCompact (γ '' T) :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const)))).image hγ.continuous
  have hp0 : Φ 0 ∈ (γ '' T)ᶜ := by
    rintro ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, e0⟩
    obtain ⟨k, hk⟩ := h0 t (by simpa [hΦ, strandMap] using e0)
    have hk0 : k = 0 := by
      have h2 : |(k : ℝ) * (2 * π)| ≤ π := hk ▸ abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
      have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hk0, Int.cast_zero, zero_mul] at hk
    rw [mem_ofPred_eq, hk, abs_zero] at ht3
    linarith
  have hΦc : Continuous Φ := (contDiff_strandMap hγ 1).continuous
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (inter_mem (Metric.ball_mem_nhds (0 : ℂ) hη₁)
      (hΦc.continuousAt.preimage_mem_nhds (inter_mem (hTc.isClosed.isOpen_compl.mem_nhds hp0)
        (hS.isOpen_compl.mem_nhds (show Φ 0 ∈ Sᶜ by simpa [hΦ, strandMap] using h0S)))))
    ((hDc.comp Complex.continuous_re).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show D (0 : ℂ).re ∈ Ioi 0 by simpa using hD0))))
  set ε := min (δ / 4) (η / 30) with hε
  have hεp : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : ∀ w ∈ box, ((ε : ℂ) * w) ∈ ball (0 : ℂ) η := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεp.le]
    have hn := Complex.norm_le_abs_re_add_abs_im w
    have : ‖w‖ ≤ 24 := hn.trans (by linarith [abs_le.2 ⟨h1.le, h2.le⟩, abs_le.2 ⟨h3.le, h4.le⟩])
    calc ε * ‖w‖ ≤ η / 30 * 24 :=
          mul_le_mul (min_le_right _ _) this (norm_nonneg _) (by positivity)
      _ < η := by linarith
  refine ⟨ε, hεp, ?_, fun w hw z hz e => ?_, fun w hw => ?_, fun w hw => ?_, fun t w hw e => ?_⟩
  · linarith [min_le_left (δ / 4) (η / 30)]
  · rw [hscale, hscale] at e
    have := hinj (hsrc (hball (hsmall w hw)).1.1) (hsrc (hball (hsmall z hz)).1.1) e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hεp.ne') this
  · exact hinjd ε w hεp.ne' (by simpa using (hball (hsmall w hw)).2)
  · exact hscale ε w ▸ (hball (hsmall w hw)).1.2.2
  · rw [hscale] at e
    obtain ⟨⟨hw1, hwT, -⟩, -⟩ := hball (hsmall w hw)
    set t' := toIcoMod Real.two_pi_pos (t₀ - π) t with ht'
    set k := toIcoDiv Real.two_pi_pos (t₀ - π) t
    have hk : t - k • (2 * π) = t' := self_sub_toIcoDiv_zsmul Real.two_pi_pos (t₀ - π) t
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (t₀ - π) t
    have hγt : γ t' = γ t := by rw [← hk]; exact hper.sub_zsmul_eq k
    have hnear : |t' - t₀| < η₁ := lt_of_not_ge fun hge =>
      hwT ⟨t', ⟨⟨hmem.1, by linarith [hmem.2]⟩, hge⟩, hγt.trans e⟩
    have heq : ((t' - t₀ : ℝ) : ℂ) = (ε : ℂ) * w := hinj
      (hsrc (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]))
      (hsrc hw1) (by
        rw [← e, ← hγt]
        simp [hΦ, strandMap])
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] at hre him
    refine ⟨(mul_eq_zero.1 him.symm).resolve_left hεp.ne', k, ?_⟩
    rw [zsmul_eq_mul] at hk
    linarith

end Strand

/-! ### Drawn links -/

/-- The velocity of the projection. -/
private theorem deriv_vertProj {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    deriv (fun s => Diagram.vertProj (c s)) t = Diagram.vertProj (deriv c t) :=
  (Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt t
    (hc.differentiable (by simp) t).hasDerivAt).deriv

/-- A link of space whose projection is a diagram is, up to the numbering, a drawn link. -/
private theorem exists_record {n : ℕ} (L : Knot.Link (𝓡 3) E3 n)
    (himm : ∀ i t, Diagram.vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      ¬ Diagram.SameParam i j s t →
        LinearIndependent ℝ ![Diagram.vertProj (deriv (L i) s), Diagram.vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      Diagram.vertProj (L j t) = Diagram.vertProj (L k u) →
        Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u) :
    ∃ (R : DrawnRecord) (σ : Fin n ≃ Fin R.frame.n), ∀ i s, L i s = R.link (σ i) s :=
  GlTwo.exists_record_of_isGeneric
    (Diagram.PlaneDiagram.isProjectionOf_ofLink L himm htrans htriple).isGeneric_toPeriodOne

/-- A diagram has a point near each parameter that is no crossing. -/
private theorem exists_notMem_crossings {n : ℕ} (D : Diagram.PlaneDiagram n) (i : Fin n) (t₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ t ∈ ball t₀ δ, D i t ∉ D.crossings := by
  by_contra hall
  push Not at hall
  have hsub := D.finite_crossings.countable.isTotallyDisconnected (D i '' ball t₀ δ)
    (image_subset_iff.2 hall)
    ((convex_ball t₀ δ).isPreconnected.image _ (D.contDiff i).continuous.continuousOn)
  refine D.deriv_ne_zero i t₀ (((hasDerivAt_const t₀ (D i t₀)).congr_of_eventuallyEq ?_).deriv)
  filter_upwards [ball_mem_nhds t₀ hδ] with t ht using
    hsub (mem_image_of_mem _ ht) (mem_image_of_mem _ (mem_ball_self hδ))

/-- A periodic set of parameters away from `t₀` has cosines away from `1`. -/
private theorem exists_cos_le {S : Set ℝ} (hS : IsClosed S)
    (hper : ∀ t, ∀ k : ℤ, t ∈ S → t - k • (2 * π) ∈ S) {t₀ : ℝ} (h0 : t₀ ∉ S) :
    ∃ a < 1, ∀ t ∈ S, Real.cos (t - t₀) ≤ a := by
  have hc : IsClosed ((fun t => Real.cos (t - t₀)) '' (Icc (t₀ - π) (t₀ + π) ∩ S)) :=
    ((isCompact_Icc.inter_right hS).image
      (Real.continuous_cos.comp (continuous_id.sub continuous_const))).isClosed
  have h1 : (1 : ℝ) ∉ (fun t => Real.cos (t - t₀)) '' (Icc (t₀ - π) (t₀ + π) ∩ S) := by
    rintro ⟨t, ⟨⟨ht1, ht2⟩, htS⟩, e⟩
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 e
    exact h0 (by rwa [show t = t₀ by linarith] at htS)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl 1 h1
  refine ⟨1 - ρ / 2, by linarith, fun t ht => le_of_not_gt fun hlt => ?_⟩
  set k := toIcoDiv Real.two_pi_pos (t₀ - π) t
  have hk : t - k • (2 * π) = toIcoMod Real.two_pi_pos (t₀ - π) t :=
    self_sub_toIcoDiv_zsmul Real.two_pi_pos (t₀ - π) t
  have hm := toIcoMod_mem_Ico Real.two_pi_pos (t₀ - π) t
  refine hball ?_ ⟨_, ⟨⟨hm.1, by linarith [hm.2]⟩, hk ▸ hper t k ht⟩, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, ← hk]
  beta_reduce
  rw [show t - k • (2 * π) - t₀ = (t - t₀) - k • (2 * π) by ring, Real.cos_periodic.sub_zsmul_eq]
  exact abs_lt.2 ⟨by linarith, by linarith [Real.cos_le_one (t - t₀)]⟩

/-- In coordinates in which a link is the real axis at height `h` its vertical mirror is the
level `im = 0`. -/
private theorem isPlanarLevel_flatChart {n : ℕ} {K : SphereLink} {L : Knot.Link (𝓡 3) E3 n}
    (hK : IsVerticalMirror K L) {P : ℂ → ℝ × ℝ} {h : ℝ} {U : Set ℂ} {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ w ∈ U, DifferentiableAt ℝ P w)
    (hA : ∀ i t, ∀ w ∈ U, planeL (L i t) = P w →
      w.im = 0 ∧ L i t 2 = h ∧ ε • deriv (L i) t = spaceL (fderiv ℝ P w 1, 0))
    (hB : ∀ w ∈ U, w.im = 0 → ∃ i t, L i t = spaceL (P w, h)) :
    K.IsPlanarLevel (flatChart P h) {p | p.1 ∈ U} fun w => w.im := by
  have hdim : ∀ w u : ℂ, fderiv ℝ (fun z : ℂ => z.im) w u = u.im := fun w u => by
    rw [show (fun z : ℂ => z.im) = Complex.imCLM from rfl, Complex.imCLM.fderiv]
    rfl
  have hpt : ∀ i t, ∀ p : Slice, p.1 ∈ U →
      Knot.mirrorMap (L i t) = flatPoint P h p →
      p.2 = 0 ∧ p.1.im = 0 ∧ ε • deriv (L i) t = spaceL (fderiv ℝ P p.1 1, 0) := by
    intro i t p hp e
    rw [← spaceL_eta (L i t), mirrorMap_spaceL, flatPoint] at e
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ spaceL_injective e
    obtain ⟨him, hz, hv⟩ := hA i t p.1 hp e1
    exact ⟨by linarith, him, hv⟩
  have hval : ∀ i t w, L i t = spaceL (P w, h) →
      Knot.mirrorMap (L i t) = flatPoint P h (w, 0) := fun i t w e => by
    rw [e, mirrorMap_spaceL, flatPoint, zero_sub]
  have hvel : ∀ (i : Fin n) (t a : ℝ) (w : ℂ),
      ε • deriv (L i) t = spaceL (fderiv ℝ P w 1, 0) →
      a • Knot.mirrorMap (deriv (L i) t) =
        spaceL (fderiv ℝ P w ((a / ε : ℝ) : ℂ), (0 : ℝ)) := fun i t a w e => by
    have e1 : deriv (L i) t = ε⁻¹ • spaceL (fderiv ℝ P w 1, 0) := by
      rw [← e, inv_smul_smul₀ hε.ne']
    rw [e1, map_smul, mirrorMap_spaceL, neg_zero, smul_smul, ← map_smul, Prod.smul_mk,
      smul_zero, ← map_smul, Complex.real_smul, mul_one, ← div_eq_mul_inv]
  refine ⟨fun p hp => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [flatChart_eq]
    constructor
    · rintro ⟨v, hvK, hvp⟩
      obtain ⟨i, t, a, -, rfl⟩ := (mem_tangents_mirror hK).1 hvK
      have h1 := hpt i t p hp (Knot.stereoInv_injective hvp)
      exact ⟨h1.1, h1.2.1⟩
    · rintro ⟨h2, him⟩
      obtain ⟨i, t, e⟩ := hB p.1 hp him
      refine ⟨spaceVec (Knot.mirrorMap (L i t)) ((1 : ℝ) • Knot.mirrorMap (deriv (L i) t)),
        (mem_tangents_mirror hK).2 ⟨i, t, 1, one_pos, rfl⟩, ?_⟩
      show Knot.stereoInv _ = Knot.stereoInv _
      rw [hval i t p.1 e, ← h2]
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [flatChart_eq] at hpv
    rw [mem_tangents_mirror hK]
    constructor
    · rintro ⟨i, t, a, ha, rfl⟩
      have hpm : Knot.mirrorMap (L i t) = flatPoint P h p :=
        (Knot.stereoInv_injective hpv).symm
      obtain ⟨h2, him, hd⟩ := hpt i t p hp hpm
      refine ⟨p.1, ((a / ε : ℝ) : ℂ), by simpa using hp, him, ?_, ?_, ?_⟩
      · rw [hdim, Complex.ofReal_im]
      · rw [hdim]
        simpa using div_pos ha hε
      · rw [tangentMap_flatChart (p := (p.1, (0 : ℝ))) (hP _ hp), hpm, hvel i t a p.1 hd,
          show ((p.1, (0 : ℝ)) : Slice) = p from Prod.ext rfl h2.symm]
    · rintro ⟨w, u, hw, him, hu, hu0, rfl⟩
      rw [hdim] at hu hu0
      obtain ⟨i, t, e⟩ := hB w hw him
      obtain ⟨-, -, hd⟩ := hA i t w hw (by rw [e, planeL_spaceL])
      refine ⟨i, t, ε * u.re, mul_pos hε (by simpa using hu0), ?_⟩
      rw [tangentMap_flatChart (hP w hw), hval i t w e, hvel i t _ w hd,
        show (((ε * u.re) / ε : ℝ) : ℂ) = u from Complex.ext
          (by rw [Complex.ofReal_re, mul_div_cancel_left₀ _ hε.ne'])
          (by rw [Complex.ofReal_im, hu])]
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [flatChart_eq] at hpv
    rw [mem_framing_mirror hK]
    constructor
    · rintro ⟨i, t, rfl⟩
      have hpm : Knot.mirrorMap (L i t) = flatPoint P h p :=
        (Knot.stereoInv_injective hpv).symm
      obtain ⟨h2, him, -⟩ := hpt i t p hp hpm
      refine ⟨p.1, by simpa using hp, him, ?_⟩
      rw [tangentMap_flatChart (p := (p.1, (0 : ℝ))) (hP _ hp), hpm, map_zero, spaceL_up,
        show ((p.1, (0 : ℝ)) : Slice) = p from Prod.ext rfl h2.symm]
    · rintro ⟨w, hw, him, rfl⟩
      obtain ⟨i, t, e⟩ := hB w hw him
      exact ⟨i, t, by rw [tangentMap_flatChart (hP w hw), hval i t w e, map_zero, spaceL_up]⟩

/-- **The chart over a flat stretch.**  Where a component of a link is horizontal there are
coordinates of the plane in which it is the real axis at one height. -/
theorem exists_flat_stretch {n : ℕ} {L : Knot.Link (𝓡 3) E3 n} {D : Diagram.PlaneDiagram n}
    (hD : D.IsProjectionOf L) {K : SphereLink} (hK : IsVerticalMirror K L) {i : Fin n} {s r : ℝ}
    (hr : 0 < r) (hs : ∀ t, |t - s| < r → L i t 2 = L i s 2) :
    ∃ (U : Set ℂ) (P : ℂ → ℝ × ℝ) (h : ℝ), IsOpen U ∧ Icc (-2 : ℝ) 2 ×ℂ Icc (-20 : ℝ) 20 ⊆ U ∧
      ContDiffOn ℝ ∞ P U ∧ InjOn P U ∧ (∀ w ∈ U, Injective (fderiv ℝ P w)) ∧
      (∀ x ∈ L.carrier, ∀ w ∈ U, (x 0, x 1) = P w → w.im = 0 ∧ x 2 = h) ∧
      K.IsPlanarLevel (flatChart P h) {p | p.1 ∈ U} (fun w => w.im) ∧
      ∃ t, flatChart P h (0, 0) = L.mirror.toSphere i t := by
  obtain ⟨t₀, hst, ht₀⟩ := exists_notMem_crossings D i s hr
  obtain ⟨δ, hδ, hflat⟩ : ∃ δ > 0, ∀ t, |t - t₀| < δ → L i t 2 = L i t₀ 2 :=
    ⟨r - |t₀ - s|, sub_pos.2 hst, fun t ht => (hs t (by
      linarith [abs_sub_le t t₀ s])).trans (hs t₀ hst).symm⟩
  have hproj := hD.1
  have hDd : ∀ i t, deriv (D i) t = Diagram.vertProj (deriv (L i) t) := fun i t => by
    rw [funext (hproj i)]
    exact deriv_vertProj (L.contDiff i) t
  set γ : ℝ → ℝ × ℝ := fun t => planeL (L i t) with hγdef
  have hγ : ContDiff ℝ ∞ γ := planeL.contDiff.comp (L.contDiff i)
  have hγd : ∀ t, deriv γ t = planeL (deriv (L i) t) := fun t =>
    (planeL.hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hγp : Periodic γ (2 * π) := fun t => by simp only [hγdef, L.periodic i t]
  -- the other components stay away
  set O : Set (ℝ × ℝ) := ⋃ j ∈ {j | j ≠ i}, planeL '' range (L j)
  have hO : IsClosed O := ((Set.toFinite _).isCompact_biUnion fun j _ =>
    (L.isCompact_range_component j).image planeL.continuous).isClosed
  obtain ⟨ε, hε, hεδ, hPi, hPd, hPO, hPγ⟩ := exists_strand_chart hγ hγp (t₀ := t₀)
    (fun e => D.deriv_ne_zero i t₀ ((hDd i t₀).trans (vertProj_eq_zero_iff.2 (hγd t₀ ▸ e))))
    (fun t e => by
      have hD' : D i t = D i t₀ := by
        rw [hproj, hproj]
        exact vertProj_eq_iff.2 e
      exact (not_not.1 fun hne' : ¬ Diagram.SameParam i i t t₀ =>
        ht₀ ⟨i, i, t, t₀, hD', rfl, hne'⟩).2)
    hδ hO (by
      simp only [O, mem_iUnion, mem_image, mem_range, not_exists, not_and]
      rintro j hj _ ⟨s, rfl⟩ e
      have hD' : D j s = D i t₀ := by
        rw [hproj, hproj]
        exact vertProj_eq_iff.2 e
      exact ht₀ ⟨j, i, s, t₀, hD', rfl, fun h' => hj h'.1⟩)
  set P := strandMap γ t₀ ε with hP
  -- the strand over the stretch
  have hnear : ∀ w ∈ box, |t₀ + ε * w.re - t₀| < δ := fun w hw => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    calc ε * |w.re| ≤ ε * 3 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hw.1.1.le, hw.1.2.le⟩) hε.le
      _ < δ := by linarith
  have hpt : ∀ t, |t - t₀| < δ → L i t = spaceL (γ t, L i t₀ 2) := fun t ht => by
    conv_lhs => rw [← spaceL_eta (L i t), hflat t ht]
  have hvel : ∀ t, |t - t₀| < δ → deriv (L i) t = spaceL (deriv γ t, 0) := fun t ht => by
    have hev : L i =ᶠ[𝓝 t] fun s => spaceL (γ s, L i t₀ 2) := by
      filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs
        continuous_const).mem_nhds ht] with s hs using hpt s hs
    rw [hev.deriv_eq]
    exact (spaceL.hasFDerivAt.comp_hasDerivAt t
      ((hγ.differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_const t _))).deriv
  have hLd : Periodic (deriv (L i)) (2 * π) := fun s => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · s) (funext (L.periodic i))
  have hA : ∀ j t, ∀ w ∈ box, planeL (L j t) = P w →
      w.im = 0 ∧ L j t 2 = L i t₀ 2 ∧ ε • deriv (L j) t = spaceL (fderiv ℝ P w 1, 0) := by
    intro j t w hw e
    obtain rfl : j = i := by_contra fun hj =>
      hPO w hw (mem_biUnion (x := j) hj ⟨_, ⟨t, rfl⟩, e⟩)
    obtain ⟨him, k, rfl⟩ := hPγ t w hw e
    rw [((L.periodic j).int_mul k) _, (hLd.int_mul k) _]
    refine ⟨him, hflat _ (hnear w hw), ?_⟩
    rw [hvel _ (hnear w hw), hP, fderiv_strandMap hγ, ← map_smul]
    simp
  refine ⟨box, P, L i t₀ 2, isOpen_Ioo.reProdIm isOpen_Ioo,
    fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      by linarith [hw.2.1], by linarith [hw.2.2]⟩,
    (contDiff_strandMap hγ ε).contDiffOn, hPi, hPd, fun x hx w hw e => ?_,
    isPlanarLevel_flatChart hK hε
      (fun w _ => (contDiff_strandMap hγ ε).differentiable (by simp) w) hA fun w hw him =>
        ⟨i, t₀ + ε * w.re, by
          rw [hpt _ (hnear w hw)]
          simp [hP, strandMap, him]⟩, t₀, ?_⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2, -⟩ := hA j t w hw (by rw [planeL_apply]; exact e)
    exact ⟨h1, h2⟩
  · show flatChart P (L i t₀ 2) (0, 0) = Knot.stereoInv (Knot.mirrorMap (L i t₀))
    rw [hpt t₀ (by simpa using hδ), flatChart_eq, mirrorMap_spaceL, spaceL_two]
    simp [flatPoint, hP, strandMap]

/-- **Flat stretches.**  An isotopy of the sphere carries the vertical mirror of a drawn link,
point by point, to that of a drawn link which is horizontal on a stretch of each component. -/
theorem exists_flat_strands (X : DrawnRecord) {K : SphereLink}
    (hK : IsVerticalMirror K X.link) :
    ∃ (X' : DrawnRecord) (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K' : SphereLink) (σ : Fin X.frame.n ≃ Fin X'.frame.n),
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧ K.IsMappedTo Ξ K' ∧
        IsVerticalMirror K' X'.link ∧
        (∀ i t, X'.link.mirror.toSphere (σ i) t = Ξ (X.link.mirror.toSphere i t)) ∧
        ∀ i, ∃ t₀, ∃ δ > 0, ∀ t, |t - t₀| < δ → X'.link i t 2 = X'.link i t₀ 2 := by
  set D := X.frame.diagram
  have hproj := X.frame.isProjectionOf.1
  have hDd : ∀ i t, deriv (D i) t = Diagram.vertProj (deriv (X.link i) t) := fun i t => by
    rw [funext (hproj i)]
    exact deriv_vertProj (X.link.contDiff i) t
  have himm : ∀ i t, Diagram.vertProj (deriv (X.link i) t) ≠ 0 := fun i t =>
    hDd i t ▸ D.deriv_ne_zero i t
  choose t₀ _ ht₀ using fun i => exists_notMem_crossings D i 0 one_pos
  -- cutoffs that live off the crossings
  choose a ha hSa using fun i => exists_cos_le
    (S := {t | D i t ∈ D.crossings})
    (D.finite_crossings.isClosed.preimage (D.contDiff i).continuous)
    (fun t k ht => by
      show D i (t - k • (2 * π)) ∈ D.crossings
      rwa [(D.periodic i).sub_zsmul_eq])
    (t₀ := t₀ i) (ht₀ i)
  set b : Fin X.frame.n → ℝ := fun i => (a i + 1) / 2 with hb
  have hab : ∀ i, 0 < b i - a i := fun i => by
    have := ha i
    simp only [hb]
    linarith
  set χ : Fin X.frame.n → ℝ → ℝ := fun i t =>
    smoothTransition ((Real.cos (t - t₀ i) - a i) / (b i - a i)) with hχ
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  have hχp : ∀ i, Periodic (χ i) (2 * π) := fun i t => by
    simp only [hχ]
    rw [add_sub_right_comm, Real.cos_add_two_pi]
  have hχ0 : ∀ i t, D i t ∈ D.crossings → χ i t = 0 := fun i t ht =>
    smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hSa i t ht]) (hab i).le)
  have hχ1 : ∀ i t, b i < Real.cos (t - t₀ i) → χ i t = 1 := fun i t ht =>
    smoothTransition.one_of_one_le ((one_le_div (hab i)).2 (by linarith))
  let h : Fin X.frame.n → ℝ := fun i => X.link i (t₀ i) 2
  -- the shifted links
  have hz : ∀ i, ContDiff ℝ ∞ fun t => X.link i t 2 := fun i =>
    contDiff_euclidean.1 (X.link.contDiff i) 2
  let c : ℝ → Fin X.frame.n → ℝ → E3 := fun u i t =>
    X.link i t + (u * (χ i t * (h i - X.link i t 2))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hcp : ∀ u i t, planeL (c u i t) = planeL (X.link i t) := fun u i t => by
    simp [c, planeL_apply]
  have hcv : ∀ u i t, Diagram.vertProj (c u i t) = D i t := fun u i t => by
    rw [hproj]
    exact vertProj_eq_iff.2 (hcp u i t)
  have hc2 : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2 := fun i =>
    ((X.link.contDiff i).comp contDiff_snd).add ((contDiff_fst.mul (((hχs i).comp contDiff_snd).mul
      (contDiff_const.sub ((hz i).comp contDiff_snd)))).smul contDiff_const)
  have hcs : ∀ u i, ContDiff ℝ ∞ (c u i) := fun u i =>
    (hc2 i).comp (contDiff_const.prodMk contDiff_id)
  have hcd : ∀ u i t, Diagram.vertProj (deriv (c u i) t) = deriv (D i) t := fun u i t => by
    rw [← deriv_vertProj (hcs u i)]
    simp only [hcv]
  have hne : ∀ u i t, deriv (c u i) t ≠ 0 := fun u i t e => by
    refine D.deriv_ne_zero i t ?_
    rw [← hcd u i t, e]
    exact map_zero Diagram.vertProjL
  have hinj : ∀ u i j s t, c u i s = c u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u i j s t e
    by_contra hneq
    have hD : D i s = D j t := by rw [← hcv u i s, ← hcv u j t, e]
    have hi : D i s ∈ D.crossings := ⟨i, j, s, t, rfl, hD.symm, hneq⟩
    simp only [c, hχ0 i s hi, hχ0 j t (hD ▸ hi), zero_mul, mul_zero, zero_smul, add_zero] at e
    exact hneq (X.link.injective e)
  let L : ℝ → Knot.Link (𝓡 3) E3 X.frame.n := fun u =>
    Knot.Link.ofContDiff (c u) (hcs u)
      (fun i t => by simp only [c, hχp i t, X.link.periodic i t]) (hne u) (hinj u)
  have hLc : ∀ u i t, L u i t = c u i t := fun _ _ _ => rfl
  have hLimm : ∀ u i t, Diagram.vertProj (deriv (L u i) t) ≠ 0 := fun u i t => by
    show Diagram.vertProj (deriv (c u i) t) ≠ 0
    rw [hcd]
    exact D.deriv_ne_zero i t
  obtain ⟨R, σ, hσ⟩ := exists_record (L 1) (hLimm 1)
    (fun i j s t e hne' => by
      show LinearIndependent ℝ
        ![Diagram.vertProj (deriv (c 1 i) s), Diagram.vertProj (deriv (c 1 j) t)]
      rw [hcd, hcd]
      exact D.transversal (by rwa [← hcv 1 i s, ← hcv 1 j t]) hne')
    (fun i j k s t v e e' => D.no_triple (by rwa [← hcv 1 i s, ← hcv 1 j t])
      (by rwa [← hcv 1 j t, ← hcv 1 k v]))
  obtain ⟨K', hK'⟩ := exists_verticalMirror (hLimm 1)
  -- the isotopy
  have hiso : (verticalFramed X.link himm).IsotopicB (verticalFramed (L 1) (hLimm 1)) := by
    refine ⟨fun u => verticalFramed (L u) (hLimm u), fun i => ?_, fun _ => contDiff_const, ?_, rfl⟩
    · exact Knot.mirrorMap.contDiff.comp (hc2 i)
    · refine Knot.FramedLink.ext' (fun i t => ?_) fun _ _ => rfl
      show Knot.mirrorMap (c 0 i t) = Knot.mirrorMap (X.link i t)
      simp [c]
  obtain ⟨Θ, hΘ, hΘc, hmap⟩ := hiso.exists_supportedFamily_apply
  obtain ⟨_, Ξ, -, hΞ, hΞx⟩ := hΘ.exists_sphereEnd
  have hKK' : K.IsMappedTo Ξ K' :=
    hmap Ξ hΞx ((isSphereImage_verticalFramed himm).2 hK)
      ((isSphereImage_verticalFramed (hLimm 1)).2 hK')
  refine ⟨R, Ξ, K', σ, hΞ, hKK', isVerticalMirror_reindex hK' σ hσ, fun i t => ?_, fun i' => ?_⟩
  · show Knot.stereoInv (Knot.mirrorMap (R.link (σ i) t)) =
      Ξ (Knot.stereoInv (Knot.mirrorMap (X.link i t)))
    rw [hΞx, ← hσ]
    exact congrArg Knot.stereoInv (hΘc i t).symm
  obtain ⟨i, rfl⟩ := σ.surjective i'
  obtain ⟨δ, hδ, hnear⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    (t₀ i) (show b i < Real.cos (t₀ i - t₀ i) by
      rw [sub_self, Real.cos_zero]
      linarith [hab i, ha i, show b i = (a i + 1) / 2 from rfl])
  have hlev : ∀ t, |t - t₀ i| < δ → L 1 i t 2 = h i := fun t ht => by
    rw [hLc]
    simp [c, hχ1 i t (hnear ht)]
  exact ⟨t₀ i, δ, hδ, fun t ht => by
    rw [← hσ, ← hσ, hlev t ht, hlev (t₀ i) (by simpa using hδ)]⟩

/-- **The drawn link with a curve of the chart.**  A simple closed curve of the coordinates off
the real axis, at the height of the stretch, is added to the drawn link without a crossing, and
its vertical mirror is the curve of the chart, framed vertically. -/
theorem exists_union_curve {X' : DrawnRecord} {K' : SphereLink}
    (hK' : IsVerticalMirror K' X'.link) {P : ℂ → ℝ × ℝ} {U : Set ℂ} {h : ℝ} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) (hinj : InjOn P U) (hd : ∀ w ∈ U, Injective (fderiv ℝ P w))
    (hax : ∀ x ∈ X'.link.carrier, ∀ w ∈ U, (x 0, x 1) = P w → w.im = 0 ∧ x 2 = h)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π)) (hgd : ∀ t, deriv g t ≠ 0)
    (hgi : ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * (2 * π))
    (hgU : range g ⊆ U \ {w | w.im = 0}) :
    ∃ (Y : DrawnRecord) (M L : SphereLink), IsVerticalMirror L Y.link ∧
      L.tangents = K'.tangents ∪ M.tangents ∧ L.framing = K'.framing ∪ M.framing ∧
      (∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧
        v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
          (⟨(g t, (0 : ℝ)), a • deriv (fun t => ((g t, (0 : ℝ)) : Slice)) t⟩ :
            TangentBundle 𝓘(ℝ, Slice) Slice)) ∧
      ∀ v, v ∈ M.framing ↔ ∃ t, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
        (⟨(g t, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := by
  set D := X'.frame.diagram
  have hproj := X'.frame.isProjectionOf.1
  have hDd : ∀ i t, deriv (D i) t = Diagram.vertProj (deriv (X'.link i) t) := fun i t => by
    rw [funext (hproj i)]
    exact deriv_vertProj (X'.link.contDiff i) t
  have hgm : ∀ t, g t ∈ U ∧ (g t).im ≠ 0 := fun t => hgU ⟨t, rfl⟩
  have hPd : ∀ t, DifferentiableAt ℝ P (g t) := fun t =>
    (hP.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hgm t).1)
  set e : ℝ → E3 := fun t => spaceL (P (g t), h) with he
  have hes : ContDiff ℝ ∞ e :=
    spaceL.contDiff.comp ((hP.comp_contDiff hg fun t => (hgm t).1).prodMk contDiff_const)
  have hed : ∀ t, deriv e t = spaceL (fderiv ℝ P (g t) (deriv g t), 0) := fun t =>
    (spaceL.hasFDerivAt.comp_hasDerivAt t
      (((hPd t).hasFDerivAt.comp_hasDerivAt t (hg.differentiable (by simp) t).hasDerivAt).prodMk
        (hasDerivAt_const t h))).deriv
  have heimm : ∀ t, Diagram.vertProj (deriv e t) ≠ 0 := fun t h0 => by
    rw [vertProj_eq_zero_iff, hed, planeL_spaceL] at h0
    exact hgd t (hd _ (hgm t).1 (h0.trans (map_zero _).symm))
  have hee : ∀ s t, Diagram.vertProj (e s) = Diagram.vertProj (e t) →
      ∃ k : ℤ, s - t = k * (2 * π) := fun s t e' => by
    rw [vertProj_eq_iff, he, planeL_spaceL, planeL_spaceL] at e'
    exact hgi s t (hinj (hgm s).1 (hgm t).1 e')
  have hdis : ∀ i s t, Diagram.vertProj (X'.link i s) ≠ Diagram.vertProj (e t) := fun i s t e' => by
    rw [vertProj_eq_iff, he, planeL_spaceL] at e'
    exact (hgm t).2 (hax _ (Knot.Link.apply_mem_carrier _ i s) _ (hgm t).1
      (by rw [← planeL_apply]; exact e')).1
  -- the curve by itself
  let Le : Knot.Link (𝓡 3) E3 1 := Knot.Link.ofContDiff (fun _ => e) (fun _ => hes)
    (fun _ t => by simp only [he, hgp t])
    (fun _ t e' => heimm t (by rw [e']; exact map_zero Diagram.vertProjL))
    fun i j s t e' => ⟨Subsingleton.elim i j, hee s t (congrArg _ e')⟩
  obtain ⟨M, hM⟩ := exists_verticalMirror (L := Le) fun _ t => heimm t
  -- the two together
  let c : Fin (X'.frame.n + 1) → ℝ → E3 := Fin.cons e fun i => X'.link i
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := Fin.cases hes fun i => X'.link.contDiff i
  have himm : ∀ i t, Diagram.vertProj (deriv (c i) t) ≠ 0 :=
    Fin.cases heimm fun i t => hDd i t ▸ D.deriv_ne_zero i t
  have hover : ∀ i j s t, Diagram.vertProj (c i s) = Diagram.vertProj (c j t) →
      Diagram.SameParam i j s t ∨ ∃ i' j', i = Fin.succ i' ∧ j = Fin.succ j' ∧ D i' s = D j' t := by
    refine Fin.cases (Fin.cases (fun s t e' => .inl ⟨rfl, hee s t e'⟩)
      fun j s t e' => absurd e'.symm (hdis j t s))
      fun i => Fin.cases (fun s t e' => absurd e' (hdis i s t))
      fun j s t e' => .inr ⟨i, j, rfl, rfl, by rw [hproj, hproj]; exact e'⟩
  have hsucc : ∀ (i j : Fin X'.frame.n) s t,
      Diagram.SameParam i.succ j.succ s t ↔ Diagram.SameParam i j s t := fun i j s t => by
    simp [Diagram.SameParam, Fin.succ_inj]
  let L' : Knot.Link (𝓡 3) E3 (X'.frame.n + 1) := Knot.Link.ofContDiff c hc
    (Fin.cases (fun t => by simp only [c, Fin.cons_zero, he, hgp t])
      fun i => X'.link.periodic i)
    (fun i t e' => himm i t (by rw [e']; exact map_zero Diagram.vertProjL))
    fun i j s t e' => by
      rcases hover i j s t (congrArg _ e') with hsame | ⟨i, j, rfl, rfl, -⟩
      · exact hsame
      · exact (hsucc i j s t).2 (X'.link.injective e')
  obtain ⟨Y, σ, hσ⟩ := exists_record L' himm
    (fun i j s t e' hne => by
      rcases hover i j s t e' with hsame | ⟨i, j, rfl, rfl, hD⟩
      · exact absurd hsame hne
      · show LinearIndependent ℝ
          ![Diagram.vertProj (deriv (X'.link i) s), Diagram.vertProj (deriv (X'.link j) t)]
        rw [← hDd, ← hDd]
        exact D.transversal hD fun hsame => hne ((hsucc i j s t).2 hsame))
    (fun i j k s t u e' e'' => by
      rcases hover i j s t e' with hsame | ⟨i', j', rfl, rfl, hD⟩
      · exact .inl hsame
      · rcases hover _ k t u e'' with hsame | ⟨j'', k', hj, rfl, hD'⟩
        · exact .inr (.inl hsame)
        · obtain rfl := Fin.succ_inj.1 hj
          simpa [hsucc] using D.no_triple hD hD')
  obtain ⟨L, hL⟩ := exists_verticalMirror (L := L') himm
  have hpoint : ∀ t, Knot.mirrorMap (e t) = flatPoint P h (g t, 0) := fun t => by
    rw [he, mirrorMap_spaceL, flatPoint, zero_sub]
  have hvel : ∀ t (a : ℝ), spaceVec (Knot.mirrorMap (e t)) (a • Knot.mirrorMap (deriv e t)) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
        (⟨(g t, (0 : ℝ)), a • deriv (fun t => ((g t, (0 : ℝ)) : Slice)) t⟩ :
          TangentBundle 𝓘(ℝ, Slice) Slice) := fun t a => by
    rw [tangentMap_flatChart (hPd t), ((hg.differentiable (by simp) t).hasDerivAt.prodMk
      (hasDerivAt_const t (0 : ℝ))).deriv, hpoint, hed, mirrorMap_spaceL, neg_zero, ← map_smul]
    refine congrArg _ (congrArg spaceL (Prod.ext (map_smul _ a _).symm ?_))
    simp
  have hfr : ∀ t, spaceVec (Knot.mirrorMap (e t)) (EuclideanSpace.single 2 1) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
        (⟨(g t, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := fun t => by
    rw [tangentMap_flatChart (hPd t), map_zero, spaceL_up, hpoint]
  have hMt : ∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧
      v = spaceVec (Knot.mirrorMap (e t)) (a • Knot.mirrorMap (deriv e t)) := fun v =>
    (mem_tangents_mirror hM).trans Fin.exists_fin_one
  have hMf : ∀ v, v ∈ M.framing ↔ ∃ t,
      v = spaceVec (Knot.mirrorMap (e t)) (EuclideanSpace.single 2 1) := fun v =>
    (mem_framing_mirror hM).trans Fin.exists_fin_one
  refine ⟨Y, M, L, isVerticalMirror_reindex hL σ hσ, Set.ext fun v => ?_, Set.ext fun v => ?_,
    fun v => ?_, fun v => ?_⟩
  · simp only [mem_union, mem_tangents_mirror hL, mem_tangents_mirror hK',
      hMt, Fin.exists_fin_succ]
    exact or_comm
  · simp only [mem_union, mem_framing_mirror hL, mem_framing_mirror hK',
      hMf, Fin.exists_fin_succ]
    exact or_comm
  · rw [hMt]
    exact exists_congr fun t => exists_congr fun a => by rw [hvel]
  · rw [hMf]
    exact exists_congr fun t => by rw [hfr]

end Lasagna.Saddle

end

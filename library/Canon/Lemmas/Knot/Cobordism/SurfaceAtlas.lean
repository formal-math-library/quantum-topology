/-
The surface of a link cobordism as a smooth surface with boundary, with collars at its ends.
-/
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.LevelAtlas
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.StripCollarNormal

/-!
# The atlas of the surface of a link cobordism

A subset of `ℝ³ × ℝ` which is, near each of its points, the image of a half-plane under an
immersion of the plane is flattened onto a half-plane by charts of the space
(`Knot.exists_halfPlaneChart_of_param`).  The surface of a link cobordism is of this kind: in the
open slab by the parametrizations of the cobordism, near an end by the cylinder over the link
there.  So it is a smooth surface with boundary, a smooth domain of `ℝ³ × ℝ`, and the cylinders
give collars on which the distance to the end is the collar coordinate.

## Main results

* `Knot.exists_halfPlaneChart_of_param`: a flattening chart from a parametrization.
* `Knot.LinkCobordism.exists_chartedSpace`: the surface of a link cobordism is a smooth surface
  with boundary, and its boundary consists of its two ends.
* `Knot.exists_cylinderEndCollar`: the collar of a surface along an end which is a cylinder over
  a link.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}

/-- An injective linear map of the plane into `ℝ³ × ℝ` extends to an isomorphism of `ℝ⁴`. -/
theorem exists_continuousLinearEquiv_extend {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ}
    (hA : Function.Injective A) :
    ∃ (B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ)
      (L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ),
      ∀ y, L y = A (y 0, y 1) + B (y 2, y 3) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl
    (A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ).range
  have hrank : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ q := by
    have h := Submodule.finrank_add_eq_of_isCompl hq
    rw [LinearMap.finrank_range_of_inj hA] at h
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at h ⊢
    omega
  let e : (ℝ × ℝ) ≃L[ℝ] q := ContinuousLinearEquiv.ofFinrankEq hrank
  let B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    q.subtypeL.comp (e : (ℝ × ℝ) →L[ℝ] q)
  let π₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 4)).prod (EuclideanSpace.proj (1 : Fin 4))
  let π₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))
  have hinj : Function.Injective (A.comp π₀ + B.comp π₂) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    change A (π₀ y) + B (π₂ y) = 0 at hy
    have hmem : A (π₀ y) ∈ (A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ).range ⊓ q := by
      refine ⟨⟨π₀ y, rfl⟩, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hy]
      exact q.neg_mem (e (π₂ y)).2
    rw [hq.inf_eq_bot, Submodule.mem_bot] at hmem
    have h0 : π₀ y = 0 := hA (by rw [hmem, map_zero])
    rw [hmem, zero_add] at hy
    have h2 : π₂ y = 0 := e.injective (by rw [map_zero]; exact Subtype.ext hy)
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h0, congrArg Prod.snd h0, congrArg Prod.fst h2, congrArg Prod.snd h2]
  refine ⟨B, (LinearEquiv.ofInjectiveOfFinrankEq
    (A.comp π₀ + B.comp π₂).toLinearMap hinj (by simp)).toContinuousLinearEquiv, fun y => rfl⟩

/-- **A flattening chart from a parametrization.**  Let `G` be smooth on an open subset `D` of
the plane, immersive at `p₀`, and map the part with nonnegative first coordinate of each open
subset of `D` onto an open subset of `F`.  Then `F` is flattened onto a half-plane near `G p₀` by
a chart of the space which is inverse to `G` on `F`. -/
theorem exists_halfPlaneChart_of_param {D : Set (ℝ × ℝ)}
    {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {p₀ : ℝ × ℝ} (hD : IsOpen D) (hp₀ : p₀ ∈ D)
    (h₀ : 0 ≤ p₀.1) (hG : ContDiffOn ℝ ∞ G D) (hinj : Function.Injective (fderiv ℝ G p₀))
    (himg : ∀ D' ⊆ D, IsOpen D' → ∃ U : Set (EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen U ∧ G '' (D' ∩ {q | 0 ≤ q.1}) = F ∩ U)
    {x : F} (hx : (x : EuclideanSpace ℝ (Fin 3) × ℝ) = G p₀) :
    ∃ d : HalfPlaneChart flatPlaneIncl flatPlaneProj F x,
      flatPlaneProj (d.toFlat x) 0 = p₀.1 ∧
      ∀ y ∈ F, y ∈ d.toFlat.source →
        (d.toFlat y 0, d.toFlat y 1) ∈ D ∧ G (d.toFlat y 0, d.toFlat y 1) = y := by
  obtain ⟨B, L, hL⟩ := exists_continuousLinearEquiv_extend hinj
  let π₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 4)).prod (EuclideanSpace.proj (1 : Fin 4))
  let π₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))
  set Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun y => G (π₀ y) + B (π₂ y) with hΓ
  set y₀ : EuclideanSpace ℝ (Fin 4) := !₂[p₀.1, p₀.2, 0, 0] with hy₀
  have hπ₀ : π₀ y₀ = p₀ := rfl
  have hDo : IsOpen (π₀ ⁻¹' D) := hD.preimage π₀.continuous
  have hΓs : ContDiffOn ℝ ∞ Γ (π₀ ⁻¹' D) :=
    (hG.comp π₀.contDiff.contDiffOn fun _ hy => hy).add (B.comp π₂).contDiff.contDiffOn
  have hΓd : HasFDerivAt Γ (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] _) y₀ := by
    have hGd : HasFDerivAt G (fderiv ℝ G p₀) (π₀ y₀) := by
      rw [hπ₀]
      exact ((hG.contDiffAt (hD.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
    refine ((hGd.comp y₀ π₀.hasFDerivAt).add (B.comp π₂).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun y => (hL y).symm
  obtain ⟨e, hy₀e, heD, hee, hes, hesymm⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    hDo (a := y₀) (by show π₀ y₀ ∈ D; rw [hπ₀]; exact hp₀) hΓs hΓd
  -- the parameters in the domain of the local inverse
  let j : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => !₂[q.1, q.2, 0, 0]
  have hjc : Continuous j := by fun_prop
  have hjΓ : ∀ q, Γ (j q) = G q := fun q => by
    show G (q.1, q.2) + B ((0 : ℝ), (0 : ℝ)) = G q
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, add_zero]
  obtain ⟨U, hU, hUeq⟩ := himg (D ∩ j ⁻¹' e.source) inter_subset_left
    (hD.inter (e.open_source.preimage hjc))
  have hy₀F : e y₀ = (x : EuclideanSpace ℝ (Fin 3) × ℝ) := by
    rw [hee, hx, show y₀ = j p₀ from rfl, hjΓ]
  have hxU : (x : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ U := by
    have h1 : G p₀ ∈ G '' ((D ∩ j ⁻¹' e.source) ∩ {q | 0 ≤ q.1}) :=
      ⟨p₀, ⟨⟨hp₀, hy₀e⟩, h₀⟩, rfl⟩
    rw [hUeq, ← hx] at h1
    exact h1.2
  -- the part of the surface in the chart
  have hF : ∀ y ∈ F, y ∈ e.target → y ∈ U →
      ∃ q : ℝ × ℝ, q ∈ D ∧ 0 ≤ q.1 ∧ G q = y ∧ e.symm y = j q := by
    intro y hy _ hyU
    have h1 : y ∈ G '' ((D ∩ j ⁻¹' e.source) ∩ {q | 0 ≤ q.1}) := by
      rw [hUeq]
      exact ⟨hy, hyU⟩
    obtain ⟨q, ⟨⟨hqD, hqe⟩, hq0⟩, rfl⟩ := h1
    refine ⟨q, hqD, hq0, rfl, ?_⟩
    rw [← hjΓ q, ← hee, e.left_inv hqe]
  refine ⟨⟨e.symm.restrOpen U hU, ⟨hy₀F ▸ e.map_source hy₀e, hxU⟩,
    hesymm.mono inter_subset_left, hes.mono inter_subset_left, flatPlaneProj_flatPlaneIncl, ?_⟩,
    ?_, fun y hy hys => ?_⟩
  · ext z
    constructor
    · rintro ⟨y, ⟨⟨hye, hyU⟩, hyF⟩, rfl⟩
      obtain ⟨q, -, hq0, -, hqe⟩ := hF y hyF hye hyU
      refine ⟨(e.symm.restrOpen U hU).map_source ⟨hye, hyU⟩, ?_⟩
      show flatPlaneIncl (flatPlaneProj (e.symm y)) = e.symm y ∧ 0 ≤ flatPlaneProj (e.symm y) 0
      rw [hqe, flatPlaneIncl_flatPlaneProj_eq_iff, flatPlaneProj_apply_zero]
      exact ⟨⟨rfl, rfl⟩, hq0⟩
    · rintro ⟨⟨hze, hzU⟩, hz1, hz2⟩
      have hze' : z ∈ e.source := hze
      have hzU' : e z ∈ U := hzU
      rw [flatPlaneIncl_flatPlaneProj_eq_iff] at hz1
      rw [flatPlaneProj_apply_zero] at hz2
      have hzj : j (π₀ z) = z := by
        ext i
        fin_cases i
        exacts [rfl, rfl, hz1.1.symm, hz1.2.symm]
      have hmem : e z ∈ G '' ((D ∩ j ⁻¹' e.source) ∩ {q | 0 ≤ q.1}) := by
        refine ⟨π₀ z, ⟨⟨heD hze', ?_⟩, hz2⟩, ?_⟩
        · show j (π₀ z) ∈ e.source
          rw [hzj]
          exact hze'
        · rw [← hjΓ (π₀ z), hzj, hee]
      rw [hUeq] at hmem
      exact ⟨e z, ⟨⟨e.map_source hze', hzU'⟩, hmem.1⟩, e.left_inv hze'⟩
  · show flatPlaneProj (e.symm (x : EuclideanSpace ℝ (Fin 3) × ℝ)) 0 = p₀.1
    rw [← hy₀F, e.left_inv hy₀e, flatPlaneProj_apply_zero]
    rfl
  · by_contra hgoal
    obtain ⟨q, hqD, -, hqy, hqe⟩ := hF y hy hys.1 hys.2
    refine hgoal ?_
    show (e.symm y 0, e.symm y 1) ∈ D ∧ G (e.symm y 0, e.symm y 1) = y
    rw [hqe]
    exact ⟨hqD, hqy⟩

/-- Near an end at height `e` where `F` is a half cylinder over the link `l`, on the side given
by the sign `σ`, there is a flattening chart in whose second coordinate `F` is parametrized by
the link. -/
theorem exists_halfPlaneChart_end
    {n : ℕ} {l : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e σ ε : ℝ}
    (hσ : σ * σ = 1)
    (hend : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, |z.2 - e| < ε →
      (z ∈ F ↔ z.1 ∈ l.carrier ∧ 0 ≤ σ * (z.2 - e)))
    {x : F} (hx : |x.1.2 - e| < ε) :
    ∃ (i : Fin n) (d : HalfPlaneChart flatPlaneIncl flatPlaneProj F x),
      flatPlaneProj (d.toFlat x) 0 = σ * (x.1.2 - e) ∧
      ∀ y ∈ F, y ∈ d.toFlat.source → (l i (d.toFlat y 1), y.2) = y := by
  have hσ' : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  obtain ⟨hxl, hxs⟩ := (hend _ hx).1 x.2
  obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hxl
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (l i q.2, e + σ * q.1) with hG
  set D : Set (ℝ × ℝ) := {q | |q.2 - s₀| < Real.pi ∧ |q.1| < ε} with hD
  have hDo : IsOpen D := (isOpen_lt (f := fun q : ℝ × ℝ => |q.2 - s₀|) (by fun_prop)
      continuous_const).inter
    (isOpen_lt (f := fun q : ℝ × ℝ => |q.1|) (by fun_prop) continuous_const)
  have hGs : ContDiff ℝ ∞ G :=
    ((l.contDiff i).comp contDiff_snd).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_fst))
  set u₀ : ℝ := σ * (x.1.2 - e) with hu₀
  have hu₀ε : |u₀| < ε := by rw [hu₀, abs_mul, hσ', one_mul]; exact hx
  have hGd : fderiv ℝ G (u₀, s₀) =
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (l i) s₀)).prod
        (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => l i q.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (l i) s₀)) (u₀, s₀) := by
      refine (((l.contDiff i).differentiable (by simp) s₀).hasDerivAt.hasFDerivAt.comp (u₀, s₀)
        hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    exact (h1.prodMk ((hasFDerivAt_fst.const_mul σ).const_add e)).fderiv
  have hinj : Function.Injective (fderiv ℝ G (u₀, s₀)) := by
    rw [hGd, injective_iff_map_eq_zero]
    intro v hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', Prod.mk_eq_zero, smul_eq_zero, smul_eq_mul,
      mul_eq_zero] at hv
    exact Prod.ext (hv.2.resolve_left fun h => by simp [h] at hσ)
      (hv.1.resolve_right (l.deriv_ne_zero i s₀))
  have himg : ∀ D' ⊆ D, IsOpen D' → ∃ U : Set (EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen U ∧ G '' (D' ∩ {q | 0 ≤ q.1}) = F ∩ U := by
    intro D' hD' hD'o
    set V' : Set (ℝ × ℝ) := {r | (σ * (r.2 - e), r.1) ∈ D'} with hV'
    have hV'o : IsOpen V' := hD'o.preimage (by fun_prop)
    obtain ⟨U, hU, hUeq⟩ := l.exists_isOpen_image_cylinderMap i s₀ le_rfl hV'o fun r hr => by
      have h := abs_lt.1 (hD' hr).1
      exact ⟨⟨by linarith [h.1], sub_lt_iff_lt_add'.1 h.2⟩, mem_univ _⟩
    refine ⟨U ∩ {z | |z.2 - e| < ε}, hU.inter (isOpen_lt (by fun_prop) continuous_const), ?_⟩
    ext z
    constructor
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      have hqe : |(G q).2 - e| < ε := by
        show |e + σ * q.1 - e| < ε
        rw [add_sub_cancel_left, abs_mul, hσ', one_mul]
        exact (hD' hq).2
      have hzU : G q ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ l.carrier} ∩ U := by
        rw [← hUeq]
        refine ⟨(q.2, e + σ * q.1), ?_, rfl⟩
        show (σ * (e + σ * q.1 - e), q.2) ∈ D'
        rwa [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
      refine ⟨(hend _ hqe).2 ⟨hzU.1, ?_⟩, hzU.2, hqe⟩
      show 0 ≤ σ * (e + σ * q.1 - e)
      rwa [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    · rintro ⟨hzF, hzU, hze⟩
      obtain ⟨hzl, hz0⟩ := (hend z hze).1 hzF
      have hz : z ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ l.carrier} ∩ U := ⟨hzl, hzU⟩
      rw [← hUeq] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      refine ⟨(σ * (r.2 - e), r.1), ⟨hr, hz0⟩, Prod.ext rfl ?_⟩
      show e + σ * (σ * (r.2 - e)) = r.2
      rw [← mul_assoc, hσ]
      ring
  obtain ⟨d, hd0, hdG⟩ := exists_halfPlaneChart_of_param (F := F) hDo
    (p₀ := (u₀, s₀)) ⟨by simpa using Real.pi_pos, hu₀ε⟩ hxs hGs.contDiffOn hinj himg
    (x := x) (Prod.ext hs₀.symm (by
      show x.1.2 = e + σ * (σ * (x.1.2 - e))
      rw [← mul_assoc, hσ]
      ring))
  refine ⟨i, d, hd0, fun y hy hys => Prod.ext ?_ rfl⟩
  exact (congrArg Prod.fst (hdG y hy hys).2 :)

/-- **The collar along a cylindrical end.**  If a surface with boundary is, near the height `e`,
the half cylinder over the link `l` on the side given by the sign `σ`, it has there a collar
contained in this band, on which the distance to the end is the collar coordinate and the circle
is run through as the link is. -/
theorem exists_cylinderEndCollar
    {l : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {e σ ε : ℝ}
    [ChartedSpace (EuclideanHalfSpace 2) F]
    (hsd : IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ))
    (hσ : σ * σ = 1) (hε : 0 < ε)
    (hend : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, |z.2 - e| < ε →
      (z ∈ F ↔ z.1 ∈ l.carrier ∧ 0 ≤ σ * (z.2 - e))) :
    ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      (∀ p, |(c p).1.2 - e| < ε) ∧
      (∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ ε / 4 →
        (c (a, Circle.exp θ)).1 = (l 0 θ, e + σ * halfLineCoord a)) ∧
      c '' {p | p.1.1 0 = 0} = {x : F | x.1.2 = e} := by
  have hσ' : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have hσσ : ∀ s : ℝ, σ * (e + σ * s - e) = s := fun s => by
    rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
  set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (l 0 q.2, e + σ * q.1) with hβ
  set U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {z | |z.2 - e| < ε} with hU
  have hband : ∀ s : ℝ, 0 ≤ s → s < ε → |e + σ * s - e| < ε := fun s h0 h1 => by
    rwa [add_sub_cancel_left, abs_mul, hσ', one_mul, abs_of_nonneg h0]
  have hβmem : ∀ s t, 0 ≤ s → s < ε → β (s, t) ∈ F ∩ U ∧ σ * ((β (s, t)).2 - e) = s := by
    intro s t h0 h1
    refine ⟨⟨(hend _ (hband s h0 h1)).2 ⟨Set.mem_iUnion.2 ⟨0, t, rfl⟩, ?_⟩, hband s h0 h1⟩,
      hσσ s⟩
    show 0 ≤ σ * (e + σ * s - e)
    rwa [hσσ]
  obtain ⟨c, hc, hci, hcr, hcv⟩ := hsd.exists_collar_of_strip_eq (β := β)
    (h := fun z => σ * (z.2 - e)) (U := U) hε (isOpen_lt (by fun_prop) continuous_const)
    (((l.contDiff 0).comp contDiff_snd).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_fst))).contDiffOn
    (fun s t => Prod.ext (l.periodic 0 t) rfl) hβmem
    (fun s t t' _ _ h => (l.injective (congrArg Prod.fst h)).2)
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    (fun x hx => by
      have h0 := ((hend x hx.2).1 hx.1).2
      refine ⟨h0, ?_, ?_⟩
      · calc σ * (x.2 - e) ≤ |σ * (x.2 - e)| := le_abs_self _
          _ < ε := by rw [abs_mul, hσ', one_mul]; exact hx.2
      obtain ⟨i, d, -, hd⟩ := exists_halfPlaneChart_end hσ hend (x := ⟨x, hx.1⟩) hx.2
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨d.toFlat.source, d.toFlat.open_source.mem_nhds d.mem_source,
        fun y => d.toFlat y 1,
        ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
          |>.comp_contDiffOn d.contDiffOn :), ?_⟩
      intro y hy
      refine Prod.ext (congrArg Prod.fst (hd y hy.1 hy.2) :) ?_
      show e + σ * (σ * (y.2 - e)) = y.2
      rw [← mul_assoc, hσ]
      ring)
  have hval : ∀ (a : EuclideanHalfSpace 1) (θ : ℝ), halfLineCoord a ≤ ε / 4 →
      (c (a, Circle.exp θ)).1 = (l 0 θ, e + σ * halfLineCoord a) := fun a θ ha => by
    rw [hcv _ ha]
    exact Prod.ext (eq_of_circleExp_eq (l.periodic 0) (Circle.exp_arg _)) rfl
  have hrange : ∀ p, |(c p).1.2 - e| < ε := fun p => by
    obtain ⟨s, h0, h1, hs⟩ := hcr p
    rw [hs]
    exact hband s h0 h1
  refine ⟨c, hc, hci, hrange, hval, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp0 : halfLineCoord p.1 = 0 := hp
    show (c p).1.2 = e
    rw [hcv p (by rw [hp0]; positivity), hp0]
    simp [hβ]
  · have hx' : x.1.2 = e := hx
    obtain ⟨hxl, -⟩ := (hend x.1 (by rw [hx', sub_self, abs_zero]; exact hε)).1 x.2
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hxl
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
    refine ⟨(halfLineMk 0, Circle.exp t), h0, Subtype.ext ?_⟩
    rw [hval _ _ (by rw [h0]; positivity), h0]
    exact Prod.ext ht (by simp [hx'])

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {k₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Near each end the surface of a link cobordism is a half cylinder over the link. -/
theorem exists_end_bands (S : LinkCobordism k₀ k₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, |z.2 - 0| < ε →
        (z ∈ S.surface ↔ z.1 ∈ k₀.carrier ∧ 0 ≤ (1 : ℝ) * (z.2 - 0))) ∧
      ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, |z.2 - 1| < ε →
        (z ∈ S.surface ↔ z.1 ∈ k₁.carrier ∧ 0 ≤ (-1 : ℝ) * (z.2 - 1)) := by
  obtain ⟨ε₀, hε₀, h₀⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, h₁⟩ := S.top'
  refine ⟨min (1 / 2) (min ε₀ ε₁), lt_min one_half_pos (lt_min hε₀ hε₁), min_le_left _ _,
    fun z hz => ?_, fun z hz => ?_⟩
  all_goals
    have hb := abs_lt.1 hz
    have hε2 := min_le_left (1 / 2 : ℝ) (min ε₀ ε₁)
    have hεi := min_le_right (1 / 2 : ℝ) (min ε₀ ε₁)
  · have h := (h₀ z.2 (by linarith [hb.2, min_le_left ε₀ ε₁])).1 z.1
    rw [Prod.mk.eta] at h
    rw [one_mul, sub_zero, ← h]
    exact ⟨fun hz' => ⟨hz'.1, hz'.2.1⟩, fun hz' => ⟨hz'.1, hz'.2, by linarith [hb.2]⟩⟩
  · have h := (h₁ z.2 (by linarith [hb.1, min_le_right ε₀ ε₁])).1 z.1
    rw [Prod.mk.eta] at h
    rw [← h]
    exact ⟨fun hz' => ⟨hz'.1, mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.2 hz'.2.2)⟩,
      fun hz' => ⟨hz'.1, by linarith [hb.1], by linarith [hz'.2]⟩⟩

/-- At a point strictly between the ends, a parametrization of the cobordism gives a flattening
chart of its surface which sends the point off the edge of the half-plane. -/
theorem exists_halfPlaneChart_interior (S : LinkCobordism k₀ k₁) {x : S.surface}
    (hx0 : 0 < x.1.2) (hx1 : x.1.2 < 1) :
    ∃ d : HalfPlaneChart flatPlaneIncl flatPlaneProj S.surface x,
      flatPlaneProj (d.toFlat x) 0 = 1 := by
  obtain ⟨V, χ, hχ, r, hr, hrx⟩ := S.exists_chart' x.1 x.2.1
  set a : ℝ × ℝ := r - (1, 0) with ha
  set W : Set (ℝ × ℝ) := V ∩ χ ⁻¹' {z | 0 < z.2 ∧ z.2 < 1} with hW
  have hWo : IsOpen W := hχ.contDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))
  have hrW : r ∈ W := ⟨hr, by rw [mem_preimage, hrx]; exact ⟨hx0, hx1⟩⟩
  set D : Set (ℝ × ℝ) := {q | q + a ∈ W} ∩ {q | 0 < q.1} with hD
  have hp : ((1 : ℝ), (0 : ℝ)) + a = r := by rw [ha]; abel
  have hG : ContDiffOn ℝ ∞ (fun q => χ (q + a)) D :=
    (hχ.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn) fun q hq => hq.1.1
  have hinj : Function.Injective (fderiv ℝ (fun q => χ (q + a)) (1, 0)) := by
    rw [fderiv_comp_add_right, hp]
    exact hχ.injective_fderiv hr
  have himg : ∀ D' ⊆ D, IsOpen D' → ∃ U : Set (EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen U ∧ (fun q => χ (q + a)) '' (D' ∩ {q | 0 ≤ q.1}) = S.surface ∩ U := by
    intro D' hD' hD'o
    obtain ⟨U, hU, hUeq⟩ := hχ.exists_isOpen_image (V' := {w | w - a ∈ D'})
      (fun w hw => by simpa using (hD' hw).1.1) (hD'o.preimage (by fun_prop))
    refine ⟨U ∩ {z | 0 < z.2 ∧ z.2 < 1}, hU.inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)), ?_⟩
    ext z
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      have h1 : χ (q + a) ∈ S.carrier ∩ U := by
        rw [← hUeq]
        exact ⟨q + a, by simpa using hq, rfl⟩
      have h2 := (hD' hq).1.2
      exact ⟨⟨h1.1, h2.1.le, h2.2.le⟩, h1.2, h2⟩
    · rintro ⟨hzF, hzU, -⟩
      have h1 : z ∈ S.carrier ∩ U := ⟨hzF.1, hzU⟩
      rw [← hUeq] at h1
      obtain ⟨w, hw, rfl⟩ := h1
      refine ⟨w - a, ⟨hw, ?_⟩, by simp⟩
      exact le_of_lt (show 0 < (w - a).1 from (hD' hw).2)
  obtain ⟨d, hd, -⟩ := exists_halfPlaneChart_of_param (F := S.surface) (x := x)
    ((hWo.preimage (f := fun q : ℝ × ℝ => q + a) (by fun_prop)).inter
      (isOpen_lt continuous_const continuous_fst))
    (p₀ := ((1 : ℝ), (0 : ℝ)))
    ⟨show ((1 : ℝ), (0 : ℝ)) + a ∈ W from hp ▸ hrW, show (0 : ℝ) < 1 from one_pos⟩
    zero_le_one hG hinj himg (by rw [hp, hrx])
  exact ⟨d, hd⟩

/-- **The surface of a link cobordism is a smooth surface with boundary.**  It carries an atlas
modelled on the half-plane for which it is a smooth domain of `ℝ³ × ℝ` with injective
differential of the inclusion, and its boundary consists of its points at the two ends. -/
theorem exists_chartedSpace (S : LinkCobordism k₀ k₁) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) S.surface,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ S.surface ∧
      Manifold.IsSmoothDomain (𝓡∂ 2)
        (Subtype.val : S.surface → EuclideanSpace ℝ (Fin 3) × ℝ) ∧
      (∀ x : S.surface, Function.Injective (mfderiv (𝓡∂ 2)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (Subtype.val : S.surface → EuclideanSpace ℝ (Fin 3) × ℝ) x)) ∧
      (𝓡∂ 2).boundary S.surface =
        Subtype.val ⁻¹' {z : EuclideanSpace ℝ (Fin 3) × ℝ | z.2 = 0 ∨ z.2 = 1} := by
  obtain ⟨ε, hε, hε2, h₀, h₁⟩ := S.exists_end_bands
  refine exists_chartedSpace_of_halfPlaneChart (ι := flatPlaneIncl) (π := flatPlaneProj)
    fun x => ?_
  by_cases hx0 : x.1.2 = 0
  · obtain ⟨-, d, hd, -⟩ := exists_halfPlaneChart_end (one_mul (1 : ℝ)) h₀ (x := x)
      (by rw [hx0, sub_zero, abs_zero]; exact hε)
    exact ⟨d, by simp [hd, hx0]⟩
  by_cases hx1 : x.1.2 = 1
  · obtain ⟨-, d, hd, -⟩ := exists_halfPlaneChart_end (by norm_num) h₁ (x := x)
      (by rw [hx1, sub_self, abs_zero]; exact hε)
    exact ⟨d, by simp [hd, hx1]⟩
  obtain ⟨d, hd⟩ := S.exists_halfPlaneChart_interior
    (lt_of_le_of_ne x.2.2.1 (Ne.symm hx0)) (lt_of_le_of_ne x.2.2.2 hx1)
  exact ⟨d, by simp [hd, hx0, hx1]⟩

end LinkCobordism

end Knot

/-
Heegaard tori with a collar over the plane, and the crossings of straight circles on them.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold3.ProjectiveChart
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Heegaard tori with a collar over the plane

A collar of a Heegaard torus is often given by a formula in two real angles and a third coordinate,
that is, as a map of `ℝ³` with the translations by `2 π` in the first two coordinates as its
identifications.  Then the torus of two angles is a complex structure on the Heegaard surface, and
two straight circles cross in the three-manifold wherever they meet with different slopes.

## Main definitions

* `FloerAnalysis.LensDiagram.IsPlaneCollar o H₁ H₂ K`: the map `K` of `ℝ³` is such a collar.
* `FloerAnalysis.LensDiagram.inclusion K`: the torus of two angles as the Heegaard torus.

## Main results

* `FloerAnalysis.LensDiagram.IsPlaneCollar.isSurfaceComplexStructure`: the complex structure.
* `FloerAnalysis.LensDiagram.IsPlaneCollar.exists_isHeegaardCrossing`: the crossings.
-/

open scoped Manifold Real ContDiff Topology
open Set Function Filter Module HeegaardFloer

noncomputable section

namespace FloerAnalysis.LensDiagram

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of a surface times a line. -/
private abbrev JS : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) :=
  ModelWithCorners.prod (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ)

/-- The plane times the line as space. -/
def space : (ℂ × ℝ) →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.1.re, w.1.im, w.2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c w => by ext i; fin_cases i <;> simp }

/-- The coordinates of a point of space. -/
theorem space_apply (w : ℂ × ℝ) : space w = !₂[w.1.re, w.1.im, w.2] := rfl

/-- The two angles of a point of the torus. -/
def angles (P : AngleTorus) : ℂ := ((P.1 : ℂ).arg : ℂ) + ((P.2 : ℂ).arg : ℂ) * Complex.I

/-- The point with these two angles. -/
theorem proj_angles (P : AngleTorus) : AngleTorus.proj (angles P) = P :=
  Prod.ext (by simp [AngleTorus.proj, AngleTorus.mk, angles, Circle.exp_arg])
    (by simp [AngleTorus.proj, AngleTorus.mk, angles, Circle.exp_arg])

variable {M : Type*} [TopologicalSpace M]

/-- The collar of the torus of two angles given by a map of space. -/
def collar (K : E3 → M) (q : AngleTorus × ℝ) : M := K (space (angles q.1, q.2))

/-- The torus of two angles as a surface, given by a map of space. -/
def inclusion (K : E3 → M) (P : AngleTorus) : M := collar K (P, 0)

variable [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- The map `K` of space is a *collar over the plane* of the Heegaard torus `H₁ ∩ H₂`: it
preserves orientation, two points have one image exactly when their first two coordinates differ
by multiples of `2 π` and their third ones agree, the third coordinate is negative on the side of
`H₁` and positive on that of `H₂`, and the Heegaard torus is covered. -/
structure IsPlaneCollar (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M) (K : E3 → M) :
    Prop where
  /-- The two sides form a Heegaard splitting of genus one. -/
  splitting : Manifold3.IsHeegaardSplitting 1 H₁ H₂
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ K
  /-- The map preserves orientation. -/
  preserves : (Manifold.Orientation.euclidean 3).Preserves o K
  /-- The fibres of the map. -/
  eq_iff : ∀ v w : ℂ × ℝ, K (space v) = K (space w) ↔
    AngleTorus.proj v.1 = AngleTorus.proj w.1 ∧ v.2 = w.2
  /-- The side of the lower handlebody. -/
  mem_lower : ∀ v, K v ∈ H₁ ↔ v 2 ≤ 0
  /-- The side of the upper handlebody. -/
  mem_upper : ∀ v, K v ∈ H₂ ↔ 0 ≤ v 2
  /-- The Heegaard torus is covered. -/
  subset_range : H₁ ∩ H₂ ⊆ range K

namespace IsPlaneCollar

variable {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {K : E3 → M}

/-- The collar over the plane. -/
theorem collar_proj (h : IsPlaneCollar o H₁ H₂ K) (w : ℂ) (t : ℝ) :
    collar K (AngleTorus.proj w, t) = K (space (w, t)) :=
  (h.eq_iff _ _).2 ⟨proj_angles _, rfl⟩

/-- The torus over the plane. -/
theorem inclusion_proj (h : IsPlaneCollar o H₁ H₂ K) (w : ℂ) :
    inclusion K (AngleTorus.proj w) = K (space (w, 0)) := h.collar_proj w 0

/-- The collar is injective. -/
theorem collar_injective (h : IsPlaneCollar o H₁ H₂ K) : Injective (collar K) := fun q q' e => by
  have := (h.eq_iff _ _).1 e
  simp only [proj_angles] at this
  exact Prod.ext this.1 this.2

/-- Near a point the collar is the map of space read in the chart. -/
theorem collar_eventuallyEq (h : IsPlaneCollar o H₁ H₂ K) (q : AngleTorus × ℝ) :
    K ∘ (fun w : ℂ × ℝ => space (w + (angles q.1, 0))) ∘ extChartAt JS q =ᶠ[𝓝 q] collar K := by
  have hs : Prod.fst ⁻¹' (chartAt ℂ q.1).source ∈ 𝓝 q :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt ℂ q.1).open_source.mem_nhds (mem_chart_source ℂ q.1))
  filter_upwards [hs] with z hz
  have hχ : extChartAt JS q z = (chartAt ℂ q.1 z.1, z.2) := by simp [chartAt_self_eq]
  simp only [comp_apply, hχ, Prod.mk_add_mk, add_zero]
  rw [← h.collar_proj]
  exact congrArg (fun p => collar K (p, z.2))
    ((AngleTorus.chart_symm_eq_proj q.1 _).symm.trans ((chartAt ℂ q.1).left_inv hz))

/-- The chart read in space. -/
private theorem hasMFDerivAt_chart (q : AngleTorus × ℝ) :
    HasMFDerivAt JS (𝓡 3) ((fun w : ℂ × ℝ => space (w + (angles q.1, 0))) ∘ extChartAt JS q) q
      space := by
  have hp : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E3) (fun w : ℂ × ℝ => space (w + (angles q.1, 0)))
      (extChartAt JS q q) space :=
    ((hasFDerivAt_comp_add_right _).2 space.hasFDerivAt).hasMFDerivAt
  have hχ : HasMFDerivAt JS 𝓘(ℝ, ℂ × ℝ) (extChartAt JS q) q
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
    have h := ((contMDiffAt_extChartAt (I := JS) (x := q) (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  exact hp.comp q hχ

/-- The collar is smooth. -/
theorem contMDiff_collar (h : IsPlaneCollar o H₁ H₂ K) : ContMDiff JS (𝓡 3) ∞ (collar K) :=
  fun q => by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (h.collar_eventuallyEq q).symm
    refine h.contMDiff.contMDiffAt.comp q (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) q ?_
      contMDiffAt_extChartAt)
    exact (space.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.contMDiffAt

variable {oS : Manifold.Orientation 𝓘(ℝ, ℂ) AngleTorus} {oR : Manifold.Orientation 𝓘(ℝ) ℝ}

/-- The collar preserves orientation. -/
theorem preserves_collar (h : IsPlaneCollar o H₁ H₂ K)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hoR : ∀ t, oR.toFun t =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) :
    (oS.prod oR).Preserves o (collar K) := fun q => by
  have hd := hasMFDerivAt_chart q
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
    (Manifold.Orientation.PreservesAt.comp (h.preserves _) ?_
      (h.contMDiff.mdifferentiable (by simp) _) hd.mdifferentiableAt) (h.collar_eventuallyEq q)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) (by simp)
    finrank_euclideanSpace_fin
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (Diag.prod_orientation_eq hoS hoR (by simp) q) (Basis.orientation_reindex _ _).symm ?_
  rw [hd.mfderiv]
  have e : (fun i : Fin 3 =>
      space (((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) i)) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
    funext i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [space_apply, Basis.reindex_apply, e0, e1, e2, Basis.prod_apply,
        Complex.coe_basisOneI]
  exact one_pos.trans_eq ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_self.symm.trans
    (congrArg _ e.symm))

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar (h : IsPlaneCollar o H₁ H₂ K) :
    IsLocalDiffeomorph JS (𝓡 3) ∞ (collar K) := fun q => by
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation AngleTorus
  obtain ⟨A, hA, -⟩ := h.preserves_collar hoS (oR := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) q
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h.contMDiff_collar y) ?_
  rw [show ⇑(mfderiv JS (𝓡 3) (collar K) q) = ⇑A from funext fun v => (hA v).symm]
  exact A.bijective

/-- **The complex structure.**  The torus of two angles is a complex structure on the Heegaard
torus. -/
theorem isSurfaceComplexStructure (h : IsPlaneCollar o H₁ H₂ K) :
    IsSurfaceComplexStructure o 1 H₁ H₂ (inclusion K) := by
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation AngleTorus
  refine Diag.isSurfaceComplexStructure_of_collar o hoS
    (oR := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) h.isLocalDiffeomorph_collar h.collar_injective
    (h.preserves_collar hoS fun _ => rfl) h.splitting (fun p t => h.mem_lower _)
    (fun p t => h.mem_upper _) fun x hx => ?_
  obtain ⟨v, rfl⟩ := h.subset_range hx
  have hv : v 2 = 0 := le_antisymm ((h.mem_lower v).1 hx.1) ((h.mem_upper v).1 hx.2)
  refine ⟨AngleTorus.proj ⟨v 0, v 1⟩, (h.inclusion_proj _).trans (congrArg K ?_)⟩
  ext i
  fin_cases i <;> simp [space_apply, hv]

/-- Equal angles less than a turn apart. -/
private theorem eq_of_exp_eq {a b : ℝ} (hab : |a - b| < 2 * π)
    (he : Circle.exp a = Circle.exp b) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rw [show a - b = m * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have h2 : |m| < 1 := by exact_mod_cast h1
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 h2
  simpa using hm

/-- The chart of a crossing over the plane: the axes go along two straight lines. -/
private def axes (w u v : ℂ) (R σ : ℝ) (z : E3) : ℂ × ℝ :=
  (w + ((R * Manifold3.shrink (z 0)) • u + (σ * (R * Manifold3.shrink (z 1))) • v), z 2)

/-- The derivative of the chart of a crossing over the plane. -/
private theorem exists_hasFDerivAt_axes (w u v : ℂ) {R σ : ℝ} (hR : 0 < R) (z : E3) :
    ContDiffAt ℝ ∞ (axes w u v R σ) z ∧ ∃ (L : E3 →L[ℝ] ℂ × ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧
      HasFDerivAt (axes w u v R σ) L z ∧ L (EuclideanSpace.single 0 1) = (a • u, 0) ∧
      L (EuclideanSpace.single 1 1) = ((σ * b) • v, 0) ∧
      L (EuclideanSpace.single 2 1) = (0, 1) := by
  set g : Fin 3 → ℝ := fun i => R * (1 / ((1 + z i ^ 2) * √(1 + z i ^ 2))) with hg
  have hr : ∀ i : Fin 3, HasFDerivAt (fun z : E3 => R * Manifold3.shrink (z i))
      (g i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) z := fun i =>
    HasDerivAt.comp_hasFDerivAt (h₂ := fun x => R * Manifold3.shrink x) (f := fun w : E3 => w i) z
      ((Manifold3.hasDerivAt_shrink (z i)).const_mul R)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : E3 => R * Manifold3.shrink (z i) := fun i =>
    contDiff_const.mul (Manifold3.contDiff_shrink.comp
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff)
  have hpos : ∀ i, 0 < g i := fun i => by
    simp only [hg]
    positivity
  refine ⟨((contDiff_const.add (((hc 0).smul contDiff_const).add
    ((contDiff_const.mul (hc 1)).smul contDiff_const))).prodMk
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff).contDiffAt, _, g 0, g 1, hpos 0, hpos 1,
    ((((hr 0).smul_const u).add (((hr 1).const_mul σ).smul_const v)).const_add w).prodMk
      (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt, ?_, ?_, ?_⟩ <;> simp

/-- **The crossings.**  Where two straight circles of the torus meet with different slopes they
cross in the three-manifold. -/
theorem exists_isHeegaardCrossing (h : IsPlaneCollar o H₁ H₂ K) {α β : Circle → AngleTorus}
    (hα : Continuous α) (hαi : Injective α) (hβ : Continuous β) (hβi : Injective β)
    {w u v : ℂ} {s t : Circle} (ha : ∀ θ : ℝ, α (s * Circle.exp θ) = AngleTorus.proj (w + θ • u))
    (hb : ∀ θ : ℝ, β (t * Circle.exp θ) = AngleTorus.proj (w + θ • v))
    (huv : u.re * v.im - u.im * v.re ≠ 0) :
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing o H₁ H₂ (inclusion K ∘ α) (inclusion K ∘ β) s t ε := by
  have hS := h.isSurfaceComplexStructure
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * (u.re * v.im - u.im * v.re) := by
    rcases huv.lt_or_gt with hlt | hgt
    · exact ⟨-1, by simpa using hlt⟩
    · exact ⟨1, by simpa using hgt⟩
  set σ : ℝ := ((ε : ℤ) : ℝ) with hσ
  have hσ1 : |σ| = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [hσ, h]
  have hσ2 : σ * σ = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [hσ, h]
  set N : ℝ := 1 + ‖u‖ + ‖v‖ with hN
  have hN1 : 1 ≤ N := by have := norm_nonneg u; have := norm_nonneg v; linarith
  have hR : 0 < N⁻¹ := inv_pos.2 (one_pos.trans_le hN1)
  have hr : ∀ x, |N⁻¹ * Manifold3.shrink x| < 1 := fun x => by
    rw [abs_mul, abs_of_pos hR]
    exact mul_lt_one_of_nonneg_of_lt_one_right (inv_le_one_of_one_le₀ hN1) (abs_nonneg _)
      (Manifold3.abs_shrink_lt_one x)
  have hs : ∀ x, 0 ≤ x * Manifold3.shrink x := fun x =>
    Manifold3.mul_nonneg_of_shrink_mul_nonneg (mul_self_nonneg _)
  set A := axes w u v N⁻¹ σ with hA
  have hemb : ∀ γ : Circle → AngleTorus, Continuous γ → Injective γ →
      Topology.IsEmbedding (inclusion K ∘ γ) ∧ range (inclusion K ∘ γ) ⊆ H₁ ∩ H₂ := fun γ hγ hγi =>
    ⟨((hS.contMDiff.continuous.comp hγ).isClosedEmbedding
      (hS.isEmbedding.injective.comp hγi)).isEmbedding,
      (range_comp_subset_range _ _).trans hS.range_eq.le⟩
  have hx : ∀ x : ℝ, K (space (A !₂[x, 0, 0])) =
      inclusion K (α (s * Circle.exp (N⁻¹ * Manifold3.shrink x))) := fun x => by
    rw [ha, h.inclusion_proj]
    simp [hA, axes, Manifold3.shrink_zero]
  have hy : ∀ y : ℝ, K (space (A !₂[0, y, 0])) =
      inclusion K (β (t * Circle.exp (σ * (N⁻¹ * Manifold3.shrink y)))) := fun y => by
    rw [hb, h.inclusion_proj]
    simp [hA, axes, Manifold3.shrink_zero]
  have h0 : (0 : E3) = !₂[(0 : ℝ), 0, 0] := by ext k; fin_cases k <;> simp
  refine ⟨ε, ⟨inferInstance, 1, h.splitting⟩, (hemb α hα hαi).1, (hemb β hβ hβi).1,
    (hemb α hα hαi).2, (hemb β hβ hβi).2, fun z => K (space (A z)), fun z => ?_,
    fun z z' e => ?_, fun z => ?_, ?_, ?_, fun z => h.mem_lower _, fun z => h.mem_upper _,
    fun x => ⟨_, (hr x).trans (by linarith [Real.pi_gt_three]), ?_, hx x⟩,
    fun y => ⟨_, ?_, ?_, hy y⟩⟩
  · exact h.contMDiff.contMDiffAt.comp z
      (space.contDiff.contDiffAt.comp z (exists_hasFDerivAt_axes w u v hR z).1).contMDiffAt
  · obtain ⟨e1, e2⟩ := (h.eq_iff _ _).1 e
    set a := N⁻¹ * Manifold3.shrink (z 0)
    set b := σ * (N⁻¹ * Manifold3.shrink (z 1))
    set a' := N⁻¹ * Manifold3.shrink (z' 0)
    set b' := σ * (N⁻¹ * Manifold3.shrink (z' 1))
    have hb : ∀ c : ℝ, |N⁻¹ * Manifold3.shrink c| ≤ N⁻¹ := fun c => by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le (Manifold3.abs_shrink_lt_one c).le
    have hσb : ∀ c : ℝ, |σ * (N⁻¹ * Manifold3.shrink c)| ≤ N⁻¹ := fun c => by
      rw [abs_mul, hσ1, one_mul]
      exact hb c
    have hnear : ∀ x y : ℝ, |x| ≤ ‖u‖ → |y| ≤ ‖v‖ → |a * x + b * y - (a' * x + b' * y)| < 2 * π :=
      fun x y hx hy => by
        have h1 : ∀ c d : ℝ, |c| ≤ N⁻¹ → |d| ≤ N⁻¹ → |c * x + d * y| ≤ 1 := fun c d hc hd => by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          calc |c| * |x| + |d| * |y| ≤ N⁻¹ * ‖u‖ + N⁻¹ * ‖v‖ := by gcongr
            _ ≤ N⁻¹ * N := by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (by linarith) hR.le
            _ = 1 := inv_mul_cancel₀ (by linarith)
        refine (abs_sub _ _).trans_lt ?_
        linarith [h1 a b (hb _) (hσb _), h1 a' b' (hb _) (hσb _), Real.pi_gt_three]
    have er := eq_of_exp_eq (by
      have := hnear u.re v.re (Complex.abs_re_le_norm u) (Complex.abs_re_le_norm v)
      simpa [hA, axes] using this) (congrArg Prod.fst e1)
    have ei := eq_of_exp_eq (by
      have := hnear u.im v.im (Complex.abs_im_le_norm u) (Complex.abs_im_le_norm v)
      simpa [hA, axes] using this) (congrArg Prod.snd e1)
    simp only [hA, axes, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, add_right_inj] at er ei e2
    have ea : a = a' := sub_eq_zero.1 ((mul_eq_zero.1 (show (a - a') *
      (u.re * v.im - u.im * v.re) = 0 by linear_combination v.im * er - v.re * ei)).resolve_right
      huv)
    have eb : b = b' := sub_eq_zero.1 ((mul_eq_zero.1 (show (b - b') *
      (u.re * v.im - u.im * v.re) = 0 by linear_combination u.re * ei - u.im * er)).resolve_right
      huv)
    have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ1
    ext i
    fin_cases i
    · exact Manifold3.shrink_injective (mul_left_cancel₀ hR.ne' ea)
    · exact Manifold3.shrink_injective (mul_left_cancel₀ hR.ne' (mul_left_cancel₀ hσ0 eb))
    · exact e2
  · have hd := (exists_hasFDerivAt_axes w u v hR (σ := σ) z)
    obtain ⟨hcd, L, a, b, ha0, hb0, hL, L0, L1, L2⟩ := hd
    have hm : HasMFDerivAt (𝓡 3) (𝓡 3) (fun z => space (A z)) z (space.comp L) :=
      (space.hasFDerivAt.comp z hL).hasMFDerivAt
    refine Manifold.Orientation.PreservesAt.comp (h.preserves _) ?_
      (h.contMDiff.mdifferentiable (by simp) _) hm.mdifferentiableAt
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Basis.orientation_reindex _ _).symm
      (Basis.orientation_reindex _ _).symm ?_
    rw [hm.mfderiv]
    have e : (fun i => (space.comp L) ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
        ![space (a • u, 0), space ((σ * b) • v, 0), space (0, 1)] := by
      funext i
      fin_cases i <;> simp [L0, L1, L2]
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![space (a • u, 0), space ((σ * b) • v, 0), space (0, 1)] := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, space_apply]
      nlinarith [mul_pos (mul_pos ha0 hb0) hε]
    exact hdet.trans_eq (congrArg _ e.symm)
  · rw [h0]
    exact (hx 0).trans (by simp [Manifold3.shrink_zero])
  · rw [h0]
    exact (hy 0).trans (by simp [Manifold3.shrink_zero])
  · rw [mul_left_comm]
    exact mul_nonneg hR.le (hs x)
  · rw [abs_mul, hσ1, one_mul]
    exact (hr y).trans (by linarith [Real.pi_gt_three])
  · calc (0 : ℝ) ≤ N⁻¹ * (y * Manifold3.shrink y) :=
          mul_nonneg hR.le (hs y)
      _ = _ := by linear_combination (-(N⁻¹ * (y * Manifold3.shrink y))) * hσ2

end IsPlaneCollar

end FloerAnalysis.LensDiagram

end

/-
The complement of the core of an embedded solid torus in a 3-manifold.
-/
import Canon.Lemmas.Knot.OpenTube
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The complement of the core of an embedded solid torus

Let `ν` be a continuous injective map of the solid torus `S¹ × D²` into a Hausdorff space charted
on Euclidean `3`-space.  The complement of the image of the core circle `S¹ × {0}` is
homeomorphic to the interior of the complement of the image of the open solid torus of half the
thickness (`Knot.TubeCore.nonempty_homeomorph_compl_core_interior_compl_half`).

The map `(z, w) ↦ ν (z, w / (1 + ‖w‖))` of `S¹ × ℂ`, the open tube `Knot.TubeCore.openTube ν`, is
continuous and injective, so it is an open embedding by invariance of domain
(`Knot.TubeCore.isOpenEmbedding_openTube`); its closed unit tube is the image under `ν` of the
solid torus of radius `1 / 2`, and the radial push of
`Knot.OpenTube.nonempty_homeomorph_compl_core` applies.
-/

open Set Metric Topology Module

namespace Knot.TubeCore

/-- The radial map `w ↦ w / (1 + ‖w‖)` of the complex plane into the open unit disc. -/
noncomputable def discSqueeze (w : ℂ) : ℂ := (1 + ‖w‖)⁻¹ • w

/-- The norm of a squeezed point. -/
theorem norm_discSqueeze (w : ℂ) : ‖discSqueeze w‖ = ‖w‖ / (1 + ‖w‖) := by
  have hpos : 0 < 1 + ‖w‖ := by positivity
  rw [discSqueeze, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_eq_div]

/-- The squeeze maps the plane into the open unit disc. -/
theorem norm_discSqueeze_lt_one (w : ℂ) : ‖discSqueeze w‖ < 1 := by
  have hpos : 0 < 1 + ‖w‖ := by positivity
  rw [norm_discSqueeze, div_lt_one hpos]
  linarith

/-- The squeeze is continuous. -/
theorem continuous_discSqueeze : Continuous discSqueeze := by
  have hd : ∀ w : ℂ, 1 + ‖w‖ ≠ 0 := fun w => by positivity
  unfold discSqueeze
  fun_prop (disch := exact hd _)

/-- The squeeze is injective. -/
theorem discSqueeze_injective : Function.Injective discSqueeze := by
  intro w w' h
  have hpos : ∀ a : ℂ, 0 < 1 + ‖a‖ := fun a => by positivity
  have hn : ‖w‖ / (1 + ‖w‖) = ‖w'‖ / (1 + ‖w'‖) := by
    rw [← norm_discSqueeze, ← norm_discSqueeze, h]
  have ht : ‖w‖ = ‖w'‖ := by
    rw [div_eq_div_iff (hpos w).ne' (hpos w').ne'] at hn
    linarith
  unfold discSqueeze at h
  rw [← ht] at h
  exact smul_right_injective ℂ (inv_ne_zero (hpos w).ne') h

/-- Every point `v` of the open unit disc is the squeeze of `v / (1 - ‖v‖)`. -/
theorem discSqueeze_inv_smul {v : ℂ} (hv : ‖v‖ < 1) : discSqueeze ((1 - ‖v‖)⁻¹ • v) = v := by
  have h1 : 0 < 1 - ‖v‖ := by linarith
  have hn : ‖(1 - ‖v‖)⁻¹ • v‖ = ‖v‖ / (1 - ‖v‖) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_eq_div]
  have h2 : 1 + ‖v‖ / (1 - ‖v‖) = (1 - ‖v‖)⁻¹ := by
    field_simp
    ring
  rw [discSqueeze, hn, h2, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

variable {M : Type*} [TopologicalSpace M] {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- The open tube of a map `ν` of the solid torus `S¹ × D²`: the map
`(z, w) ↦ ν (z, w / (1 + ‖w‖))` of `S¹ × ℂ`, onto the image of the open solid torus. -/
noncomputable def openTube (ν : Circle × closedBall (0 : ℂ) 1 → M) (q : Circle × ℂ) : M :=
  ν (q.1, ⟨discSqueeze q.2, mem_closedBall_zero_iff.2 (norm_discSqueeze_lt_one q.2).le⟩)

/-- The open tube of a continuous map of the solid torus is continuous. -/
theorem continuous_openTube (hν : Continuous ν) : Continuous (openTube ν) :=
  hν.comp (continuous_fst.prodMk ((continuous_discSqueeze.comp continuous_snd).subtype_mk _))

omit [TopologicalSpace M] in
/-- The open tube of an injective map of the solid torus is injective. -/
theorem openTube_injective (hinj : Function.Injective ν) : Function.Injective (openTube ν) := by
  intro q q' hqq
  have h2 := hinj hqq
  rw [Prod.mk.injEq] at h2
  exact Prod.ext h2.1 (discSqueeze_injective (congrArg Subtype.val h2.2))

/-- **Invariance of domain for tubes.** The open tube of a continuous injective map of the solid
torus into a space charted on Euclidean `3`-space is an open embedding: the image of the open
solid torus is open. -/
theorem isOpenEmbedding_openTube [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hν : Continuous ν)
    (hinj : Function.Injective ν) : IsOpenEmbedding (openTube ν) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex]
  have hjo : IsOpenMap (openTube ν) :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3)) hdim continuous_id Function.injective_id
      (fun q => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) q.1).prod (OpenPartialHomeomorph.refl ℂ),
        by simp⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_openTube hν) (openTube_injective hinj)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_openTube hν)
    (openTube_injective hinj) hjo

omit [TopologicalSpace M] in
/-- The core of the open tube of `ν` is the image under `ν` of the core circle. -/
theorem image_openTube_core :
    openTube ν '' {q | q.2 = 0} = ν '' {p | (p.2 : ℂ) = 0} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    refine ⟨_, ?_, rfl⟩
    show discSqueeze q.2 = 0
    rw [hq', discSqueeze, smul_zero]
  · rintro ⟨p, hp, rfl⟩
    have hp' : (p.2 : ℂ) = 0 := hp
    refine ⟨(p.1, 0), rfl, ?_⟩
    show ν (p.1, ⟨discSqueeze 0, _⟩) = ν p
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    show discSqueeze 0 = (p.2 : ℂ)
    rw [hp', discSqueeze, smul_zero]

omit [TopologicalSpace M] in
/-- The open unit tube of the open tube of `ν` is the image under `ν` of the open solid torus of
radius `1 / 2`. -/
theorem image_openTube_unitTube :
    openTube ν '' {q | ‖q.2‖ < 1} = ν '' {p | ‖(p.2 : ℂ)‖ < 1 / 2} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : ‖q.2‖ < 1 := hq
    refine ⟨_, ?_, rfl⟩
    show ‖discSqueeze q.2‖ < 1 / 2
    rw [norm_discSqueeze, div_lt_iff₀ (by positivity)]
    linarith [norm_nonneg q.2]
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖(p.2 : ℂ)‖ < 1 / 2 := hp
    have h1 : 0 < 1 - ‖(p.2 : ℂ)‖ := by linarith
    refine ⟨(p.1, (1 - ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ)), ?_, ?_⟩
    · show ‖(1 - ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ)‖ < 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_eq_div, div_lt_one h1]
      linarith
    · show ν (p.1, ⟨discSqueeze ((1 - ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ)), _⟩) = ν p
      congr 1
      exact Prod.ext rfl (Subtype.ext (discSqueeze_inv_smul (by linarith)))

/-- **The complement of the core is the interior of the exterior of the half tube.** Let `ν` be a
continuous injective map of the solid torus `S¹ × D²` into a Hausdorff space charted on Euclidean
`3`-space. The complement of the image of the core circle is homeomorphic to the interior of the
complement of the image of the open solid torus of radius `1 / 2`. -/
theorem nonempty_homeomorph_compl_core_interior_compl_half [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hν : Continuous ν)
    (hinj : Function.Injective ν) :
    Nonempty (↥(ν '' {p | (p.2 : ℂ) = 0})ᶜ ≃ₜ
      ↥(interior (ν '' {p | ‖(p.2 : ℂ)‖ < 1 / 2})ᶜ)) := by
  have hj := isOpenEmbedding_openTube hν hinj
  rw [← image_openTube_core, ← image_openTube_unitTube,
    OpenTube.interior_compl_image_unitTube hj]
  exact OpenTube.nonempty_homeomorph_compl_core hj

end Knot.TubeCore

/-
Knot exteriors from embedded solid tori.
-/
import Canon.Knot.Exterior
import Canon.Lemmas.Knot.SolidTorusOpen
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.Lemmas.TopManifold.GlueCobordism

/-!
# Knot exteriors from embedded solid tori

`Knot.IsExterior` removes an open solid torus with a collar.  The books remove the interior of an
embedded solid torus and say that a 3-manifold with boundary remains.  By the collar theorem the
two descriptions agree.

## Main results

* `Knot.isExterior_iff_exists_isEmbedding`: an exterior of a knot is a 3-manifold that remains when
  the interior of an embedded solid torus about the knot is removed.
-/

open Set Metric Topology Function unitInterval
open scoped NNReal

namespace Knot

variable {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- If the sphere without the interior of an embedded solid torus is a 3-manifold, the points of the
boundary of the solid torus are boundary points of it. -/
theorem mem_boundary_compl_openSolidTorus (hν : Continuous ν)
    (hE : TopManifold.IsTopologicalManifold 3 ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ)
    {x : ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ} {p : Circle × closedBall (0 : ℂ) 1} (hp : ν p = x) :
    x ∈ TopManifold.boundary 3 ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ := by
  obtain ⟨Φ, hΦ⟩ | ⟨_, hΦ⟩ := hE.2.2 x
  · let g : Φ.source → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y => y.1.1
    have hg : IsOpenMap g := Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id)
      continuous_id injective_id (fun y => by
        have : Nonempty Φ.source := ⟨y⟩
        exact ⟨(Φ.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ,
          by simp⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (by fun_prop) (Subtype.val_injective.comp Subtype.val_injective)
    let c : I → Circle × closedBall (0 : ℂ) 1 := fun t => (p.1, ⟨(t : ℝ) • (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)⟩)
    have hc : Continuous c := by fun_prop
    have h1 : c ⁻¹' (ν ⁻¹' range g) ∈ 𝓝 1 :=
      ((hg.isOpen_range.preimage hν).preimage hc).mem_nhds
        ⟨⟨x, hΦ⟩, by simp [c, g, ← hp]⟩
    obtain ⟨l, hl, hlt⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, zero_lt_one⟩
    obtain ⟨t, hlt', ht⟩ := exists_between hl
    obtain ⟨y, hy⟩ := hlt ⟨hlt', ht.le⟩
    refine absurd ⟨c t, ?_, hy.symm⟩ y.1.2
    show ‖(t : ℝ) • (p.2 : ℂ)‖ < 1
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_lt_one_of_nonneg_of_lt_one_left t.2.1 ht (mem_closedBall_zero_iff.1 p.2.2)
  · exact hΦ

/-- An embedded solid torus and a collar of its complement form an embedded open solid torus. -/
theorem exists_isOpenEmbedding_of_collar (hν : IsEmbedding ν)
    {c : ℝ≥0 × Circle × Circle → ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ} (hc : IsEmbedding c)
    (hc0 : ∀ (z w : Circle) (hw : (w : ℂ) ∈ closedBall 0 1), c (0, z, w) = ν (z, ⟨w, hw⟩)) :
    ∃ F : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding F ∧
      ∀ p : Circle × closedBall (0 : ℂ) 1, F (p.1, p.2) = ν p := by
  let r : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right 1 _⟩
  have hr : ∀ w : ℂ, ‖w‖ ≤ 1 → (r w : ℂ) = w := fun w hw => by simp [r, max_eq_left hw]
  have hrc : Continuous r := Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun w => by positivity).smul continuous_id) _
  have hd : ∀ w : ℂ, ‖w‖ * (Circle.exp w.arg : ℂ) = w := fun w => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hdc : ContinuousOn (fun w : ℂ => Circle.exp w.arg) {w | w ≠ 0} := by
    refine Circle.isEmbedding_coe.continuousOn_iff.2
      (ContinuousOn.congr (f := fun w : ℂ => (‖w‖ : ℂ)⁻¹ * w) ?_ fun w hw => ?_)
    · exact ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun w hw => by simpa using hw)
        continuousOn_id
    · have hw' : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
      exact (eq_inv_mul_iff_mul_eq₀ hw').2 (hd w)
  have h1 : ∀ p : Circle × ℂ, ‖p.2‖ = 1 → ν (p.1, r p.2) = c (0, p.1, Circle.exp p.2.arg) :=
    fun p hp => by
      have h := hd p.2
      rw [hp, Complex.ofReal_one, one_mul] at h
      rw [hc0 _ _ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)]
      exact congrArg ν (Prod.ext rfl (Subtype.ext ((hr _ hp.le).trans h.symm)))
  let F : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    if ‖p.2‖ ≤ 1 then ν (p.1, r p.2) else c ((‖p.2‖ - 1).toNNReal, p.1, Circle.exp p.2.arg)
  have hFν : ∀ p : Circle × closedBall (0 : ℂ) 1, F (p.1, p.2) = ν p := fun p => by
    have hp := mem_closedBall_zero_iff.1 p.2.2
    simp only [F, if_pos hp]
    exact congrArg ν (Prod.ext rfl (Subtype.ext (hr _ hp)))
  have hFc : Continuous F := by
    refine continuous_if_le (by fun_prop) continuous_const
      (hν.continuous.comp (by fun_prop)).continuousOn
      ((continuous_subtype_val.comp hc.continuous).comp_continuousOn ?_) fun p hp => ?_
    · refine ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop)
        (hdc.comp (by fun_prop) fun p hp => ?_))
      exact norm_pos_iff.1 (zero_lt_one.trans_le hp)
    · rw [h1 p hp, hp, sub_self, Real.toNNReal_zero]
  have hne : ∀ p q : Circle × ℂ, ‖p.2‖ ≤ 1 → 1 < ‖q.2‖ → F p ≠ F q := fun p q hp hq h => by
    simp only [F, if_pos hp, if_neg hq.not_ge] at h
    have hp1 : ‖p.2‖ = 1 := hp.eq_of_not_lt fun hlt =>
      (c _).2 ⟨_, show ‖(r p.2 : ℂ)‖ < 1 from (hr _ hp).symm ▸ hlt, h⟩
    have h0 := congrArg Prod.fst (hc.injective (Subtype.ext ((h1 p hp1).symm.trans h)))
    exact (Real.toNNReal_pos.2 (sub_pos.2 hq)).ne h0
  have hFi : Injective F := fun p q h => by
    rcases le_or_gt ‖p.2‖ 1 with hp | hp <;> rcases le_or_gt ‖q.2‖ 1 with hq | hq
    · simp only [F, if_pos hp, if_pos hq] at h
      obtain ⟨hz, hw⟩ := Prod.mk.inj (hν.injective h)
      exact Prod.ext hz (by rw [← hr _ hp, ← hr _ hq, hw])
    · exact absurd h (hne p q hp hq)
    · exact absurd h.symm (hne q p hq hp)
    · simp only [F, if_neg hp.not_ge, if_neg hq.not_ge] at h
      obtain ⟨hn, hzw⟩ := Prod.mk.inj (hc.injective (Subtype.ext h))
      obtain ⟨hz, hw⟩ := Prod.mk.inj hzw
      have hn' := (Real.toNNReal_eq_toNNReal_iff (sub_pos.2 hp).le (sub_pos.2 hq).le).1 hn
      exact Prod.ext hz (by rw [← hd p.2, ← hd q.2, hw, sub_left_injective hn'])
  exact ⟨F, .of_continuous_injective_isOpenMap hFc hFi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3)) (by simp) (ι := id)
      continuous_id injective_id (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod
        (OpenPartialHomeomorph.refl ℂ), by simp⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hFc hFi), hFν⟩

/-- **Knot exteriors from embedded solid tori.**  A set is an exterior of the knot `K` exactly when
it is a 3-manifold, possibly with boundary, and remains when the interior of an embedded solid torus
with core `K` is removed from the sphere. -/
theorem isExterior_iff_exists_isEmbedding {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsExterior K E ↔ TopManifold.IsTopologicalManifold 3 E ∧
      ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K ∧ E = (ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ := by
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    have hF' := hF.comp (Homeomorph.uniqueProd (Fin 1) (Circle × ℂ)).isOpenEmbedding
    have himage : (F ∘ Homeomorph.uniqueProd (Fin 1) (Circle × ℂ)) '' {p | ‖p.2.2‖ < 1} =
        F '' {p | ‖p.2‖ < 1} := by
      rw [image_comp]
      exact congrArg _ (Subset.antisymm (by rintro _ ⟨q, hq, rfl⟩; exact hq)
        fun p hp => ⟨(0, p), hp, rfl⟩)
    have hsub {s : Set ℂ} (hs : s ⊆ closedBall 0 1) :
        (fun p : Circle × closedBall (0 : ℂ) 1 => F (p.1, p.2)) '' {p | (p.2 : ℂ) ∈ s} =
          F '' {p | p.2 ∈ s} :=
      Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩)
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(p.1, ⟨p.2, hs hp⟩), hp, rfl⟩)
    refine ⟨himage ▸ Manifold3.LinkTube.isTopologicalManifold_compl_tubes hF',
      fun p => F (p.1, p.2), hF.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),
      hsub (s := {0}) (by simp), congrArg _ (hsub (s := {w | ‖w‖ < 1}) fun w hw =>
        mem_closedBall_zero_iff.2 hw.le).symm⟩
  · rintro ⟨hE, ν, hν, rfl, rfl⟩
    have hU : IsOpen (ν '' {p | ‖(p.2 : ℂ)‖ < 1}) :=
      isOpen_image_openSolidTorus_of_chartedSpace hν.continuous hν.injective
    have : CompactSpace ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ :=
      isCompact_iff_compactSpace.1 hU.isClosed_compl.isCompact
    have hw (w : Circle) : (w : ℂ) ∈ closedBall 0 1 := mem_closedBall_zero_iff.2 w.norm_coe.le
    let i : Circle × Circle → Circle × closedBall (0 : ℂ) 1 := fun p => (p.1, ⟨p.2, hw p.2⟩)
    have hi : IsEmbedding i := IsEmbedding.id.prodMap (Circle.isEmbedding_coe.codRestrict _ hw)
    let j : Circle × Circle → ↥(ν '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ := fun p => ⟨ν (i p), by
      rintro ⟨q, hq, hqp⟩
      rw [hν.injective hqp] at hq
      exact (show ‖(p.2 : ℂ)‖ < 1 from hq).ne p.2.norm_coe⟩
    have hj : IsEmbedding j := (hν.comp hi).codRestrict _ fun p => (j p).2
    obtain ⟨c, hc, hc0, -⟩ := TopManifold.exists_collar_of_isEmbedding (n := 2) hE
      TopManifold.exists_chart_circle_prod_circle hj
      (range_subset_iff.2 fun p => mem_boundary_compl_openSolidTorus hν.continuous hE rfl)
    obtain ⟨F, hF, hFν⟩ := exists_isOpenEmbedding_of_collar hν hc.isEmbedding
      fun z w _ => congrArg Subtype.val (hc0 (z, w))
    have hsub {s : Set ℂ} (hs : s ⊆ closedBall 0 1) :
        F '' {p | p.2 ∈ s} = ν '' {p | (p.2 : ℂ) ∈ s} :=
      Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(p.1, ⟨p.2, hs hp⟩), hp, (hFν _).symm⟩)
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(p.1, p.2), hp, hFν p⟩)
    exact ⟨F, hF, hsub (s := {0}) (by simp), congrArg _ (hsub (s := {w | ‖w‖ < 1}) fun w hw =>
      mem_closedBall_zero_iff.2 hw.le).symm⟩

end Knot

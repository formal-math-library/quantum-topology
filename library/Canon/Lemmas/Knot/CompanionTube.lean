import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.SolidTorusOpen
import Canon.Lemmas.SkeinStructure.StateSurface.DeformationGroups

/-!
# Shrinking an embedded solid torus

An embedded solid torus of a three-manifold, shrunk towards its core by a factor `r < 1`, extends
to an open embedding of `S¹ × ℂ`, however wild the given boundary torus is. Off a set that stays
within radius less than `r` the two boundary tori are homotopic, so one is injective on fundamental
groups as soon as the other is.

## Main results

* `Knot.exists_isOpenEmbedding_shrink`
* `Knot.isOpenEmbedding_shrink_comp`
* `Knot.injective_map_boundaryTorus_of_shrink`
-/

open Set Metric Topology Function

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- A factor of size at most one keeps a point of the closed disc in the closed disc. -/
theorem smul_mem_closedDisc {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (w : closedBall (0 : ℂ) 1) :
    r • (w : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_one₀ hr1 (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)

/-- An injective continuous map of `S¹ × ℂ` into a space charted on Euclidean three-space is an
open embedding. -/
theorem isOpenEmbedding_of_injective_circleProdComplex
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M} (hf : Continuous f)
    (hinj : Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hinj <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3))
      (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        Complex.finrank_real_complex])
      continuous_id injective_id
      (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl ℂ),
        ⟨mem_chart_source _ p.1, mem_univ _⟩⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hf hinj

/-- An embedded solid torus, shrunk by a factor `r < 1`, extends to an open embedding of
`S¹ × ℂ`. -/
theorem exists_isOpenEmbedding_shrink [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {e : Circle × closedBall (0 : ℂ) 1 → M} (he : Continuous e) (hinj : Injective e) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ f : Circle × ℂ → M, IsOpenEmbedding f ∧ ∀ p : Circle × closedBall (0 : ℂ) 1,
      f (p.1, p.2) = e (p.1, ⟨r • (p.2 : ℂ), smul_mem_closedDisc hr.le hr1.le p.2⟩) := by
  set c : ℝ := r⁻¹ - 1 with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]
    exact one_lt_inv₀ hr |>.2 hr1
  have hd : ∀ t : ℝ, 0 < max t 1 + c := fun t => by linarith [le_max_right t 1]
  let m : ℂ → ℂ := fun w => (max ‖w‖ 1 + c)⁻¹ • w
  have hmn : ∀ w, ‖m w‖ = ‖w‖ / (max ‖w‖ 1 + c) := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hd _).le), inv_mul_eq_div]
  have hm1 : ∀ w, m w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, hmn, div_le_one (hd _)]
    linarith [le_max_left ‖w‖ 1]
  have hmono : StrictMonoOn (fun t : ℝ => t / (max t 1 + c)) (Ici 0) := by
    intro a ha b hb hab
    rw [mem_Ici] at ha hb
    rw [div_lt_div_iff₀ (hd a) (hd b), mul_add, mul_add]
    have h1 : a * max b 1 ≤ b * max a 1 := by
      rw [mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ hb, mul_comm a b]
      exact max_le_max le_rfl (by linarith)
    have h2 : a * c < b * c := mul_lt_mul_of_pos_right hab hc0
    linarith
  have hmc : Continuous m :=
    ((continuous_norm.max continuous_const).add continuous_const).inv₀
      (fun w => (hd ‖w‖).ne') |>.smul continuous_id
  have hmi : Injective m := fun x y h => by
    have h' : ‖x‖ = ‖y‖ := hmono.injOn (norm_nonneg x) (norm_nonneg y)
      (by simpa only [hmn] using congrArg (fun z : ℂ => ‖z‖) h)
    simp only [m, h'] at h
    exact smul_right_injective ℂ (inv_ne_zero (hd _).ne') h
  refine ⟨fun x => e (x.1, ⟨m x.2, hm1 x.2⟩),
    isOpenEmbedding_of_injective_circleProdComplex
      (he.comp (continuous_fst.prodMk ((hmc.comp continuous_snd).subtype_mk _)))
      (fun x y h => ?_), fun p => ?_⟩
  · have h' := hinj h
    exact Prod.ext (congrArg Prod.fst h' :)
      (hmi (congrArg (fun z : Circle × closedBall (0 : ℂ) 1 => (z.2 : ℂ)) h'))
  · refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
    show (max ‖(p.2 : ℂ)‖ 1 + c)⁻¹ • (p.2 : ℂ) = r • (p.2 : ℂ)
    rw [max_eq_right (mem_closedBall_zero_iff.1 p.2.2), hc, add_sub_cancel, inv_inv]

/-- An open copy of three-space in the solid torus, shrunk towards the core, is again an open copy
of three-space. -/
theorem isOpenEmbedding_shrink_comp {b : EuclideanSpace ℝ (Fin 3) → Circle × closedBall (0 : ℂ) 1}
    (hb : IsOpenEmbedding b) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsOpenEmbedding fun x =>
      ((b x).1, (⟨r • ((b x).2 : ℂ), smul_mem_closedDisc hr.le hr1.le (b x).2⟩ :
        closedBall (0 : ℂ) 1)) := by
  set g : EuclideanSpace ℝ (Fin 3) → Circle × closedBall (0 : ℂ) 1 := fun x =>
    ((b x).1, ⟨r • ((b x).2 : ℂ), smul_mem_closedDisc hr.le hr1.le (b x).2⟩)
  let j : Circle × closedBall (0 : ℂ) 1 → Circle × ℂ := Prod.map id Subtype.val
  have hj : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hgc : Continuous g :=
    (continuous_fst.comp hb.continuous).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp hb.continuous)).const_smul r).subtype_mk _)
  have hgi : Injective g := fun x y h => by
    refine hb.injective (Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_))
    exact smul_right_injective ℂ hr.ne'
      (congrArg (fun z : Circle × closedBall (0 : ℂ) 1 => (z.2 : ℂ)) h)
  refine .of_continuous_injective_isOpenMap hgc hgi fun U hU => ?_
  have h := Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 1) × ℂ)
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex])
    continuous_id injective_id (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩)
    (fun q : Circle × ℂ => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) q.1).prod
      (OpenPartialHomeomorph.refl ℂ), ⟨mem_chart_source _ q.1, mem_univ _⟩⟩)
    (hj.continuous.comp hgc) (hj.injective.comp hgi) U hU
  rw [← hj.injective.preimage_image (g '' U), ← image_comp]
  exact h.preimage hj.continuous

/-- Off a set within radius less than `r`, the boundary torus of an embedded solid torus is
injective on fundamental groups if the concentric torus of radius `r` is. -/
theorem injective_map_boundaryTorus_of_shrink {e : Circle × closedBall (0 : ℂ) 1 → M}
    (he : Continuous e) (hinj : Injective e) {P : Set (Circle × closedBall (0 : ℂ) 1)} {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hP : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < r)
    (ι ι' : C(Circle × Circle, ↥(e '' P)ᶜ))
    (hι : ∀ x : Circle × Circle, (ι x : M) =
      e (x.1, ⟨(x.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe x.2).le⟩))
    (hι' : ∀ x : Circle × Circle, (ι' x : M) = e (x.1, ⟨r • (x.2 : ℂ),
      smul_mem_closedDisc hr hr1 ⟨(x.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe x.2).le⟩⟩))
    (x : Circle × Circle) (h : Injective (FundamentalGroup.map ι' x)) :
    Injective (FundamentalGroup.map ι x) := by
  refine SkeinStructure.injective_map_of_homotopic ι (ContinuousMap.id _)
    (i := ι') (ContinuousMap.Homotopic.symm ?_) x h
  let ρ : unitInterval → ℝ := fun t => (1 - t) * 1 + t * r
  have hρ : ∀ t, r ≤ ρ t ∧ ρ t ≤ 1 := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> simp only [ρ] <;> nlinarith
  have hmem : ∀ q : unitInterval × (Circle × Circle), ρ q.1 • (q.2.2 : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun q => smul_mem_closedDisc (hr.trans (hρ _).1) (hρ _).2
      ⟨(q.2.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe q.2.2).le⟩
  refine ⟨⟨⟨fun q => ⟨e (q.2.1, ⟨_, hmem q⟩), ?_⟩, ?_⟩, fun y => ?_, fun y => ?_⟩⟩
  · rintro ⟨p, hp, hpe⟩
    have h1 : ‖(p.2 : ℂ)‖ = ρ q.1 := by
      rw [show p = (q.2.1, ⟨_, hmem q⟩) from hinj hpe]
      show ‖ρ q.1 • (q.2.2 : ℂ)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (hr.trans (hρ _).1), Circle.norm_coe, mul_one]
    exact absurd (hP p hp) (by rw [h1]; exact not_lt.2 (hρ _).1)
  · refine (he.comp ((continuous_fst.comp continuous_snd).prodMk
      (Continuous.subtype_mk ?_ hmem))).subtype_mk _
    fun_prop
  · refine Subtype.ext ?_
    show e _ = (ι y : M)
    rw [hι y]
    refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
    simp [ρ]
  · refine Subtype.ext ?_
    show e _ = (((ContinuousMap.id _).comp ι') y : M)
    rw [show (((ContinuousMap.id _).comp ι') y : M) = (ι' y : M) from rfl, hι' y]
    refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
    simp [ρ]

end Knot

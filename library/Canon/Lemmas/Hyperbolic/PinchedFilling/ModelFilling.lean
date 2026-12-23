/-
The model of a filled cusped hyperbolic manifold is Hausdorff and is a Dehn filling of the core.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.CuspDepth
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.OrbitMetric

/-!
# The model of the filled manifold is a Dehn filling of the core

Let `D` be filling data for a complete hyperbolic structure `S` on a space `X`: finitely many
pairwise disjoint cusp charts, each adapted to a slope. The model `D.Model` is the core at height
`2` with a solid torus `D² × S¹` attached along each torus of height `2`. This file shows that
the model is a Hausdorff space and that it is obtained from the core at height `1` by Dehn
filling along the slopes.

The solid torus of the filling over a cusp is the solid torus glued in together with the part
of the cusp between the heights `1` and `2`: in `D² × S¹` the disc of radius `1/2` is rescaled
onto the solid torus glued in, and the point `(ζ, v)` with `1/2 ≤ ‖ζ‖ ≤ 1` goes to the point of
the cusp with torus coordinates `(ζ / ‖ζ‖, v)` at the height `3 - 2‖ζ‖`.

## Main results

* `Hyperbolic.CompleteStructure.metrizableSpace`: the space of a complete hyperbolic structure
  is metrizable.
* `Hyperbolic.CompleteStructure.FillingData.isClosed_core`: the core at a height `c ≥ 1` is
  closed.
* `Hyperbolic.CompleteStructure.FillingData.t2Space_model`: the model is Hausdorff.
* `Hyperbolic.CompleteStructure.FillingData.exists_isDehnFillingGluing`: the inclusion of the
  core at height `1` and the maps `FillingData.solidTorusMap` of the solid tori exhibit the model
  as the Dehn filling of the core along the circles `u ↦ E i (u, 1, 1)`.
* `Hyperbolic.CompleteStructure.FillingData.nonempty_homeomorph_model`: so every Dehn filling of
  the core at height `1` along these circles is homeomorphic to the model.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The space of a complete hyperbolic structure is metrizable. -/
theorem metrizableSpace (S : CompleteStructure X) : TopologicalSpace.MetrizableSpace X := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have hfin : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : S.Γ | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
    fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  obtain ⟨m, hm, -⟩ := OrbitMetric.exists_metricSpace_of_homeomorph hfin
    (fun g p h => Subtype.ext (S.free g g.2 p h)) S.homeomorph
  subst hm
  infer_instance

namespace FillingData

variable {ι : Type} (D : S.FillingData ι)

/-- Two points of the cusps agree only if they lie in the same cusp and have the same
coordinates. -/
theorem eq_of_apply_eq {i k : ι} {q q' : Circle × Circle × Ici (1 : ℝ)}
    (h : (D.chart i).E q = (D.chart k).E q') : i = k ∧ q = q' := by
  by_cases hik : i = k
  · subst hik
    exact ⟨rfl, (D.chart i).isClosedEmbedding.injective h⟩
  · exact (Set.disjoint_left.1 (D.disjoint hik) ⟨q, rfl⟩ ⟨q', h.symm⟩).elim

/-- A point of a cusp lies in the core at height `c` exactly when its height is at most `c`. -/
theorem apply_mem_core_iff {i : ι} {q : Circle × Circle × Ici (1 : ℝ)} {c : ℝ} :
    (D.chart i).E q ∈ D.core c ↔ (q.2.2 : ℝ) ≤ c := by
  constructor
  · intro h
    by_contra hq
    exact h i ⟨q, not_le.1 hq, rfl⟩
  · rintro h k ⟨q', hq', hqq'⟩
    obtain ⟨-, rfl⟩ := D.eq_of_apply_eq hqq'
    exact absurd h (not_le.2 hq')

/-- The cores grow with the height. -/
theorem core_subset_core {c c' : ℝ} (h : c ≤ c') : D.core c ⊆ D.core c' := by
  rintro x hx i ⟨q, hq, rfl⟩
  exact hx i ⟨q, lt_of_le_of_lt h hq, rfl⟩

/-- The core at a height `c ≥ 1` is closed. -/
theorem isClosed_core {c : ℝ} (hc : 1 ≤ c) : IsClosed (D.core c) := by
  have : D.core c = ⋂ i, ((D.chart i).E '' {q | c < (q.2.2 : ℝ)})ᶜ := by
    ext x
    simp [core]
  rw [this]
  exact isClosed_iInter fun i => ((D.chart i).isOpen_image_setOf_lt hc).isClosed_compl

/-- A point of the space is in the core at height `c` or in the part of a cusp above height
`c`. -/
theorem mem_core_or_exists (c : ℝ) (x : X) :
    x ∈ D.core c ∨ ∃ i q, c < (q.2.2 : ℝ) ∧ (D.chart i).E q = x := by
  by_cases h : ∃ i q, c < (q.2.2 : ℝ) ∧ (D.chart i).E q = x
  · exact Or.inr h
  · refine Or.inl fun i hi => h ?_
    obtain ⟨q, hq, rfl⟩ := hi
    exact ⟨i, q, hq, rfl⟩

/-- The seam of the model is injective on the side of the core. -/
theorem seamCore_injective : Function.Injective D.seamCore := by
  rintro ⟨i, u, v⟩ ⟨k, u', v'⟩ h
  obtain ⟨rfl, h'⟩ := D.eq_of_apply_eq (congrArg Subtype.val h)
  simp only [Prod.mk.injEq] at h'
  rw [h'.1, h'.2.1]

/-- The seam of the model is injective on the side of the solid tori. -/
theorem seamTorus_injective : Function.Injective (seamTorus (ι := ι)) := by
  rintro ⟨i, p⟩ ⟨k, p'⟩ h
  simp only [seamTorus, Prod.mk.injEq] at h
  rw [h.1, Manifold3.isEmbedding_torusToSolidTorus.injective h.2]

/-- The rescaling `ζ ↦ 2ζ` of the disc of radius `1/2` onto the unit disc, extended to the
plane by the radial retraction onto the unit disc. -/
def innerDisc (ζ : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖2 * ζ‖)⁻¹ • (2 * ζ), by
    have hpos : (0 : ℝ) < max 1 ‖2 * ζ‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) hpos.le⟩

/-- On the disc of radius `1/2` the rescaling is `ζ ↦ 2ζ`. -/
theorem coe_innerDisc_of_le {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 2) : (innerDisc ζ : ℂ) = 2 * ζ := by
  have h2 : ‖2 * ζ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  change (max 1 ‖2 * ζ‖)⁻¹ • (2 * ζ) = 2 * ζ
  rw [max_eq_left h2, inv_one, one_smul]

/-- The rescaling of the disc is continuous. -/
theorem continuous_innerDisc : Continuous innerDisc := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun ζ : ℂ => max 1 ‖2 * ζ‖ :=
    continuous_const.max (continuous_norm.comp (continuous_const.mul continuous_id))
  exact (hc.inv₀ fun ζ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul
    (continuous_const.mul continuous_id)

/-- On the circle of radius `1/2` the rescaling is the direction. -/
theorem innerDisc_of_norm_eq {ζ : ℂ} (h : ‖ζ‖ = 1 / 2) :
    innerDisc ζ = SolidTorusExtension.circleToDisc (Jordan.dir ζ) := by
  have hζ : ζ ≠ 0 := by
    rintro rfl
    norm_num at h
  apply Subtype.ext
  rw [coe_innerDisc_of_le h.le]
  change 2 * ζ = (Jordan.dir ζ : ℂ)
  rw [Jordan.coe_dir hζ, h]
  push_cast
  ring

/-- The height `3 - 2‖ζ‖` in the cusp of the point of the solid torus over the point `ζ` of the
disc, cut off to the interval `[1, 2]`. -/
def collarHeight (ζ : ℂ) : Ici (1 : ℝ) :=
  ⟨max 1 (min 2 (3 - 2 * ‖ζ‖)), mem_Ici.2 (le_max_left _ _)⟩

/-- The height is at most `2`. -/
theorem collarHeight_le_two (ζ : ℂ) : (collarHeight ζ : ℝ) ≤ 2 :=
  max_le one_le_two (min_le_left _ _)

/-- On the annulus `1/2 ≤ ‖ζ‖ ≤ 1` the height is `3 - 2‖ζ‖`. -/
theorem coe_collarHeight {ζ : ℂ} (h₁ : 1 / 2 ≤ ‖ζ‖) (h₂ : ‖ζ‖ ≤ 1) :
    (collarHeight ζ : ℝ) = 3 - 2 * ‖ζ‖ := by
  change max 1 (min 2 (3 - 2 * ‖ζ‖)) = 3 - 2 * ‖ζ‖
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The height is continuous. -/
theorem continuous_collarHeight : Continuous collarHeight :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul continuous_norm)))) _

/-- The inclusion of the core at height `1` into the model. -/
def coreToModel (x : D.core 1) : D.Model :=
  GluedSpace.inl D.seamCore seamTorus ⟨x, D.core_subset_core one_le_two x.2⟩

/-- The outer part of a solid torus in the core: the point `(ζ, v)` with `1/2 ≤ ‖ζ‖ ≤ 1` goes to
the point of the cusp with torus coordinates `(ζ / ‖ζ‖, v)` at the height `3 - 2‖ζ‖`. -/
def collarMap (i : ι) (x : closedBall (0 : ℂ) 1 × Circle) : D.core 2 :=
  ⟨(D.chart i).E (Jordan.dir x.1, x.2, collarHeight x.1),
    D.apply_mem_core_iff.2 (collarHeight_le_two _)⟩

/-- The solid torus of the model over a cusp, reparametrised so that it is attached to the core
at height `1`: the disc of radius `1/2` is rescaled onto the solid torus glued in, and the
annulus `1/2 ≤ ‖ζ‖ ≤ 1` parametrises the part of the cusp between the heights `1` and `2`. -/
def solidTorusMap (i : ι) (x : closedBall (0 : ℂ) 1 × Circle) : D.Model :=
  if ‖(x.1 : ℂ)‖ ≤ 1 / 2 then GluedSpace.inr D.seamCore seamTorus (i, (innerDisc x.1, x.2))
  else GluedSpace.inl D.seamCore seamTorus (D.collarMap i x)

/-- On the circle of radius `1/2` the outer part of the solid torus is the seam. -/
theorem collarMap_of_norm_eq {i : ι} {x : closedBall (0 : ℂ) 1 × Circle}
    (h : ‖(x.1 : ℂ)‖ = 1 / 2) : D.collarMap i x = D.seamCore (i, (Jordan.dir x.1, x.2)) := by
  apply Subtype.ext
  have : collarHeight x.1 = rayTwo := by
    apply Subtype.ext
    rw [coe_collarHeight h.ge (by rw [h]; norm_num), h]
    norm_num [rayTwo]
  change (D.chart i).E (Jordan.dir x.1, x.2, collarHeight x.1) = _
  rw [this]
  rfl

/-- The solid torus map on the disc of radius `1/2`. -/
theorem solidTorusMap_of_le {i : ι} {x : closedBall (0 : ℂ) 1 × Circle}
    (h : ‖(x.1 : ℂ)‖ ≤ 1 / 2) :
    D.solidTorusMap i x = GluedSpace.inr D.seamCore seamTorus (i, (innerDisc x.1, x.2)) :=
  if_pos h

/-- The solid torus map on the annulus `1/2 ≤ ‖ζ‖`. -/
theorem solidTorusMap_of_ge {i : ι} {x : closedBall (0 : ℂ) 1 × Circle}
    (h : 1 / 2 ≤ ‖(x.1 : ℂ)‖) :
    D.solidTorusMap i x = GluedSpace.inl D.seamCore seamTorus (D.collarMap i x) := by
  by_cases h' : ‖(x.1 : ℂ)‖ ≤ 1 / 2
  · have he := le_antisymm h' h
    rw [D.solidTorusMap_of_le h', D.collarMap_of_norm_eq he, innerDisc_of_norm_eq he]
    exact (GluedSpace.inl_seam (a := D.seamCore) (b := seamTorus)
      (i, (Jordan.dir x.1, x.2))).symm
  · exact if_neg h'

/-- The solid torus map in the coordinates of the cusp: the point of the cusp with torus
coordinates `(u, v)` at a height `h ≤ 2` is the image of `(((3 - h) / 2) u, v)`. -/
theorem solidTorusMap_eq_inl {i : ι} {x : closedBall (0 : ℂ) 1 × Circle}
    {q : Circle × Circle × Ici (1 : ℝ)} (hq : (q.2.2 : ℝ) ≤ 2)
    (hx : (x.1 : ℂ) = (((3 - (q.2.2 : ℝ)) / 2 : ℝ) : ℂ) * (q.1 : ℂ)) (hv : x.2 = q.2.1) :
    D.solidTorusMap i x =
      GluedSpace.inl D.seamCore seamTorus ⟨(D.chart i).E q, D.apply_mem_core_iff.2 hq⟩ := by
  have h1 : (1 : ℝ) ≤ q.2.2 := q.2.2.2
  have hr : (0 : ℝ) < (3 - (q.2.2 : ℝ)) / 2 := by linarith
  have hn : ‖(x.1 : ℂ)‖ = (3 - (q.2.2 : ℝ)) / 2 := by
    rw [hx, Jordan.norm_ofReal_mul_circle hr.le]
  rw [D.solidTorusMap_of_ge (by rw [hn]; linarith)]
  congr 1
  apply Subtype.ext
  change (D.chart i).E (Jordan.dir x.1, x.2, collarHeight x.1) = (D.chart i).E q
  have hd : Jordan.dir x.1 = q.1 := by rw [hx, Jordan.dir_ofReal_mul hr]
  have hh : collarHeight x.1 = q.2.2 := by
    apply Subtype.ext
    rw [coe_collarHeight (by rw [hn]; linarith) (by rw [hn]; linarith), hn]
    ring
  rw [hd, hv, hh]

/-- The solid torus map on the boundary torus: the point `(u, v)` goes to the point of the cusp
with the same torus coordinates at height `1`. -/
theorem solidTorusMap_circleToDisc (i : ι) (u v : Circle) :
    D.solidTorusMap i (SolidTorusExtension.circleToDisc u, v) =
      D.coreToModel ⟨(D.chart i).E (u, v, rayOne), D.apply_mem_core_iff.2 le_rfl⟩ := by
  refine D.solidTorusMap_eq_inl (q := (u, v, rayOne)) one_le_two ?_ rfl
  change (u : ℂ) = (((3 - (1 : ℝ)) / 2 : ℝ) : ℂ) * (u : ℂ)
  norm_num

/-- Every point of the solid tori glued in is in the image of the solid torus maps. -/
theorem exists_solidTorusMap_eq_inr (i : ι) (y : closedBall (0 : ℂ) 1 × Circle) :
    ∃ x, D.solidTorusMap i x = GluedSpace.inr D.seamCore seamTorus (i, y) := by
  have hy : ‖(y.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.1.2
  have hn : ‖(y.1 : ℂ) / 2‖ = ‖(y.1 : ℂ)‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hle : ‖(y.1 : ℂ) / 2‖ ≤ 1 / 2 := by rw [hn]; linarith
  refine ⟨(⟨(y.1 : ℂ) / 2, mem_closedBall_zero_iff.2 (hle.trans (by norm_num))⟩, y.2), ?_⟩
  rw [D.solidTorusMap_of_le hle]
  congr 2
  refine Prod.ext (Subtype.ext ?_) rfl
  change (innerDisc ((y.1 : ℂ) / 2) : ℂ) = y.1
  rw [coe_innerDisc_of_le hle]
  ring

/-- Every point of a cusp at a height at most `2` is in the image of the solid torus map of the
cusp. -/
theorem exists_solidTorusMap_eq_inl (i : ι) {q : Circle × Circle × Ici (1 : ℝ)}
    (hq : (q.2.2 : ℝ) ≤ 2) :
    ∃ x, D.solidTorusMap i x =
      GluedSpace.inl D.seamCore seamTorus ⟨(D.chart i).E q, D.apply_mem_core_iff.2 hq⟩ := by
  have h1 : (1 : ℝ) ≤ q.2.2 := q.2.2.2
  have hr : (0 : ℝ) ≤ (3 - (q.2.2 : ℝ)) / 2 := by linarith
  have hn : ‖(((3 - (q.2.2 : ℝ)) / 2 : ℝ) : ℂ) * (q.1 : ℂ)‖ ≤ 1 := by
    rw [Jordan.norm_ofReal_mul_circle hr]
    linarith
  exact ⟨(⟨_, mem_closedBall_zero_iff.2 hn⟩, q.2.1), D.solidTorusMap_eq_inl hq rfl rfl⟩

/-- Two points of the solid tori have the same image in the model only if they are the same
point of the same solid torus. -/
theorem eq_of_solidTorusMap_eq {i k : ι} {x x' : closedBall (0 : ℂ) 1 × Circle}
    (h : D.solidTorusMap i x = D.solidTorusMap k x') : i = k ∧ x = x' := by
  have ha := D.seamCore_injective
  have hb := seamTorus_injective (ι := ι)
  have hmix : ∀ {i k : ι} {x x' : closedBall (0 : ℂ) 1 × Circle}, ‖(x.1 : ℂ)‖ ≤ 1 / 2 →
      ¬ ‖(x'.1 : ℂ)‖ ≤ 1 / 2 → D.solidTorusMap i x ≠ D.solidTorusMap k x' := by
    intro i k x x' hx hx' h
    rw [D.solidTorusMap_of_le hx, D.solidTorusMap_of_ge (not_le.1 hx').le] at h
    obtain ⟨p, hp, -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h.symm
    obtain ⟨-, hq⟩ := D.eq_of_apply_eq (congrArg Subtype.val hp)
    have h2 : (collarHeight x'.1 : ℝ) = 2 := congrArg (fun q => (q.2.2 : ℝ)) hq
    rw [coe_collarHeight (not_le.1 hx').le (mem_closedBall_zero_iff.1 x'.1.2)] at h2
    linarith [not_le.1 hx']
  by_cases hx : ‖(x.1 : ℂ)‖ ≤ 1 / 2 <;> by_cases hx' : ‖(x'.1 : ℂ)‖ ≤ 1 / 2
  · rw [D.solidTorusMap_of_le hx, D.solidTorusMap_of_le hx'] at h
    have h' := GluedSpace.inr_injective ha hb h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hik, hd, hv⟩ := h'
    refine ⟨hik, Prod.ext (Subtype.ext ?_) hv⟩
    have h2 := congrArg Subtype.val hd
    rw [coe_innerDisc_of_le hx, coe_innerDisc_of_le hx'] at h2
    exact mul_left_cancel₀ two_ne_zero h2
  · exact absurd h (hmix hx hx')
  · exact absurd h.symm (hmix hx' hx)
  · have hx1 := (not_le.1 hx).le
    have hx1' := (not_le.1 hx').le
    rw [D.solidTorusMap_of_ge hx1, D.solidTorusMap_of_ge hx1'] at h
    obtain ⟨hik, hq⟩ := D.eq_of_apply_eq (congrArg Subtype.val (GluedSpace.inl_injective ha hb h))
    simp only [Prod.mk.injEq] at hq
    obtain ⟨hd, hv, hh⟩ := hq
    have hn : ‖(x.1 : ℂ)‖ = ‖(x'.1 : ℂ)‖ := by
      have h2 := congrArg Subtype.val hh
      rw [coe_collarHeight hx1 (mem_closedBall_zero_iff.1 x.1.2),
        coe_collarHeight hx1' (mem_closedBall_zero_iff.1 x'.1.2)] at h2
      linarith
    have hne : (x.1 : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
    have hne' : (x'.1 : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨hik, Prod.ext (Subtype.ext ?_) hv⟩
    calc (x.1 : ℂ) = (‖(x.1 : ℂ)‖ : ℂ) * Jordan.dir x.1 := (Jordan.norm_mul_dir hne).symm
      _ = (‖(x'.1 : ℂ)‖ : ℂ) * Jordan.dir x'.1 := by rw [hn, hd]
      _ = x'.1 := Jordan.norm_mul_dir hne'

variable [TopologicalSpace ι]

/-- The seam of the model is continuous on the side of the solid tori. -/
theorem continuous_seamTorus : Continuous (seamTorus (ι := ι)) :=
  continuous_fst.prodMk
    (Manifold3.isEmbedding_torusToSolidTorus.continuous.comp continuous_snd)

/-- The solid torus maps are continuous. -/
theorem continuous_solidTorusMap (i : ι) : Continuous (D.solidTorusMap i) := by
  have hnorm : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => ‖(x.1 : ℂ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
  refine continuous_if ?_ ?_ ?_
  · intro x hx
    have hx' : ‖(x.1 : ℂ)‖ = 1 / 2 := frontier_le_subset_eq hnorm continuous_const hx
    rw [← D.solidTorusMap_of_le hx'.le, D.solidTorusMap_of_ge hx'.ge]
  · refine Continuous.continuousOn ?_
    exact GluedSpace.continuous_inr.comp (continuous_const.prodMk
      ((continuous_innerDisc.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))
  · have hsub : closure {x : closedBall (0 : ℂ) 1 × Circle | ¬ ‖(x.1 : ℂ)‖ ≤ 1 / 2} ⊆
        {x | 1 / 2 ≤ ‖(x.1 : ℂ)‖} :=
      closure_minimal (fun x hx => (not_le.1 hx).le) (isClosed_le continuous_const hnorm)
    refine ContinuousOn.mono ?_ hsub
    refine GluedSpace.continuous_inl.comp_continuousOn ?_
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    have hdir : ContinuousOn (fun x : closedBall (0 : ℂ) 1 × Circle => Jordan.dir x.1)
        {x | 1 / 2 ≤ ‖(x.1 : ℂ)‖} := by
      refine Jordan.continuousOn_dir.comp
        (continuous_subtype_val.comp continuous_fst).continuousOn fun x hx => ?_
      have hx' : (1 : ℝ) / 2 ≤ ‖(x.1 : ℂ)‖ := hx
      exact norm_pos_iff.1 (by linarith)
    exact (D.chart i).isClosedEmbedding.continuous.comp_continuousOn
      (hdir.prodMk (continuous_snd.continuousOn.prodMk
        (continuous_collarHeight.comp (continuous_subtype_val.comp continuous_fst)).continuousOn))

variable [DiscreteTopology ι]

/-- The seam of the model is continuous on the side of the core. -/
theorem continuous_seamCore : Continuous D.seamCore := by
  rw [continuous_prod_of_discrete_left]
  intro i
  refine Continuous.subtype_mk ?_ _
  exact (D.chart i).isClosedEmbedding.continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

variable [Finite ι]

/-- The seam of the model is a closed embedding into the core. -/
theorem isClosedEmbedding_seamCore : IsClosedEmbedding D.seamCore := by
  have := S.metrizableSpace
  exact D.continuous_seamCore.isClosedEmbedding D.seamCore_injective

/-- The seam of the model is a closed embedding into the solid tori. -/
theorem isClosedEmbedding_seamTorus : IsClosedEmbedding (seamTorus (ι := ι)) :=
  continuous_seamTorus.isClosedEmbedding seamTorus_injective

/-- The model of the filled manifold is a Hausdorff space. -/
theorem t2Space_model : T2Space D.Model := by
  have := S.metrizableSpace
  have hm : TopologicalSpace.MetrizableSpace
      (D.core 2 ⊕ ι × (closedBall (0 : ℂ) 1 × Circle)) := by
    let := TopologicalSpace.metrizableSpaceMetric (D.core 2)
    let := TopologicalSpace.metrizableSpaceMetric (ι × (closedBall (0 : ℂ) 1 × Circle))
    let := Metric.metricSpaceSum (X := D.core 2) (Y := ι × (closedBall (0 : ℂ) 1 × Circle))
    infer_instance
  exact GluedSpace.t2Space_of_isClosedMap_of_surjective GluedSpace.continuous_mk
    (GluedSpace.isClosedMap_mk D.isClosedEmbedding_seamCore isClosedEmbedding_seamTorus)
    GluedSpace.mk_surjective

/-- The solid torus maps are closed embeddings. -/
theorem isClosedEmbedding_solidTorusMap (i : ι) : IsClosedEmbedding (D.solidTorusMap i) := by
  have := D.t2Space_model
  exact (D.continuous_solidTorusMap i).isClosedEmbedding
    fun x x' h => (D.eq_of_solidTorusMap_eq h).2

/-- The inclusion of the core at height `1` into the model is a closed embedding. -/
theorem isClosedEmbedding_coreToModel : IsClosedEmbedding D.coreToModel := by
  have h₁ : IsClosedEmbedding
      (fun x : D.core 1 => (⟨x, D.core_subset_core one_le_two x.2⟩ : D.core 2)) := by
    refine (IsClosedEmbedding.of_comp_iff
      (D.isClosed_core one_le_two).isClosedEmbedding_subtypeVal).1 ?_
    exact (D.isClosed_core le_rfl).isClosedEmbedding_subtypeVal
  exact (GluedSpace.isClosedEmbedding_inl D.isClosedEmbedding_seamCore
    isClosedEmbedding_seamTorus).comp h₁

/-- The model of the filled manifold is a Dehn filling of the core at height `1`: it is
obtained from the core by attaching a solid torus along each torus of height `1`, the meridian
of the `i`-th solid torus being glued onto the circle `u ↦ E i (u, 1, 1)` of the slope. -/
theorem exists_isDehnFillingGluing {N : Set X} (hN : N = D.core 1) (T : ι → Set N)
    (hT : ∀ i, T i = Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}))
    (c : ι → Circle → N) (hc : ∀ i u, (c i u : X) = (D.chart i).E (u, 1, rayOne)) :
    ∃ (j : N → D.Model) (g : ι → closedBall (0 : ℂ) 1 × Circle → D.Model),
      Manifold3.IsDehnFillingGluing j g T c := by
  subst hN
  have ha := D.seamCore_injective
  have hb := seamTorus_injective (ι := ι)
  -- the points of the torus at height one are boundary points of the solid torus
  have hbd : ∀ i (y : D.core 1), y ∈ T i →
      ∃ x : closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ = 1 ∧
        D.solidTorusMap i x = D.coreToModel y := by
    intro i y hy
    rw [hT i] at hy
    obtain ⟨⟨u, v, t⟩, ht, hq⟩ := hy
    have ht' : t = rayOne := Subtype.ext ht
    subst ht'
    refine ⟨(SolidTorusExtension.circleToDisc u, v), u.norm_coe, ?_⟩
    rw [D.solidTorusMap_circleToDisc]
    exact congrArg D.coreToModel (Subtype.ext hq)
  -- a point of the core at height one in a solid torus lies on the torus at height one
  have hmeet : ∀ i (y : D.core 1) (x : closedBall (0 : ℂ) 1 × Circle),
      D.coreToModel y = D.solidTorusMap i x → y ∈ T i := by
    intro i y x h
    rw [hT i]
    by_cases hx : ‖(x.1 : ℂ)‖ ≤ 1 / 2
    · rw [D.solidTorusMap_of_le hx] at h
      obtain ⟨p, hp, -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h
      have hy : (D.chart p.1).E (p.2.1, p.2.2, rayTwo) ∈ D.core 1 := by
        have hyp : (y : X) = (D.chart p.1).E (p.2.1, p.2.2, rayTwo) := congrArg Subtype.val hp
        exact hyp ▸ y.2
      have h21 : (2 : ℝ) ≤ 1 := D.apply_mem_core_iff.1 hy
      norm_num at h21
    · rw [D.solidTorusMap_of_ge (not_le.1 hx).le] at h
      have hy : (y : X) = (D.chart i).E (Jordan.dir x.1, x.2, collarHeight x.1) :=
        congrArg Subtype.val (GluedSpace.inl_injective ha hb h)
      have hle : (collarHeight x.1 : ℝ) ≤ 1 := D.apply_mem_core_iff.1 (hy ▸ y.2)
      exact ⟨_, le_antisymm hle (mem_Ici.1 (collarHeight x.1).2), hy.symm⟩
  refine ⟨D.coreToModel, D.solidTorusMap, D.isClosedEmbedding_coreToModel,
    D.isClosedEmbedding_solidTorusMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k hik
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    exact hik (D.eq_of_solidTorusMap_eq hx').1.symm
  · refine eq_univ_of_forall fun m => ?_
    rcases GluedSpace.exists_inl_or_inr m with ⟨y, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
    · rcases D.mem_core_or_exists 1 (y : X) with hy | ⟨i, q, hq, hqy⟩
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
      · have hq2 : (q.2.2 : ℝ) ≤ 2 := D.apply_mem_core_iff.1 (hqy ▸ y.2)
        obtain ⟨x, hx⟩ := D.exists_solidTorusMap_eq_inl i hq2
        refine Or.inr (mem_iUnion.2 ⟨i, x, ?_⟩)
        rw [hx]
        exact congrArg _ (Subtype.ext hqy)
    · obtain ⟨x, hx⟩ := D.exists_solidTorusMap_eq_inr i y
      exact Or.inr (mem_iUnion.2 ⟨i, x, hx⟩)
  · intro i
    ext m
    constructor
    · rintro ⟨⟨y, rfl⟩, ⟨x, hx⟩⟩
      exact ⟨y, hmeet i y x hx.symm, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, -, hx⟩ := hbd i y hy
      exact ⟨⟨y, rfl⟩, ⟨x, hx⟩⟩
  · intro i
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ‖(x.1 : ℂ)‖ = 1 := hx
      have h := D.solidTorusMap_circleToDisc i (SolidTorusExtension.toCircle (x.1 : ℂ) hx1) x.2
      exact ⟨_, hmeet i _ x h.symm, h.symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx1, hx⟩ := hbd i y hy
      exact ⟨x, hx1, hx⟩
  · intro i u
    have h := D.solidTorusMap_circleToDisc i u 1
    rw [show Manifold3.solidTorusMeridian u = (SolidTorusExtension.circleToDisc u, 1) from rfl, h]
    exact congrArg D.coreToModel (Subtype.ext (hc i u).symm)

/-- Every space obtained from the core at height `1` by Dehn filling along the circles
`u ↦ E i (u, 1, 1)` of the slopes is homeomorphic to the model. -/
theorem nonempty_homeomorph_model {N : Set X} (hN : N = D.core 1) (T : ι → Set N)
    (hT : ∀ i, T i = Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}))
    (c : ι → Circle → N) (hc : ∀ i u, (c i u : X) = (D.chart i).E (u, 1, rayOne))
    {M : Type*} [TopologicalSpace M] (hM : Manifold3.IsDehnFilling N T c M) :
    Nonempty (M ≃ₜ D.Model) := by
  obtain ⟨j, gl, h⟩ := D.exists_isDehnFillingGluing hN T hT c hc
  obtain ⟨j', hj'⟩ := hM.2.2
  obtain ⟨e, -⟩ := hj'.exists_homeomorph (⟨gl, h⟩ : Manifold3.IsDehnFillingVia j T c)
  exact ⟨e⟩

end FillingData

end CompleteStructure

end Hyperbolic

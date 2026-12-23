/-
The product piece in a closed manifold and how it meets the sutured manifold there.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.InclM
import Canon.Lemmas.GaugeAnalysis.Closure.NoTori
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The two pieces of a closure

The height `t` on the auxiliary surface is the angle `arccos t` of the product piece.  The two
pieces fill the closed manifold, their ends go onto the seam, and no other two of their points are
identified but those glued along the annuli.

## Main definitions

* `GaugeAnalysis.Closure.Seam.inclT`: the map of the product piece.

## Main results

* `GaugeAnalysis.Closure.Seam.eq_or_ends_of_inclM_eq`, `GaugeAnalysis.Closure.Seam.eq_or_ends_of_inclT_eq`,
  `GaugeAnalysis.Closure.Seam.glued_or_ends_of_inclM_eq_inclT`: which points are identified.
* `GaugeAnalysis.Closure.Seam.range_inclM_union_range_inclT`: the pieces fill the manifold.
* `GaugeAnalysis.Closure.Seam.image_top`, `GaugeAnalysis.Closure.Seam.image_bottom`: both ends are the
  seam.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}

namespace Seam

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The map of the product piece. -/
def inclT (p : Icc (-1 : ℝ) 1 × d.body) : S.Y :=
  S.cap ((p.2 : Surface.standard g), arccos p.1)

/-- The map of the product piece is continuous. -/
theorem continuous_inclT : Continuous S.inclT :=
  S.continuousOn_cap.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (Real.continuous_arccos.comp (continuous_subtype_val.comp continuous_fst)))
    fun p => ⟨d.body_subset_punctured p.2.2, arccos_nonneg _, arccos_le_pi _⟩

/-- At height `1` the product piece is on the seam. -/
theorem inclT_top {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) = 1) (q : d.body) :
    S.inclT (t, q) = S.jS (0, E.kB q) := by
  rw [inclT, ht, arccos_one, S.cap_zero]

/-- At height `-1` the product piece is on the seam. -/
theorem inclT_bottom {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) = -1) (q : d.body) :
    S.inclT (t, q) = S.jS (0, h.symm (E'.kB q)) := by
  rw [inclT, ht, arccos_neg_one, S.cap_pi]

/-- Between the ends the product piece is in the middle. -/
theorem inclT_of_mem {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (-1 : ℝ) 1) (q : d.body) :
    S.inclT (t, q) = S.jW (B.jB ((q : Surface.standard g), arccos t)) :=
  S.cap_of_mem ⟨arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩

omit S in
/-- A height is an end or between the ends. -/
theorem height_cases (t : Icc (-1 : ℝ) 1) :
    (t : ℝ) = 1 ∨ (t : ℝ) = -1 ∨ (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.2 with h | h | h
  exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]

/-- Over the rims the product piece is glued to the annuli. -/
theorem inclT_rim (i : Fin γ.numAnnuli) (z : Circle) (t : Icc (-1 : ℝ) 1) :
    S.inclT (t, d.rim i z) = S.inclM (γ.collar i (z, (t : ℝ))) := by
  refine (S.inclM_arm i z (r := 0) (θ := arccos t) ⟨le_rfl, by norm_num⟩
    ⟨arccos_nonneg _, arccos_le_pi _⟩).symm.trans (congrArg S.inclM ?_)
  rw [BoundaryCollar.arm_apply]
  simp only [elliptic, Real.sinh_zero, zero_mul, Real.cosh_zero, one_mul,
    Real.cos_arccos t.2.1 t.2.2, K.lift_zero]
  rfl

/-- An open annulus is in the middle. -/
theorem inclM_annulus_jB (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    S.inclM (γ.collar i (z, t)) = S.jW (B.jB (d.band i (z, 0), arccos t)) :=
  (S.inclM_annulus i z ht).trans (S.cap_of_mem ⟨arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩)

omit S in
/-- Without tori a point is inside, in a side or in an open annulus. -/
theorem point_cases (hT : γ.tori = ∅) (m : M) : m ∈ (𝓡∂ 3).interior M ∨ m ∈ γ.rPlus ∨
    m ∈ γ.rMinus ∨ ∃ i z t, t ∈ Ioo (-1 : ℝ) 1 ∧ γ.collar i (z, t) = m := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint m with hi | hb
  · exact Or.inl hi
  · rcases γ.boundary_eq.subset hb with ((hp | hm) | ht) | ha
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact absurd (hT ▸ ht) (notMem_empty m)
    · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 ha
      exact Or.inr (Or.inr (Or.inr ⟨i, z, t, ht, he⟩))

/-- The band is injective on the level `0`. -/
theorem jS_zero_injective {x x' : E.S} (e : S.jS (0, x) = S.jS (0, x')) : x = x' := by
  have hmid : ∀ x : E.S, ((0, x) : ℝ × E.S) ∈ bandOpens E.S := fun x =>
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact (Prod.mk.inj (S.injOn_jS (hmid x) (hmid x') e)).2

/-- A point inside is not identified with a point of the edge of the product piece. -/
theorem jA_ne_jB_band {m : M} (hm : m ∈ (𝓡∂ 3).interior M) (i : Fin γ.numAnnuli) (z : Circle)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : B.jA m ≠ B.jB (d.band i (z, 0), θ) := fun e => by
  obtain ⟨j, p, hp, hb, -⟩ :=
    (B.eq_iff m hm (d.band i (z, 0), θ) ⟨d.band_mem_punctured i (by norm_num), hθ⟩).1 e
  exact d.band_notMem_body j hp (hb ▸ d.band_zero_mem_body i z)

/-- Two points of `M` are identified only if one is in `R₊` and the other in `R₋`. -/
theorem eq_or_ends_of_inclM_eq (hT : γ.tori = ∅) {m m' : M} (e : S.inclM m = S.inclM m') :
    m = m' ∨ (m ∈ γ.rPlus ∧ m' ∈ γ.rMinus) ∨ (m ∈ γ.rMinus ∧ m' ∈ γ.rPlus) := by
  have hsub := γ.isSide_rPlus.subset_boundary
  have hsub' := γ.isSide_rMinus.subset_boundary
  have hI : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → arccos t ∈ Ioo 0 π := fun ht =>
    ⟨arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩
  have hinj := S.isOpenEmbedding_jW.injective
  rcases point_cases hT m with hm | hm | hm | ⟨i, z, t, ht, rfl⟩ <;>
    rcases point_cases hT m' with hm' | hm' | hm' | ⟨j, z', t', ht', rfl⟩
  case inr.inl.inr.inl =>
    rw [S.inclM_rPlus (y := ⟨m, hsub hm⟩) hm, S.inclM_rPlus (y := ⟨m', hsub hm'⟩) hm'] at e
    exact Or.inl (congrArg Subtype.val
      (E.injOn_ofSide γ.isSide_rPlus hm hm' (S.jS_zero_injective e)))
  case inr.inl.inr.inr.inl => exact Or.inr (Or.inl ⟨hm, hm'⟩)
  case inr.inr.inl.inr.inl => exact Or.inr (Or.inr ⟨hm, hm'⟩)
  case inr.inr.inl.inr.inr.inl =>
    rw [S.inclM_rMinus (y := ⟨m, hsub' hm⟩) hm, S.inclM_rMinus (y := ⟨m', hsub' hm'⟩) hm'] at e
    exact Or.inl (congrArg Subtype.val (E'.injOn_ofSide γ.isSide_rMinus hm hm'
      (h.symm.injective (S.jS_zero_injective e))))
  case inl.inl =>
    rw [S.inclM_interior hm, S.inclM_interior hm'] at e
    exact Or.inl (B.injOn_jA hm hm' (hinj e))
  case inl.inr.inr.inr =>
    rw [S.inclM_interior hm, S.inclM_annulus_jB j z' ht'] at e
    exact absurd (hinj e) (jA_ne_jB_band hm j z' (hI ht'))
  case inr.inr.inr.inl =>
    rw [S.inclM_interior hm', S.inclM_annulus_jB i z ht] at e
    exact absurd (hinj e).symm (jA_ne_jB_band hm' i z (hI ht))
  case inr.inr.inr.inr.inr.inr =>
    rw [S.inclM_annulus_jB i z ht, S.inclM_annulus_jB j z' ht'] at e
    obtain ⟨hb, ha⟩ := Prod.mk.inj (B.injOn_jB ⟨d.band_mem_punctured i (by norm_num), hI ht⟩
      ⟨d.band_mem_punctured j (by norm_num), hI ht'⟩ (hinj e))
    obtain ⟨rfl, hp⟩ := d.band_eq (p := (z, 0)) (q := (z', 0)) (by norm_num) (by norm_num) hb
    rw [(Prod.mk.inj hp).1, (arccos_inj ht.1.le ht.2.le ht'.1.le ht'.2.le).1 ha]
    exact Or.inl rfl
  all_goals
    exfalso
    first
      | rw [S.inclM_interior hm] at e
      | rw [S.inclM_rPlus (y := ⟨m, hsub hm⟩) hm] at e
      | rw [S.inclM_rMinus (y := ⟨m, hsub' hm⟩) hm] at e
      | rw [S.inclM_annulus_jB i z ht] at e
    first
      | rw [S.inclM_interior hm'] at e
      | rw [S.inclM_rPlus (y := ⟨m', hsub hm'⟩) hm'] at e
      | rw [S.inclM_rMinus (y := ⟨m', hsub' hm'⟩) hm'] at e
      | rw [S.inclM_annulus_jB j z' ht'] at e
    first
      | exact S.jS_zero_ne _ _ e
      | exact S.jS_zero_ne _ _ e.symm

/-- Two points of the product piece are identified only if they are at the two ends. -/
theorem eq_or_ends_of_inclT_eq {p p' : Icc (-1 : ℝ) 1 × d.body} (e : S.inclT p = S.inclT p') :
    p = p' ∨ ((p.1 : ℝ) = 1 ∧ (p'.1 : ℝ) = -1) ∨ ((p.1 : ℝ) = -1 ∧ (p'.1 : ℝ) = 1) := by
  obtain ⟨t, q⟩ := p
  obtain ⟨t', q'⟩ := p'
  rcases height_cases t with ht | ht | ht <;> rcases height_cases t' with ht' | ht' | ht'
  case inl.inr.inl => exact Or.inr (Or.inl ⟨ht, ht'⟩)
  case inr.inl.inl => exact Or.inr (Or.inr ⟨ht, ht'⟩)
  case inl.inl =>
    rw [S.inclT_top ht, S.inclT_top ht'] at e
    exact Or.inl (Prod.ext (Subtype.ext (ht.trans ht'.symm)) (Subtype.ext (E.injOn_kB
      (d.body_subset_punctured q.2) (d.body_subset_punctured q'.2) (S.jS_zero_injective e))))
  case inr.inl.inr.inl =>
    rw [S.inclT_bottom ht, S.inclT_bottom ht'] at e
    exact Or.inl (Prod.ext (Subtype.ext (ht.trans ht'.symm)) (Subtype.ext (E'.injOn_kB
      (d.body_subset_punctured q.2) (d.body_subset_punctured q'.2)
      (h.symm.injective (S.jS_zero_injective e)))))
  case inr.inr.inr.inr =>
    rw [S.inclT_of_mem ht, S.inclT_of_mem ht'] at e
    obtain ⟨hq, ha⟩ := Prod.mk.inj (B.injOn_jB
      ⟨d.body_subset_punctured q.2, arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩
      ⟨d.body_subset_punctured q'.2, arccos_pos.2 ht'.2, arccos_lt_pi.2 ht'.1⟩
      (S.isOpenEmbedding_jW.injective e))
    exact Or.inl (Prod.ext (Subtype.ext ((arccos_inj t.2.1 t.2.2 t'.2.1 t'.2.2).1 ha))
      (Subtype.ext hq))
  all_goals
    exfalso
    first
      | rw [S.inclT_top ht] at e
      | rw [S.inclT_bottom ht] at e
      | rw [S.inclT_of_mem ht] at e
    first
      | rw [S.inclT_top ht'] at e
      | rw [S.inclT_bottom ht'] at e
      | rw [S.inclT_of_mem ht'] at e
    first
      | exact S.jS_zero_ne _ _ e
      | exact S.jS_zero_ne _ _ e.symm

/-- A point of `M` and a point of the product piece are identified only by the gluing or at
opposite ends. -/
theorem glued_or_ends_of_inclM_eq_inclT (hT : γ.tori = ∅) {m : M} {t : Icc (-1 : ℝ) 1}
    {q : d.body} (e : S.inclM m = S.inclT (t, q)) :
    (∃ i z, q = d.rim i z ∧ m = γ.collar i (z, (t : ℝ))) ∨
      (m ∈ γ.rPlus ∧ (t : ℝ) = -1) ∨ (m ∈ γ.rMinus ∧ (t : ℝ) = 1) := by
  have hinj := S.isOpenEmbedding_jW.injective
  rcases point_cases hT m with hm | hm | hm | ⟨i, z, s, hs, rfl⟩ <;>
    rcases height_cases t with ht | ht | ht
  case inr.inl.inr.inl => exact Or.inr (Or.inl ⟨hm, ht⟩)
  case inr.inr.inl.inl => exact Or.inr (Or.inr ⟨hm, ht⟩)
  case inr.inl.inl =>
    let y : (𝓡∂ 3).boundary M := ⟨m, γ.isSide_rPlus.subset_boundary hm⟩
    rw [S.inclM_rPlus (y := y) hm, S.inclT_top ht] at e
    obtain ⟨i, z, hy, hq⟩ := (E.ofSide_eq_kB_iff γ.isSide_rPlus (y := y) hm q.2).1
      (S.jS_zero_injective e)
    refine Or.inl ⟨i, z, Subtype.ext hq.symm, ?_⟩
    rw [ht]
    exact (congrArg Subtype.val hy).symm
  case inr.inr.inl.inr.inl =>
    let y : (𝓡∂ 3).boundary M := ⟨m, γ.isSide_rMinus.subset_boundary hm⟩
    rw [S.inclM_rMinus (y := y) hm, S.inclT_bottom ht] at e
    obtain ⟨i, z, hy, hq⟩ := (E'.ofSide_eq_kB_iff γ.isSide_rMinus (y := y) hm q.2).1
      (h.symm.injective (S.jS_zero_injective e))
    refine Or.inl ⟨i, z, Subtype.ext hq.symm, ?_⟩
    rw [ht]
    exact (congrArg Subtype.val hy).symm
  case inl.inr.inr =>
    rw [S.inclM_interior hm, S.inclT_of_mem ht] at e
    obtain ⟨j, p, hp, hq, -⟩ := (B.eq_iff m hm _
      ⟨d.body_subset_punctured q.2, arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩).1 (hinj e)
    exact absurd (hq ▸ q.2) (d.band_notMem_body j hp)
  case inr.inr.inr.inr.inr =>
    rw [S.inclM_annulus_jB i z hs, S.inclT_of_mem ht] at e
    obtain ⟨hb, ha⟩ := Prod.mk.inj (B.injOn_jB
      ⟨d.band_mem_punctured i (by norm_num), arccos_pos.2 hs.2, arccos_lt_pi.2 hs.1⟩
      ⟨d.body_subset_punctured q.2, arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩ (hinj e))
    rw [(arccos_inj hs.1.le hs.2.le t.2.1 t.2.2).1 ha]
    exact Or.inl ⟨i, z, Subtype.ext hb.symm, rfl⟩
  all_goals
    exfalso
    first
      | rw [S.inclM_interior hm] at e
      | rw [S.inclM_rPlus (y := ⟨m, γ.isSide_rPlus.subset_boundary hm⟩) hm] at e
      | rw [S.inclM_rMinus (y := ⟨m, γ.isSide_rMinus.subset_boundary hm⟩) hm] at e
      | rw [S.inclM_annulus_jB i z hs] at e
    first
      | rw [S.inclT_top ht] at e
      | rw [S.inclT_bottom ht] at e
      | rw [S.inclT_of_mem ht] at e
    first
      | exact S.jS_zero_ne _ _ e
      | exact S.jS_zero_ne _ _ e.symm

/-- The two pieces fill the manifold. -/
theorem range_inclM_union_range_inclT : range S.inclM ∪ range S.inclT = univ := by
  refine eq_univ_of_forall fun y => ?_
  rcases S.cover y with ⟨w, rfl⟩ | ⟨x, rfl⟩
  · rcases B.cover w with ⟨m, hm, rfl⟩ | ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩
    · exact Or.inl ⟨m, S.inclM_interior hm⟩
    · rcases d.mem_body_or_band hq with hb | ⟨i, ⟨z, r⟩, hp, rfl⟩
      · refine Or.inr ⟨(⟨cos θ, neg_one_le_cos θ, cos_le_one θ⟩, ⟨q, hb⟩), ?_⟩
        show S.cap (q, arccos (cos θ)) = _
        rw [arccos_cos hθ.1.le hθ.2.le, S.cap_of_mem hθ]
      · exact Or.inl ⟨_, (S.inclM_arm i z ⟨hp.1.le, hp.2⟩ ⟨hθ.1.le, hθ.2.le⟩).trans
          (S.cap_of_mem hθ)⟩
  · rcases E.exists_ofSide_or_body γ.isSide_rPlus x with ⟨y', hy', rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨y', S.inclM_rPlus hy'⟩
    · exact Or.inr ⟨(⟨1, by norm_num⟩, ⟨q, hq⟩), S.inclT_top rfl _⟩

/-- The top ends fill the seam. -/
theorem image_top : S.inclM '' γ.rPlus ∪ S.inclT '' {p | (p.1 : ℝ) = 1} =
    range fun x : E.S => S.jS (0, x) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨m, hm, rfl⟩ | ⟨⟨t, q⟩, ht, rfl⟩)
    · exact ⟨_, (S.inclM_rPlus (y := ⟨m, γ.isSide_rPlus.subset_boundary hm⟩) hm).symm⟩
    · exact ⟨_, (S.inclT_top ht q).symm⟩
  · rintro _ ⟨x, rfl⟩
    rcases E.exists_ofSide_or_body γ.isSide_rPlus x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨y, hy, S.inclM_rPlus hy⟩
    · exact Or.inr ⟨(⟨1, by norm_num⟩, ⟨q, hq⟩), rfl, S.inclT_top rfl _⟩

/-- The bottom ends fill the seam. -/
theorem image_bottom : S.inclM '' γ.rMinus ∪ S.inclT '' {p | (p.1 : ℝ) = -1} =
    range fun x : E.S => S.jS (0, x) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨m, hm, rfl⟩ | ⟨⟨t, q⟩, ht, rfl⟩)
    · exact ⟨_, (S.inclM_rMinus (y := ⟨m, γ.isSide_rMinus.subset_boundary hm⟩) hm).symm⟩
    · exact ⟨_, (S.inclT_bottom ht q).symm⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := h.symm.surjective x
    rcases E'.exists_ofSide_or_body γ.isSide_rMinus x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨y, hy, S.inclM_rMinus hy⟩
    · exact Or.inr ⟨(⟨-1, by norm_num⟩, ⟨q, hq⟩), rfl, S.inclT_bottom rfl _⟩

/-- The glued manifold is compact. -/
theorem compactSpace (hT : γ.tori = ∅) : CompactSpace S.Y := by
  have : CompactSpace d.body := isCompact_iff_compactSpace.1 d.isCompact_body
  refine ⟨?_⟩
  rw [← S.range_inclM_union_range_inclT]
  exact (isCompact_range (S.continuous_inclM hT)).union (isCompact_range S.continuous_inclT)

end Seam

end GaugeAnalysis.Closure

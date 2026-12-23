/-
The one relation between the crossing and curl skein of a connected surface and its quotient by the
relations of the circles.
-/
import Canon.Lemmas.Homfly.CircleBeside.Relation
import Canon.Lemmas.Homfly.CrossingCurlForms

/-!
# The circle alone

Over a connected surface without distinguished points the crossing and curl relations give the
relation of a null-homotopic circle beside every diagram but the empty one. So the relation of one
circle alone is all that separates `Homfly.CrossingCurlSkein` from `Homfly.ClosedSkein`.

## Main results

* `Homfly.CrossingCurlSkein.ker_toClosedSkein_eq_span_singleton`
-/

noncomputable section

namespace Homfly

open Set
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F : Set ℂ}

/-- The thickening of a surface with connected interior is connected. -/
theorem isPreconnected_thickening (hF : IsPreconnected (interior F)) :
    IsPreconnected (thickening F) := by
  have e : thickening F = (fun q : ℂ × ℝ => (!₂[q.1.re, q.1.im, q.2] : R3)) ''
      (interior F ×ˢ univ) := by
    ext p
    constructor
    · refine fun hp => ⟨(shadow p, p 2), ⟨hp, mem_univ _⟩, ?_⟩
      ext k
      fin_cases k <;> rfl
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
  rw [e]
  refine (hF.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  exacts [Complex.continuous_re.comp continuous_fst, Complex.continuous_im.comp continuous_fst,
    continuous_snd]

/-- **The relation of one circle alone** separates the skein of the crossing and curl relations of
a connected surface from its quotient by the relations of all circles. -/
theorem CrossingCurlSkein.ker_toClosedSkein_eq_span_singleton (hF : IsPreconnected (interior F))
    {φ : R3 → R3} (hφ : IsChartIn (thickening F) φ) {O : ClosedLink F}
    (hO : ShowsPicture φ trivialCircle O.1) (hO' : AgreeOff φ (ClosedLink.empty F).1 O.1) :
    LinearMap.ker (toClosedSkein F x v z) =
      Submodule.span R {((↑v⁻¹ : R) - v) • mk x v z (ClosedLink.empty F) - z • mk x v z O} := by
  have h00 : (0 : R3) ∈ Skein.standardBall := fun k => by simp
  have hc := isPreconnected_thickening hF
  have h0 : (ClosedLink.empty F).1.points = ∅ := by
    simp [ClosedLink.empty, FramedCurves.points]
  have he : ∀ φ, ShowsPicture φ ∅ (ClosedLink.empty F).1 := fun φ => by simp [ShowsPicture, h0]
  rw [ker_toClosedSkein]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨φ', T, T', hφ', h, h', ha, rfl⟩
    by_cases hT : T.1.points = ∅
    · have e1 : mk x v z T = mk x v z (ClosedLink.empty F) :=
        mk_congr (IsSurfaceTangle.mk_eq_of_points_eq _ _ (hT.trans h0.symm))
      have e2 : mk x v z T' = mk x v z O := by
        refine mk_congr (mk_eq_of_trivialCircle (T := ClosedLink.empty F) hφ' (he _) h' ?_ hφ
          (he _) hO hO' hc subset_rfl (by simp [h0]) (hφ'.2 ⟨0, h00, rfl⟩) (hφ.2 ⟨0, h00, rfl⟩))
        rw [AgreeOff, h0, ← hT]
        exact ha
      rw [e1, e2]
      exact Submodule.subset_span rfl
    · obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hT
      have hqF : q.1 ∈ thickening F := IsEmbeddingFamily.fst_mem_thickening T.2 hq
      rw [smul_mk_trivialCircle x v z (by simp) hφ' h h' ha ⟨q, hq,
        hc.subset_connectedComponentIn (hφ'.2 ⟨0, h00, rfl⟩) subset_rfl hqF⟩, sub_self]
      exact Submodule.zero_mem _
  · rintro _ rfl
    exact ⟨φ, ClosedLink.empty F, O, hφ, he _, hO, hO', rfl⟩

/-- **With distinguished points the circles follow**: over a connected surface with a distinguished
point on its boundary the skein with the relations of the circles is the skein of the crossing and
curl relations. -/
theorem SurfaceSkein.exists_equiv_crossingCurlSkein {Qin Qout : Set ℂ}
    (hF : Knot.IsPlanarSurface F ∨ F = univ) (hQ : Qin ∪ Qout ⊆ frontier F)
    (hd : Disjoint Qin Qout) (hc : IsPreconnected (interior F)) (hne : (Qin ∪ Qout).Nonempty) :
    ∃ e : SurfaceSkein F Qin Qout hF hQ hd x v z ≃ₗ[R] CrossingCurlSkein F x v z Qin Qout,
      ∀ L, e (SurfaceSkein.mk hF hQ hd x v z L) = CrossingCurlSkein.mk x v z L := by
  have h : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z ∪
      loopRelators (thickening F) (IsSurfaceTangle F Qin Qout) v z) =
      Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F Qin Qout) x v z) := by
    refine le_antisymm (Submodule.span_le.2 (union_subset Submodule.subset_span ?_))
      (Submodule.span_mono subset_union_left)
    rintro _ ⟨φ, T, T', hφ, h, h', ha, rfl⟩
    obtain ⟨i⟩ : Nonempty (Fin T.1.1) := by
      rcases union_nonempty.1 hne with hne | hne
      · exact range_nonempty_iff_nonempty.1 (T.2.2.2.2.2.2.2.2.1 ▸ hne.image onPlane)
      · exact range_nonempty_iff_nonempty.1 (T.2.2.2.2.2.2.2.2.2.1 ▸ hne.image onPlane)
    have hi : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hrel := CrossingCurlSkein.smul_mk_trivialCircle x v z
      (disjoint_interior_frontier.symm.mono_left hQ) hφ h h' ha
      ⟨_, Or.inl (mem_iUnion.2 ⟨i, 1 / 2, ⟨hi.1.le, hi.2.le⟩, 1, 1, 0, one_pos, one_pos, rfl⟩),
        (isPreconnected_thickening hc).subset_connectedComponentIn
          (hφ.2 ⟨0, fun k => by simp, rfl⟩) subset_rfl (T.2.2.2.2.2.2.1 i _ hi)⟩
    let π : (Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) →₀ R) →ₗ[R]
        CrossingCurlSkein F x v z Qin Qout := Submodule.mkQ _
    have hπ : ∀ L (c : R), π (Finsupp.single (Quot.mk _ L) c) = c • CrossingCurlSkein.mk x v z L :=
      fun L c => by
        rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
        rfl
    refine (Submodule.Quotient.mk_eq_zero _).1 (?_ : π _ = 0)
    rw [map_sub, hπ, hπ, hrel, sub_self]
  exact ⟨Submodule.quotEquivOfEq _ _ h, fun L => rfl⟩

end Homfly

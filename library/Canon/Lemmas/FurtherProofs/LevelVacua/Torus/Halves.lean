/-
The half translation of the torus in the lines of a cut.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Discs
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.MeridianRank
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.TwoSeams

/-!
# The half translation exchanges the halves of the sphere

The torus with two marked points is glued from the sphere with two marked points on a meridian, and
this sphere is cut along the equator into two spheres with one such point.  The half translation of
the torus carries the seam of the one glueing to that of the other, so that it exchanges the halves.

## Main results

* `LevelVacua.isPairLabelling_halves`: the labels of the halves.
* `LevelVacua.pairComponent_halfShift`: **the half translation in the lines of the cut.**
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus AlgebraicTopology Set
open FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] {c : _}
  {G : ((meridianSphere {1 / 2}).union (meridianSphere {1 / 2})).Glueing
    (sumInl _ _ (northPoint 0 _ _)) (sumInr _ _ (southPoint 0 _ _)) c
    (meridianSphere {1 / 4, 3 / 4})}

/-- The glueing of the sphere onto the torus with two marked points. -/
abbrev pairGlueing := circleGlueing {1 / 4, 3 / 4} (by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro t (rfl | rfl) <;> norm_num)

omit [LabelSet Λ] in
/-- The poles of the sphere are poles of the halves. -/
theorem collapse_poles
    (hG : ∀ t s, 1 / 2 < t → t ≤ 1 → G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]))
    (hG' : ∀ t s, 0 ≤ t → t < 1 / 2 → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s])) :
    G.collapse north = Sum.inr north ∧ G.collapse south = Sum.inl south := by
  have hn := hG' 0 0 le_rfl (by norm_num)
  have hs := hG 1 0 (by norm_num) le_rfl
  rw [sphPt_of_fst_eq_zero rfl, sphPt_of_fst_eq_zero (by norm_num)] at hn
  rw [sphPt_of_fst_eq_one rfl, sphPt_of_fst_eq_one (by norm_num)] at hs
  exact ⟨hn, hs⟩

/-- The labels of the two halves of the sphere, for labels `a`, `b` at `1 / 4`, `3 / 4`. -/
theorem isPairLabelling_halves
    (hG : ∀ t s, 1 / 2 < t → t ≤ 1 → G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]))
    (hG' : ∀ t s, 0 ≤ t → t < 1 / 2 → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s]))
    {f : ℝ → Λ} {a b : Λ} (ha : f (1 / 4) = a) (hb : f (3 / 4) = b) (μ ν : Λ) :
    IsPairLabelling (A := meridianLabeled {1 / 2} ν (fun _ => b) (LabelSet.dual μ))
      (B := meridianLabeled {1 / 2} μ (fun _ => a) (LabelSet.dual ν))
      (Z := Labeled.mk _ (pairGlueing.label (circleLabeled _ f).label μ)) G := by
  -- a point of the torus, its images in the sphere and in one of the halves
  have key (t : ℝ) (ht : t ∈ ({1 / 4, 3 / 4} : Finset ℝ)) (h₀ : 0 < t) (h₁ : t < 1)
      (x : ((meridianSphere {1 / 2}).union (meridianSphere {1 / 2})).points)
      (hx : G.collapse (sphPt !₂[t, 1 / 2]) = x.1) :
      G.label (pairGlueing.label (circleLabeled _ f).label μ) ν x = f t := by
    have hp : sphPt !₂[t, 1 / 2] ∈ (meridianSphere {1 / 4, 3 / 4}).points :=
      mem_points_meridianSphere.2 (Or.inr ⟨t, ht, rfl⟩)
    refine (G.label_collapse _ ν ⟨_, hp⟩ x hx).trans ((pairGlueing.label_collapse _ μ
      ⟨_, mem_points_circleTorus.2 ⟨t, ht, rfl⟩⟩ ⟨_, hp⟩ ?_).trans
        (label_circleLabeled h₀.le h₁ rfl))
    exact (collapse_comp_proj_eventuallyEq (z := !₂[t, 1 / 2]) h₀ h₁).eq_of_nhds
  obtain ⟨hn, hs⟩ := collapse_poles hG hG'
  set A := meridianLabeled {1 / 2} ν (fun _ => b) (LabelSet.dual μ)
  set B := meridianLabeled {1 / 2} μ (fun _ => a) (LabelSet.dual ν)
  have hν : A.label (northPoint 0 _ _) = ν := meridianLabeled_north _ _ _ _
  have hN : sphPt !₂[1 / 2, 1 / 2] ≠ north := sphPt_ne_north (by norm_num) (by norm_num)
  have hS : sphPt !₂[1 / 2, 1 / 2] ≠ south := sphPt_ne_south (by norm_num) (by norm_num)
  rintro ⟨u | u, hu⟩
  · show G.label _ (A.label (northPoint 0 _ _)) _ = A.label ⟨u, Finset.inl_mem_disjSum.1 hu⟩
    rw [hν]
    rcases mem_points_meridianSphere.1 (Finset.inl_mem_disjSum.1 hu) with (rfl | rfl) | ⟨t, ht, rfl⟩
    · exact (G.label_left _ _).trans hν.symm
    · exact (G.label_collapse _ ν (southPoint 0 _ _) (sumInl _ _ (southPoint 0 _ _)) hs).trans
        ((pairGlueing.label_right _ μ).trans (meridianLabeled_south _ _ _ _).symm)
    · obtain rfl := Finset.mem_singleton.1 ht
      refine (key (3 / 4) (by simp) (by norm_num) (by norm_num) _ ?_).trans (hb.trans
        (meridianLabeled_of_ne _ _ _ _ (fun h => hN (congrArg Subtype.val h))
          fun h => hS (congrArg Subtype.val h)).symm)
      exact (hG _ _ (by norm_num) (by norm_num)).trans
        (congrArg (fun t => Sum.inl (sphPt !₂[t, 1 / 2])) (by norm_num))
  · show G.label _ (A.label (northPoint 0 _ _)) _ = B.label ⟨u, Finset.inr_mem_disjSum.1 hu⟩
    rw [hν]
    rcases mem_points_meridianSphere.1 (Finset.inr_mem_disjSum.1 hu) with (rfl | rfl) | ⟨t, ht, rfl⟩
    · exact (G.label_collapse _ ν (northPoint 0 _ _) (sumInr _ _ (northPoint 0 _ _)) hn).trans
        ((pairGlueing.label_left _ μ).trans (meridianLabeled_north _ _ _ _).symm)
    · exact (G.label_right _ _).trans (meridianLabeled_south _ _ _ _).symm
    · obtain rfl := Finset.mem_singleton.1 ht
      refine (key (1 / 4) (by simp) (by norm_num) (by norm_num) _ ?_).trans (ha.trans
        (meridianLabeled_of_ne _ _ _ _ (fun h => hN (congrArg Subtype.val h))
          fun h => hS (congrArg Subtype.val h)).symm)
      exact (hG' _ _ (by norm_num) (by norm_num)).trans
        (congrArg (fun t => Sum.inr (sphPt !₂[t, 1 / 2])) (by norm_num))

omit [LabelSet Λ] in
/-- Translations of the torus are homotopic to the identity. -/
theorem homotopic_addDiffeo (a : FlatTorus 2) :
    ContinuousMap.Homotopic (.id _) (⟨FlatTorus.addDiffeo a, (FlatTorus.addDiffeo a).continuous⟩ :
      C(FlatTorus 2, FlatTorus 2)) := by
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective a
  refine ⟨⟨⟨fun p => FlatTorus.addDiffeo (FlatTorus.proj ((p.1 : ℝ) • v)) p.2,
    (FlatTorus.contMDiff_addDiffeo_smul v).continuous.comp
      (continuous_subtype_val.prodMap continuous_id)⟩, fun y => ?_, fun y => ?_⟩⟩
  · show FlatTorus.addDiffeo (FlatTorus.proj ((0 : ℝ) • v)) y = y
    rw [zero_smul, FlatTorus.proj_zero, FlatTorus.addDiffeo_zero]
    rfl
  · show FlatTorus.addDiffeo (FlatTorus.proj ((1 : ℝ) • v)) y = _
    rw [one_smul]
    rfl

omit [LabelSet Λ] in
/-- The glueing of the sphere onto the torus, followed by the half translation. -/
theorem exists_halfGlueing : ∃ L : (meridianSphere {1 / 4, 3 / 4}).Glueing (northPoint 0 _ _)
    (southPoint 0 _ _) poleGlueingMap (circleTorus {1 / 4, 3 / 4}),
    ∀ y, L.collapse y = collapse (halfShift.1 y) := by
  let i : C(FlatTorus 2, FlatTorus 2) := ⟨halfShift.1, halfShift.1.continuous⟩
  let j : C(FlatTorus 2, FlatTorus 2) := ⟨halfShift.1.symm, halfShift.1.symm.continuous⟩
  have h : j.Homotopic (j.comp i) :=
    (ContinuousMap.Homotopic.refl j).comp (homotopic_addDiffeo (.proj !₂[1 / 2, 0]))
  rw [show j.comp i = .id _ from ContinuousMap.ext halfShift.1.symm_apply_apply] at h
  obtain ⟨L, hL⟩ := StandardSpheres.exists_glueing_of_markedDiffeo_of_push pairGlueing
    ⟨halfShift.1.symm, halfShift.2.symm⟩ ((congrArg (fun m => Submodule.comap m _)
      ((singularCohomologyB.map_eq_of_homotopic ℤ ℤ 1 h).trans
        (singularCohomologyB.map_id _ _ _))).trans (Submodule.comap_id _))
  exact ⟨L, fun y => (congrArg L.collapse (halfShift.1.symm_apply_apply y)).symm.trans (hL _)⟩

omit [LabelSet Λ] in
/-- The two halves of the sphere are glued along the equator. -/
theorem sphPt_half_mem_range_seam
    (hG : ∀ t s, 1 / 2 < t → t ≤ 1 → G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]))
    (hG' : ∀ t s, 0 ≤ t → t < 1 / 2 → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s]))
    (s : ℝ) : sphPt !₂[1 / 2, s] ∈ range G.seam := by
  by_contra h
  -- every point other than the two glued ones comes from a point off the equator
  have key : ∀ x ∉ ({Sum.inl north, Sum.inr south} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      ∃ t s', 0 ≤ t ∧ t ≤ 1 ∧ t ≠ 1 / 2 ∧ G.collapse (sphPt !₂[t, s']) = x := by
    have hz (z : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t = z 0) : !₂[t, z 1] = z := by
      ext i
      fin_cases i
      exacts [ht, rfl]
    rintro (u | u) hu
    · by_cases hS : u = south
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, (hG _ _ (by norm_num) le_rfl).trans
          (congrArg Sum.inl ((sphPt_of_fst_eq_one (by norm_num)).trans hS.symm))⟩
      · obtain ⟨z, h₀, h₁, rfl⟩ := exists_sphPt_eq u (fun h => hu (by simp [h])) hS
        exact ⟨(z 0 + 1) / 2, z 1, by linarith, by linarith, fun h => by linarith,
          (hG _ _ (by linarith) (by linarith)).trans
            (congrArg (fun z => Sum.inl (sphPt z)) (hz z (by ring)))⟩
    · by_cases hN : u = north
      · exact ⟨0, 0, le_rfl, zero_le_one, by norm_num, (hG' _ _ le_rfl (by norm_num)).trans
          (congrArg Sum.inr ((sphPt_of_fst_eq_zero (by norm_num)).trans hN.symm))⟩
      · obtain ⟨z, h₀, h₁, rfl⟩ := exists_sphPt_eq u hN fun h => hu (by simp [h])
        exact ⟨z 0 / 2, z 1, by linarith, by linarith, fun h => by linarith,
          (hG' _ _ (by linarith) (by linarith)).trans
            (congrArg (fun z => Sum.inr (sphPt z)) (hz z (by ring)))⟩
  have hm := G.bijOn_collapse.mapsTo h
  obtain ⟨t, s', h₀, h₁, hne, he⟩ := key _ hm
  have h' : sphPt !₂[t, s'] ∉ range G.seam := fun hs =>
    hm (Or.inl (he.symm.trans ((G.mem_range_seam_iff _).1 hs)))
  have h2 : Real.cos (Real.pi * (1 / 2)) = Real.cos (Real.pi * t) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => x.1 2)
      (G.bijOn_collapse.injOn h h' he.symm)
  have h3 := Real.injOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ h2
  exact hne (mul_left_cancel₀ Real.pi_ne_zero h3).symm

omit [LabelSet Λ] in
/-- The half translation exchanges the two halves. -/
theorem swap_collapse_halfShift
    (hG : ∀ t s, 1 / 2 < t → t ≤ 1 → G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]))
    (hG' : ∀ t s, 0 ≤ t → t < 1 / 2 → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s]))
    {y : FlatTorus 2} (hy : y ∉ range seam) (hy' : collapse y ∉ range G.seam) :
    (G.collapse (collapse y)).swap = G.collapse (collapse (halfShift.1 y)) := by
  obtain ⟨t, s, h₀, h₁, rfl⟩ : ∃ t s, 0 < t ∧ t < 1 ∧ FlatTorus.proj !₂[t, s] = y := by
    rw [range_seam] at hy
    obtain ⟨h₀, h₁⟩ := lift_fst_mem_Ioo hy
    refine ⟨_, FlatTorus.lift y 1, h₀, h₁, (congrArg FlatTorus.proj ?_).trans
      (FlatTorus.proj_lift y)⟩
    ext i
    fin_cases i <;> rfl
  have hc {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
      collapse (FlatTorus.proj !₂[t, s]) = sphPt !₂[t, s] :=
    (collapse_comp_proj_eventuallyEq (z := !₂[t, s]) h₀ h₁).eq_of_nhds
  rw [hc h₀ h₁] at hy' ⊢
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [hG' _ _ h₀.le h, show halfShift.1 (.proj !₂[t, s]) = FlatTorus.proj !₂[t + 1 / 2, s] from
      addDiffeo_half_proj 0 (by push_cast; ring) _, hc (by linarith) (by linarith),
      hG _ _ (by linarith) (by linarith)]
    exact congrArg (fun t => Sum.inl (sphPt !₂[t, s])) (by ring)
  · exact absurd (sphPt_half_mem_range_seam hG hG' s) hy'
  · rw [hG _ _ h h₁.le, show halfShift.1 (.proj !₂[t, s]) = FlatTorus.proj !₂[t - 1 / 2, s] from
      addDiffeo_half_proj (-1) (by push_cast; ring) _, hc (by linarith) (by linarith),
      hG' _ _ (by linarith) (by linarith)]
    exact congrArg (fun t => Sum.inr (sphPt !₂[t, s])) (by ring)

/-- **The half translation in the lines of the cut**: it exchanges the two halves. -/
theorem pairComponent_halfShift [Finite Λ] (V : BordismB.ModularFunctor Λ)
    (hV : HasSymmetricUnion V)
    (hG : ∀ t s, 1 / 2 < t → t ≤ 1 → G.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]))
    (hG' : ∀ t s, 0 ≤ t → t < 1 / 2 → G.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s]))
    {f g : ℝ → Λ} {a b : Λ} (ha : f (1 / 4) = a) (hb : f (3 / 4) = b) (ha' : g (3 / 4) = a)
    (hb' : g (1 / 4) = b) (μ ν : Λ) (x : V.obj (circleLabeled _ f)) :
    pairComponent V (isPairLabelling_halves hG hG' hb' ha' ν μ)
        (V.glueIso pairGlueing _
          (V.map (halfShiftHom f g (hb'.trans hb.symm) (ha'.trans ha.symm)) x) ν) =
      TensorProduct.comm ℂ _ _ (pairComponent V (isPairLabelling_halves hG hG' ha hb μ ν)
        (V.glueIso pairGlueing _ x μ)) := by
  obtain ⟨L, hL⟩ := exists_halfGlueing
  have hglued : L.IsGluedMorphism pairGlueing (Morphism.id _)
      (halfShiftHom f g (hb'.trans hb.symm) (ha'.trans ha.symm)).toMorphism :=
    ⟨rfl, ⟨_, Morphism.isMarkedDiffeo_refl _⟩, halfShift, rfl, rfl, rfl, rfl,
      fun y _ => (hL y).symm⟩
  let S := meridianSphere {1 / 4, 3 / 4}
  let ι : ∀ κ, Labeled.mk S (L.label (circleLabeled _ f).label κ) ⟶
      Labeled.mk S (pairGlueing.label (circleLabeled _ g).label κ) := fun κ =>
    ⟨Morphism.id _, preservesLabels_of_isGluedMorphism hglued (Labeled.Hom.preservesLabels _) κ⟩
  have e : L.label (circleLabeled _ f).label ν = pairGlueing.label (circleLabeled _ g).label ν :=
    funext fun p => ((ι ν).preservesLabels ⟨_, Morphism.isMarkedDiffeo_refl _⟩ rfl p).symm
  have key : ∀ (m : S.points → Λ) (e : L.label (circleLabeled _ f).label ν = m)
      (k : IsPairLabelling (A := meridianLabeled {1 / 2} μ (fun _ => a) (LabelSet.dual ν))
        (B := meridianLabeled {1 / 2} ν (fun _ => b) (LabelSet.dual μ)) (Z := Labeled.mk S m) G)
      (j : Labeled.mk S (L.label (circleLabeled _ f).label ν) ⟶ Labeled.mk S m)
      (hj : j.toMorphism = Morphism.id _) (w), pairComponent V k (V.map j w) =
        pairComponent V (Z := Labeled.mk S (L.label (circleLabeled _ f).label ν)) (e ▸ k) w := by
    rintro _ rfl k j hj w
    rw [show j = 𝟙 _ from Labeled.Hom.ext hj, V.map_id]
    rfl
  refine (congrArg _ (V.glueIso_glueingMap L pairGlueing _ _ _ ι (fun _ => rfl) hglued x ν)).trans
    ((key _ e _ (ι ν) rfl _).trans ?_)
  have (x : Λ) (f) (y) : Subsingleton (singularCohomologyB ℤ
      (meridianLabeled {1 / 2} x f y).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  obtain ⟨hn, hs⟩ := collapse_poles hG hG'
  refine comm_pairComponent_glueIso (Z := circleLabeled _ f) (K := pairGlueing) (H := G) (L := L)
    (A := meridianLabeled {1 / 2} ν (fun _ => b) (LabelSet.dual μ))
    (B := meridianLabeled {1 / 2} μ (fun _ => a) (LabelSet.dual ν)) (s := southPoint 0 _ _)
    (n := northPoint 0 _ _) V hV hn hs hn hs (fun y hy hy' => ?_)
    (isPairLabelling_halves hG hG' ha hb μ ν) _ x
  exact (swap_collapse_halfShift hG hG' hy hy').trans (congrArg G.collapse (hL y).symm)

end LevelVacua

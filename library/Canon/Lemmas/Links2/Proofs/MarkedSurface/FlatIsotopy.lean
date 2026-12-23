/-
Isotopic multicurves of a marked surface: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links.Proofs.Skein.VerticalPosition
import Canon.Lemmas.Links2.Proofs.MarkedSurface.FlatFamily
import Canon.Lemmas.Links2.Proofs.StatedTangle.CurvePush
import Canon.Lemmas.Links2.Proofs.StatedTangle.FramedCurves

/-!
# Isotopies of multicurves

An official isotopy of multicurves is a smooth family of bands, whose edges lie over disjoint
embedded curves.  With their ends pushed into the surface, and with heights and vectors which go
from those of the first multicurve to those of the last one, these curves are an isotopy of
multicurves of the proofs.

## Main results

* `Published2.Links.MarkedSurface.isIsotopic_of_curves`: multicurves over isotopic curves.
* `Published2.Links.MarkedSurface.isIsotopic_iff`
-/

noncomputable section

open Set Function Canon Canon.Skein Skein
open Published2.Links.StatedTangle Published.Links.MullerDiagram
open scoped Manifold ContDiff

namespace Published2.Links

section HeightLength

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The height of a framed point and the vertical part of its vector. -/
def StatedTangle.heightLength (P : FramedPoint F) : ℝ × ℝ := (P.height, P.vector.2)

variable [IsManifold (𝓡∂ 2) ∞ F]

theorem StatedTangle.contMDiff_heightLength :
    ContMDiff thickeningModel.tangent 𝓘(ℝ, ℝ × ℝ) ∞ (heightLength : FramedPoint F → ℝ × ℝ) :=
  contMDiff_height.prodMk_space contMDiff_vectorSnd

/-- The framed points of an embedded diagram are vertical, with heights between `0` and `1`. -/
theorem StatedTangle.heightLength_mem {α : Tangle F} (hα : α.IsEmbeddedDiagram) {P : FramedPoint F}
    (hP : P ∈ α.support) : heightLength P ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) ∧
      vertPoint P.proj.1 (heightLength P).1 (heightLength P).2 = P := by
  obtain ⟨⟨c, hc, h⟩, hI⟩ : (∃ c > (0 : ℝ), P.vector = (0, c)) ∧ P.height ∈ Ioo (0 : ℝ) 1 := by
    rcases hP with hP | hP
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hP
      exact ⟨hα.1 i t, α.isTangleBand.loop_height i t⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hP
      exact ⟨hα.2.1 i t ht, α.isTangleBand.arc_height i t ht⟩
  have e : heightLength P = (P.height, c) := Prod.ext rfl (congrArg Prod.snd h :)
  rw [e]
  exact ⟨⟨hI, hc⟩, (eq_vertPoint h).symm⟩

end HeightLength

namespace MarkedSurface

variable {S : Canon.MarkedSurface}

/-- **Multicurves over isotopic curves.**  Two multicurves of the proofs are isotopic when a smooth
family of disjoint embedded curves leads from the curves under the first to those under the second
one, the closed curves do not bound discs, and the ends keep their order on the boundary edges. -/
theorem isIsotopic_of_curves {C C' : S.FlatMulticurve}
    {x : Fin C.link.numLoops → ℝ × ℝ → S.punctured} {y : Fin C.link.numArcs → ℝ × ℝ → S.punctured}
    (hx : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (x i))
    (hy : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (y j) (univ ×ˢ Icc 0 1))
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, IsLoopArcSystem (fun i t => x i (u, t)) fun j t => y j (u, t))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ¬ Surface.BoundsDisk (range fun t => x i (u, t)))
    (ho : ∀ p q : C.link.End, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      S.BoundaryPrecedes (y p.1 (u, endTime p.2)) (y q.1 (u, endTime q.2)) →
        S.BoundaryPrecedes (y p.1 (v, endTime p.2)) (y q.1 (v, endTime q.2)))
    (h₀ : IsFramedAlong C.link.toTangle (fun i t => x i (0, t)) (fun j t => y j (0, t))
      C.link.loop C.link.arc) {P : Fin C.link.numLoops → ℝ → FramedPoint S.punctured}
    {Q : Fin C.link.numArcs → ℝ → FramedPoint S.punctured}
    (h₁ : IsFramedAlong C'.link.toTangle (fun i t => x i (1, t)) (fun j t => y j (1, t)) P Q) :
    C.IsIsotopic C' := by
  obtain ⟨z, hz0, hze, hzs, hz⟩ := exists_curvePush hx hy hs
  let w : ℝ → ℝ := Real.smoothTransition
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff
  have hwI (v) : w v ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hw0 : w 0 = 0 := Real.smoothTransition.zero
  have hw1 : w 1 = 1 := Real.smoothTransition.one
  let e (v : ℝ) : ℝ := w v * (1 - w v)
  have he : ContDiff ℝ ∞ e := hw.mul (contDiff_const.sub hw)
  have hv (v) := hz (e v) ⟨mul_nonneg (hwI v).1 (sub_nonneg.2 (hwI v).2),
    mul_le_one₀ (hwI v).2 (sub_nonneg.2 (hwI v).2) (sub_le_self _ (hwI v).1)⟩ (w v) (hwI v)
  -- the heights and the lengths of the vectors
  let mean (v : ℝ) (A B : FramedPoint S.punctured) : ℝ × ℝ :=
    (1 - w v) • heightLength A + w v • heightLength B
  have hmean (v) {A B} (hA : A ∈ C.link.support) (hB : B ∈ C'.link.support) :
      mean v A B ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) :=
    (convex_Ioo (0 : ℝ) 1).prod (convex_Ioi (0 : ℝ)) (heightLength_mem C.isFlat.1 hA).1
      (heightLength_mem C'.isFlat.1 hB).1 (sub_nonneg.2 (hwI v).2) (hwI v).1 (sub_add_cancel 1 _)
  have hmeans {s : Set ℝ} {A B : ℝ → FramedPoint S.punctured}
      (hA : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ A s)
      (hB : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ B s) :
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mean p.1 (A p.2) (B p.2)) (univ ×ˢ s) := by
    have h {A : ℝ → FramedPoint S.punctured}
        (hA : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ A s) :
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => heightLength (A p.2)) (univ ×ˢ s) :=
      (contMDiff_heightLength.comp_contMDiffOn hA).contDiffOn.comp contDiffOn_snd fun p hp => hp.2
    exact ((contDiff_const.sub (hw.comp contDiff_fst)).contDiffOn.smul (h hA)).add
      ((hw.comp contDiff_fst).contDiffOn.smul (h hB))
  have hL (i) : ContDiff ℝ ∞ fun p : ℝ × ℝ => mean p.1 (C.link.loop i p.2) (P i p.2) := by
    have := hmeans (h₀.contMDiff i).contMDiffOn (h₁.contMDiff i).contMDiffOn (s := univ)
    rwa [univ_prod_univ, contDiffOn_univ] at this
  have hA (j) := hmeans (h₀.contMDiffOn j) (h₁.contMDiffOn j)
  -- the later ends are higher
  have hlt (v) (p q : C.link.End)
      (h : S.BoundaryPrecedes (y p.1 (w v, endTime p.2)) (y q.1 (w v, endTime q.2))) :
      (mean v (C.link.arc p.1 (endTime p.2)) (Q p.1 (endTime p.2))).1 <
        (mean v (C.link.arc q.1 (endTime q.2)) (Q q.1 (endTime q.2))).1 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hend (q : C.link.End) := C'.link.toTangle.exists_endPoint_of_mem_support
      (h₁.arc_mem q.1 (endTime_mem q.2)) (h₁.arc_shadow q.1 _ (endTime_mem q.2) ▸
        ((hs 1 h1).mem_boundary_iff q.1 _ (endTime_mem q.2)).2 (by cases q.2 <;> simp [endTime]))
    obtain ⟨⟨p', hp'⟩, q', hq'⟩ := hend p, hend q
    have l₀ := C.isFlat.2.2 p q (by
      rw [Tangle.endPoint, Tangle.endPoint, h₀.arc_shadow _ _ (endTime_mem _),
        h₀.arc_shadow _ _ (endTime_mem _)]
      exact ho p q _ (hwI v) _ h0 h)
    have l₁ := C'.isFlat.2.2 p' q' (by
      rw [hp', hq', h₁.arc_shadow _ _ (endTime_mem _), h₁.arc_shadow _ _ (endTime_mem _)]
      exact ho p q _ (hwI v) _ h1 h)
    rw [hp', hq'] at l₁
    refine sub_pos.1 ((Tangle.convexComb_pos (hwI v) (sub_pos.2 l₀) (sub_pos.2 l₁)).trans_eq ?_)
    simp only [mean, heightLength, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Tangle.endPoint]
    ring
  have hb (v) : IsTangleBand
      (fun i t => vertPoint (x i (w v, t)) (mean v (C.link.loop i t) (P i t)).1
        (mean v (C.link.loop i t) (P i t)).2)
      fun j t => vertPoint (z (e v) j (w v, t)) (mean v (C.link.arc j t) (Q j t)).1
        (mean v (C.link.arc j t) (Q j t)).2 := by
    refine isTangleBand_vertPoint (hv v).1 (fun j b => (hv v).2 j b ?_)
      (fun i => contDiffOn_univ.1 ((hL i).contDiffOn.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        (v, t)).contDiffOn (mapsTo_univ _ _)))
      (fun i t => by simp only [h₀.periodic i t, h₁.periodic i t])
      (fun i t => hmean v (h₀.loop_mem i t) (h₁.loop_mem i t))
      (fun j => (hA j).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (v, t)).contDiffOn
        fun t ht => ⟨mem_univ _, ht⟩)
      (fun j t ht => hmean v (h₀.arc_mem j ht) (h₁.arc_mem j ht)) fun p q hpq hpq' => ?_
    · rcases (hwI v).1.eq_or_lt with h | h
      · exact .inr (h ▸ h₀.transverse j b)
      rcases (hwI v).2.eq_or_lt with h' | h'
      · exact .inr (h'.symm ▸ h₁.transverse j b)
      · exact .inl (mul_pos h (sub_pos.2 h'))
    · rw [hze, hze] at hpq'
      have hne : y p.1 (w v, endTime p.2) ≠ y q.1 (w v, endTime q.2) := fun h => hpq (by
        obtain ⟨e₁, e₂⟩ := (hs _ (hwI v)).eq_imp _ _ _ (endTime_mem p.2) _ (endTime_mem q.2) h
        exact Prod.ext e₁ (by revert e₂; cases p.2 <;> cases q.2 <;> simp [endTime]))
      rcases boundaryPrecedes_or hpq' hne with h | h
      exacts [(hlt v p q h).ne, (hlt v q p h).ne']
  have hm0 (A B : FramedPoint S.punctured) : mean 0 A B = heightLength A := by simp [mean, hw0]
  have hm1 (A B : FramedPoint S.punctured) : mean 1 A B = heightLength B := by simp [mean, hw1]
  refine ⟨fun i p => vertPoint (x i (w p.1, p.2)) (mean p.1 (C.link.loop i p.2) (P i p.2)).1
      (mean p.1 (C.link.loop i p.2) (P i p.2)).2,
    fun j p => vertPoint (z (e p.1) j (w p.1, p.2)) (mean p.1 (C.link.arc j p.2) (Q j p.2)).1
      (mean p.1 (C.link.arc j p.2) (Q j p.2)).2, hb,
    fun i => contMDiff_vertPoint ((hx i).comp ((hw.comp contDiff_fst).prodMk
      contDiff_snd).contMDiff) (hL i).fst.contMDiff (hL i).snd.contMDiff,
    fun j => contMDiffOn_vertPoint (hzs e w he hw j) (hA j).fst.contMDiffOn (hA j).snd.contMDiffOn,
    fun v => ⟨⟨fun i t => ⟨_, (hmean v (h₀.loop_mem i t) (h₁.loop_mem i t)).2, rfl⟩,
        fun j t ht => ⟨_, (hmean v (h₀.arc_mem j ht) (h₁.arc_mem j ht)).2, rfl⟩,
        (hv v).1.isCurveSystem.eq_imp, fun i j s t ht e => (hv v).1.ne_curve j i s t ht e.symm,
        (hv v).1.eq_imp⟩, hd _ (hwI v), fun p q h => hlt v p q ?_⟩,
    fun i t => ?_, fun j t ht => ?_, Eq.trans (congrArg₂ (· ∪ ·)
      (iUnion_congr fun i => congrArg range (funext fun t => ?_))
      (iUnion_congr fun j => image_congr fun t ht => ?_)) h₁.support_eq⟩
  · rw [← hze (e v), ← hze (e v)]
    exact h
  · dsimp only
    rw [hm0, hw0, ← h₀.loop_shadow i t]
    exact (heightLength_mem C.isFlat.1 (h₀.loop_mem i t)).2
  · dsimp only
    rw [hm0, show e 0 = 0 by simp [e, hw0], hw0, hz0, ← h₀.arc_shadow j t ht]
    exact (heightLength_mem C.isFlat.1 (h₀.arc_mem j ht)).2
  · dsimp only
    rw [hm1, hw1, ← h₁.loop_shadow i t]
    exact (heightLength_mem C'.isFlat.1 (h₁.loop_mem i t)).2
  · dsimp only
    rw [hm1, show e 1 = 0 by simp [e, hw1], hw1, hz0, ← h₁.arc_shadow j t ht]
    exact (heightLength_mem C'.isFlat.1 (h₁.arc_mem j ht)).2

/-- A point which moves in the boundary stays on its boundary edge. -/
theorem sameBoundaryEdge_of_path {p : ℝ → S.punctured × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (p u).1) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : SameBoundaryEdge (p u).1 (p v).1 :=
  (isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn hp)).subset_connectedComponentIn
    (mem_image_of_mem _ hu) (by rintro _ ⟨t, ht, rfl⟩; exact hb t ht) (mem_image_of_mem _ hv)

/-- **The order of two ends is kept** when they move along a boundary edge and the one which comes
later is always higher. -/
theorem boundaryPrecedes_of_path {p q : ℝ → S.punctured × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1)) (hpb : ∀ u ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (p u).1)
    (hqb : ∀ u ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (q u).1)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, (p u).1 ≠ (q u).1)
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, S.BoundaryPrecedes (p u).1 (q u).1 → (p u).2 < (q u).2)
    (ho' : ∀ u ∈ Icc (0 : ℝ) 1, S.BoundaryPrecedes (q u).1 (p u).1 → (q u).2 < (p u).2)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : S.BoundaryPrecedes (p u).1 (q u).1) : S.BoundaryPrecedes (p v).1 (q v).1 := by
  have hor {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) := boundaryPrecedes_or
    (((sameBoundaryEdge_of_path hp hpb ht hu).trans (sameBoundaryEdge h)).trans
      (sameBoundaryEdge_of_path hq hqb hu ht)) (hne t ht)
  refine (hor hv).resolve_right fun h' => ?_
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (a := u) (b := v) (f := fun t => (q t).2 - (p t).2)
    (((continuous_snd.comp_continuousOn hq).sub (continuous_snd.comp_continuousOn hp)).mono
      (ordConnected_Icc.uIcc_subset hu hv)) (mem_uIcc.2 (.inr ⟨(sub_neg.2 (ho' v hv h')).le,
        (sub_pos.2 (ho u hu h)).le⟩))
  have ht' := ordConnected_Icc.uIcc_subset hu hv ht
  rcases hor ht' with h | h
  · exact (sub_pos.2 (ho t ht' h)).ne' e
  · exact (sub_neg.2 (ho' t ht' h)).ne e

/-- The curves of a tangle are the points below the vertical bands over them. -/
theorem curvePoints_shadow {α : Canon.Skein.StatedTangle S.punctured}
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (h : IsVerticalBandsOf α T) :
    curvePoints (Export.loopShadow α.toTangle) (Export.arcShadow α.toTangle) =
      Prod.fst '' T.1.1 := by
  refine (image_fst h).symm ▸ subset_antisymm ?_ ?_
  · rintro x (hx | hx)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨.inl (i, t), rfl⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact ⟨.inr (j, ⟨t, ht⟩), rfl⟩
  · rintro _ ⟨⟨i, t⟩ | ⟨j, t⟩, rfl⟩
    exacts [.inl (mem_iUnion.2 ⟨i, t, rfl⟩), .inr (mem_iUnion.2 ⟨j, t, t.2, rfl⟩)]

/-- **Isotopies of multicurves.**  Two multicurves of the proofs are isotopic exactly when the
official multicurves which represent vertical bands over them are isotopic. -/
theorem isIsotopic_iff {C C' : S.FlatMulticurve}
    {Y Y' : Published2.FlatMulticurve (puncturedOrientation S)}
    {L L' : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hL : Y.Represents L) (hL' : Y'.Represents L')
    (h : IsVerticalBandsOf C.link L) (h' : IsVerticalBandsOf C'.link L') :
    C.IsIsotopic C' ↔ Y.IsIsotopic Y' := by
  refine ⟨isIsotopic_of_family hL hL' h h', fun hi => ?_⟩
  obtain ⟨n₁, m₁, c₁, a₁, Z, T, hsm, hZ, rfl, rfl⟩ := hi
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hfl (u) (hu : u ∈ Icc (0 : ℝ) 1) : IsFlat (puncturedOrientation S) (T u) := (hZ u hu).2.2.2.1
  have hemb (u) (hu : u ∈ Icc (0 : ℝ) 1) : TangleDiagram.IsEmbedded (T u) :=
    ⟨(hfl u hu).1, (hfl u hu).2.1⟩
  -- the official isotopy with the parameters of `C`
  obtain ⟨hs₁, he₁⟩ :=
    isLoopArcSystem_edge (hemb 0 h0) (hZ 0 h0).1 (congrArg Prod.fst (hZ 0 h0).2.1)
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hc₀, ha₀⟩ := exists_reparam_of_curvePoints_eq
    (Export.isLoopArcSystem_shadow C.isFlat.1) hs₁
    ((curvePoints_shadow h).trans (hL.2.2.trans ((hZ 0 h0).2.2.2.2.symm.trans he₁.symm)))
  have hiso := IsTangleIsotopy.comp_reparam ⟨hsm, fun u hu => (hZ u hu).1⟩ hπ hρ hΦ hΨ
  set c : ℝ → Fin C.link.numLoops → ℝ × ℝ → S.punctured × ℝ := fun u i => c₁ u (π i) ∘ Φ i
  set a : ℝ → Fin C.link.numArcs → ℝ × ℝ → S.punctured × ℝ := fun u j => a₁ u (ρ j) ∘ Ψ j
  have hset (u) (hu : u ∈ Icc (0 : ℝ) 1) : (T u).1.1 = bandSystemSet (c u) (a u) := by
    rw [(hZ u hu).2.1, bandSystemSet, bandSystemSet,
      bandSet_comp_annulusReparam (hZ u hu).1.1.1.2.1 hπ.2 hΦ,
      arcBandSet_comp_rectReparam (a₁ u) hρ.2 hΨ]
  have hs (u) (hu : u ∈ Icc (0 : ℝ) 1) :=
    isLoopArcSystem_edge (hemb u hu) (hiso.2 u hu) (hset u hu)
  obtain ⟨_, _, h₀⟩ := exists_isFramedAlong C.isFlat.1 (hs 0 h0).1 ((hs 0 h0).2.trans
    ((hZ 0 h0).2.2.2.2.trans (hL.2.2.symm.trans (curvePoints_shadow h).symm)))
  obtain ⟨P, Q, h₁⟩ := exists_isFramedAlong C'.isFlat.1 (hs 1 h1).1 ((hs 1 h1).2.trans
    ((hZ 1 h1).2.2.2.2.trans (hL'.2.2.symm.trans (curvePoints_shadow h').symm)))
  have hx0 (i t) : (C.link.loop i t).proj.1 = (c 0 i (t, -1)).1 := by
    obtain ⟨e, e'⟩ := hc₀ i t (-1) (by norm_num)
    exact e.symm.trans (congrArg (fun p => (c₁ 0 (π i) p).1) (Prod.ext rfl e'.symm))
  have hy0 (j) (t) (ht : t ∈ Icc (0 : ℝ) 1) : (C.link.arc j t).proj.1 = (a 0 j (t, 1)).1 := by
    obtain ⟨e, e'⟩ := ha₀ j (t, 1) ⟨ht, by norm_num, le_rfl⟩
    exact e.symm.trans (congrArg (fun p => (a₁ 0 (ρ j) p).1) (Prod.ext rfl e'.symm))
  -- the ends
  have htop (q : C.link.End) : ((endTime q.2, 1) : ℝ × ℝ) ∈ bandRect :=
    ⟨endTime_mem q.2, by norm_num, le_rfl⟩
  have hE (q : C.link.End) : ContinuousOn (fun u => a u q.1 (endTime q.2, 1)) (Icc 0 1) :=
    (hiso.1.2 q.1).continuousOn.comp (by fun_prop : Continuous fun u : ℝ =>
      (u, endTime q.2, (1 : ℝ))).continuousOn fun u _ => ⟨mem_univ _, htop q⟩
  have hEb (q : C.link.End) (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      (𝓡∂ 2).IsBoundaryPoint (a u q.1 (endTime q.2, 1)).1 :=
    ((hs u hu).1.mem_boundary_iff q.1 _ (endTime_mem q.2)).2 (by cases q.2 <;> simp [endTime])
  have hm (q : C.link.End) (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasMarkedCircle (a u q.1 (endTime q.2, 1)).1 :=
    HasMarkedCircle.of_sameBoundaryEdge (hy0 q.1 _ (endTime_mem q.2) ▸ C.isLink.2 q)
      (sameBoundaryEdge_of_path (hE q) (hEb q) h0 hu)
  have hlt (p q : C.link.End) (u) (hu : u ∈ Icc (0 : ℝ) 1)
      (h : S.BoundaryPrecedes (a u p.1 (endTime p.2, 1)).1 (a u q.1 (endTime q.2, 1)).1) :
      (a u p.1 (endTime p.2, 1)).2 < (a u q.1 (endTime q.2, 1)).2 :=
    (hfl u hu).2.2.2 _ (hset u hu ▸ .inr (mem_iUnion.2 ⟨p.1, mem_image_of_mem _ (htop p)⟩)) _
      (hset u hu ▸ .inr (mem_iUnion.2 ⟨q.1, mem_image_of_mem _ (htop q)⟩))
      ((boundaryPrecedes_iff (hm p u hu)).1 h)
  refine isIsotopic_of_curves (x := fun i p => (c p.1 i (p.2, -1)).1)
    (y := fun j p => (a p.1 j (p.2, 1)).1) (fun i => ?_) (fun j => ?_) (fun u hu => (hs u hu).1)
    (fun u hu i => ?_) (fun p q u hu v hv h => ?_) ⟨C.link.isTangleBand.loops.smooth,
      C.link.isTangleBand.loops.periodic, C.link.isTangleBand.smooth, hx0, hy0, rfl,
      h₀.transverse⟩ h₁
  · exact contMDiff_fst.comp ((hiso.1.1 i).comp
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2, (-1 : ℝ))).contMDiff)
  · exact contMDiff_fst.comp_contMDiffOn ((hiso.1.2 j).comp
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2, (1 : ℝ))).contMDiff.contMDiffOn
        fun p hp => ⟨mem_univ _, hp.2, by norm_num, le_rfl⟩)
  · refine (hfl u hu).2.2.1 _ ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨c u i (t, -1), hset u hu ▸ .inl ⟨i, t, -1, by norm_num, rfl⟩, rfl⟩
  · refine boundaryPrecedes_of_path (hE p) (hE q) (hEb p) (hEb q) (fun t ht e => ?_) (hlt p q)
      (hlt q p) hu hv h
    obtain ⟨e₁, e₂⟩ := (hs t ht).1.eq_imp _ _ _ (endTime_mem p.2) _ (endTime_mem q.2) e
    obtain rfl : p = q := Prod.ext e₁ (by revert e₂; cases p.2 <;> cases q.2 <;> simp [endTime])
    exact Canon.MarkedSurface.not_boundaryPrecedes_self (hm p u hu) h

end MarkedSurface

end Published2.Links

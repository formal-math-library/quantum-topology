/-
A ring over or under a strand in a thickened annulus, in the skein module.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularJoin

/-!
# A ring over or under a strand in a thickened annulus

In the Kauffman bracket skein module of an oriented three-manifold, a link with a strand across a
thickened annulus and a ring over that strand is a combination of the two links in which the strand
winds once round the annulus, one way or the other. For a ring under the strand the coefficients are
exchanged.

## Main results

* `Canon.Skein.exists_isIsotopic_scaledFrame`: framings may be multiplied by a constant.
* `Canon.Skein.IsAnnularChart.isIsotopic_ring`: a ring may be moved over a link.
* `Canon.Skein.IsAnnularChart.mk_ring_above`, `mk_ring_below`: a ring over or under a strand.

Route: the ring is moved to the height at which it forms the model of a crossing with the strand.
The two smoothings of the crossing are strands that wind. For a ring under the strand the annulus is
turned upside down.
-/

open scoped Manifold ContDiff
open Set Function Module Bundle

noncomputable section

namespace Canon.Skein

/-- The half turn about the axis of positions. -/
def upendMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 1) -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))

/-- The half turn in coordinates. -/
theorem upendMap_apply (q : EuclideanSpace ℝ (Fin 3)) : upendMap q = !₂[-q 0, q 1, -q 2] := by
  ext i
  fin_cases i <;> simp [upendMap]
  ring

/-- A half turn preserves the orientation. -/
theorem isOrientationPreserving_upendMap :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) upendMap := by
  intro q
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    ContinuousLinearMap.fderiv, ← LinearMap.det_toMatrix
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, upendMap_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {R : Type*} [CommRing R] {o : ManifoldOrientation I M} {P : EuclideanSpace ℝ (Fin 3) → M}

/-- A framed point with its vector multiplied by a constant. -/
def scaledFrame (c : ℝ) (z : TangentBundle I M) : TangentBundle I M := ⟨z.proj, c • z.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Scaling the vector of a framed point of an annulus. -/
theorem scaledFrame_annularPoint (c a x s h : ℝ) :
    scaledFrame c (annularPoint I P a x s h) = annularPoint I P (c * a) x s h := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show c • mfderiv (𝓡 3) I P !₂[x, s, h] (a • vertical) =
    mfderiv (𝓡 3) I P !₂[x, s, h] ((c * a) • vertical)
  rw [mul_smul]
  exact (map_smul (mfderiv (𝓡 3) I P !₂[x, s, h]) c (a • vertical)).symm

omit [T2Space M] in
/-- **Framings may be multiplied by a constant.** -/
theorem exists_isIsotopic_scaledFrame (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (L : FramedLink I M) {c : ℝ} (hc : c ≠ 0) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ L'.support = scaledFrame c '' L.support := by
  choose u hu hup huproj hpos using fun i => exists_positive_normal hE o
    (L.isFramedLinkBand.smooth i) (L.isFramedLinkBand.periodic i)
    (L.isFramedLinkBand.independent i)
  let F (s : ℝ) (z w : TangentBundle I M) : TangentBundle I M :=
    ⟨z.proj, ((1 + s * (c - 1)) • modelVec (I := I) z.2 +
      (s * (1 - s)) • modelVec (I := I) w.2 : E)⟩
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    F p.1 (L.band i p.2) (u i p.2)
  have hΦ : FramedLink.IsSmoothFamily Φ := by
    have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i) := fun i =>
      contMDiff_combination ((L.isFramedLinkBand.smooth i).comp
        contDiff_snd.contMDiff) ((hu i).comp contDiff_snd.contMDiff) (fun p => huproj i p.2)
        (by fun_prop) (by fun_prop)
    refine ⟨hs, fun s => ⟨fun i => (hs i).comp (f := fun t => (s, t))
      (contDiff_const.prodMk contDiff_id).contMDiff, fun i t =>
      congrArg₂ (F s) (L.isFramedLinkBand.periodic i t) (hup i t),
      fun i j t t' h => L.isFramedLinkBand.injective i j t t' h, fun i t => ?_⟩⟩
    have hind : LinearIndependent ℝ (M := E)
        ![modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t),
          modelVec (I := I) (L.band i t).2, modelVec (I := I) (u i t).2] := by
      obtain ⟨f, -, -, hf⟩ := hpos i t
      exact (linearIndependent_triple_iff hE).1 (by_contra fun hdep =>
        hf.ne' (f.map_linearDependent _ hdep))
    have h := linearIndependent_pair_combination hind (a := 0) (b := 1 + s * (c - 1))
      (c := s * (1 - s)) (by
        by_contra! h
        rcases mul_eq_zero.1 h.2 with h' | h'
        · simp [h'] at h
        · obtain rfl : s = 1 := by linarith
          exact hc (by linarith [h.1]))
    rwa [zero_smul, zero_add] at h
  refine ⟨hΦ.member 1, .trans _ (hΦ.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _)
    fun i => funext fun t => ?_) hΦ.isIsotopic, ?_⟩
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show (1 + 0 * (c - 1)) • modelVec (I := I) (L.band i t).2 +
      ((0 : ℝ) * (1 - 0)) • modelVec (I := I) (u i t).2 = modelVec (I := I) (L.band i t).2
    simp
  · rw [FramedLink.support, FramedLink.support, image_iUnion]
    refine iUnion_congr fun i => (congrArg range (funext fun t => ?_)).trans (range_comp _ _)
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show (1 + 1 * (c - 1)) • modelVec (I := I) (L.band i t).2 +
      ((1 : ℝ) * (1 - 1)) • modelVec (I := I) (u i t).2 = c • modelVec (I := I) (L.band i t).2
    simp

namespace IsAnnularChart

/-- A crossing of a strand with a ring over it is smoothed to strands that wind once. -/
theorem mk_crossing (hP : IsAnnularChart o P) (A : Rˣ) {C : Set (TangentBundle I M)}
    (hC : Disjoint (TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) {L L₁ L₂ : FramedLink I M}
    (hL : L.support = C ∪ annularStrand I P (1 / 2) 0 ∪ annularRing I P (1 / 2) 0 (1 / 32))
    (hL₁ : L₁.support = C ∪ annularStrand I P (1 / 2) η)
    (hL₂ : L₂.support = C ∪ annularStrand I P (1 / 2) (-η)) :
    SkeinModule.mk o R A L =
      (A : R) • SkeinModule.mk o R A L₁ + (↑A⁻¹ : R) • SkeinModule.mk o R A L₂ := by
  have hbox : (P ∘ crossingMap) '' modelBox ⊆ P '' {q | |q 1| < 1 ∧ |q 2| < 1} := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := abs_lt.1 (hp 1)
    have h2 := abs_lt.1 (hp 2)
    have h3 := bend_le (p 0 ^ 2)
    have h4 := bend_nonneg (p 0 ^ 2)
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show |p 1 / 8| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · show |1 / 32 + (p 2 - bend (p 0 ^ 2)) / 2| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hdis : Disjoint (TotalSpace.proj '' (C ∪ farPart I P)) ((P ∘ crossingMap) '' modelBox) := by
    rw [image_union]
    refine (hC.mono_right hbox).union_left (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ h
    exact hz.2 h
  have hcross : AgreesWith (P ∘ crossingMap) (C ∪ farPart I P) crossingModel L :=
    ⟨hdis, by rw [hL, union_assoc, hP.strand_union_ring, union_assoc]⟩
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hP.isPositiveEmbedding_crossing hcross
  have hmA : smoothingModelA = joinedModel (1 : ℤ) := by
    ext p
    rw [mem_smoothingModelA_iff]
    simp [joinedModel]
  have hmB : smoothingModelB = joinedModel (-1 : ℤ) := by
    ext p
    rw [mem_smoothingModelB_iff]
    have h : smoothingWidth (-p 0 + p 1) = smoothingWidth (p 0 - p 1) := by
      rw [smoothingWidth, smoothingWidth, show (-p 0 + p 1) ^ 2 = (p 0 - p 1) ^ 2 by ring]
    simp [joinedModel, h, show -p 0 - p 1 = -(p 0 + p 1) by ring, -neg_add_rev]
  rw [SkeinModule.mk_kauffmanTriple ⟨_, _, hP.isPositiveEmbedding_crossing, hcross, hA, hB⟩]
  congr 2
  · refine SkeinModule.mk_eq_mk_of_isIsotopic (hP.isIsotopic_joined hC hη h₀ h₁ (.inl rfl) ?_ ?_)
    · rw [hA.2, hmA, union_assoc, ← hP.image_joinedPoint (.inl rfl)]
    · simpa using hL₁
  · refine SkeinModule.mk_eq_mk_of_isIsotopic (hP.isIsotopic_joined hC hη h₀ h₁ (.inr rfl) ?_ ?_)
    · rw [hB.2, hmB, union_assoc, ← hP.image_joinedPoint (.inr rfl)]
    · rw [hL₂]
      congr 2
      funext s
      simp

/-- **A ring may be moved** over a link to another height, with another vertical framing. -/
theorem isIsotopic_ring (hP : IsAnnularChart o P) {K L L' : FramedLink I M} {b b' h h' : ℝ}
    (hb : b ≠ 0) (hb' : b' ≠ 0) (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h' ∈ Ioo (0 : ℝ) 1)
    (hK : ∀ x : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1, P !₂[x, 0, z] ∉ K.image)
    (hL : L.support = K.support ∪ annularRing I P b 0 h)
    (hL' : L'.support = K.support ∪ annularRing I P b' 0 h') : L.IsIsotopic L' := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hmem : ∀ u, Real.smoothTransition u ∈ Icc 0 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let q (T t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[t, 0, (1 - T) * h + T * h']
  let v (T : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, T * (1 - T), (1 - T) * b + T * b']
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle I M := fun _ p =>
    tangentMap (𝓡 3) I P (spaceFramedPoint (q (Real.smoothTransition p.1) p.2)
      (v (Real.smoothTransition p.1)))
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ 0) := by
    refine (LineKink.contMDiff_framed hP.smooth).comp (f := fun p : ℝ × ℝ =>
      (q (Real.smoothTransition p.1) p.2, v (Real.smoothTransition p.1))) (ContDiff.contMDiff ?_)
    refine (contDiff_euclidean.2 fun i => ?_).prodMk (contDiff_euclidean.2 fun i => ?_)
    · fin_cases i <;> simp [q] <;> fun_prop
    · fin_cases i <;> simp [v] <;> fun_prop
  have hΦ : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun i => by rwa [Subsingleton.elim i 0], fun u => ⟨fun i => ?_, fun i t => ?_,
      fun i j t t' e => ⟨Subsingleton.elim i j, ?_⟩, fun i t => ?_⟩⟩
    · rw [Subsingleton.elim i 0]
      exact hs.comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id).contMDiff
    · refine Eq.trans ?_ (congrArg (fun P => tangentMap (𝓡 3) I P (spaceFramedPoint
        (q (Real.smoothTransition u) t) (v (Real.smoothTransition u)))) (funext hP.periodic))
      refine Eq.trans ?_ (tangentMap_comp_spaceFramedPoint hP.smooth (q := q _ t)
        ((hasFDerivAt_id _).add_const (EuclideanSpace.single 0 (1 : ℝ))) (v _)).symm
      show tangentMap (𝓡 3) I P (spaceFramedPoint (q _ (t + 1)) (v _)) = _
      congr 2
      ext i
      fin_cases i <;> simp [q]
    · obtain ⟨k, hk⟩ := hP.injective (q _ t) (q _ t') e
      exact ⟨k, by simpa [q] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hk⟩
    · have hd : HasDerivAt (q (Real.smoothTransition u)) (EuclideanSpace.single 0 1) t := by
        refine ((((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) 1)).add_const
          (EuclideanSpace.single (2 : Fin 3) ((1 - Real.smoothTransition u) * h +
            Real.smoothTransition u * h'))).congr_deriv (one_smul _ _)).congr_of_eventuallyEq
              (.of_forall fun t => ?_)
        ext i
        fin_cases i <;> simp [q]
      refine LineKink.linearIndependent_framed hP.smooth hP.positive.injective_mfderiv hd ?_
      by_cases hw : Real.smoothTransition u * (1 - Real.smoothTransition u) = 0
      · refine linearIndependent_pair_of_minor 0 2 ?_
        rcases mul_eq_zero.1 hw with e | e
        · simp [e, hb]
        · simp [show Real.smoothTransition u = 1 by linarith, hb']
      · exact linearIndependent_pair_of_minor 0 1 (by simpa [v] using hw)
  have hd : ∀ u, Disjoint (hΦ.member u).image K.image := fun u => disjoint_left.2 fun z hz => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
    exact hK t _ (convex_Ioo 0 1 hh hh' (sub_nonneg.2 (hmem u).2) (hmem u).1 (by ring))
  have hring : ∀ u, (hΦ.member u).support = range fun t => Φ 0 (u, t) := fun u =>
    iUnion_const (ι := Fin 1) (range fun t => Φ 0 (u, t))
  refine .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _
    (hΦ.isIsotopic_union K hd) (FramedLink.isIsotopic_of_support_eq ?_))
  · rw [FramedLink.support_union, hL, hring, union_comm]
    refine congrArg (· ∪ K.support) (congrArg range (funext fun t => ?_))
    show tangentMap (𝓡 3) I P (spaceFramedPoint !₂[t, 0, h] (b • vertical)) =
      tangentMap (𝓡 3) I P (spaceFramedPoint (q (Real.smoothTransition 0) t)
        (v (Real.smoothTransition 0)))
    congr 2
    · simp [q]
    · ext i
      fin_cases i <;> simp [v, vertical]
  · rw [FramedLink.support_union, hL', hring, union_comm K.support]
    refine congrArg (· ∪ K.support) (congrArg range (funext fun t => ?_))
    show tangentMap (𝓡 3) I P (spaceFramedPoint (q (Real.smoothTransition 1) t)
      (v (Real.smoothTransition 1))) =
        tangentMap (𝓡 3) I P (spaceFramedPoint !₂[t, 0, h'] (b' • vertical))
    congr 2
    · simp [q]
    · ext i
      fin_cases i <;> simp [v, vertical]

/-- A ring over a strand whose framing is half as long as the unit of height. -/
theorem mk_ring_above_half (hP : IsAnnularChart o P) (A : Rˣ) {C : Set (TangentBundle I M)}
    (hC : Disjoint (TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) {b h : ℝ} (hb : b ≠ 0) (hh : h ∈ Ioo (0 : ℝ) 1)
    {L L₁ L₂ : FramedLink I M}
    (hL : L.support = C ∪ annularStrand I P (1 / 2) 0 ∪ annularRing I P b 0 h)
    (hL₁ : L₁.support = C ∪ annularStrand I P (1 / 2) η)
    (hL₂ : L₂.support = C ∪ annularStrand I P (1 / 2) (-η)) :
    SkeinModule.mk o R A L =
      (A : R) • SkeinModule.mk o R A L₁ + (↑A⁻¹ : R) • SkeinModule.mk o R A L₂ := by
  have ha : (1 / 2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨K, hK⟩ := (hP.isArc ha hη).exists_holdsArc
    (hP.isArc ha (contDiff_const (c := (0 : ℝ)))) ⟨hC, hL₁⟩ fun s hs => by
      rcases le_abs'.1 hs with h | h
      · simp only [h₀ s (by linarith)]
      · simpa [h₁ s (by linarith)] using (hP.annularPoint_add_int (1 / 2) 0 s 0 1).symm
  have hKs : K.support = C ∪ annularStrand I P (1 / 2) 0 := hK.2
  have hno : ∀ x : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1, P !₂[x, 0, z] ∉ K.image := fun x z hz h => by
    obtain ⟨w, hw, h⟩ : P !₂[x, 0, z] ∈ TotalSpace.proj '' K.support := h
    rcases hKs.subset hw with hw | ⟨s, -, rfl⟩
    · exact hC.notMem_of_mem_left ⟨w, hw, h⟩ ⟨_, ⟨by simp, show |z| < 1 from
        abs_lt.2 ⟨by linarith [hz.1], hz.2⟩⟩, rfl⟩
    · exact hz.1.ne (hP.eq_of_apply_eq (p := !₂[(0 : ℝ → ℝ) s, s, 0]) h).2
  obtain ⟨L', hL'⟩ := hP.exists_support_union_ring (b := 1 / 2) (L := K) ha fun x =>
    hno x (1 / 32) ⟨by norm_num, by norm_num⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (hP.isIsotopic_ring hb ha hh ⟨by norm_num, by norm_num⟩
    hno (by rw [hL, hKs]) hL')]
  exact hP.mk_crossing A hC hη h₀ h₁ (by rw [hL', hKs]) hL₁ hL₂

/-- **A ring over a strand** is smoothed to strands that wind once round the annulus. -/
theorem mk_ring_above (hP : IsAnnularChart o P) (A : Rˣ) {C : Set (TangentBundle I M)}
    (hC : Disjoint (TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) {a b h : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) {L L₁ L₂ : FramedLink I M}
    (hL : L.support = C ∪ annularStrand I P a 0 ∪ annularRing I P b 0 h)
    (hL₁ : L₁.support = C ∪ annularStrand I P a η)
    (hL₂ : L₂.support = C ∪ annularStrand I P a (-η)) :
    SkeinModule.mk o R A L =
      (A : R) • SkeinModule.mk o R A L₁ + (↑A⁻¹ : R) • SkeinModule.mk o R A L₂ := by
  have hc : 1 / (2 * a) ≠ 0 := by positivity
  obtain ⟨-, -, hE, -⟩ := hP.isPositiveEmbedding_crossing
  have hstrand : ∀ f : ℝ → ℝ, scaledFrame (1 / (2 * a)) '' annularStrand I P a f =
      annularStrand I P (1 / 2) f := fun f => by
    refine (image_image _ _ _).trans (image_congr fun s _ => (scaledFrame_annularPoint ..).trans ?_)
    rw [one_div_mul_eq_div, div_mul_cancel_right₀ ha, annularPoint, one_div]
  have hring : scaledFrame (1 / (2 * a)) '' annularRing I P b 0 h =
      annularRing I P (1 / (2 * a) * b) 0 h :=
    (range_comp _ _).symm.trans (congrArg range (funext fun t => scaledFrame_annularPoint ..))
  have hC' : Disjoint (TotalSpace.proj '' (scaledFrame (1 / (2 * a)) '' C))
      (P '' {q | |q 1| < 1 ∧ |q 2| < 1}) := by
    rwa [image_image]
  obtain ⟨K, hK, hK'⟩ := exists_isIsotopic_scaledFrame hE o L hc
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_isIsotopic_scaledFrame hE o L₁ hc
  obtain ⟨K₂, hK₂, hK₂'⟩ := exists_isIsotopic_scaledFrame hE o L₂ hc
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hK, SkeinModule.mk_eq_mk_of_isIsotopic hK₁,
    SkeinModule.mk_eq_mk_of_isIsotopic hK₂]
  exact hP.mk_ring_above_half A hC' hη h₀ h₁ (mul_ne_zero hc hb) hh
    (by rw [hK', hL, image_union, image_union, hstrand, hring])
    (by rw [hK₁', hL₁, image_union, hstrand]) (by rw [hK₂', hL₂, image_union, hstrand])

omit [T2Space M] in
/-- A thickened annulus may be turned upside down. -/
theorem comp_upendMap (hP : IsAnnularChart o P) : IsAnnularChart o (P ∘ upendMap) := by
  have hu : ContMDiff (𝓡 3) (𝓡 3) ∞ upendMap := upendMap.contDiff.contMDiff
  refine ⟨hP.smooth.comp hu, hP.positive.comp isOrientationPreserving_upendMap
    (hP.smooth.mdifferentiable (by simp)) (hu.mdifferentiable (by simp)), fun q => ?_,
    fun p q h => ?_⟩
  · refine Eq.trans (hP.periodic _).symm (congrArg P ?_)
    ext i
    fin_cases i <;> simp [upendMap_apply]
  · obtain ⟨k, hk⟩ := hP.injective _ _ h
    refine ⟨-k, ?_⟩
    rw [upendMap_apply, upendMap_apply] at hk
    ext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hk
    fin_cases i <;> simp at this ⊢ <;> linarith

omit [T2Space M] in
/-- The framed points of an annulus that is turned upside down. -/
theorem annularPoint_upendMap (hP : IsAnnularChart o P) (a x s h : ℝ) :
    annularPoint I (P ∘ upendMap) a x s h = annularPoint I P (-a) (-x) s (-h) := by
  rw [annularPoint, tangentMap_comp_spaceFramedPoint hP.smooth upendMap.hasFDerivAt, annularPoint,
    upendMap_apply, upendMap_apply]
  congr 2
  ext i
  fin_cases i <;> simp [vertical]

/-- **A ring under a strand** is smoothed to strands that wind once round the annulus. -/
theorem mk_ring_below (hP : IsAnnularChart o P) (A : Rˣ) {C : Set (TangentBundle I M)}
    (hC : Disjoint (TotalSpace.proj '' C) (P '' {q | |q 1| < 1 ∧ |q 2| < 1}))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (h₀ : ∀ s ≤ -(1 / 2), η s = 0)
    (h₁ : ∀ s, 1 / 2 ≤ s → η s = 1) {a b h : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hh : h ∈ Ioo (-1 : ℝ) 0) {L L₁ L₂ : FramedLink I M}
    (hL : L.support = C ∪ annularStrand I P a 0 ∪ annularRing I P b 0 h)
    (hL₁ : L₁.support = C ∪ annularStrand I P a η)
    (hL₂ : L₂.support = C ∪ annularStrand I P a (-η)) :
    SkeinModule.mk o R A L =
      (↑A⁻¹ : R) • SkeinModule.mk o R A L₁ + (A : R) • SkeinModule.mk o R A L₂ := by
  have hstrand : ∀ f : ℝ → ℝ, annularStrand I P a f =
      annularStrand I (P ∘ upendMap) (-a) (-f) := fun f => image_congr fun s _ =>
    ((hP.annularPoint_upendMap (-a) (-f s) s 0).trans (by
      rw [neg_neg, neg_neg, neg_zero, annularPoint])).symm
  have hring : annularRing I P b 0 h = annularRing I (P ∘ upendMap) (-b) 0 (-h) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨-t, (hP.annularPoint_upendMap (-b) (-t) 0 (-h)).trans (by
        rw [neg_neg, neg_neg, neg_neg, annularPoint])⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨-t, ((hP.annularPoint_upendMap (-b) t 0 (-h)).trans (by
        rw [neg_neg, neg_neg, annularPoint])).symm⟩
  have hbox : (P ∘ upendMap) '' {q | |q 1| < 1 ∧ |q 2| < 1} ⊆ P '' {q | |q 1| < 1 ∧ |q 2| < 1} := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, by simpa [upendMap_apply] using hq, rfl⟩
  rw [add_comm]
  exact hP.comp_upendMap.mk_ring_above A (hC.mono_right hbox) hη h₀ h₁ (neg_ne_zero.2 ha)
    (neg_ne_zero.2 hb) (h := -h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
    (by rw [hL, hstrand, hring, neg_zero]) (by rw [hL₂, hstrand, neg_neg]) (by rw [hL₁, hstrand])

end IsAnnularChart

end Canon.Skein

end

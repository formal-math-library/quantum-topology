/-
Plain paths with a thin pair of circles, along the cone of a marked neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainCurve
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TripleNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.PlainThinNeck
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Curves of plain paths with a thin pair

Plain paths depend on the values of the cut-off only.  So a diffeomorphism of the torus that moves
no point where the cut-off does not vanish changes the marking of the surface and not the path.
Along the cone of the marking the plain paths form a curve.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.plainPath_torusMarking`: the path does not change.
* `FurtherProofs.FloerNaturality.exists_thinCutoff`: a cut-off for thin circles.
* `FurtherProofs.FloerNaturality.IsPlainBase.isStep_thinCone`: the curve.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherProofs.NeckTriangles FurtherTheory.FloerNaturality
open scoped Manifold ContDiff NNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

section Split

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {f f' : OpenPartialHomeomorph S S'} {W W' : Set S'}

/-- Split paths depend on the values of the map and of the cut-off only. -/
theorem splitPath_congr (hW : IsOpen W) (hW' : IsOpen W') (hd : Disjoint f.target W)
    (hd' : Disjoint f'.target W') (hWW : W = W') (hs : f.source = f'.source)
    (h : EqOn f f' f.source) {χ χ' : S' → ℝ} (hχ : ∀ e ∈ W, χ e = χ' e)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    splitPath f hW hd χ J = splitPath f' hW' hd' χ' J := by
  classical
  subst hWW
  have hsrc : (splitChart (d := d) f hW hd).source = (splitChart f' hW' hd').source := by
    ext p
    rw [mem_splitChart_source, mem_splitChart_source, hs]
  have heq : EqOn (splitChart (d := d) f hW hd) (splitChart f' hW' hd')
      (splitChart (d := d) f hW hd).source := fun p hp => by
    rw [splitChart_apply, splitChart_apply,
      map_eq_map_of_eqOn fun a ha => h (((mem_splitChart_source f hW hd).1 hp).1 a ha)]
  have htgt : (splitChart (d := d) f hW hd).target = (splitChart f' hW' hd').target := by
    rw [← OpenPartialHomeomorph.image_source_eq_target,
      ← OpenPartialHomeomorph.image_source_eq_target, ← hsrc]
    exact heq.image_eq
  have hsymm : EqOn (splitChart (d := d) f hW hd).symm (splitChart f' hW' hd').symm
      (splitChart (d := d) f hW hd).target := fun y hy => by
    have hp := (splitChart (d := d) f hW hd).map_target hy
    refine (splitChart (d := d) f' hW' hd').injOn (hsrc ▸ hp)
      ((splitChart (d := d) f' hW' hd').map_target (htgt ▸ hy)) ?_
    rw [(splitChart (d := d) f' hW' hd').right_inv (htgt ▸ hy), ← heq hp,
      (splitChart (d := d) f hW hd).right_inv hy]
  funext s y
  show splitMap f hW hd χ J s y = splitMap f' hW' hd' χ' J s y
  rw [splitMap, splitMap]
  by_cases hy : y ∈ (splitChart (d := d) f hW hd).target
  · rw [if_pos hy, if_pos (htgt ▸ hy)]
    have hp := (splitChart (d := d) f hW hd).map_target hy
    have h1 : splitDerivInv (d := d) f hW hd y = splitDerivInv f' hW' hd' y :=
      (hsymm.eventuallyEq_of_mem
        ((splitChart (d := d) f hW hd).open_target.mem_nhds hy)).mfderiv_eq
    rw [h1, ← hsymm hy, splitDeriv_congr hW hW' hd hd' h hp,
      hχ _ ((mem_splitChart_source f hW hd).1 hp).2]
  · rw [if_neg hy, if_neg (htgt ▸ hy)]

end Split

section Torus

variable {D : PointedDiagram} (N : NeckPlace D) {c : BoundaryCoordinates D.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)

/-- A diffeomorphism of the torus where the cut-off vanishes does not change the plain path. -/
theorem NeckPlace.plainPath_torusMarking {χ : AngleTorus → ℝ} (hχ : ∀ e, χ e ≠ 0 → φ e = e)
    (J : D.target.Path D.d) :
    N.plainPath χ J (torusMarking hc.target hφ) = N.plainPath χ J (.refl (ModelSurface c)) := by
  have hfix : ∀ z ∉ innerSide c N.coord (1 / 2), extendTorusDiffeomorph hφ hc.target z = z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := exists_oldMap_of_notMem_innerSide hz
    exact extendTorusDiffeomorph_oldMap hφ hc.target hx
  have hinner : neckInner N.coord (torusMarking hc.target hφ).map.toHomeomorph (1 / 2) =
      neckInner N.coord (MarkedSurface.refl (ModelSurface c)).map.toHomeomorph (1 / 2) := by
    have h1 : extendTorusDiffeomorph hφ hc.target '' (innerSide c N.coord (1 / 2))ᶜ =
        (innerSide c N.coord (1 / 2))ᶜ := (image_congr hfix).trans (image_id' _)
    rw [image_compl_eq (f := ⇑(extendTorusDiffeomorph hφ hc.target))
      (extendTorusDiffeomorph hφ hc.target).bijective, compl_inj_iff] at h1
    exact h1.trans (image_id' _).symm
  refine splitPath_congr _ _ _ _ hinner ?_ ?_ (fun e _ => ?_) J
  · rfl
  · exact fun x hx => extendTorusDiffeomorph_oldMap hφ hc.target hx.1.1
  · have key : ∀ z, torusFunction c χ z =
        torusFunction c χ (extendTorusDiffeomorph hφ hc.target z) := fun z => by
      rcases mem_oldMap_target_or c z with h | h
      · rw [← (oldMap c).right_inv h,
          extendTorusDiffeomorph_oldMap hφ hc.target ((oldMap c).map_target h)]
      · have hy := (newMap c).map_target h
        have hφy : φ ((newMap c).symm z) ∈ (newMap c).source :=
          FloerTheory.AbsoluteGrading.mapsTo_newMap_source hc.target φ.injective hφ hy
        rw [← (newMap c).right_inv h, extendTorusDiffeomorph_newMap hφ hc.target hy, torusFunction,
          torusFunction, if_pos ((newMap c).map_source hy), if_pos ((newMap c).map_source hφy),
          (newMap c).left_inv hy, (newMap c).left_inv hφy]
        by_cases h0 : χ ((newMap c).symm z) = 0
        · by_contra h1
          have h2 := φ.injective (hχ (φ ((newMap c).symm z)) fun h3 => h1 (h0.trans h3.symm))
          exact h1 (by rw [h2])
        · rw [hχ _ h0]
    refine (key _).trans (congrArg (torusFunction c χ) ?_)
    exact (extendTorusDiffeomorph hφ hc.target).apply_symm_apply e

end Torus

/-- **A cut-off for thin circles**: one near the circles off the marked points, zero near these and
off a band. -/
theorem exists_thinCutoff {h R : ℝ} {q : Fin 3 → ℂ} (hq : IsThinMarking h q R) :
    ∃ χ, IsCrossingCutoff univ χ ∧ (∀ e ∈ markDiscs q (R / 2), χ e = 0) ∧
      (∀ z : ℂ, |z.im| ≤ 1 / 8 → AngleTorus.proj z ∉ markDiscs q R →
        {e | χ e = 1} ∈ 𝓝 (AngleTorus.proj z)) ∧
      ∀ e, χ e ≠ 0 → ∃ z : ℂ, |z.im| < 1 / 4 ∧ AngleTorus.proj z = e := by
  obtain ⟨ψ, hψ, hψI, hψ0, hψ1⟩ := exists_markCutoff q (half_lt_self hq.pos)
  have hA : IsClosed {e : AngleTorus | e.2 ∈ Circle.exp '' Icc (-(1 / 8)) (1 / 8)} :=
    ((isCompact_Icc.image Circle.exp.continuous).isClosed).preimage AngleTorus.continuous_snd
  have hK : IsOpen {e : AngleTorus | e.2 ∈ Circle.exp '' Ioo (-(1 / 4)) (1 / 4)} :=
    (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).preimage AngleTorus.continuous_snd
  obtain ⟨η, hη, hηI, hη0, hη1⟩ := exists_cutoff hA (K := {e : AngleTorus |
    e.2 ∈ Circle.exp '' Ioo (-(1 / 4)) (1 / 4)}) (by
      rw [hK.interior_eq]
      exact fun e he => image_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) he)
  have hsupp : ∀ e, ψ e * η e ≠ 0 → ∃ z : ℂ, |z.im| < 1 / 4 ∧ AngleTorus.proj z = e := by
    intro e he
    obtain ⟨y, hy, hye⟩ := not_not.1 fun h => (mul_ne_zero_iff.1 he).2 (hη0 e h)
    obtain ⟨x, hx⟩ := Circle.exp_surjective e.1
    exact ⟨⟨x, y⟩, abs_lt.2 hy, Prod.ext hx hye⟩
  have hone : ∀ z : ℂ, |z.im| ≤ 1 / 8 → AngleTorus.proj z ∉ markDiscs q R →
      {e | ψ e * η e = 1} ∈ 𝓝 (AngleTorus.proj z) := fun z hz hzq => by
    filter_upwards [(isCompact_markDiscs q R).isClosed.isOpen_compl.mem_nhds hzq,
      (eventually_nhdsSet_iff_forall.1 hη1) (AngleTorus.proj z) ⟨z.im, abs_le.1 hz, rfl⟩]
      with e h1 h2
    show ψ e * η e = 1
    rw [hψ1 e h1, h2, mul_one]
  refine ⟨fun e => ψ e * η e, ⟨hψ.mul hη, fun e => ⟨mul_nonneg (hψI e).1 (hηI e).1,
    mul_le_one₀ (hψI e).2 (hηI e).1 (hηI e).2⟩, fun e he => ⟨mem_univ _, fun h => ?_⟩, ?_⟩,
    fun e he => mul_eq_zero_of_left (hψ0 e he) _, hone, hsupp⟩
  · obtain ⟨z, hz, rfl⟩ := hsupp e he
    exact disjoint_left.1 (disjoint_torusCoord_source_crossNbhd one_le_two) h
      ⟨z, Or.inr (hz.trans (by norm_num)), rfl⟩
  · have h0 : AngleTorus.proj 0 = AngleTorus.mk 1 1 := by simp [AngleTorus.proj]
    refine h0 ▸ hone 0 (by norm_num) fun ⟨z, hz, hz0⟩ => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hz0)
    refine (hq.facts ((mem_closedBall_iff_norm.1 hi).trans (by linarith [hq.pos]))).2 n ?_
    rw [hn, Complex.zero_re]
    ring

variable {D : MultiDiagram 3} {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1} {l a b : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {T : MarkedCircles} {h01 : (0 : Fin 3) ≠ 1}
  {A : AnalyticData (D.pair 0 1 h01)} {B : AnalyticData ((N.pair h01).model hc)}
  {A' : AnalyticData (N.thinModel hc T)} {J : D.PathOn} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {Y : MarkedSurface (ModelSurface c)}
  {U : Set AngleTorus}

/-- **Along the cone** of a marked neck the plain paths with a thin pair form one step. -/
theorem IsPlainBase.isStep_thinCone {Z : Set (N.thinModel hc T).Generator}
    (hJ : IsPlainBase (N.pair h01) hc A B χ J) (hB : IsNeckData (N.pair h01) hc A K B)
    (hl : 64 * l ≤ 1) (hχ : IsCrossingCutoff U χ) (haT : a ≤ 2 * T.radius)
    (hχ0 : ∀ e ∈ markDiscs T.mark a, χ e = 0) (hm : A'.metric = B.metric)
    (hn : A'.nearDiagonal = B.nearDiagonal ∪ markedTuples c T.mark a (D.d + 1))
    (hY : IsNeckMarking (D := D.pair 0 1 h01) c P Y) (hP : IsTorusStructure P)
    (hpos : ∀ t, IsPositivePath (D := markedDiagram (N.thinModel hc T) (Y.cone t))
      (markedGenerator (N.thinModel hc T) (Y.cone t) '' Z) ((N.pair h01).plainPath χ J (Y.cone t)))
    (h₀ : (markedData (D := N.thinModel hc T) (.refl (ModelSurface c)) A').IsPath
      ((N.pair h01).plainPath χ J (.refl (ModelSurface c))))
    (hpos₀ : IsPositivePath (D := markedDiagram (N.thinModel hc T) (.refl (ModelSurface c)))
      (markedGenerator (N.thinModel hc T) (.refl (ModelSurface c)) '' Z)
      ((N.pair h01).plainPath χ J (.refl (ModelSurface c))))
    (h₁ : (markedData (D := N.thinModel hc T) Y A').IsPath ((N.pair h01).plainPath χ J Y))
    (hpos₁ : IsPositivePath (D := markedDiagram (N.thinModel hc T) Y)
      (markedGenerator (N.thinModel hc T) Y '' Z) ((N.pair h01).plainPath χ J Y)) :
    PositiveDatum.IsStep (S := Z) ⟨.refl (ModelSurface c), A', _, h₀, hpos₀⟩
      ⟨Y, A', (N.pair h01).plainPath χ J Y, h₁, hpos₁⟩ := by
  have hYt := hY.cone hP
  have hI : IsNeckMarking (D := D.pair 0 1 h01) c (scaledStructure P 0) (.refl (ModelSurface c)) :=
    Y.cone_zero ▸ hYt 0
  have hpath := fun t => (hJ.isThinNeck_plainPath (hYt t) hB le_rfl hl hχ haT hχ0 hm hn).isPath_thin
  have key : ∀ Y' Y'' : MarkedSurface (ModelSurface c), Y' = Y'' → ∀ h hpos h' hpos',
      (⟨Y', A', (N.pair h01).plainPath χ J Y', h, hpos⟩ : PositiveDatum Z) =
        ⟨Y'', A', (N.pair h01).plainPath χ J Y'', h', hpos'⟩ := by
    rintro Y' _ rfl _ _ _ _
    rfl
  have hcone := MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Y)
    (Y.isSurfaceFamily_const univ)
  have h := PositiveDatum.IsStep.curve (S := Z) (fun t => Y.cone t) A'
    (fun t => (N.pair h01).plainPath χ J (Y.cone t)) (fun t₀ =>
      isContinuousCurve_of_dependsSmoothly A'.isOpen_nearDiagonal A'.diagonal_subset
        (hcone.comp (c := fun t : ℝ => ((0 : ℝ), t₀ + t)) (contDiff_const.prodMk
          (contDiff_const.add contDiff_id)).contDiffOn fun _ _ => ⟨mem_univ _, mem_univ _⟩)
        (fun t s hs x hx => (hpath (t₀ + t)).2.1 s hs x
          ((nearDiagonal_markedData (D := N.thinModel hc T) (Y.cone (t₀ + t)) A').ge hx))
        (hJ.dependsSmoothly_plainPath hB (by linarith [hc.pos]) hχ hI (fun t => hYt (t₀ + t))
          (hcone.comp (c := fun t : ℝ => ((0 : ℝ), t₀ + t)) (contDiff_const.prodMk
            (contDiff_const.add contDiff_id)).contDiffOn fun _ _ => ⟨mem_univ _, mem_univ _⟩)))
    hpath 0 1 fun s _ => hpos s
  rw [key _ _ Y.cone_zero _ _ h₀ hpos₀, key _ _ Y.cone_one _ _ h₁ hpos₁] at h
  exact h

end FurtherProofs.FloerNaturality

end

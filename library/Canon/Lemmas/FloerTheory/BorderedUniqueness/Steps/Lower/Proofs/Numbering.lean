/-
Lemmas only: the middle generators near the pairs of a left and a right generator.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeIdempotents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.ProductPaths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows

/-!
# The numbering of the middle generators

A small wave of the neck bands has one crossing with the upper circles near each crossing of the
glued diagram.  So a left generator and a right generator that occupy complementary arcs give a
middle generator near their points, the tuple of the capped piece of the arc of the right one with
the tuple of the piece left to it, and different pairs give different ones.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_waveCopy`: the crossings of a small wave.
* `FloerTheory.BorderedUniqueness.Lower.eventually_waveNumbering`: the numbering.
-/

open Set Function Filter Topology Metric HeegaardFloer Manifold3
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open BorderedFloer BorderedFloer.Gluing
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- **The crossings of a small wave** of bands about the lower circles with the upper circles:
one for each crossing of the lower circles, in its neighbourhood and on the same circles, and no
others. -/
theorem exists_waveCopy {D : BasedDiagram} {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily K G) (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, U p ∈ 𝓝 p) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), CurveFamily.IsCurveFamily (bandCurve G (τ, 0)) →
      ∃ T : D.Surface → D.Surface, BijOn T (circleSet D.lower ∩ circleSet D.upper)
          (circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper) ∧
        ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, T p ∈ U p ∧ ∀ k,
          (p ∈ range (D.lower k) → T p ∈ range (bandCurve G (τ, 0) k)) ∧
          (p ∈ range (D.upper k) → T p ∈ range (D.upper k)) := by
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  set b₀ := bandCurve G 0
  have hb₀ : CurveFamily.IsCurveFamily b₀ := hG.isCurveFamily_bandCurve (by simp)
  have hrange : ∀ k, range (b₀ k) = range (D.lower k) := fun k =>
    (hG.range_bandCurve_zero k).trans (hcore k).symm
  have hset : circleSet b₀ = circleSet D.lower := iUnion_congr hrange
  have hab : CurveFamily.Crosses D.upper b₀ := fun i k t t' e =>
    HS.transverse_of_range_eq (D.upper_isSmoothEmbedding i) (D.lower_isSmoothEmbedding k)
      ((hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent k)
      (hrange k) (fun t t' e h => by
        refine D.transverse k i t' t e.symm ?_
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        linarith) e
  obtain ⟨Qf, Kf, circ, lo, hi, ch, q, -, hfar⟩ := HS.exists_farData D.isCurveFamily_upper hb₀
    hab finite_empty (empty_subset _)
  obtain ⟨τ₀, hτ₀, htrans⟩ := HS.exists_translate D.isCurveFamily_upper hb₀ hab hG.isBand
    (fun k t => by simp [b₀, hG.bandCurve_exp (v := 0) (by simp), wave]) hG.eq_of_apply_eq hfar
    (U := U) fun p hp => hU p ⟨hset.subset hp.2, hp.1⟩
  filter_upwards [Ioo_mem_nhdsGT hτ₀, Ioo_mem_nhdsGT one_pos] with τ hτ hτ1 hMf
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by
    simpa [abs_of_pos hτ1.1] using hτ1.2
  have hle : ∀ r : ℝ, |r| ≤ 1 → |τ * r| < τ₀ := fun r hr => by
    rw [abs_mul, abs_of_pos hτ.1]
    exact (mul_le_of_le_one_right hτ.1.le hr).trans_lt hτ.2
  obtain ⟨-, T, hT, hTU, hTidx⟩ := htrans (fun _ t => τ * Real.sin t)
    (fun _ => Real.differentiable_sin.const_mul _) (fun _ t => by simp [Real.sin_add_two_pi])
    (fun _ t => hle _ (Real.abs_sin_le_one t))
    (fun _ t => by
      rw [deriv_const_mul _ (Real.differentiable_sin t), Real.deriv_sin]
      exact hle _ (Real.abs_cos_le_one t))
    _ hMf fun k t => by simp [hG.bandCurve_exp hv, wave]
  refine ⟨T, by rwa [← hset, inter_comm (circleSet b₀), inter_comm (circleSet (bandCurve G _))],
    fun p hp => ⟨hTU p ⟨hp.2, hset.superset hp.1⟩, fun k =>
      ⟨fun h => ((hTidx p ⟨hp.2, hset.superset hp.1⟩ k).2.1 (hrange k ▸ h)),
        (hTidx p ⟨hp.2, hset.superset hp.1⟩ k).1⟩⟩⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A pair of tuples of the pieces, numbered by a bijection of their numbers. -/
theorem mk_elim_symm {S : Type*} [TopologicalSpace S] [Nonempty S] {m d n : ℕ} (hn : d + m = n)
    (e : Fin m ⊕ Fin d ≃ Fin n) (l : Fin m → S) (r : Fin d → S) :
    SymmetricProductSpace.mk (Sum.elim l r ∘ e.symm) =
      castTuple hn (gluePair (OpenPartialHomeomorph.refl S)
        (SymmetricProductSpace.mk r, SymmetricProductSpace.mk l)) := by
  subst hn
  show _ = gluePair (OpenPartialHomeomorph.refl S) _
  rw [gluePair_mk]
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans e), funext fun k => ?_⟩
  induction k using Fin.addCases <;> simp

section

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **The numbering.**  The pairs of a chosen left generator and a right generator with the same
idempotent number middle generators near their points, each a tuple of the capped piece of the arc
and one of the piece left to it. -/
theorem eventually_waveNumbering (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {A : Type}
    (eL : A → L.Generator) (heL : Injective eL)
    {U : GluedSurface L H → Set (GluedSurface L H)}
    (hU : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper, U p ∈ 𝓝 p)
    (hn : H.genus + L.genus = (gluedBased L H).d) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (hM : IsDiagramFamily (gluedBased L H) (bandCurve G (τ, 0)))
        (hMu : CurveFamily.Crosses (bandCurve G (τ, 0)) (gluedBased L H).upper),
      ∃ (r : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
        (e₁ : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
          (withCircles hM (isDiagramFamily_upper (gluedBased L H)) hMu).Generator),
        Injective e₁ ∧
        (∀ y, (r y).1 ∈ H.occupied y.1 ∧
          (r y).2 ∈ torus (range ∘ cappedSelect (bandCurve G (τ, 0)) (r y).1) ∩
            torus (range ∘ (cappedBased L H (r y).1).upper) ∧
          ∃ t, SymmetricProductSpace.mk t = (r y).2 ∧
            (∀ k, t k ∈ interior (rightCore L H) ∧ ∃ p ∈ right L H '' y.1.1, t k ∈ U p) ∧
            ∀ p ∈ right L H '' y.1.1, ∃ k, t k ∈ U p) ∧
        ∀ p, ∃ gL : Fin L.genus → GluedSurface L H,
          (∀ l, gL l ∈ range (leftSelect (bandCurve G (τ, 0)) (r p.1.2).1 l)) ∧
          SymmetricProductSpace.mk gL ∈ torus (range ∘ leftUpper L H) ∧
          (∀ l, gL l ∈ interior (leftCore L H) ∧ ∃ q ∈ left L H '' (eL p.1.1).1, gL l ∈ U q) ∧
          (∀ q ∈ left L H '' (eL p.1.1).1, ∃ l, gL l ∈ U q) ∧
          (e₁ p).1 = castTuple hn (gluePair (OpenPartialHomeomorph.refl (GluedSurface L H))
            ((r p.1.2).2, SymmetricProductSpace.mk gL)) := by
  classical
  set X := circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper
  -- the neighbourhoods inside the cores
  set U' : GluedSurface L H → Set (GluedSurface L H) := fun p =>
    U p ∩ ((if p ∈ interior (leftCore L H) then interior (leftCore L H) else univ) ∩
      if p ∈ interior (rightCore L H) then interior (rightCore L H) else univ)
  have hU' : ∀ p ∈ X, U' p ∈ 𝓝 p := fun p hp => by
    refine inter_mem (hU p hp) (inter_mem ?_ ?_) <;> split_ifs with h <;>
      first | exact univ_mem | exact isOpen_interior.mem_nhds h
  filter_upwards [exists_waveCopy (D := gluedBased L H) hS.bands.bands
    (fun k => (hS.bands.core k).symm) hU'] with τ hcopy hM hMu
  obtain ⟨T, hTinj, hT⟩ := hcopy
    ((withCircles hM (isDiagramFamily_upper (gluedBased L H)) hMu).isCurveFamily_lower)
  -- the places of the circles of the pieces
  have hlow : ∀ (i : Fin 2) (u : Fin L.genus ⊕ Fin H.genus),
      (gluedBased L H).lower (pieceLower L H i u) = lowerCircle L H (lowerPlace L H i u) :=
    fun i u => congrArg (lowerCircle L H) (Equiv.apply_symm_apply (lowerIndex L H) _)
  have hupL : ∀ l, range (leftUpper L H l) ⊆ interior (leftCore L H) := fun l =>
    (congrArg range (upper_pieceUpper L H (.inl l)).symm).trans_subset
      ((isSplitPiece_cappedBased L H 0).upper_left l)
  -- the tuple of a right generator
  have hright : ∀ y : MatchedGenerator L H eL, ∃ (i : Fin 2) (t u : Fin H.genus → GluedSurface L H),
      i ∈ H.occupied y.1 ∧ range t = right L H '' y.1.1 ∧
      SymmetricProductSpace.mk u = SymmetricProductSpace.mk t ∧
      (∀ k, t k ∈ range ((gluedBased L H).lower (pieceLower L H i (.inr k)))) ∧
      ∀ k, u k ∈ range ((cappedBased L H i).upper k) := fun y => by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)
    have hiy : i ∈ H.occupied y.1 := hi ▸ Finset.mem_singleton_self i
    obtain ⟨e, he⟩ := exists_cappedGenerator_equiv L H i
    obtain ⟨⟨t, ht, htz⟩, u, hu, huz⟩ := (e.symm ⟨y.1, hiy⟩).2
    refine ⟨i, t, u, hiy, (he _ t htz).trans (by rw [Equiv.apply_symm_apply]),
      huz.trans htz.symm, fun k => ?_, hu⟩
    rw [lower_pieceLower]
    exact ht k
  choose ri tR uR hocc hrange hperm htR huR using hright
  -- the tuple of a left generator beside it
  have hleft : ∀ p : {p : A × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2},
      ∃ t u : Fin L.genus → GluedSurface L H, range t = left L H '' (eL p.1.1).1 ∧
      SymmetricProductSpace.mk u = SymmetricProductSpace.mk t ∧
      (∀ l, t l ∈ range ((gluedBased L H).lower (pieceLower L H (ri p.1.2) (.inl l)))) ∧
      ∀ l, u l ∈ range (leftUpper L H l) := fun p => by
    have hocc' : Fin.rev (ri p.1.2) ∈ L.occupied (eL p.1.1) := by
      have h := p.2
      have hy := hocc p.1.2
      simp only [chosenIdem, matchedIdem, leftIdem, rightIdem] at h
      have h1 := mem_occupied_iff_notMem (eL p.1.1) (i := 1) (j := 0) (by decide)
      have h2 := mem_occupied_iff_notMem p.1.2.1 (i := 1) (j := 0) (by decide)
      generalize ri p.1.2 = i at hy
      fin_cases i <;> by_cases h3 : (0 : Fin 2) ∈ L.occupied (eL p.1.1) <;>
        by_cases h4 : (1 : Fin 2) ∈ H.occupied p.1.2.1 <;> simp_all
    obtain ⟨e, he⟩ := exists_leftGenerator_equiv L H (ri p.1.2)
    obtain ⟨⟨t, ht, htz⟩, u, hu, huz⟩ := (e.symm ⟨eL p.1.1, hocc'⟩).2
    refine ⟨t, u, (he _ t htz).trans (by rw [Equiv.apply_symm_apply]), huz.trans htz.symm,
      fun l => ?_, hu⟩
    rw [hlow]
    exact ht l
  choose tL uL hrangeL hpermL htL huL using hleft
  -- the points are crossings in the cores
  have hrangeEq : ∀ {d : ℕ} {a b : Fin d → GluedSurface L H},
      SymmetricProductSpace.mk a = SymmetricProductSpace.mk b → range a = range b := fun h => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact (σ.surjective.range_comp _).symm
  have hR : ∀ y k, tR y k ∈ X ∧ tR y k ∈ interior (rightCore L H) := fun y k => by
    obtain ⟨k', hk'⟩ := (hrangeEq (hperm y)).superset (mem_range_self k)
    refine ⟨⟨mem_iUnion.2 ⟨_, htR y k⟩, ?_⟩, hk' ▸
      (isSplitPiece_cappedBased L H (ri y)).upper_subset k' (huR y k')⟩
    refine mem_iUnion.2 ⟨pieceUpper L H (.inr k'), ?_⟩
    rw [upper_pieceUpper]
    exact hk' ▸ huR y k'
  have hL : ∀ p l, tL p l ∈ X ∧ tL p l ∈ interior (leftCore L H) := fun p l => by
    obtain ⟨l', hl'⟩ := (hrangeEq (hpermL p)).superset (mem_range_self l)
    refine ⟨⟨mem_iUnion.2 ⟨_, htL p l⟩, ?_⟩, hl' ▸ hupL l' (huL p l')⟩
    refine mem_iUnion.2 ⟨pieceUpper L H (.inl l'), ?_⟩
    rw [upper_pieceUpper]
    exact hl' ▸ huL p l'
  have hmap : ∀ {d : ℕ} {a b : Fin d → GluedSurface L H},
      SymmetricProductSpace.mk a = SymmetricProductSpace.mk b →
        SymmetricProductSpace.mk (T ∘ a) = SymmetricProductSpace.mk (T ∘ b) := fun h => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩
  have hTR : ∀ y k, T (tR y k) ∈ U (tR y k) ∧ T (tR y k) ∈ interior (rightCore L H) := fun y k => by
    obtain ⟨h1, -, h2⟩ := (hT _ (hR y k).1).1
    exact ⟨h1, by rwa [if_pos (hR y k).2] at h2⟩
  have hTL : ∀ p l, T (tL p l) ∈ U (tL p l) ∧ T (tL p l) ∈ interior (leftCore L H) := fun p l => by
    obtain ⟨h1, h2, -⟩ := (hT _ (hL p l).1).1
    exact ⟨h1, by rwa [if_pos (hL p l).2] at h2⟩
  -- the middle generators
  have hmem : ∀ p, SymmetricProductSpace.mk
        (Sum.elim (T ∘ tL p) (T ∘ tR p.1.2) ∘ (pieceLower L H (ri p.1.2)).symm) ∈
      torus (range ∘ bandCurve G (τ, 0)) ∩ torus (range ∘ (gluedBased L H).upper) := fun p => by
    refine ⟨⟨_, fun k => ?_, rfl⟩,
      Sum.elim (T ∘ uL p) (T ∘ uR p.1.2) ∘ (pieceUpper L H).symm, fun k => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := (pieceLower L H (ri p.1.2)).surjective k
      rcases u with l | k
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact ((hT _ (hL p l).1).2 _).1 (htL p l)
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        exact ((hT _ (hR p.1.2 k).1).2 _).1 (htR p.1.2 k)
    · obtain ⟨u, rfl⟩ := (pieceUpper L H).surjective k
      rcases u with l | k
      · obtain ⟨l', hl'⟩ := (hrangeEq (hpermL p)).subset (mem_range_self l)
        have h := ((hT _ (hL p l').1).2 (pieceUpper L H (.inl l))).2
          (by rw [upper_pieceUpper, hl']; exact huL p l)
        rw [hl'] at h
        simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact h
      · obtain ⟨k', hk'⟩ := (hrangeEq (hperm p.1.2)).subset (mem_range_self k)
        have h := ((hT _ (hR p.1.2 k').1).2 (pieceUpper L H (.inr k))).2
          (by rw [upper_pieceUpper, hk']; exact huR p.1.2 k)
        rw [hk'] at h
        simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        exact h
    · refine ((mk_elim_symm hn _ _ _).trans ?_).trans (mk_elim_symm hn _ _ _).symm
      exact congrArg₂ (fun a b => castTuple hn (gluePair _ (a, b))) (hmap (hperm p.1.2))
        (hmap (hpermL p))
  refine ⟨fun y => (ri y, SymmetricProductSpace.mk (T ∘ tR y)), fun p => ⟨_, hmem p⟩,
    fun p p' h => ?_, fun y => ⟨hocc y, ⟨⟨_, fun k => ?_, rfl⟩, ⟨T ∘ uR y, fun k => ?_,
      hmap (hperm y)⟩⟩, T ∘ tR y, rfl, fun k => ?_, fun q hq => ?_⟩, fun p => ?_⟩
  · -- the points determine the pair
    have himage : ∀ p : {p : A × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2},
        range (Sum.elim (T ∘ tL p) (T ∘ tR p.1.2) ∘ (pieceLower L H (ri p.1.2)).symm) =
          T '' (left L H '' (eL p.1.1).1 ∪ right L H '' p.1.2.1.1) := fun p => by
      refine ((Equiv.surjective _).range_comp _).trans ?_
      exact (Set.Sum.elim_range _ _).trans (((congrArg₂ (· ∪ ·)
        ((range_comp _ _).trans (congrArg (T '' ·) (hrangeL p)))
        ((range_comp _ _).trans (congrArg (T '' ·) (hrange p.1.2))))).trans (image_union _ _ _).symm)
    have hsub : ∀ p : {p : A × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2},
        left L H '' (eL p.1.1).1 ∪ right L H '' p.1.2.1.1 ⊆ X := fun p => by
      exact union_subset ((hrangeL p).symm.trans_subset (range_subset_iff.2 fun l => (hL p l).1))
        ((hrange p.1.2).symm.trans_subset (range_subset_iff.2 fun k => (hR p.1.2 k).1))
    have heq := (hTinj.injOn.image_eq_image_iff (hsub p) (hsub p')).1
      ((himage p).symm.trans ((hrangeEq (congrArg Subtype.val h)).trans (himage p')))
    have hcores : Disjoint (interior (leftCore L H)) (interior (rightCore L H)) :=
      ((disjoint_leftPart_rightPart L H).mono (cores_subset_parts L H).1
        (cores_subset_parts L H).2).mono interior_subset interior_subset
    have hLsub : ∀ p : {p : A × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2},
        left L H '' (eL p.1.1).1 ⊆ interior (leftCore L H) := fun p => by
      rw [← hrangeL p]
      exact range_subset_iff.2 fun l => (hL p l).2
    have hRsub : ∀ y : MatchedGenerator L H eL,
        right L H '' y.1.1 ⊆ interior (rightCore L H) := fun y => by
      rw [← hrange y]
      exact range_subset_iff.2 fun k => (hR y k).2
    have h1 := congrArg (· ∩ interior (leftCore L H)) heq
    have h2 := congrArg (· ∩ interior (rightCore L H)) heq
    simp only [union_inter_distrib_right, inter_eq_left.2 (hLsub p), inter_eq_left.2 (hLsub p'),
      ((hcores.mono_right (hRsub p.1.2)).symm).inter_eq,
      ((hcores.mono_right (hRsub p'.1.2)).symm).inter_eq, union_empty] at h1
    simp only [union_inter_distrib_right, inter_eq_left.2 (hRsub p.1.2),
      inter_eq_left.2 (hRsub p'.1.2), (hcores.mono_left (hLsub p)).inter_eq,
      (hcores.mono_left (hLsub p')).inter_eq, empty_union] at h2
    have hsrc : ∀ x : L.Generator, x.1 ⊆ (left L H).source := fun x q hq => mem_piece L H
      (notMem_disc L (crossings_notMem L (generator_subset L x hq))
        (ball_subset_ball (by norm_num)))
    have hsrc' : ∀ y : H.Generator, y.1 ⊆ (right L H).source := fun y q hq => mem_piece' L H
      (notMem_disc H (crossings_notMem H (generator_subset H y hq))
        (ball_subset_ball (by norm_num)))
    refine Subtype.ext (Prod.ext (heL (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_)))
    · exact ((left L H).injOn.image_eq_image_iff (hsrc _) (hsrc _)).1 h1
    · exact ((right L H).injOn.image_eq_image_iff (hsrc' _) (hsrc' _)).1 h2
  · exact ((hT _ (hR y k).1).2 _).1 (htR y k)
  · obtain ⟨k', hk'⟩ := (hrangeEq (hperm y)).subset (mem_range_self k)
    have h := ((hT _ (hR y k').1).2 (pieceUpper L H (.inr k))).2
      (by rw [upper_pieceUpper, hk']; exact huR y k)
    rwa [hk', upper_pieceUpper] at h
  · exact ⟨(hTR y k).2, _, (hrange y).subset (mem_range_self k), (hTR y k).1⟩
  · obtain ⟨k, rfl⟩ := (hrange y).superset hq
    exact ⟨k, (hTR y k).1⟩
  · refine ⟨T ∘ tL p, fun l => ((hT _ (hL p l).1).2 _).1 (htL p l),
      ⟨T ∘ uL p, fun l => ?_, hmap (hpermL p)⟩,
      fun l => ⟨(hTL p l).2, _, (hrangeL p).subset (mem_range_self l), (hTL p l).1⟩,
      fun q hq => ?_, mk_elim_symm hn (pieceLower L H (ri p.1.2)) _ _⟩
    · obtain ⟨l', hl'⟩ := (hrangeEq (hpermL p)).subset (mem_range_self l)
      have h := ((hT _ (hL p l').1).2 (pieceUpper L H (.inl l))).2
        (by rw [upper_pieceUpper, hl']; exact huL p l)
      rwa [hl', upper_pieceUpper] at h
    · obtain ⟨l, rfl⟩ := (hrangeL p).superset hq
      exact ⟨l, (hTL p l).1⟩

end

end FloerTheory.BorderedUniqueness.Lower

end

/-
The families of cobordisms between two vertices of a cube of resolutions.
-/
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyFunctions
import Canon.Lemmas.FurtherProofs.SingularCube.FamilySlices
import Canon.Lemmas.FurtherProofs.SingularCube.SmoothTerms
import Canon.Lemmas.FurtherProofs.SingularCube.TimeCritical

/-!
# Families of cobordisms between the vertices of a cube

The data of a cube of resolutions and admissible perturbations over its families of metrics are, for
each pair of vertices, those of a family of cobordisms of links with singular bundle data.

## Main definition

* `IsPairFunction X v u f`: the functions of connections `f` give perturbations over the family.

## Main results

* `exists_isPieceFunctions`: functions which move the pieces.
* `isTrivialisation_pair`, `pairMetrics_add`: they carry the cobordisms of the family to each other.
* `isSingularCobordism_pair`: each of them is a cobordism with singular bundle data.
* `isFamilyBetween_pair`: they are those of a family of cobordisms.
* `isOrientation_pair`: the almost complex structures orient the cobordisms of the family.
-/

open Set Filter SingularInstanton TranslationFamily
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u s : P.Crossing → Fin 2} {x : ℍ[ℝ]} {t : ℝ} {τ : P.Crossing → ℝ}

/-- The slices of the families of a pair of vertices. -/
abbrev pairSlices (h : u < v) (τ : P.Crossing → ℝ) (t : ℝ) : Set ℍ[ℝ] :=
  sliceComplement (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
    (X.cobordism v u h.le).sheet t

/-- The metrics of the families of a pair of vertices. -/
abbrev pairMetrics (h : u < v) (τ : P.Crossing → ℝ) : Gram4 :=
  movedGram (pieceBall X) (differing v u) (X.cobordism v u h.le).metric τ

/-- The perturbation terms of the families of a pair of vertices for the functions `f`. -/
abbrev pairTerms (v u : P.Crossing → Fin 2)
    (f : (P.Crossing → ℝ) → ℝ → Form → ℝ) : (P.Crossing → ℝ) → ℝ → Form → Form :=
  staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u f

variable {X} in
/-- On a static slice the perturbation term is the gradient of the function at the vertex of the
slice. -/
theorem pairTerms_eq {f : (P.Crossing → ℝ) → ℝ → Form → ℝ} (ht : IsStatic (differing v u) τ t)
    (hs : sliceVertex v u τ t = s) (B : Form) : pairTerms X v u f τ t B =
      starTwo (X.aux s).metric (variation (X.ball s).arcLink.complement (f τ t) B) :=
  hs ▸ if_pos ht

/-- The sheet of a pair of vertices is the cylinder over the arc. -/
theorem isSheet_moved (h : u < v) (τ : P.Crossing → ℝ) :
    IsSheet (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (X.cobordism v u h.le).sheet := by
  rw [X.sheet_eq]
  refine (X.ball u).arcLink.isSheet_arcCylinder_of_eventually fun p hp => ?_
  obtain ⟨s, hs, hps⟩ := hp
  have h0 : p.2 ∉ crossingBalls X.chart {i | v i ≠ u i} := fun hb => by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hb
    exact arcCoe_notMem_crossingBalls X (v := u) hs (hps ▸ mem_iUnion₂.2 ⟨i, mem_univ i, hi⟩)
  filter_upwards [continuous_snd.continuousAt.eventually
    ((isClosed_crossingBalls X _).isOpen_compl.mem_nhds h0)] with q hq
  change (movedTime _ _ τ q.1 q.2, q.2) ∈ pairSurface X h ↔ _
  exact (mem_hopfSurface_iff X h.le hq _).trans (exists_link_iff X hq)

/-! ### Moving the pieces -/

/-- **Functions which move the pieces** and do not change near the balls. -/
theorem exists_isPieceFunctions : ∃ χ : P.Crossing → ℍ[ℝ] → ℝ, IsPieceFunctions (pieceBall X) χ ∧
    (∀ i, ContDiff ℝ ∞ (χ i)) ∧ ∀ i j, ∀ x ∈ pieceBall X j, ∀ᶠ y in 𝓝 x, χ i y = χ i x := by
  have h1 (i : P.Crossing) : ∃ f : ℍ[ℝ] → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∈ pieceBall X i, ∀ᶠ y in 𝓝 x, f y = 1) ∧
        ∀ j ≠ i, ∀ x ∈ pieceBall X j, ∀ᶠ y in 𝓝 x, f y = 0 := by
    obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℍ[ℝ])
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => isClosed_crossingBall X j)
      (isClosed_crossingBall X i)
      (disjoint_iUnion_left.2 fun j => disjoint_crossingBall X j.2)
    exact ⟨f, f.contMDiff.contDiff, hf, eventually_nhdsSet_iff_forall.1 hf1, fun j hj x hx =>
      eventually_nhdsSet_iff_forall.1 hf0 x (mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩)⟩
  choose f hf hI h1 h0 using h1
  have h2 (i j : P.Crossing) (x) (hx : x ∈ pieceBall X j) : ∀ᶠ y in 𝓝 x, f i y = f i x := by
    rcases eq_or_ne j i with rfl | hj
    · exact (h1 j x hx).mono fun y hy => hy.trans (h1 j x hx).self_of_nhds.symm
    · exact (h0 i j hj x hx).mono fun y hy => hy.trans (h0 i j hj x hx).self_of_nhds.symm
  have h3 (i : P.Crossing) (x : ℍ[ℝ]) : 0 ≤ 1 - f i x := sub_nonneg.2 (hI i x).2
  let χ (i : P.Crossing) (x : ℍ[ℝ]) : ℝ := f i x * ∏ j with j < i, (1 - f j x)
  have hχ (i) : ContDiff ℝ ∞ (χ i) := (hf i).mul (contDiff_prod fun j _ => contDiff_const.sub (hf j))
  refine ⟨χ, ⟨fun i => .of_contDiff (hχ i) subset_rfl, fun x => ⟨fun i =>
    mul_nonneg (hI i x).1 (Finset.prod_nonneg fun j _ => h3 j x), ?_⟩, fun i x hx => ?_⟩, hχ,
      fun i j x hx => ?_⟩
  · have h4 := Finset.prod_one_sub_ordered Finset.univ fun i => f i x
    have h5 : 0 ≤ ∏ i, (1 - f i x) := Finset.prod_nonneg fun i _ => h3 i x
    linarith
  · have h4 (j) (hj : j ∈ ({j | j < i} : Finset P.Crossing)) : 1 - f j x = 1 := by
      rw [(h0 j i (Finset.mem_filter.1 hj).2.ne' x hx).self_of_nhds, sub_zero]
    change f i x * _ = 1
    rw [(h1 i x hx).self_of_nhds, Finset.prod_eq_one h4, one_mul]
  · filter_upwards [eventually_all.2 fun k => h2 k j x hx] with y hy
    simp only [χ, hy]

variable {X} in
/-- In the ball of one piece the functions of the others are zero. -/
theorem _root_.SingularInstanton.IsPieceFunctions.displacement_eq {χ : P.Crossing → ℍ[ℝ] → ℝ}
    (hχ : IsPieceFunctions (pieceBall X) χ) {i : P.Crossing} {x : ℍ[ℝ]} (hx : x ∈ pieceBall X i)
    (τ : P.Crossing → ℝ) : displacement χ τ x = τ i := by
  have h1 := (hχ.2.1 x).2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hχ.2.2 i x hx, add_le_iff_nonpos_right] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hχ.2.1 x).1 j).1
    (h1.antisymm (Finset.sum_nonneg fun j _ => (hχ.2.1 x).1 j))
  rw [displacement, Finset.sum_eq_single i (fun j _ hj => by
    rw [h2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), mul_zero]) fun h =>
      absurd (Finset.mem_univ i) h, hχ.2.2 i x hx, mul_one]

section Translations

variable {χ : P.Crossing → ℍ[ℝ] → ℝ} (hχ : IsPieceFunctions (pieceBall X) χ) (h : u < v)
  (τ : P.Crossing → ℝ)
include hχ

/-- When the pieces are moved on by `w`, each point of the sphere sees the same time as before, or
lies in no piece. -/
private theorem movedTime_add (w : P.Crossing → ℝ) (t : ℝ) (x : ℍ[ℝ]) :
    movedTime (pieceBall X) (differing v u) (τ + w) (t + displacement χ w x) x =
        movedTime (pieceBall X) (differing v u) τ t x ∨ ∀ i ∈ differing v u, x ∉ pieceBall X i := by
  by_cases hb : ∃ i ∈ differing v u, x ∈ pieceBall X i
  · obtain ⟨i, hi, hx⟩ := hb
    have hd := pairwiseDisjoint_pieceBall X (differing v u)
    rw [movedTime_of_mem hd hi hx, movedTime_of_mem hd hi hx, hχ.displacement_eq hx, Pi.add_apply]
    exact .inl (by ring)
  · push Not at hb
    exact .inr hb

/-- **The cobordisms of a pair of vertices** are carried to each other by the translations. -/
theorem isTrivialisation_pair : IsTrivialisation (differing v u) (pairSlices X h) χ τ := by
  refine ⟨hχ.1, fun w t x => and_congr_right fun hx => and_congr (not_congr ?_)
    (not_congr (mem_sheet_iff X h.le _ _))⟩
  change (movedTime _ _ _ _ x, x) ∈ pairSurface X h ↔ (movedTime _ _ _ _ x, x) ∈ pairSurface X h
  rcases movedTime_add X hχ (v := v) (u := u) τ w t x with e | e
  · rw [e]
  · exact iff_of_eq (isStaticOff_pairSurface X h _ _ x hx e)

/-- The translations keep the metrics. -/
theorem pairMetrics_add (w : parameterSpace (differing v u)) {t : ℝ} {x : ℍ[ℝ]}
    (hx : x ∈ pairSlices X h τ t) :
    pairMetrics X h (τ + w) (t + displacement χ w x) x = pairMetrics X h τ t x := by
  change (X.cobordism v u h.le).metric (movedTime _ _ _ _ x) x =
    (X.cobordism v u h.le).metric (movedTime _ _ _ _ x) x
  rcases movedTime_add X hχ (v := v) (u := u) τ w t x with e | e
  · rw [e]
  · exact (metric_static X h.le hx.1 ((notMem_crossingBalls_iff X).2 e) hx.2.1).symm

end Translations

/-! ### The cobordisms -/

/-- Before all pieces the moved surface is the cylinder over the first link, and after them over the
second one. -/
theorem movedSurface_ends (h : u < v) (τ : P.Crossing → ℝ) (t : ℝ) :
    ((∀ i ∈ differing v u, t ≤ τ i) →
      Prod.mk t ⁻¹' movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ =
        {x | ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)}) ∧
    ((∀ i ∈ differing v u, τ i + 1 ≤ t) →
      Prod.mk t ⁻¹' movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ =
        {x | ∃ i θ, x = toQuaternion ((X.ball u).arcLink.link i θ)}) := by
  set c := X.cobordism v u h.le
  have key {x : ℍ[ℝ]} (hx : ∀ i ∈ differing v u, x ∉ pieceBall X i) (s s' : ℝ) :
      (s, x) ∈ pairSurface X h ↔ (s', x) ∈ pairSurface X h := by
    by_cases hn : ‖x‖ = 1
    · exact iff_of_eq (isStaticOff_pairSurface X h s s' x hn hx)
    · exact ⟨fun h => (hn (c.isSurface.1 _ h)).elim, fun h => (hn (c.isSurface.1 _ h)).elim⟩
  refine ⟨fun ht => Set.ext fun x => ?_, fun ht => Set.ext fun x => ?_⟩ <;>
    change (movedTime _ _ τ t x, x) ∈ pairSurface X h ↔ _ <;>
    by_cases hb : ∃ i ∈ differing v u, x ∈ pieceBall X i
  · obtain ⟨i, hi, hx⟩ := hb
    rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) hi hx]
    exact c.mem_iff_of_nonpos _ (sub_nonpos.2 (ht i hi)) x
  · push Not at hb
    exact (key hb _ 0).trans (c.mem_iff_of_nonpos 0 le_rfl x)
  · obtain ⟨i, hi, hx⟩ := hb
    rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) hi hx]
    exact c.mem_iff_of_one_le _ (le_sub_iff_add_le'.2 (ht i hi)) x
  · push Not at hb
    exact (key hb _ 1).trans (c.mem_iff_of_one_le 1 le_rfl x)

/-- The perturbation term of the two vertices on the ends of the cobordism with the pieces at the
times `τ`, which is zero between them. -/
def pairEnds (h : u < v) (τ : P.Crossing → ℝ) (t : ℝ) (B : Form) : Form :=
  let s₁ := lower (differing v u) (differing_nonempty h) τ
  let s₀ := upper (differing v u) (differing_nonempty h) τ
  let f (s : P.Crossing → Fin 2) := variation (X.ball s).arcLink.complement (X.aux s).perturbation B
  if t ≤ s₁ then starTwo (X.aux v).metric (endCutoff (s₁ - t) • f v + endBump (s₁ - t) • f v) else
    if s₀ ≤ t then starTwo (X.aux u).metric (endCutoff (t - s₀) • f u + endBump (t - s₀) • f u)
      else 0

/-- The first piece starts before the last one ends. -/
theorem lower_lt_upper {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty) (τ : Fin N → ℝ) :
    lower I hI τ < upper I hI τ := by
  obtain ⟨i, hi⟩ := hI
  exact ((Finset.inf'_le τ hi).trans (Finset.le_sup' τ hi)).trans_lt (lt_add_one _)

/-- **The data of a pair of vertices are those of a cobordism** of links with singular bundle data
for each translation of the pieces. -/
theorem isSingularCobordism_pair (h : u < v) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : P.Crossing → ℝ) :
    IsSingularCobordism (pairSlices X h τ) (pairMetrics X h τ) (pairEnds X h τ)
      (movedModel X h ψ τ) (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (lower (differing v u) (differing_nonempty h) τ)
      (upper (differing v u) (differing_nonempty h) τ) (X.aux v) (X.aux u) := by
  set c := X.cobordism v u h.le
  have hlt := lower_lt_upper (differing_nonempty h) τ
  refine ⟨c.sheet, (X.aux v).perturbation, (X.aux u).perturbation, ⟨hlt, rfl⟩,
    ⟨isSurface_movedSurface c.isSurface (isStaticOff_pairSurface X h)
      (fun i _ => isClosed_crossingBall X i) (pairwiseDisjoint_pieceBall X _), isSheet_moved X h τ,
      isSingularModelAlong_movedModel X h hψ τ, isOrbifoldMetricAlong_pair X h τ⟩,
    ⟨(X.aux v).isAdmissible.2.2.2.1, (X.aux u).isAdmissible.2.2.2.1⟩, fun t => ⟨fun ht => ?_,
      fun ht => ?_, fun h1 h2 B k x _ => ?_⟩⟩
  · have h1 (i) (hi : i ∈ differing v u) : t ≤ τ i := ht.trans (Finset.inf'_le τ hi)
    refine ⟨(movedSurface_ends X h τ t).1 h1, Set.ext fun x => (mem_sheet_iff X h.le t 0).trans
      (Set.ext_iff.1 (c.sheet_ends.1 0 le_rfl) x), fun x hx => ⟨⟨?_,
        (movedModel_ends X h hψ τ t).1 h1 x hx⟩, fun B k => ?_⟩⟩
    · have h2 := sliceVertex_of_le h1
      rw [pairMetrics, movedGram_eq X h (fun i hi => .inl (h1 i hi)) (by rwa [h2]), h2]
    · exact congrFun (congrFun (if_pos ht) k) x
  · have h1 (i) (hi : i ∈ differing v u) : τ i + 1 ≤ t :=
      (add_le_add_left (Finset.le_sup' τ hi) 1).trans ht
    refine ⟨(movedSurface_ends X h τ t).2 h1, Set.ext fun x => (mem_sheet_iff X h.le t 1).trans
      (Set.ext_iff.1 (c.sheet_ends.2 1 le_rfl) x), fun x hx => ⟨⟨?_,
        (movedModel_ends X h hψ τ t).2 h1 x hx⟩, fun B k => ?_⟩⟩
    · have h2 := sliceVertex_of_lt fun i hi => (lt_add_one _).trans_le (h1 i hi)
      rw [pairMetrics, movedGram_eq X h (fun i hi => .inr (h1 i hi)) (by rwa [h2]), h2]
    · exact congrFun (congrFun ((if_neg (hlt.trans_le ht).not_ge).trans (if_pos ht)) k) x
  · exact congrFun (congrFun (show pairEnds X h τ t B = 0 from
      (if_neg h1.not_ge).trans (if_neg h2.not_ge)) k) x

/-- The functions of connections `f` give perturbations over the family of cobordisms of a pair of
vertices: they are combinations of holonomy perturbations on the static slices, vary smoothly, move
with the pieces, and are those of the vertices on the ends. -/
structure IsPairFunction (v u : P.Crossing → Fin 2) (f : (P.Crossing → ℝ) → ℝ → Form → ℝ) :
    Prop where
  mem_span (τ : P.Crossing → ℝ) (t : ℝ) : f τ t ∈ Submodule.span ℝ
    {f | IsHolonomyPerturbation (X.ball (sliceVertex v u τ t)).arcLink.complement
      (X.aux (sliceVertex v u τ t)).metric (X.model (sliceVertex v u τ t)) f}
  hasCollarForm (s : P.Crossing → Fin 2) : HasCollarForm (X.ball s).arcLink.complement
    (X.aux s).metric (X.model s) (X.aux s).perturbation v u s f
  movesWithPieces : MovesWithPieces (differing v u) f
  eq_left (τ : P.Crossing → ℝ) (t : ℝ) : (∀ i ∈ differing v u, t + 1 ≤ τ i) →
    f τ t = (X.aux v).perturbation
  eq_right (τ : P.Crossing → ℝ) (t : ℝ) : (∀ i ∈ differing v u, τ i + 2 ≤ t) →
    f τ t = (X.aux u).perturbation

/-- **The data of a pair of vertices are those of a family of cobordisms** between the links of the
two vertices. -/
theorem isFamilyBetween_pair (h : u < v) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ)
    {f : (P.Crossing → ℝ) → ℝ → Form → ℝ} (hf : IsPairFunction X v u f) :
    IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) := by
  have h0 : pairMetrics X h 0 = (X.cobordism v u h.le).metric :=
    funext₂ fun t x => by simp [movedGram, movedTime]
  refine ⟨pieceBall X, pairSurface X h, ⟨fun i _ => isClosedBall_pieceBall X i,
      pairwiseDisjoint_pieceBall X _, h0 ▸ isProductOutsidePieces X h⟩,
    .inl ⟨fun _ => 1 / 2, fun i => toQuaternion (Knot.stereoInv (X.chart i 0)), fun i _ =>
      stereo_mem_crossingBalls.2 ⟨i, rfl, 0, by simp, rfl⟩, isTimeCritical_movedSurface_iff X h⟩,
    fun τ => ⟨congrArg (sliceComplement _) (X.sheet_eq v u h.le), fun _ _ _ => by rw [h0]⟩,
    fun τ => ⟨_, isSingularCobordism_pair X h hψ τ, fun t => ?_⟩, fun τ c t B k x _ => ?_,
    isSmoothTermAt_staticPerturbation X.aux (fun τ t hs => ?_) hf.hasCollarForm⟩
  · have hlt := lower_lt_upper (differing_nonempty h) τ
    by_cases hs : IsStatic (differing v u) τ t
    swap
    · refine .inl fun B k x _ => ?_
      simp only [IsStatic, not_forall, not_or, not_le] at hs
      obtain ⟨i, hi, h1, h2⟩ := hs
      have h3 : ¬t ≤ lower (differing v u) (differing_nonempty h) τ :=
        ((Finset.inf'_le _ hi).trans_lt h1).not_ge
      have h4 : ¬upper (differing v u) (differing_nonempty h) τ ≤ t :=
        (h2.trans_le (add_le_add_left (Finset.le_sup' _ hi) 1)).not_ge
      have h5 : ¬IsStatic (differing v u) τ t := fun h => (h i hi).elim h1.not_ge h2.not_ge
      simp only [pairTerms, staticPerturbation, if_neg h5, pairEnds, if_neg h3, if_neg h4]
    rcases le_or_gt t (lower (differing v u) (differing_nonempty h) τ - 1) with h1 | h1
    · refine .inl fun B k x _ => ?_
      have h2 (i) (hi : i ∈ differing v u) : t + 1 ≤ τ.1 i :=
        (le_sub_iff_add_le.1 h1).trans (Finset.inf'_le _ hi)
      have h3 := sliceVertex_of_le fun i hi => (le_add_of_nonneg_right zero_le_one).trans (h2 i hi)
      simp only [pairTerms_eq hs h3, hf.eq_left _ _ h2, pairEnds,
        if_pos (h1.trans (sub_le_self _ zero_le_one)), endCutoff, endBump]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 3 - _) (by linarith), one_smul, mul_zero,
        zero_smul, add_zero]
    rcases le_or_gt (upper (differing v u) (differing_nonempty h) τ + 1) t with h2 | h2
    · refine .inl fun B k x _ => ?_
      have h3 (i) (hi : i ∈ differing v u) : τ.1 i + 2 ≤ t := by
        have h4 : τ.1 i ≤ (differing v u).sup' (differing_nonempty h) τ := Finset.le_sup' _ hi
        rw [upper] at h2
        linarith
      have h4 := sliceVertex_of_lt fun i hi => (lt_add_of_pos_right _ zero_lt_two).trans_le (h3 i hi)
      simp only [pairTerms_eq hs h4, hf.eq_right _ _ h3, pairEnds,
        if_neg (show ¬t ≤ lower _ _ τ.1 by linarith), if_pos (show upper _ _ τ.1 ≤ t by linarith),
        endCutoff, endBump]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 3 - _) (by linarith), one_smul, mul_zero,
        zero_smul, add_zero]
    refine .inr ⟨⟨h1, h2⟩, ?_⟩
    rw [pairSlices, sliceComplement_moved X h hs]
    exact ⟨_, _, _, X.aux (sliceVertex v u τ t), rfl, f τ t, hf.mem_span τ t, fun x hx =>
      ⟨movedGram_eq X h hs hx, fun B k => by rw [pairTerms_eq hs rfl]⟩⟩
  · have h1 (i) (hi : i ∈ differing v u) : translate (differing v u) c τ i = τ i + c := if_pos hi
    have h2 : IsStatic (differing v u) (translate (differing v u) c τ) (t + c) ↔
        IsStatic (differing v u) τ t := forall₂_congr fun i hi => by
      rw [h1 i hi, add_le_add_iff_right, add_right_comm, add_le_add_iff_right]
    have h3 : sliceVertex v u (translate (differing v u) c τ) (t + c) = sliceVertex v u τ t :=
      funext fun i => by
        by_cases hi : i ∈ differing v u
        · simp only [sliceVertex, h1 i hi, add_le_add_iff_right]
        · have e : v i = u i := by simpa [differing] using hi
          rw [sliceVertex, sliceVertex, e, ite_self, ite_self]
    by_cases h4 : IsStatic (differing v u) τ t
    · rw [pairTerms_eq (h2.2 h4) h3, pairTerms_eq h4 rfl, hf.movesWithPieces _ _ c t h1]
    · simp only [pairTerms, staticPerturbation, if_neg h4, if_neg (h2.not.2 h4)]
  · rw [pairSlices, sliceComplement_moved X h hs]
    exact ⟨rfl, fun x hx => movedGram_eq X h hs hx⟩

/-- **The almost complex structures of a pair of vertices** orient the cobordisms of the family. -/
theorem isOrientation_pair (h : u < v) (τ : P.Crossing → ℝ) :
    IsOrientation (movedComplex X h τ)
      (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (lower (differing v u) (differing_nonempty h) τ)
      (upper (differing v u) (differing_nonempty h) τ) (X.field v) (X.field u) := by
  refine ⟨isAlmostComplex_movedComplex X h τ, fun x hx => ?_⟩
  have hl {t : ℝ} (ht : t ≤ lower (differing v u) (differing_nonempty h) τ) :=
    (movedComplex_ends X h τ t).1 (fun i hi => ht.trans (Finset.inf'_le τ hi)) x
      (mem_sphere_zero_iff_norm.2 hx)
  have hu {t : ℝ} (ht : upper (differing v u) (differing_nonempty h) τ ≤ t) :=
    (movedComplex_ends X h τ t).2
      (fun i hi => (add_le_add_left (Finset.le_sup' τ hi) 1).trans ht) x
      (mem_sphere_zero_iff_norm.2 hx)
  obtain ⟨r, hr, h1⟩ := (X.complex v u h.le).field₁ x hx
  obtain ⟨r', hr', h0⟩ := (X.complex v u h.le).field₀ x hx
  refine ⟨⟨r, hr, fun t ht => ?_⟩, r', hr', fun t ht => ?_⟩
  · rw [hl ht, hl le_rfl]
    exact ⟨rfl, h1⟩
  · rw [hu ht, hu le_rfl]
    exact ⟨rfl, h0⟩

end FurtherProofs.SingularCube

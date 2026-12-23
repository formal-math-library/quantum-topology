/-
Regular discs of one piece with a constant generator of the other.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairEquations
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairTori
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ConstantProduct

/-!
# Regular pairs at split paths

At a scaled split path a regular disc of a capped piece with a constant generator of the other
piece is a regular disc of the glued diagram.  For a constant right generator the right path has
to be near the complex structure; for a constant left generator the switch has to be away from it.

## Main results

* `FloerTheory.BorderedUniqueness.appendTuple_mem_torus_append_iff`: tori on the pairs.
* `FloerTheory.BorderedUniqueness.eventually_norm_modelMap_sub_lt`: paths near the complex structure
  are near it at a tuple.
* `FloerTheory.BorderedUniqueness.isRegularDisc_right_pair`: right discs.
* `FloerTheory.BorderedUniqueness.exists_nhds_forall_isRegularDisc_left_pair`: left discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Tuples

variable {S : Type*} [TopologicalSpace S] {m n : ℕ}

/-- A pair is on the torus of two disjoint families exactly when both tuples are on theirs, as
soon as one of the tuples avoids the other family. -/
theorem appendTuple_mem_torus_append_iff {a : Fin m → Set S} {A : Fin n → Set S}
    (hd : ∀ k l, Disjoint (a k) (A l)) {t : SymmetricProductSpace S m}
    {q : SymmetricProductSpace S n}
    (h : (∀ r ∈ points t, ∀ l, r ∉ A l) ∨ ∀ r ∈ points q, ∀ k, r ∉ a k) :
    Stab.appendTuple (t, q) ∈ torus (Fin.append a A) ↔ t ∈ torus a ∧ q ∈ torus A := by
  classical
  rw [torus_append]
  refine ⟨?_, fun h' => ⟨(t, q), h', rfl⟩⟩
  rintro ⟨⟨t', q'⟩, ⟨ht, hq⟩, he⟩
  have hpts : points t' + points q' = points t + points q := by
    rw [← Stab.points_appendTuple (t', q'), ← Stab.points_appendTuple (t, q), he]
  have ha : ∀ r ∈ points t', r ∈ ⋃ k, a k := fun r hr => by
    obtain ⟨f, hf, rfl⟩ := ht
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
    exact mem_iUnion_of_mem k (hf k)
  have hA : ∀ r ∈ points q', r ∈ ⋃ l, A l := fun r hr => by
    obtain ⟨f, hf, rfl⟩ := hq
    obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hr
    exact mem_iUnion_of_mem l (hf l)
  have hdis : Disjoint (⋃ k, a k) (⋃ l, A l) :=
    disjoint_iUnion_left.2 fun k => disjoint_iUnion_right.2 (hd k)
  have key : t' = t ∧ q' = q := by
    rcases h with h | h
    · have hf := congrArg (Multiset.filter (· ∈ ⋃ l, A l)) hpts
      rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hA,
        Multiset.filter_eq_nil.2 fun r hr => disjoint_left.1 hdis (ha r hr),
        Multiset.filter_eq_nil.2 fun r hr hrA => (mem_iUnion.1 hrA).elim (h r hr), zero_add,
        zero_add] at hf
      have heq : points q' = points q := Multiset.eq_of_le_of_card_le
        (hf ▸ Multiset.filter_le _ _) (by simp [SymmetricProductSpace.card_points])
      rw [heq] at hpts
      exact ⟨SymmetricProductSpace.ext (add_right_cancel hpts), SymmetricProductSpace.ext heq⟩
    · have hf := congrArg (Multiset.filter (· ∈ ⋃ k, a k)) hpts
      rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 ha,
        Multiset.filter_eq_nil.2 fun r hr => disjoint_right.1 hdis (hA r hr),
        Multiset.filter_eq_nil.2 fun r hr hra => (mem_iUnion.1 hra).elim (h r hr), add_zero,
        add_zero] at hf
      have heq : points t' = points t := Multiset.eq_of_le_of_card_le
        (hf ▸ Multiset.filter_le _ _) (by simp [SymmetricProductSpace.card_points])
      rw [heq] at hpts
      exact ⟨SymmetricProductSpace.ext heq, SymmetricProductSpace.ext (add_left_cancel hpts)⟩
  exact ⟨key.1 ▸ ht, key.2 ▸ hq⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- A path near the complex structure is near it at a given tuple. -/
theorem eventually_norm_modelMap_sub_lt (y : SymmetricProductSpace S n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n) in
      𝓝 (complexStructurePath (SymmetricProductSpace S n)), ∀ s ∈ Icc (0 : ℝ) 1,
        ‖Scaling.modelMap (J s y) - Scaling.mulI (Fin n → ℂ)‖ < δ := by
  set x := extChartAt 𝓘(ℝ, Fin n → ℂ) y
  set T : Set (ℝ × (Fin n → ℂ)) := Icc (0 : ℝ) 1 ×ˢ x.target
  have hcont : Continuous fun J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n) =>
      UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ T}
        (iteratedFDerivWithin ℝ 0 (pathInChart 𝓘(ℝ, Fin n → ℂ) J y) T) :=
    continuous_iff_le_induced.2 (iInf_le_of_le y (iInf_le _ 0))
  have hev := Metric.tendstoUniformlyOn_iff.1
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1
      (hcont.tendsto (complexStructurePath (SymmetricProductSpace S n)))
      (Icc (0 : ℝ) 1 ×ˢ {x y}) ⟨isCompact_Icc.prod isCompact_singleton,
        prod_mono Subset.rfl (singleton_subset_iff.2
          (x.map_source (mem_extChartAt_source y)))⟩) δ hδ
  filter_upwards [hev] with J hJ s hs
  have h := hJ (s, x y) ⟨hs, rfl⟩
  simp only [Function.comp_apply, UniformOnFun.toFun_ofFun, iteratedFDerivWithin_zero_eq_comp,
    LinearIsometryEquiv.dist_map, FloerAnalysis.pathInChart_eq_coefficients, x] at h
  rw [dist_comm, dist_eq_norm] at h
  exact lt_of_eq_of_lt (congrArg norm (congrArg₂ (· - ·)
    (PathCoefficients.coefficients_self J s y).symm
    (PathCoefficients.coefficients_self (complexStructurePath (SymmetricProductSpace S n))
      s y).symm)) h

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Scaled structures are near `i`, uniformly in the scale, when the structure is. -/
theorem exists_pos_norm_scaleToI_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ), ‖A - Scaling.mulI (Fin n → ℂ)‖ < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖Scaling.scaleToI t A - Scaling.mulI (Fin n → ℂ)‖ < ε := by
  have hu : IsUnit (Scaling.mulI (Fin n → ℂ) + Scaling.mulI (Fin n → ℂ)) :=
    Scaling.isUnit_of_injective fun v w h => by
      have h' : (2 : ℂ) • Complex.I • v = (2 : ℂ) • Complex.I • w := by
        simpa [two_smul] using h
      exact smul_right_injective _ Complex.I_ne_zero (smul_right_injective _ two_ne_zero h')
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) × ℝ in
      𝓝 (Scaling.mulI (Fin n → ℂ), t),
      ‖Scaling.scaleToI z.2 z.1 - Scaling.mulI (Fin n → ℂ)‖ < ε := by
    intro t _
    have hc := ((Scaling.contDiffAt_scaleToI (t := t) (n := (0 : WithTop ℕ∞)) hu
      (by rw [Scaling.deviation_mulI, smul_zero, add_zero]; exact isUnit_one)).continuousAt.comp
      (f := fun z : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) × ℝ => (z.2, z.1))
      (x := (Scaling.mulI (Fin n → ℂ), t)) continuous_swap.continuousAt).sub
      (continuousAt_const (y := Scaling.mulI (Fin n → ℂ)))
    refine hc.norm.eventually_lt_const ?_
    show ‖Scaling.scaleToI t (Scaling.mulI (Fin n → ℂ)) - Scaling.mulI (Fin n → ℂ)‖ < ε
    rw [Scaling.scaleToI_mulI, sub_self, norm_zero]
    exact hε
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun A t => ‖Scaling.scaleToI t A - Scaling.mulI (Fin n → ℂ)‖ < ε) hev)
  exact ⟨δ, hδ, fun A hA => h (by rwa [mem_ball, dist_eq_norm])⟩

end Tuples

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The circles of both families of the two pieces are disjoint. -/
theorem disjoint_circles_pieces (i : Fin 2) (k : Fin L.genus) (l : Fin H.genus) :
    Disjoint (range (leftLower L H i k)) (range ((cappedBased L H i).lower l)) ∧
      Disjoint (range (leftUpper L H k)) (range ((cappedBased L H i).upper l)) := by
  have hne : Fin.castAdd H.genus k ≠ Fin.natAdd L.genus l := fun h => by
    simp [Fin.ext_iff] at h; omega
  have h₁ := (isCurveFamily_append L H i).1.disjoint hne
  have h₂ := (isCurveFamily_append L H i).2.disjoint hne
  simp only [Function.onFun, Function.comp_apply, Fin.append_left, Fin.append_right] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The glued tori on the pairs of which one tuple avoids the circles of the other piece. -/
theorem appendTuple_mem_gluedTori (i : Fin 2)
    {t : SymmetricProductSpace (gluedBased L H).Surface L.genus}
    {q : SymmetricProductSpace (gluedBased L H).Surface H.genus}
    (h : (∀ r ∈ points t, r ∉ ⋃ l, range ((cappedBased L H i).lower l) ∪
        range ((cappedBased L H i).upper l)) ∨
      ∀ r ∈ points q, r ∉ ⋃ k, range (leftLower L H i k) ∪ range (leftUpper L H k)) :
    (Stab.appendTuple (t, q) ∈ torus (range ∘ (gluedBased L H).lower) ↔
        t ∈ torus (range ∘ leftLower L H i) ∧ q ∈ torus (range ∘ (cappedBased L H i).lower)) ∧
      (Stab.appendTuple (t, q) ∈ torus (range ∘ (gluedBased L H).upper) ↔
        t ∈ torus (range ∘ leftUpper L H) ∧ q ∈ torus (range ∘ (cappedBased L H i).upper)) := by
  have he : ∀ {m n : ℕ} (a : Fin m → Circle → GluedSurface L H)
      (b : Fin n → Circle → GluedSurface L H),
      range ∘ Fin.append a b = Fin.append (range ∘ a) (range ∘ b) := fun a b =>
    funext (Fin.addCases (fun k => by simp) fun k => by simp)
  obtain ⟨h₁, h₂⟩ := torus_gluedBased L H i
  constructor
  · rw [h₁, he]
    exact appendTuple_mem_torus_append_iff (fun k l => (disjoint_circles_pieces i k l).1)
      (h.imp (fun h r hr l hl => h r hr (mem_iUnion_of_mem l (.inl hl)))
        fun h r hr k hk => h r hr (mem_iUnion_of_mem k (.inl hk)))
  · rw [h₂, he]
    exact appendTuple_mem_torus_append_iff (fun k l => (disjoint_circles_pieces i k l).2)
      (h.imp (fun h r hr l hl => h r hr (mem_iUnion_of_mem l (.inr hl)))
        fun h r hr k hk => h r hr (mem_iUnion_of_mem k (.inr hk)))

/-- The points of a left generator are in the left part and off the right circles. -/
theorem points_leftGenerator (i : Fin 2) (a : (leftBased L H i).Generator) :
    ∀ r ∈ points a.1, r ∈ leftPart L H ∧
      r ∉ ⋃ l, range ((cappedBased L H i).lower l) ∪ range ((cappedBased L H i).upper l) := by
  intro r hr
  obtain ⟨p, hp, hpa⟩ := a.2.1
  obtain ⟨p', hp', hpa'⟩ := a.2.2
  obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 (hpa ▸ hr)
  obtain ⟨k', hk'⟩ := SymmetricProductSpace.mem_points_mk.1 (hpa' ▸ hr)
  refine ⟨(cores_subset_parts L H).1 ((upper_subset_cores L H i).2 k' (hk' ▸ hp' k')),
    fun h => ?_⟩
  obtain ⟨l, hl | hl⟩ := mem_iUnion.1 h
  · exact disjoint_left.1 (disjoint_circles_pieces i k l).1 (hk ▸ hp k) hl
  · exact disjoint_left.1 (disjoint_circles_pieces i k' l).2 (hk' ▸ hp' k') hl

/-- The points of a right generator are in the right part and off the left circles. -/
theorem points_rightGenerator (i : Fin 2) (b : (cappedBased L H i).Generator) :
    ∀ r ∈ points b.1, r ∈ rightPart L H ∧
      r ∉ ⋃ k, range (leftLower L H i k) ∪ range (leftUpper L H k) := by
  intro r hr
  obtain ⟨p, hp, hpb⟩ := b.2.1
  obtain ⟨p', hp', hpb'⟩ := b.2.2
  obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpb ▸ hr)
  obtain ⟨l', hl'⟩ := SymmetricProductSpace.mem_points_mk.1 (hpb' ▸ hr)
  refine ⟨(cores_subset_parts L H).2 ((upper_subset_cores L H i).1 l' (hl' ▸ hp' l')),
    fun h => ?_⟩
  obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
  · exact disjoint_left.1 (disjoint_circles_pieces i k l).1 hk (hl ▸ hp l)
  · exact disjoint_left.1 (disjoint_circles_pieces i k l').2 hk (hl' ▸ hp' l')

/-- **Regular right discs with a constant left generator.** -/
theorem isRegularDisc_right_pair [Fact ((1 : ℝ≥0∞) ≤ 4)]
    {D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)}
    {J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hJ₁ : IsGoodRight L H D₁ J₁)
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)}
    {P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    {D : AnalyticData (gluedBased L H)} (hP : D.IsPath P)
    (hS : IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁ U P)
    {i : Fin 2} {x y : (gluedBased L H).Generator}
    {a : (leftBased L H i).Generator}
    {b b' : (cappedBased L H i).Generator} (ha : a.1 ∉ closure U)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hw : TR.IsRegularDisc 4 J₁ (TR.lowerTorus (cappedBased L H i))
      (TR.upperTorus (cappedBased L H i)) b.1 b'.1 w)
    (hwR : ∀ z, ∀ r ∈ points (w z), r ∈ rightPart L H)
    (hx : x.1 = Stab.appendTuple (a.1, b.1)) (hy : y.1 = Stab.appendTuple (a.1, b'.1))
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hu : ∀ z, u z = Stab.appendTuple (a.1, w z)) :
    TR.IsRegularDisc 4 P (TR.lowerTorus (gluedBased L H)) (TR.upperTorus (gluedBased L H))
      x.1 y.1 u := by
  have hOL : IsOpen (X := (gluedBased L H).Surface) (leftPart L H) := isOpen_leftPart L H
  have hOR : IsOpen (X := (gluedBased L H).Surface) (rightPart L H) := isOpen_rightPart L H
  have hd : Disjoint (α := Set (gluedBased L H).Surface) (leftPart L H) (rightPart L H) :=
    disjoint_leftPart_rightPart L H
  obtain ⟨χ, -, -, hχU, -, hprod⟩ := IsScaledSplit.exists_cutoff
    (S := (gluedBased L H).Surface) hOL hOR hd
    (cores_subset_parts L H).1 (cores_subset_parts L H).2 hJ₁.1 hS
  have h₀ : CurveFamily.IsCurveFamily (S := (gluedBased L H).Surface) (leftLower L H i) :=
    (leftBased L H i).isCurveFamily_lower
  have h₁ : CurveFamily.IsCurveFamily (S := (gluedBased L H).Surface) (leftUpper L H) :=
    (leftBased L H i).isCurveFamily_upper
  have h₀₁ : CurveFamily.Crosses (S := (gluedBased L H).Surface) (leftLower L H i)
      (leftUpper L H) := (leftBased L H i).crosses
  obtain ⟨ε, hε, key⟩ := exists_pos_isRegularDisc_product (p := (4 : ℝ≥0∞))
    (S := (gluedBased L H).Surface) (d := L.genus + H.genus) (Nat.add_comm H.genus L.genus)
    (by norm_num) ENNReal.ofNat_ne_top h₀ h₁ (leftBased L H i).contMDiff_lower
    (leftBased L H i).contMDiff_upper h₀₁ a.2.1 a.2.2
  -- the union, right tuple first
  let sw := Homeomorph.prodComm (SymmetricProductSpace (gluedBased L H).Surface H.genus)
    (SymmetricProductSpace (gluedBased L H).Surface L.genus)
  let Φ := sw.toOpenPartialHomeomorph.trans
    (Stab.blockChart (a := L.genus) (b := H.genus) hOL hOR hd)
  have hΦ : ∀ q, Φ q = Stab.appendTuple (q.2, q.1) := fun q => rfl
  have hΦd : ∀ q ∈ Φ.source, ∀ (α : Fin H.genus → ℂ) (τ : Fin L.genus → ℂ),
      mfderiv ((𝓘(ℝ, Fin H.genus → ℂ)).prod 𝓘(ℝ, Fin L.genus → ℂ))
          𝓘(ℝ, Fin (L.genus + H.genus) → ℂ) Φ q
          ((α, τ) : (Fin H.genus → ℂ) × (Fin L.genus → ℂ)) =
        appendDeriv (q.2, q.1) (τ, α) := fun q hq α τ => by
    have h₁ : HasMFDerivAt ((𝓘(ℝ, Fin H.genus → ℂ)).prod 𝓘(ℝ, Fin L.genus → ℂ))
        ((𝓘(ℝ, Fin L.genus → ℂ)).prod 𝓘(ℝ, Fin H.genus → ℂ))
        (fun z : SymmetricProductSpace (gluedBased L H).Surface H.genus ×
          SymmetricProductSpace (gluedBased L H).Surface L.genus => (z.2, z.1)) q _ :=
      (hasMFDerivAt_snd q).prodMk (hasMFDerivAt_fst q)
    have h₂ := (((Stab.contMDiffOn_blockChart_real hOL hOR hd).contMDiffAt
      ((Stab.blockChart (a := L.genus) (b := H.genus) hOL hOR hd).open_source.mem_nhds
        (show (q.2, q.1) ∈ _ from hq.2))).mdifferentiableAt (by simp)).hasMFDerivAt.comp q h₁
    exact congrArg (fun f => f ((α, τ) : (Fin H.genus → ℂ) × (Fin L.genus → ℂ))) h₂.mfderiv
  set F := ⋃ l, range ((cappedBased L H i).lower l) ∪ range ((cappedBased L H i).upper l)
  have hF : IsClosed F := isClosed_iUnion_of_finite fun l =>
    ((cappedBased L H i).isClosed_circles l).1.union ((cappedBased L H i).isClosed_circles l).2
  set O : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus ×
      SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
    {r | ∀ p ∈ points r, p ∈ rightPart L H} ×ˢ
      ({t | ∀ p ∈ points t, p ∈ leftPart L H ∩ Fᶜ} ∩ (closure U)ᶜ)
  have hO : IsOpen O := (SymmetricProductSpace.isOpen_setOf_forall_mem hOR).prod
    ((SymmetricProductSpace.isOpen_setOf_forall_mem (hOL.inter hF.isOpen_compl)).inter
      isClosed_closure.isOpen_compl)
  have haO : ∀ r, (∀ p ∈ points r, p ∈ rightPart L H) → (r, a.1) ∈ O := fun r hr =>
    ⟨hr, points_leftGenerator i a, ha⟩
  have hsrc : O ⊆ Φ.source := fun q hq => ⟨trivial, fun p hp => (hq.2.1 p hp).1, hq.1⟩
  have hT := fun q (hq : q ∈ O) => appendTuple_mem_gluedTori i (t := q.2) (q := q.1)
    (.inl fun p hp => (hq.2.1 p hp).2)
  rw [hx, hy]
  refine key J₁ _ _ b.1 b'.1 w ((hJ₁.2 i).1).1 hw Φ
    ((Stab.contMDiffOn_blockChart_real hOL hOR hd).comp
      (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn fun q hq => hq.2)
    ((contMDiff_snd.prodMk contMDiff_fst).comp_contMDiffOn
      ((Stab.contMDiffOn_blockChart_symm_real hOL hOR hd).mono fun t ht => ht.1))
    P (TR.lowerTorus (gluedBased L H)) (TR.upperTorus (gluedBased L H)) hP.1 O hO hsrc
    (haO _ fun p hp => (points_rightGenerator i b p hp).1)
    (haO _ fun p hp => (points_rightGenerator i b' p hp).1) (fun z => haO _ (hwR z))
    (fun q hq => (hT q hq).1.trans and_comm) (fun q hq => (hT q hq).2.trans and_comm)
    (fun s hs q hq => ⟨Scaling.mulI (Fin L.genus → ℂ), fun α τ => ?_, fun _ => by simpa using hε⟩)
    u hu
  refine ((congrArg (P s (Φ q)) (hΦd q (hsrc hq) α τ)).trans
    ((hprod s hs (q.2, q.1) ⟨fun p hp => (hq.2.1 p hp).1, hq.1⟩ τ α).trans ?_)).trans
    (hΦd q (hsrc hq) _ _).symm
  have hone : Scaling.scaleToI 1 (Scaling.modelMap (J₁ s q.1)) = Scaling.modelMap (J₁ s q.1) :=
    Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => (hJ₁.2 i).1.1.1 s hs q.1 v)
      ((D₁ i).toNearlySymmetricData.isUnit_scaling (hJ₁.2 i).1 hs q.1
        (right_mem_Icc.2 zero_le_one)).1
  rw [hχU q.2 fun h => hq.2.2 (subset_closure h), hone]
  rfl

/-- **Regular left discs with a constant right generator**, near the complex structure. -/
theorem exists_nhds_forall_isRegularDisc_left_pair (L : AnalyticBorderedDiagram W.reverse)
    (H : AnalyticBorderedDiagram W) [Fact ((1 : ℝ≥0∞) ≤ 4)] :
    ∃ N ∈ 𝓝 (complexStructurePath
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ (J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)), J₁ ∈ N →
      ∀ (D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)), IsGoodRight L H D₁ J₁ →
      ∀ (U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
        (D : AnalyticData (gluedBased L H)), D.IsPath P →
        IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁ U P →
      ∀ (i : Fin 2) (x y : (gluedBased L H).Generator) (a a' : (leftBased L H i).Generator)
        (b : (cappedBased L H i).Generator)
        (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus)),
        TR.IsRegularDisc 4
          (complexStructurePath (d := L.genus)
            (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (TR.lowerTorus (leftBased L H i)) (TR.upperTorus (leftBased L H i)) a.1 a'.1 v →
        (∀ z, ∀ r ∈ points (v z), r ∈ leftPart L H) →
        x.1 = Stab.appendTuple (a.1, b.1) → y.1 = Stab.appendTuple (a'.1, b.1) →
        ∀ (u : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)),
          (∀ z, u z = Stab.appendTuple (v z, b.1)) →
          TR.IsRegularDisc 4 P (TR.lowerTorus (gluedBased L H)) (TR.upperTorus (gluedBased L H))
            x.1 y.1 u := by
  have := fun i => (cappedBased L H i).finite_generator
  have hfam : ∀ i : Fin 2,
      CurveFamily.IsCurveFamily (S := (gluedBased L H).Surface) (cappedBased L H i).lower ∧
        CurveFamily.IsCurveFamily (S := (gluedBased L H).Surface) (cappedBased L H i).upper ∧
        CurveFamily.Crosses (S := (gluedBased L H).Surface) (cappedBased L H i).lower
          (cappedBased L H i).upper := fun i =>
    ⟨(cappedBased L H i).isCurveFamily_lower, (cappedBased L H i).isCurveFamily_upper,
      (cappedBased L H i).crosses⟩
  choose ε hε key using fun (i : Fin 2) (b : (cappedBased L H i).Generator) =>
    exists_pos_isRegularDisc_product (p := (4 : ℝ≥0∞)) (S := (gluedBased L H).Surface)
      (dA := L.genus) (d := L.genus + H.genus) rfl (by norm_num) ENNReal.ofNat_ne_top
      (hfam i).1 (hfam i).2.1 (cappedBased L H i).contMDiff_lower
      (cappedBased L H i).contMDiff_upper (hfam i).2.2 b.2.1 b.2.2
  choose δ hδ hscale using fun i b =>
    exists_pos_norm_scaleToI_sub_lt (n := H.genus) (hε i b)
  have hnear : ∀ᶠ J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus) in
      𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ (i : Fin 2) (b : (cappedBased L H i).Generator), ∀ s ∈ Icc (0 : ℝ) 1,
        ‖Scaling.modelMap (J s b.1) - Scaling.mulI (Fin H.genus → ℂ)‖ < δ i b :=
    eventually_all.2 fun i => eventually_all.2 fun b =>
      eventually_norm_modelMap_sub_lt 
        (show SymmetricProductSpace (gluedBased L H).Surface H.genus from b.1) (hδ i b)
  refine ⟨_, hnear, ?_⟩
  intro J₁ hN D₁ hJ₁ U P D hP hS i x y a a' b v hv hvL hx hy u hu
  have hOL : IsOpen (X := (gluedBased L H).Surface) (leftPart L H) := isOpen_leftPart L H
  have hOR : IsOpen (X := (gluedBased L H).Surface) (rightPart L H) := isOpen_rightPart L H
  have hd : Disjoint (α := Set (gluedBased L H).Surface) (leftPart L H) (rightPart L H) :=
    disjoint_leftPart_rightPart L H
  obtain ⟨χ, -, hχI, -, -, hprod⟩ := IsScaledSplit.exists_cutoff
    (S := (gluedBased L H).Surface) hOL hOR hd
    (cores_subset_parts L H).1 (cores_subset_parts L H).2 hJ₁.1 hS
  set F := ⋃ k, range (leftLower L H i k) ∪ range (leftUpper L H k)
  have hF : IsClosed F := isClosed_iUnion_of_finite fun k =>
    ((leftBased L H i).isClosed_circles k).1.union ((leftBased L H i).isClosed_circles k).2
  set O : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus ×
      SymmetricProductSpace (gluedBased L H).Surface H.genus) :=
    {t | ∀ p ∈ points t, p ∈ leftPart L H} ×ˢ {r | ∀ p ∈ points r, p ∈ rightPart L H ∩ Fᶜ}
  have hO : IsOpen O := (SymmetricProductSpace.isOpen_setOf_forall_mem hOL).prod
    (SymmetricProductSpace.isOpen_setOf_forall_mem (hOR.inter hF.isOpen_compl))
  have hbO : ∀ t, (∀ p ∈ points t, p ∈ leftPart L H) → (t, b.1) ∈ O := fun t ht =>
    ⟨ht, points_rightGenerator i b⟩
  have hsrc : O ⊆ (Stab.blockChart (a := L.genus) (b := H.genus) hOL hOR hd).source :=
    fun q hq => ⟨hq.1, fun p hp => (hq.2 p hp).1⟩
  have hT := fun q (hq : q ∈ O) => appendTuple_mem_gluedTori i (t := q.1) (q := q.2)
    (.inr fun p hp => (hq.2 p hp).2)
  rw [hx, hy]
  exact key i b
    (complexStructurePath (d := L.genus) (SymmetricProductSpace (gluedBased L H).Surface L.genus))
    _ _ a.1 a'.1 v ComplexStructurePath.isAlmostComplexPath_smul_I hv _
    (Stab.contMDiffOn_blockChart_real hOL hOR hd)
    (Stab.contMDiffOn_blockChart_symm_real hOL hOR hd) P _ _ hP.1 O hO hsrc
    (hbO _ fun p hp => (points_leftGenerator i a p hp).1)
    (hbO _ fun p hp => (points_leftGenerator i a' p hp).1) (fun z => hbO _ (hvL z))
    (fun q hq => (hT q hq).1) (fun q hq => (hT q hq).2)
    (fun s hs q hq => ⟨Scaling.scaleToI (χ q.1) (Scaling.modelMap (J₁ s q.2)),
      fun α τ => hprod s hs q (hsrc hq) α τ,
      fun h => hscale i b _ (h.symm ▸ hN i b s hs) _ (hχI q.1)⟩)
    u hu

end FloerTheory.BorderedUniqueness

end

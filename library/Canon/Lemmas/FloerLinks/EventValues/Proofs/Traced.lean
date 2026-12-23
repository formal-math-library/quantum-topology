/-
The slices of a traced cobordism are in general position where the family projects so.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Part
import Canon.Bridge.Proofs.Knot.Movie.Family
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal

/-!
# Slices of traced cobordisms

A smooth family of links that makes up the levels of a cobordism gives the slices of its slab with
one direction of each component, so where a link of the family has a regular projection the slab
is in general position.  The directions need not be those of the family.

## Main results

* `FloerLinks.EventValues.exists_isSliceAt_reverseComponents`: the slices.
* `FloerLinks.EventValues.isGenericOver_of_isProjectionOf`: general position.
* `FloerLinks.EventValues.not_isCriticalPoint_of_isPart`: no critical points.
-/

noncomputable section

open Set Function Filter FoamCat
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}

open Canon Canon.LinkCobordism in
/-- Each link of the family is, some components turned round, the slice at its time. -/
theorem exists_isSliceAt_reverseComponents (h : IsTracedBy X Y E Φ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ r, E.toSlab.IsSliceAt t ((Φ t).toPeriodOne.reverseComponents r) := by
  classical
  set T := E.toSlab
  set L := (Φ t).toPeriodOne
  let c : Fin X.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i τ s => (Φ τ).toPeriodOne.curve i s
  have hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i)) := fun i =>
    (h.1 i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hlev : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x, τ) ∈ T.carrier ↔ x ∈ (Φ τ).toPeriodOne.image :=
    fun τ hτ x => by
      rw [Knot.Link.image_toPeriodOne]
      exact ⟨fun hx => (h.2 τ hτ x).1 hx.1, fun hx => ⟨(h.2 τ hτ x).2 hx, hτ.1, hτ.2⟩⟩
  have hin : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, ((c i τ s, τ) : SpaceTime) ∈ T.carrier :=
    fun i τ hτ s => (hlev τ hτ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
  let u : Fin X.numComponents → ℝ → SpaceTime := fun i s =>
    (partialTime (uncurry (c i)) (t, s), 1)
  let v : Fin X.numComponents → ℝ → SpaceTime := fun i s => (deriv (L.curve i) s, 0)
  have hmem : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈ T.carrier ∧
      u i s ∈ tangentSpan T.carrier (L.curve i s, t) ∧
      v i s ∈ tangentSpan T.carrier (L.curve i s, t) ∧ LinearIndependent ℝ ![u i s, v i s] := by
    intro i s
    have hdiff := (hc i).differentiable (by simp)
    refine ⟨hin i t ht s, ?_, ?_, ?_⟩
    · have hd := hasDerivAt_along (f := uncurry (c i)) (τ := t) (hasDerivAt_const t s) (hdiff _)
      rw [zero_smul, add_zero] at hd
      exact mem_tangentSpan_of_hasDerivWithinAt (γ := fun τ => ((c i τ s, τ) : SpaceTime))
        (A := Icc 0 1) (hd.prodMk (hasDerivAt_id t)).hasDerivWithinAt
        (uniqueDiffOn_Icc one_pos t ht).accPt fun τ hτ => hin i τ hτ s
    · exact mem_tangentSpan_of_eventually (γ := fun s' => ((L.curve i s', t) : SpaceTime))
        ((((L.smooth i).differentiable (by simp) s).hasDerivAt).prodMk (hasDerivAt_const s t))
        (Eventually.of_forall (hin i t ht))
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
      have ha : a = 0 := by simpa [u, v] using h₂
      subst ha
      exact ⟨rfl, by simpa [v, L.deriv_ne_zero i s] using h₁⟩
  have hconst : ∀ i s, T.IsPositiveFrame (L.curve i s, t) (u i s) (v i s) ↔
      T.IsPositiveFrame (L.curve i 0, t) (u i 0) (v i 0) := fun i => by
    have hvc : Continuous (v i) :=
      ((L.smooth i).continuous_deriv (by simp)).prodMk continuous_const
    have huc : Continuous (u i) := ((contDiff_partialTime (hc i)).continuous.comp
      (continuous_const.prodMk continuous_id)).prodMk continuous_const
    have hγ : Continuous fun s => ((L.curve i s, t) : SpaceTime) :=
      (L.smooth i).continuous.prodMk continuous_const
    intro s
    rcases le_total 0 s with hs | hs
    · exact (T.isPositiveFrame_iff_of_path hs hγ.continuousOn huc.continuousOn hvc.continuousOn
        fun a _ => hmem i a).symm
    · exact T.isPositiveFrame_iff_of_path hs hγ.continuousOn huc.continuousOn hvc.continuousOn
        fun a _ => hmem i a
  let r : Fin L.numComponents → Bool := fun i =>
    decide (¬ T.IsPositiveFrame (L.curve i 0, t) (u i 0) (v i 0))
  refine ⟨r, Set.ext fun x => (hlev t ht x).trans ?_, fun i s => ?_⟩
  · simp only [Canon.Link.image, mem_iUnion]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, _, Canon.Link.curve_reverseParam r (i, s)⟩
    · rintro ⟨i, s, rfl⟩
      obtain ⟨p, hp⟩ := Canon.Link.reverseParam_surjective r (i, s)
      exact ⟨p.1, p.2, by rw [← Canon.Link.curve_reverseParam r p, hp]⟩
  · by_cases hpos : T.IsPositiveFrame (L.curve i 0, t) (u i 0) (v i 0)
    · have hr : (L.reverseComponents r).curve i = L.curve i :=
        funext fun s' => by simp [Canon.Link.reverseComponents, r, hpos]
      rw [hr]
      exact ⟨u i s, one_pos, (hconst i s).2 hpos⟩
    · have hr : (L.reverseComponents r).curve i = fun s' => L.curve i (-s') :=
        funext fun s' => by simp [Canon.Link.reverseComponents, r, hpos]
      rw [hr, deriv_comp_neg]
      obtain ⟨hp, hu, hv, hind⟩ := hmem i (-s)
      have hneg := (T.isPositiveFrame_or_swap hp hu hv hind).resolve_left
        fun hf => hpos ((hconst i (-s)).1 hf)
      obtain ⟨form, -, halt, -, hiff⟩ := T.exists_form
      refine ⟨u i (-s), one_pos, (hiff _ _ _).2 ?_⟩
      obtain ⟨-, hv', hu', hform⟩ := (hiff _ _ _).1 hneg
      have e : ((-deriv (L.curve i) (-s), 0) : SpaceTime) = -v i (-s) := by simp [v]
      rw [e]
      refine ⟨hp, hu', Submodule.neg_mem _ hv', ?_⟩
      have h3 := halt _ hp (u i (-s) + v i (-s))
      simp [halt _ hp (u i (-s)), halt _ hp (v i (-s))] at h3
      simp only [map_neg]
      exact hform.trans_le (le_neg_iff_add_nonpos_left.2 h3.le)

open Canon Canon.LinkCobordism in
/-- Where the link of the family has a regular projection the slab is in general position. -/
theorem isGenericOver_of_isProjectionOf (h : IsTracedBy X Y E Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {P : Diagram.PlaneDiagram X.numComponents} (hP : P.IsProjectionOf (Φ t)) :
    E.toSlab.IsGenericOver t univ := by
  obtain ⟨r, hr⟩ := exists_isSliceAt_reverseComponents h ht
  exact hr.isGenericOver_univ (hP.isGeneric_toPeriodOne.reverseComponents r)

open Canon Canon.LinkCobordism in
/-- In every stretch of which a traced cobordism is the part the slices are those of the family. -/
theorem exists_isSliceAt_of_isPart (h : IsTracedBy X Y E Φ) {L₀ L₁ : Canon.Link}
    {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ} (hab : a < b) (hT : E.toSlab.IsPart T a b) {τ : ℝ}
    (hτ : τ ∈ Icc a b) :
    ∃ r, T.IsSliceAt τ ((Φ ((τ - a) / (b - a))).toPeriodOne.reverseComponents r) := by
  have hs : (τ - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hτ.1) (sub_nonneg.2 hab.le),
      (div_le_one (sub_pos.2 hab)).2 (sub_le_sub hτ.2 le_rfl)⟩
  obtain ⟨r, hr⟩ := exists_isSliceAt_reverseComponents h hs
  refine ⟨r, ?_⟩
  have := (hT.isSliceAt_iff hab hs).1 hr
  rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel] at this

open Canon Canon.LinkCobordism in
/-- A traced cobordism has no critical point during a stretch of which it is the part. -/
theorem not_isCriticalPoint_of_isPart (h : IsTracedBy X Y E Φ) {L₀ L₁ : Canon.Link}
    {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ} (hab : a < b) (hT : E.toSlab.IsPart T a b)
    {p : SpaceTime} (hp : p ∈ T.carrier) (hpt : p.2 ∈ Icc a b) : ¬ T.IsCriticalPoint p := by
  obtain ⟨r, hr⟩ := exists_isSliceAt_of_isPart h hab hT hpt
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hr.1.subset (show (p.1, p.2) ∈ T.carrier from hp))
  obtain ⟨w, hw, hpos⟩ := hr.2 i s
  rw [hs] at hpos
  exact fun hc => hw.ne' (hc.2 w (mem_tangentSpan_of_isPositiveFrame T hpos).1)

open Canon Canon.LinkCobordism in
/-- During such a stretch the picture is in general position at the times at which the family
projects regularly. -/
theorem isGenericOver_of_isPart (h : IsTracedBy X Y E Φ) {L₀ L₁ : Canon.Link}
    {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ} (hab : a < b) (hT : E.toSlab.IsPart T a b) {τ : ℝ}
    (hτ : τ ∈ Icc a b)
    (hP : ∃ P : Diagram.PlaneDiagram X.numComponents,
      P.IsProjectionOf (Φ ((τ - a) / (b - a)))) : T.IsGenericOver τ univ := by
  obtain ⟨P, hP⟩ := hP
  obtain ⟨r, hr⟩ := exists_isSliceAt_of_isPart h hab hT hτ
  exact hr.isGenericOver_univ (hP.isGeneric_toPeriodOne.reverseComponents r)

end FloerLinks.EventValues

end

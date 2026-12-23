/-
Isomorphisms of marked bundles over cobordisms with given slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedCobordism

/-!
# Marked bundles over cobordisms with given slices

Two bundles with the same marking over a cobordism are isomorphic, and the isomorphism fits to their
lifts to the unit quaternions.  On the incoming end it is a given one of the slices.  On the
outgoing end it does not depend on the time and differs from a given one by a continuous function
with values in the unit quaternions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.cylinder`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.slice`: inverse conjugations, and those
  of cylinders and their slices.
* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked.exists_isConjugation_ends`: the isomorphism.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'}

/-- Bundles which agree are isomorphic. -/
theorem isConjugation_of_agreesAlong (h : F.AgreesAlong F'.toMetricBundle j) {V : Set X} :
    F.IsConjugation F' j V fun _ => 1 :=
  ⟨fun _ => norm_one, _, h.isCovered, fun _ _ _ => rfl, fun _ _ q => by simp⟩

namespace IsConjugation

/-- Inverse conjugations. -/
theorem symm {V : Set X} {g : X → ℍ[ℝ]} (h : F.IsConjugation F' j V g) :
    F'.IsConjugation F j.symm (j.symm ⁻¹' V) fun y => (g (j.symm y))⁻¹ := by
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  refine ⟨fun y => by simp [h.norm_eq_one], _, hU.symm, fun y p q => ?_, fun y hy q => ?_⟩
  · rw [LinearIsometryEquiv.symm_apply_eq, hmul]
    simp
  · rw [LinearIsometryEquiv.symm_apply_eq, hUg _ ⟨j.map_target hy.1, hy.2⟩]
    simp [mul_assoc, h.ne_zero]

/-- Conjugations of cylinders. -/
theorem cylinder {V : Set X} {g : X → ℍ[ℝ]} (h : F.IsConjugation F' j V g) :
    F.cylinder.IsConjugation F'.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) (Prod.snd ⁻¹' V)
      fun p => g p.2 := by
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  exact ⟨fun p => h.norm_eq_one _, _, hU.prod contDiffOn_id contDiffOn_id, fun p => hmul _,
    fun p hp => hUg _ ⟨hp.1.2, hp.2⟩⟩

/-- A conjugation of cylinders at one time. -/
theorem slice {i : OpenPartialHomeomorph (ℝ × X) (ℝ × X')} {V : Set (ℝ × X)} {g : ℝ × X → ℍ[ℝ]}
    (h : F.cylinder.IsConjugation F'.cylinder i V g)
    (hi : ∀ p ∈ i.source, p.2 ∈ j.source ∧ i p = (p.1, j p.2)) {t : ℝ}
    (ht : ∀ x ∈ j.source, (t, x) ∈ i.source) :
    F.IsConjugation F' j ((t, ·) ⁻¹' V) fun x => g (t, x) := by
  obtain ⟨U, hU, hmul, hUg⟩ := h.exists_isCovered
  exact ⟨fun x => h.norm_eq_one _, fun x => U (t, x), .of_cylinder (hU.comp_time hi
    (θ := fun _ => t) contMDiff_const fun p hp => ⟨ht _ hp.2, rfl⟩), fun x => hmul _,
      fun x hx => hUg _ ⟨ht x hx.1, hx.2⟩⟩

end IsConjugation

end QuaternionBundle

variable [I.Boundaryless] [T2Space X] {T : MetricFrame I X 4} [I'.Boundaryless]
  {T' : MetricFrame I' X' 4} {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [FiniteDimensional ℝ E₃] [MeasurableSpace E₃] [BorelSpace E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {J : ModelWithCorners ℝ E₃ H₃} [J.Boundaryless] {N N' : SliceDatum J}

/-- **Marked bundles over cobordisms with given slices are isomorphic.** The time is `τ`, and the
ends are `e` and `e'`. The isomorphisms `g` and `g'` of the slices fit to the lifts. -/
theorem QuaternionBundle.IsMarked.exists_isConjugation_ends (hd : IsLocallyDouble I X)
    (hX : IsSharp I X) {w : Set X} (hw : IsMarking I w) {F : QuaternionBundle T}
    (hF : F.IsMarked w (fun _ : Unit => (singularSet I X ∪ w)ᶜ) fun _ _ => 1)
    {F' : QuaternionBundle T'} {w' : Set X'} {κ : Type*} {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]}
    (hF' : F'.IsMarked w' O p) {j : OpenPartialHomeomorph X X'} (hjs : j.source = univ)
    (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hjw : ∀ x, j x ∈ w' ↔ x ∈ w) {τ : X → ℝ} (hτ : IsSmoothFunction I τ)
    (hτc : ∀ a b, IsCompact (τ ⁻¹' Icc a b))
    (hτS : ∀ x, ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 1 < τ y) ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X)
    {e : F.EndAt N (-1)} {e' : F.EndAt N' 1} (he : e.map.target = {x | τ x < 0})
    (he' : e'.map.target = {x | 1 < τ x}) (heτ : ∀ t y, t < 0 → τ (e.map (t, y)) = t)
    (heτ' : ∀ t y, 0 < t → τ (e'.map (t, y)) = 1 + t) {B : QuaternionBundle N.frame}
    {B' : QuaternionBundle N'.frame}
    (hB : B.cylinder.AgreesAlong F'.toMetricBundle (e.map.trans j))
    (hB' : B'.cylinder.AgreesAlong F'.toMetricBundle (e'.map.trans j)) {v : Set N.Slice}
    {v' : Set N'.Slice} (hv : ∀ t y, t < 0 → (e.map (t, y) ∈ w ↔ y ∈ v))
    (hv' : ∀ t y, 0 < t → (e'.map (t, y) ∈ w ↔ y ∈ v')) {Q : κ → Set N.Slice}
    {r : κ → N.Slice → ℍ[ℝ]} (hQ : ∀ k t y, t < 0 → (j (e.map (t, y)) ∈ O k ↔ y ∈ Q k))
    (hr : ∀ k t, t < 0 → ∀ y ∈ Q k, p k (j (e.map (t, y))) = r k y) {Q' : κ → Set N'.Slice}
    {r' : κ → N'.Slice → ℍ[ℝ]} (hQ' : ∀ k t y, 0 < t → (j (e'.map (t, y)) ∈ O k ↔ y ∈ Q' k))
    (hr' : ∀ k t, 0 < t → ∀ y ∈ Q' k, p k (j (e'.map (t, y))) = r' k y) {g : N.Slice → ℍ[ℝ]}
    (hg : N.bundle.IsConjugation B (.refl _) (singularSet J N.Slice ∪ v)ᶜ g)
    (hgr : ∀ k, ContinuousOn (fun y => (r k y)⁻¹ * g y) (Q k)) {g' : N'.Slice → ℍ[ℝ]}
    (hg' : N'.bundle.IsConjugation B' (.refl _) (singularSet J N'.Slice ∪ v')ᶜ g')
    (hgr' : ∀ k, ContinuousOn (fun y => (r' k y)⁻¹ * g' y) (Q' k)) :
    ∃ f : X → ℍ[ℝ], F.IsConjugation F' j (singularSet I X ∪ w)ᶜ f ∧
      (∀ k, ContinuousOn (fun x => (p k (j x))⁻¹ * f x) (j ⁻¹' O k)) ∧
      (∃ a, ∀ t y, t < a → f (e.map (t, y)) = g y) ∧
      ∃ u : N'.Slice → ℍ[ℝ],
        N'.bundle.IsConjugation N'.bundle (.refl _) (singularSet J N'.Slice ∪ v')ᶜ u ∧
        ContinuousOn u (singularSet J N'.Slice ∪ v')ᶜ ∧
          ∃ b, ∀ t y, b < t → f (e'.map (t, y)) = g' y * u y := by
  have hjx (x : X) : x ∈ j.source := hjs ▸ mem_univ x
  have hjc : Continuous j := continuousOn_univ.1 (hjs ▸ j.continuousOn)
  have hes {t : ℝ} {y : N.Slice} : (t, y) ∈ e.map.source ↔ t < 0 := by
    rw [e.mem_source_map, neg_one_mul, neg_pos]
  have hes' {t : ℝ} {y : N'.Slice} : (t, y) ∈ e'.map.source ↔ 0 < t := by
    rw [e'.mem_source_map, one_mul]
  have hN : N.bundle.cylinder.AgreesAlong F.toMetricBundle e.map :=
    ⟨e.isIdentification.toIsIdentification.isPositive, e.isIdentification.isCovered⟩
  have hN' : N'.bundle.cylinder.AgreesAlong F.toMetricBundle e'.map :=
    ⟨e'.isIdentification.toIsIdentification.isPositive, e'.isIdentification.isCovered⟩
  have hV {t : ℝ} {y : N.Slice} (ht : t < 0) :
      e.map (t, y) ∈ (singularSet I X ∪ w)ᶜ ↔ y ∈ (singularSet J N.Slice ∪ v)ᶜ := by
    obtain ⟨i, hi, -⟩ := hN.isPositive _ (hes.2 ht)
    rw [mem_compl_iff, mem_compl_iff, mem_union, mem_union, hv t y ht, hi.mem_singularSet_iff,
      singularSet_prod, mem_prod, and_iff_right (mem_univ _)]
  have hV' {t : ℝ} {y : N'.Slice} (ht : 0 < t) :
      e'.map (t, y) ∈ (singularSet I X ∪ w)ᶜ ↔ y ∈ (singularSet J N'.Slice ∪ v')ᶜ := by
    obtain ⟨i, hi, -⟩ := hN'.isPositive _ (hes'.2 ht)
    rw [mem_compl_iff, mem_compl_iff, mem_union, mem_union, hv' t y ht, hi.mem_singularSet_iff,
      singularSet_prod, mem_prod, and_iff_right (mem_univ _)]
  -- the isomorphism before the cobordism
  have h1 : F.IsConjugation F' (j.restrOpen e.map.target e.map.open_target)
      (singularSet I X ∪ w)ᶜ fun x => g (e.map.symm x).2 := by
    have h2 := ((QuaternionBundle.isConjugation_of_agreesAlong (F := F) (F' := N.bundle.cylinder)
      hN.symm (V := (singularSet I X ∪ w)ᶜ)).trans hg.cylinder fun x hx => ?_).trans_agreesAlong hB
    · simp only [mul_one] at h2
      refine h2.of_eqOn (fun x hx => ?_) fun x hx => ?_
      · exact ⟨⟨hx.2, mem_univ _, mem_univ _⟩, e.map.map_target hx.2, hjx _⟩
      · exact congrArg j (e.map.right_inv hx.2).symm
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ : ∃ q ∈ e.map.source, e.map q = x :=
        ⟨_, e.map.map_target hx.1, e.map.right_inv hx.1⟩
      rw [mem_preimage, e.map.left_inv ht]
      exact (hV (hes.1 ht)).1 hx.2
  have h2 (k : κ) : ContinuousOn (fun x => (p k (j x))⁻¹ * g (e.map.symm x).2)
      (e.map.target ∩ j ⁻¹' O k) := by
    have h3 {x : X} (hx : x ∈ e.map.target ∩ j ⁻¹' O k) :
        (e.map.symm x).2 ∈ Q k ∧ p k (j x) = r k (e.map.symm x).2 := by
      obtain ⟨⟨t, y⟩, ht, rfl⟩ : ∃ q ∈ e.map.source, e.map q = x :=
        ⟨_, e.map.map_target hx.1, e.map.right_inv hx.1⟩
      rw [e.map.left_inv ht]
      have h4 := (hQ k t y (hes.1 ht)).1 hx.2
      exact ⟨h4, hr k t (hes.1 ht) y h4⟩
    refine ((hgr k).comp (continuous_snd.comp_continuousOn (e.map.continuousOn_symm.mono
      inter_subset_left)) fun x hx => (h3 hx).1).congr fun x hx => ?_
    rw [(h3 hx).2]
    rfl
  have h3 : e'.map.source = Ioi 0 ×ˢ univ := Set.ext fun q => by
    rw [hes', mem_prod, mem_Ioi, and_iff_left (mem_univ _)]
  -- the isomorphism
  obtain ⟨f, hf, hfc, ⟨a, ha⟩, b, h, hb⟩ := hF.exists_isConjugation_cobordism hd hX hw hF' hjs hj
    hjw hτ hτc hτS (fun x hx => he.superset hx) h1 h2 h3 he' heτ' hN' hB'
      (fun s t y hs ht h => (hv' t y ht).2 ((hv' s y hs).1 h)) fun k s t y hs ht h => by
        have h4 := (hQ' k s y hs).1 h
        exact ⟨(hQ' k t y ht).2 h4, (hr' k t ht y h4).trans (hr' k s hs y h4).symm⟩
  -- a late slice
  set c : ℝ := max b 0 + 1
  have hc : 0 < c := by positivity
  have hch : (fun y => f (e'.map (c, y))) = h :=
    funext fun y => hb _ y ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have h4 : N'.bundle.IsConjugation B' (.refl _) (singularSet J N'.Slice ∪ v')ᶜ h := by
    have h5 := ((QuaternionBundle.isConjugation_of_agreesAlong (F := N'.bundle.cylinder) (F' := F)
      hN' (V := e'.map ⁻¹' (singularSet I X ∪ w)ᶜ)).trans hf fun q hq => hq.2).trans_agreesAlong
        hB'.symm
    simp only [mul_one] at h5
    have h6 := h5.slice (j := .refl _) (t := c) (fun q hq => ⟨mem_univ _, ?_⟩) fun y _ => ?_
    · rw [hch] at h6
      exact (Set.ext fun y => hV' hc : (c, ·) ⁻¹' (e'.map ⁻¹' (singularSet I X ∪ w)ᶜ) = _) ▸ h6
    · exact (e'.map.trans j).left_inv ⟨hq.1.1, hq.1.2⟩
    · exact ⟨⟨hes'.2 hc, hjx _⟩, (e'.map.trans j).map_source ⟨hes'.2 hc, hjx _⟩⟩
  refine ⟨f, hf, hfc, ⟨min a 0, fun t y ht => ?_⟩, fun y => (g' y)⁻¹ * h y, ?_, fun y hy => ?_,
    max b 0, fun t y ht => ?_⟩
  · obtain ⟨h5, h6⟩ := lt_min_iff.1 ht
    rw [ha _ ((heτ t y h6).trans_lt h5), e.map.left_inv (hes.2 h6)]
  · exact (h4.trans hg'.symm fun y hy => hy.2).of_eqOn (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
      fun _ _ => rfl
  · -- it is continuous
    have h5 : Continuous fun y => e'.map (c, y) := continuousOn_univ.1
      (e'.map.continuousOn.comp (by fun_prop) fun y _ => hes'.2 hc)
    obtain ⟨k, hk⟩ : ∃ k, y ∈ Q' k := by
      obtain ⟨i, hi⟩ := hj (e'.map (c, y))
      have h6 : j (e'.map (c, y)) ∈ ⋃ k, O k := by
        rw [hF'.isUnitLift.iUnion_eq, mem_compl_iff, mem_union, hi.mem_singularSet_iff, hjw]
        exact (hV' hc).2 hy
      exact (mem_iUnion.1 h6).imp fun k => (hQ' k c y hc).1
    have h6 : Q' k = (fun y => j (e'.map (c, y))) ⁻¹' O k := Set.ext fun y => (hQ' k c y hc).symm
    have h7 : IsOpen (Q' k) := h6 ▸ (hF'.isUnitLift.isOpen k).preimage (hjc.comp h5)
    have h8 : ContinuousOn (fun y => (r' k y)⁻¹ * h y) (Q' k) :=
      ((hfc k).comp h5.continuousOn fun y hy => (hQ' k c y hc).2 hy).congr fun y hy => by
        rw [← hr' k c hc y hy, ← hch]
        rfl
    have h0 {y : N'.Slice} (hy : y ∈ Q' k) : r' k y ≠ 0 := by
      rw [← hr' k c hc y hy]
      exact norm_ne_zero_iff.1 (by simp [(hF'.isUnitLift.isUnitFrame k).1])
    refine (((((hgr' k).continuousAt (h7.mem_nhds hk)).inv₀ (mul_ne_zero (inv_ne_zero (h0 hk))
      (hg'.ne_zero y))).mul (h8.continuousAt (h7.mem_nhds hk))).congr ?_).continuousWithinAt
    filter_upwards [h7.mem_nhds hk] with z hz
    simp [h0 hz, mul_assoc]
  · rw [hb t y ((le_max_left _ _).trans ht.le), mul_inv_cancel_left₀ (hg'.ne_zero y)]

end FurtherProofs.Orbifold

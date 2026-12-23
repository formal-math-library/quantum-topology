/-
Marked bundles over composites of foams as bundles whose ends are joined.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.CompositeTimes
import Canon.Lemmas.FurtherProofs.FoamMaps.PartModels
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds

/-!
# Bundles over composites of foams

A marked bundle over a composite of two foams may consist of marked bundles over these.  Then it
belongs to a bundle over an orbifold which consists of the two others, whose ends are joined.

## Main results

* `FurtherProofs.FoamMaps.Composite.IsJoined.exists_model`: the bundle over the composite.
* `FurtherProofs.FoamMaps.Composite.isJoin`: its parts are joined.
* `FurtherProofs.FoamMaps.Composite.neck_left`, `FurtherProofs.FoamMaps.Composite.neck_right`:
  the joined ends.
* `FurtherProofs.FoamMaps.Composite.endAt_left`, `FurtherProofs.FoamMaps.Composite.endAt_right`:
  the other ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.FoamMaps

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {F'' : MetricBundle T'' V}

/-- Bundles agree where both agree with a third one. -/
private theorem agreesAlong_of_agreesAlong {a : OpenPartialHomeomorph X'' X'}
    {b : OpenPartialHomeomorph X'' X} (ha : F''.AgreesAlong F' a) (hb : F''.AgreesAlong F b)
    {i : OpenPartialHomeomorph X' X}
    (hi : ∀ x ∈ i.source, ∃ p ∈ a.source, a p = x ∧ p ∈ b.source ∧ b p = i x) :
    F'.AgreesAlong F i := by
  refine (ha.symm.trans hb).of_eqOn (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨p, hp, rfl, hp', -⟩ := hi x hx
    refine ⟨a.map_source hp, ?_⟩
    show a.symm (a p) ∈ b.source
    rwa [a.left_inv hp]
  · obtain ⟨p, hp, rfl, hp', h⟩ := hi x hx
    exact h.symm.trans (congrArg b (a.left_inv hp).symm)

/-- A part of a cylinder in other times. -/
private theorem exists_isCovered_time [I''.Boundaryless] {T : MetricFrame I X (n + 1)}
    {F : MetricBundle T V} {a i : OpenPartialHomeomorph (ℝ × X'') X}
    (ha : F''.cylinder.AgreesAlong F a) {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hc : Convex ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) (hd : ∀ t ∈ S, 0 < deriv f t)
    (hi : ∀ p : ℝ × X'', p.1 ∈ S → (f p.1, p.2) ∈ a.source ∧ a (f p.1, p.2) = i p) {p : ℝ × X''}
    (hp : p.1 ∈ S) : ∃ j : OpenPartialHomeomorph (ℝ × X'') X, p ∈ j.source ∧ j =ᶠ[𝓝 p] i ∧
      F''.cylinder.IsCovered F j fun _ => .refl ℝ V := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_agreesAlong_cylinder F'' hS hc hf hd
  refine ⟨φ.trans a, ⟨(h1 p).2 hp, ?_⟩, ?_, (h3.trans ha).isCovered⟩
  · show φ p ∈ a.source
    exact h2 p ▸ (hi p hp).1
  · filter_upwards [(hS.preimage continuous_fst).mem_nhds hp] with q hq
    exact (congrArg a (h2 q)).trans (hi q hq).2

end General

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃} {δ : ℝ}

local instance : BorelSpace M := ⟨rfl⟩

/-- The outer ends of a composite. -/
private def outer (Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃)
    (δ : ℝ) : Set (Bifold Z.atlas) :=
  {x | (x : ℝ × M).1 < -δ ∨ 1 + δ < (x : ℝ × M).1}

private theorem isOpen_outer : IsOpen (outer Z δ) :=
  (isOpen_lt (continuous_fst (X := ℝ) (Y := M)) continuous_const).union
    (isOpen_lt continuous_const continuous_fst)

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hd : ∀ i, Convex ℝ (d.atlas.domain i)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'} {γ : MarkedConnection d.atlas U'' w''}
  {c₁ : MarkedConnection X.atlas U₁ w₁} {c₂ : MarkedConnection Y.atlas U₂ w₂}
  {c : MarkedConnection Z.atlas U₃ w₃}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  {T'' : SliceTerm (markedSlice d.metric d.isOriented hd γ).quaternions}
  {hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2)}
  {hβ₂ : Y.left.IsAsymptotic c₂ β (Iic (-1))} {hγ₂ : Y.right.IsAsymptotic c₂ γ (Ici 2)}
  {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hY : ∀ i, Convex ℝ (Y.atlas.domain i)}
  {hZ : ∀ i, Convex ℝ (Z.atlas.domain i)} {h : Composite X Y Z} (hδ : 0 < δ)

section Ends

variable (m : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
include hδ

/-- The bundle on the first end. -/
private theorem exists_left : ∃ i : OpenPartialHomeomorph (ℝ × Bifold a.atlas) (Bifold X.atlas),
    (∀ p, p ∈ i.source ↔ p.1 < -δ) ∧ (∀ p, (i p : ℝ × M) = p) ∧
      (markedSlice a.metric a.isOriented ha α).quaternions.toMetricBundle.cylinder.AgreesAlong
        m.bundle.toMetricBundle i := by
  refine ⟨((X.left.isPiece isOpen_Iio).map).restrOpen {p | p.1 < -δ}
    (isOpen_lt continuous_fst continuous_const), fun p => ⟨And.right, fun hp =>
      ⟨⟨show p.1 < 0 by linarith, mem_univ _⟩, hp⟩⟩, fun p => rfl, m.agreesAlong_collar (.inl 0)
        fun p hp => ⟨?_, rfl⟩⟩
  have h1 : p.1 < -δ := hp.2
  show 0 + δ < -1 * p.1
  linarith

/-- The bundle on the second end. -/
private theorem exists_right : ∃ i : OpenPartialHomeomorph (ℝ × Bifold b.atlas) (Bifold X.atlas),
    (∀ p, p ∈ i.source ↔ 1 + δ < p.1) ∧ (∀ p, (i p : ℝ × M) = p) ∧
      (markedSlice b.metric b.isOriented hb β).quaternions.toMetricBundle.cylinder.AgreesAlong
        m.bundle.toMetricBundle i := by
  refine ⟨((X.right.isPiece isOpen_Ioi).map).restrOpen {p | 1 + δ < p.1}
    (isOpen_lt continuous_const continuous_fst), fun p => ⟨And.right, fun hp =>
      ⟨⟨show 1 < p.1 by linarith, mem_univ _⟩, hp⟩⟩, fun p => rfl, m.agreesAlong_collar (.inr 0)
        fun p hp => ⟨?_, rfl⟩⟩
  have h1 : 1 + δ < p.1 := hp.2
  show 1 + δ < 1 * p.1
  linarith

end Ends

variable (m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') δ)

private theorem target_subset_outer (e) : (m.ends.endAt e).map.target ⊆ outer Z δ := by
  rw [← (m.ends.endAt e).map.image_source_eq_target]
  rintro _ ⟨p, hp, rfl⟩
  have h1 := ((m.ends.endAt e).mem_source_map p).1 hp
  have h2 := congrArg Prod.fst (m.map_eq e p h1)
  rcases e with e | e
  · refine .inl (h2.trans_lt ?_)
    have h3 : 0 < -1 * p.1 := h1
    show p.1 + -1 * (0 + δ) < -δ
    linarith
  · refine .inr (lt_of_lt_of_eq ?_ h2.symm)
    have h3 : 0 < 1 * p.1 := h1
    show 1 + δ < p.1 + 1 * (1 + δ)
    linarith

section Parts

variable (hj : h.IsJoined c₁ β c₂ c) {O : Set (Bifold Z.atlas)} (hO : IsOpen O)
  (hO₁ : outer Z δ ⊆ O)
include hδ hj hO₁

/-- Models of the composite which are given ones on the first part. -/
private theorem exists_early
    (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    (hO₂ : ∀ x, h.isPart_early.map x ∈ O → h.isPart_early.map x ∈ outer Z δ) :
    ∃ m', h.isPart_early.IsRestriction m₁ m' ∧ m.AgreesOn m' hO := by
  have h0 {x : Bifold X.atlas} (hx : h.isPart_early.map x ∈ O) : (x : ℝ × M).1 < -δ ∧
      h.isPart_early.map x = (x : ℝ × M) := by
    have h4 : h.early (x : ℝ × M).1 < -δ := (hO₂ x hx).resolve_right fun h5 =>
      (h.early_le_one (x : ℝ × M).1).not_gt (lt_trans (by linarith) h5)
    have h5 := h.early_eq_of_neg (h4.trans (by linarith))
    exact ⟨h5 ▸ h4, Prod.ext h5 rfl⟩
  have h1 (i j) {x y : Coord 4} := hj.isMarkedPart_early.transition_eq i j (x := x) (y := y)
  refine h.isPart_early.exists_isRestriction h1 m₁ m hO
    (fun e => (target_subset_outer m e).trans hO₁) ?_ fun σ hσ x hx => ?_
  · obtain ⟨i, hi, hi', h2⟩ := exists_left hδ m₁
    obtain ⟨j, hj, hj', h3⟩ := exists_left hδ m
    refine (agreesAlong_of_agreesAlong h2 h3 fun x hx => ?_).isCovered
    obtain ⟨h4, h5⟩ := h0 hx.2
    exact ⟨x, (hi _).2 h4, hi' _, (hj _).2 h4, (hj' _).trans h5.symm⟩
  · obtain ⟨h4, h5⟩ := h0 hx
    have h6 : 0 + δ < -1 * (x : ℝ × M).1 := by linarith
    refine (congrArg (m.readSection σ) h5).trans ((m.readSection_collar (.inl 0) hσ h6).trans
      (Eq.trans ?_ (m₁.readSection_collar (.inl 0) (h.isPart_early.isZeroForm h1 hσ) h6).symm))
    exact congrArg (fun k => toSection (fun i y => σ (k i) (timeCons (x : ℝ × M).1 y)) _)
      (funext h.index_left)

/-- Models of the composite which are given ones on the second part. -/
private theorem exists_late
    (m₂ : (Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ)
    (hO₂ : ∀ x, h.isPart_late.map x ∈ O → h.isPart_late.map x ∈ outer Z δ) :
    ∃ m', h.isPart_late.IsRestriction m₂ m' ∧ m.AgreesOn m' hO := by
  have h0 {x : Bifold Y.atlas} (hx : h.isPart_late.map x ∈ O) : 1 + δ < (x : ℝ × M).1 ∧
      h.isPart_late.map x = (x : ℝ × M) := by
    have h4 : 1 + δ < h.late (x : ℝ × M).1 := (hO₂ x hx).resolve_left fun h5 =>
      (h.zero_le_late (x : ℝ × M).1).not_gt (h5.trans (by linarith))
    have h5 := h.late_eq_of_lt (lt_trans (by linarith) h4)
    exact ⟨h5 ▸ h4, Prod.ext h5 rfl⟩
  have h1 (i j) {x y : Coord 4} := hj.isMarkedPart_late.transition_eq i j (x := x) (y := y)
  refine h.isPart_late.exists_isRestriction h1 m₂ m hO
    (fun e => (target_subset_outer m e).trans hO₁) ?_ fun σ hσ x hx => ?_
  · obtain ⟨i, hi, hi', h2⟩ := exists_right hδ m₂
    obtain ⟨j, hj, hj', h3⟩ := exists_right hδ m
    refine (agreesAlong_of_agreesAlong h2 h3 fun x hx => ?_).isCovered
    obtain ⟨h4, h5⟩ := h0 hx.2
    exact ⟨x, (hi _).2 h4, hi' _, (hj _).2 h4, (hj' _).trans h5.symm⟩
  · obtain ⟨h4, h5⟩ := h0 hx
    have h6 : 1 + δ < 1 * (x : ℝ × M).1 := by linarith
    refine (congrArg (m.readSection σ) h5).trans ((m.readSection_collar (.inr 0) hσ h6).trans
      (Eq.trans ?_ (m₂.readSection_collar (.inr 0) (h.isPart_late.isZeroForm h1 hσ) h6).symm))
    exact congrArg (fun k => toSection (fun i y => σ (k i) (timeCons (x : ℝ × M).1 y)) _)
      (funext h.index_right)

end Parts

variable {m}
  {m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {m₂ : (Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') δ}

/-- Models of the composite which are products on the neck. -/
private theorem exists_middle (hδ : 0 < δ) (hδ' : δ ≤ 1) (hj : h.IsJoined c₁ β c₂ c)
    (h1 : h.isPart_early.IsRestriction m₁ m) (h2 : h.isPart_late.IsRestriction m₂ m) :
    ∃ m' : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') δ,
      h.isPart_early.IsRestriction m₁ m' ∧ h.isPart_late.IsRestriction m₂ m' ∧
      IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m' := by
  have he {t : ℝ} (ht : t ∈ Ioo (-1) 0) : 2 < 1 - t⁻¹ ∧ h.early (1 - t⁻¹) = h.middle t := by
    have h3 := (one_lt_inv₀ (neg_pos.2 ht.2)).2 (by linarith [ht.1])
    rw [inv_neg] at h3
    have h4 : 2 < 1 - t⁻¹ := by linarith
    rw [h.early_eq h4, sub_sub_cancel_left, inv_neg, inv_inv, neg_neg]
    exact ⟨h4, rfl⟩
  have hl {t : ℝ} (ht : t ∈ Ioo 0 1) : -t⁻¹ < -1 ∧ h.late (-t⁻¹) = h.middle t := by
    have h3 := neg_lt_neg ((one_lt_inv₀ ht.1).2 ht.2)
    rw [h.late_eq h3, inv_neg, inv_inv, neg_neg]
    exact ⟨h3, rfl⟩
  have h0 {q : ℝ × Bifold b.atlas} (hq : q.1 ∈ Ioo (-1) 1)
      (hO : h.isPiece_middle.map q ∈ h.isPart_early.map.target ∪ h.isPart_late.map.target) :
      q.1 ∈ Ioo (-1) 0 ∨ q.1 ∈ Ioo 0 1 := by
    rcases lt_trichotomy q.1 0 with h3 | h3 | h3
    · exact .inl ⟨hq.1, h3⟩
    · have h4 : (h.isPiece_middle.map q : ℝ × M).1 = h.middle 0 := congrArg h.middle h3
      rcases hO with ⟨x, -, hx⟩ | ⟨x, -, hx⟩
      · exact ((h.early_lt_middle _).ne ((congrArg Prod.fst hx).trans h4)).elim
      · exact ((h.middle_lt_late _).ne' ((congrArg Prod.fst hx).trans h4)).elim
    · exact .inr ⟨h3, hq.2⟩
  refine (IsPiece.exists_isProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle
    hj.isMarkedPullBack.1 m (h.isPart_early.map.open_target.union h.isPart_late.map.open_target)
      (fun e x hx => ?_) (.of_forall fun q hq => ⟨_, .rfl, ?_⟩) fun σ hσ q hq hqO => ?_).imp
        fun m' h3 => ⟨h1.of_agreesOn h3.2 fun x => .inl (h.isPart_early.map.map_source trivial),
          h2.of_agreesOn h3.2 fun x => .inr (h.isPart_late.map.map_source trivial), h3.1⟩
  · rcases target_subset_outer m e hx with hx | hx
    · exact .inl ⟨x, trivial, Prod.ext (h.early_eq_self (hx.trans (by linarith))) rfl⟩
    · exact .inr ⟨x, trivial, Prod.ext (h.late_eq_self (lt_trans (by linarith) hx)) rfl⟩
  · rcases h0 hq.1.1 hq.2 with h5 | h5
    · obtain ⟨i, hi, hi', h6⟩ := exists_right hδ m₁
      refine exists_isCovered_time (h6.trans h1.agreesAlong) isOpen_Ioo (convex_Ioo (-1) 0)
        (f := fun t => 1 - t⁻¹) (contDiffOn_const.sub (contDiffOn_id.inv fun t ht => ht.2.ne))
          (fun t ht => ?_) (fun p hp => ⟨⟨(hi _).2 ?_, trivial⟩, ?_⟩) h5
      · rw [((hasDerivAt_inv ht.2.ne).const_sub 1).deriv, neg_neg]
        exact inv_pos.2 (even_two.pow_pos ht.2.ne)
      · linarith [(he hp).1]
      · exact (congrArg h.isPart_early.map (hi' _)).trans (Prod.ext (he hp).2 rfl)
    · obtain ⟨i, hi, hi', h6⟩ := exists_left hδ m₂
      refine exists_isCovered_time (h6.trans h2.agreesAlong) isOpen_Ioo (convex_Ioo 0 1)
        (f := fun t => -t⁻¹) (contDiffOn_id.inv fun t ht => ht.1.ne').neg
          (fun t ht => ?_) (fun p hp => ⟨⟨(hi _).2 ?_, trivial⟩, ?_⟩) h5
      · rw [(hasDerivAt_inv ht.1.ne').fun_neg.deriv, neg_neg]
        exact inv_pos.2 (pow_pos ht.1 2)
      · linarith [(hl hp).1]
      · exact (congrArg h.isPart_late.map (hi' _)).trans (Prod.ext (hl hp).2 rfl)
  · rcases h0 hq hqO with h5 | h5
    · have h6 : 1 + δ < 1 * (1 - q.1⁻¹) := by linarith [(he h5).1]
      have h7 : h.isPiece_middle.map q = h.isPart_early.map ((1 - q.1⁻¹, q.2) : ℝ × M) :=
        Prod.ext (he h5).2.symm rfl
      refine (congrArg (m.readSection σ) h7).trans ((h1.readSection_map hσ _).trans ?_)
      exact (m₁.readSection_collar (.inr 0) (h.isPart_early.isZeroForm
        (fun i j => hj.isMarkedPart_early.transition_eq i j) hσ) (p := (1 - q.1⁻¹, q.2)) h6).trans
          (congrArg spinValue (hj.apply_early hσ _ h5 (Over.coord_mem _)).symm)
    · have h6 : 0 + δ < -1 * (-q.1⁻¹) := by linarith [(hl h5).1]
      have h7 : h.isPiece_middle.map q = h.isPart_late.map ((-q.1⁻¹, q.2) : ℝ × M) :=
        Prod.ext (hl h5).2.symm rfl
      refine (congrArg (m.readSection σ) h7).trans ((h2.readSection_map hσ _).trans ?_)
      exact (m₂.readSection_collar (.inl 0) (h.isPart_late.isZeroForm
        (fun i j => hj.isMarkedPart_late.transition_eq i j) hσ) (p := (-q.1⁻¹, q.2)) h6).trans
          (congrArg spinValue (hj.apply_late hσ _ h5 (Over.coord_mem _)).symm)

variable (m₁ m₂) in
/-- **The bundle over the composite** is given by bundles over the two parts and is a product on the
neck. -/
theorem Composite.IsJoined.exists_model (hj : h.IsJoined c₁ β c₂ c) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') δ,
      h.isPart_early.IsRestriction m₁ m ∧ h.isPart_late.IsRestriction m₂ m ∧
      IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m := by
  obtain ⟨m₃⟩ := (Z.bifoldEnds ha hd hα hγ).nonempty_model (ho := Z.isOriented) (hA := hZ)
    (S := Z.sliceTerm ha hd T T'') c.isConnection hδ
  obtain ⟨m₄, h1, -⟩ := exists_early hδ m₃ hj isOpen_outer subset_rfl m₁ fun _ => id
  obtain ⟨m₅, h2, h3⟩ := exists_late hδ m₄ hj (isOpen_outer.union h.isPart_early.map.open_target)
    subset_union_left m₂ fun x hx => hx.resolve_right fun ⟨y, _, hy⟩ =>
      ((h.early_lt_middle _).trans (h.middle_lt_late _)).ne (congrArg Prod.fst hy)
  exact exists_middle hδ hδ' hj
    (h1.of_agreesOn h3 fun x => .inr (h.isPart_early.map.map_source trivial)) h2

/-- **The first end** of the composite is that of its first part. -/
theorem Composite.endAt_left (hδ : 0 < δ) (k : Fin 1) {p : ℝ × Bifold a.atlas} (hp : p.1 < 0) :
    (m.ends.endAt (.inl k)).map p = h.isPart_early.map ((m₁.ends.endAt (.inl k)).map p) := by
  have h1 : 0 < -1 * p.1 := by linarith
  have h2 : p.1 + -1 * (0 + δ) < 0 := by linarith
  refine (m.map_eq (.inl k) p h1).trans (Eq.trans ?_
    (congrArg h.isPart_early.map (m₁.map_eq (.inl k) p h1)).symm)
  exact Prod.ext (h.early_eq_self h2).symm rfl

/-- **The second end** of the composite is that of its second part. -/
theorem Composite.endAt_right (hδ : 0 < δ) (k : Fin 1) {p : ℝ × Bifold d.atlas} (hp : 0 < p.1) :
    (m.ends.endAt (.inr k)).map p = h.isPart_late.map ((m₂.ends.endAt (.inr k)).map p) := by
  have h1 : 0 < 1 * p.1 := by linarith
  have h2 : 1 < p.1 + 1 * (1 + δ) := by linarith
  refine (m.map_eq (.inr k) p h1).trans (Eq.trans ?_
    (congrArg h.isPart_late.map (m₂.map_eq (.inr k) p h1)).symm)
  exact Prod.ext (h.late_eq_self h2).symm rfl

/-- **The first half of the neck** is an end of the first part. -/
theorem Composite.neck_left
    (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') 1) (k : Fin 1)
    {t : ℝ} (ht : 0 < t) (y : Bifold b.atlas) :
    h.isPart_early.map ((m₁.ends.endAt (.inr k)).map (t, y)) =
      h.isPiece_middle.map (-(1 + t)⁻¹, y) := by
  have h1 : (m₁.ends.endAt (.inr k)).map (t, y) = (t + 2, y) :=
    (m₁.map_eq (.inr k) (t, y) (show 0 < 1 * t by linarith)).trans
      (Prod.ext (show t + 1 * (1 + 1) = t + 2 by ring) rfl)
  refine (congrArg h.isPart_early.map h1).trans (Prod.ext
    ((h.early_eq (t := t + 2) (by linarith)).trans ?_) rfl)
  rw [show t + 2 - 1 = 1 + t by ring]
  rfl

/-- **The second half of the neck** is an end of the second part. -/
theorem Composite.neck_right
    (m₂ : (Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1)
    (k : Fin 1) {t : ℝ} (ht : 0 < t) (y : Bifold b.atlas) :
    h.isPart_late.map ((m₂.ends.endAt (.inl k)).map (-t, y)) =
      h.isPiece_middle.map ((1 + t)⁻¹, y) := by
  have h1 : (m₂.ends.endAt (.inl k)).map (-t, y) = (-(1 + t), y) :=
    (m₂.map_eq (.inl k) (-t, y) (show 0 < -1 * -t by linarith)).trans
      (Prod.ext (show -t + -1 * (0 + 1) = -(1 + t) by ring) rfl)
  refine (congrArg h.isPart_late.map h1).trans (Prod.ext
    ((h.late_eq (t := -(1 + t)) (by linarith)).trans ?_) rfl)
  rw [inv_neg, neg_neg]
  rfl

/-- **The bundle over the composite** consists of those over its two parts, whose ends are
joined. -/
theorem Composite.isJoin
    {m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1}
    {m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') 1}
    {m₂ : (Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY (Y.sliceTerm hb hd T' T'') 1}
    (h₁ : h.isPart_early.IsRestriction m₁ m)
    (h₂ : h.isPart_late.IsRestriction m₂ m)
    (h₃ : IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m)
    {W₁ : m₁.bundle.Ends
      (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
        fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
      (Sum.elim (fun _ => 1) fun _ => -1)}
    (hW₁ : W₁.IsReindexed m₁.ends (Equiv.sumComm _ _))
    {W₂ : m₂.bundle.Ends
      (Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
        fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
      (Sum.elim (fun _ => -1) fun _ => 1)}
    (hW₂ : W₂.IsReindexed m₂.ends (Equiv.refl _)) :
    IsJoin m.bundle W₁ W₂ h.isPart_early.map h.isPart_late.map fun _ => h.isPiece_middle.map where
  source_left := rfl
  source_right := rfl
  agreesAlong_left := h₁.agreesAlong
  agreesAlong_right := h₂.agreesAlong
  disjoint := by
    rw [disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    exact ((h.early_lt_middle _).trans (h.middle_lt_late _)).ne' (congrArg Prod.fst hy)
  mem_source_neck _ y := ⟨by simp, trivial⟩
  agreesAlong_neck _ := h₃.agreesAlong
  exists_neck_left k := ⟨0, fun t ht y => (Composite.neck_left m₁ k ht y).symm.trans (congrArg
    (fun e => h.isPart_early.map (e.map (t, y))) (eq_of_heq (hW₁.endAt_heq (.inl k))).symm)⟩
  exists_neck_right k := ⟨0, fun t ht y => (Composite.neck_right m₂ k ht y).symm.trans (congrArg
    (fun e => h.isPart_late.map (e.map (-t, y))) (eq_of_heq (hW₂.endAt_heq (.inl k))).symm)⟩
  injective_neck := by
    rintro ⟨k, y⟩ ⟨l, z⟩ hyz
    obtain rfl := Subsingleton.elim k l
    exact congrArg (Sigma.mk k) (congrArg Prod.snd hyz)
  compl_eq := by
    refine Subset.antisymm (fun x hx => mem_iUnion.2 ⟨0, (x : ℝ × M).2, Prod.ext ?_ rfl⟩) ?_
    · refine le_antisymm (not_lt.1 fun h1 => hx ?_) (not_lt.1 fun h1 => hx ?_)
      · obtain ⟨t, ht⟩ := h.range_early.symm.subset h1
        exact .inl ⟨(t, (x : ℝ × M).2), trivial, Prod.ext ht rfl⟩
      · obtain ⟨t, ht⟩ := h.range_late.symm.subset h1
        exact .inr ⟨(t, (x : ℝ × M).2), trivial, Prod.ext ht rfl⟩
    · rintro _ ⟨_, ⟨k, rfl⟩, y, rfl⟩ (⟨x, -, hx⟩ | ⟨x, -, hx⟩)
      · exact (h.early_lt_middle _).ne (congrArg Prod.fst hx)
      · exact (h.middle_lt_late _).ne' (congrArg Prod.fst hx)

end FurtherProofs.FoamMaps

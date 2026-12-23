/-
Isomorphisms of bundles over a cobordism which consists of two others.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.CompositeTimes

/-!
# Isomorphisms over a composite

Bundles over a composite of two cobordisms consist of bundles over these.  Isomorphisms of the
parts make up an isomorphism over the composite if they are the same on the slices of the neck.

* `FurtherProofs.FoamMaps.Composite.exists_isBundleIso`
-/

open scoped Manifold ContDiff
open Set Function InstantonWeb
open FurtherProofs.Orbifold.Official (timeEquiv timeEquiv_apply)

namespace FurtherProofs.FoamMaps.Composite

section Law

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} {B : BifoldAtlas n I W S} {P Q : BifoldBundle B}
  {τ : FrameZeroForm B} {i j l : B.Index} {x y z : Coord n}

/-- The law of an isomorphism of bundles at three points over one point. -/
private theorem law_trans (hx : B.IsRegularPoint i x) (hy : B.IsRegularPoint j y)
    (hz : B.IsRegularPoint l z) (hxy : B.chart i x = B.chart j y)
    (hyz : B.chart j y = B.chart l z)
    (h : Q.transition i j x y * τ i x = τ j y * P.transition i j x y)
    (h' : Q.transition j l y z * τ j y = τ l z * P.transition j l y z) :
    Q.transition i l x z * τ i x = τ l z * P.transition i l x z := by
  rw [← Q.transition_comp i j l x y z hx hy hz hxy hyz, mul_assoc, h, ← mul_assoc, h', mul_assoc,
    P.transition_comp i j l x y z hx hy hz hxy hyz]

/-- The law of an isomorphism of bundles in the other direction. -/
private theorem law_symm (hx : B.IsRegularPoint i x) (hy : B.IsRegularPoint j y)
    (hxy : B.chart i x = B.chart j y)
    (h : Q.transition i j x y * τ i x = τ j y * P.transition i j x y) :
    Q.transition j i y x * τ j y = τ i x * P.transition j i y x := by
  have h1 := congrArg (Q.transition j i y x * · * P.transition j i y x) h
  simp only [mul_assoc] at h1
  rw [P.transition_comp j i j y x y hy hx hy hxy.symm hxy, P.transition_self j y hy, mul_one,
    ← mul_assoc, Q.transition_comp i j i x y x hx hy hx hxy hxy.symm, Q.transition_self i x hx,
    one_mul] at h1
  exact h1.symm

/-- Over a set of points the law of an isomorphism of bundles need only be shown in the charts of a
part. -/
private theorem law_of_part {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
    [ChartedSpace H' W'] {S' : Set W'} {m : ℕ} {B' : BifoldAtlas m I' W' S'}
    {P' Q' : BifoldBundle B'} {τ' : FrameZeroForm B'} (hτ' : P'.IsBundleIso Q' τ')
    {O : Set W} {k : B'.Index → B.Index} {f : Coord m → Coord n} {c : W' → W}
    (hf : ∀ i x, B'.IsRegularPoint i x → B.IsRegularPoint (k i) (f x) ∧
      B.chart (k i) (f x) = c (B'.chart i x) ∧ τ (k i) (f x) = τ' i x) (hc : Injective c)
    (hPQ : ∀ i j x y, B'.IsRegularPoint i x → B'.IsRegularPoint j y → B'.chart i x = B'.chart j y →
      P.transition (k i) (k j) (f x) (f y) = P'.transition i j x y ∧
        Q.transition (k i) (k j) (f x) (f y) = Q'.transition i j x y)
    (hO : ∀ i x, B.IsRegularPoint i x → B.chart i x ∈ O → ∃ l y, B'.IsRegularPoint l y ∧
      B.chart i x = B.chart (k l) (f y) ∧
        Q.transition i (k l) x (f y) * τ i x = τ' l y * P.transition i (k l) x (f y))
    (hx : B.IsRegularPoint i x) (hy : B.IsRegularPoint j y) (hxy : B.chart i x = B.chart j y)
    (h : B.chart i x ∈ O) : Q.transition i j x y * τ i x = τ j y * P.transition i j x y := by
  obtain ⟨i', x', hx', e, hi⟩ := hO i x hx h
  obtain ⟨j', y', hy', e', hj⟩ := hO j y hy (hxy ▸ h)
  obtain ⟨h1, h2, h3⟩ := hf i' x' hx'
  obtain ⟨h4, h5, h6⟩ := hf j' y' hy'
  have e₁ := e.symm.trans (hxy.trans e')
  have e₂ : B'.chart i' x' = B'.chart j' y' := hc (h2.symm.trans (e₁.trans h5))
  obtain ⟨h7, h8⟩ := hPQ i' j' x' y' hx' hy' e₂
  rw [← h3] at hi
  rw [← h6] at hj
  refine law_trans hx h4 hy (e.trans e₁) e'.symm (law_trans hx h1 h4 e e₁ hi ?_)
    (law_symm hy h4 e' hj)
  rw [h3, h6, h7, h8]
  exact hτ'.2.2 i' j' x' y' hx' hy' e₂

end Law

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)
  {c₁ d₁ : MarkedConnection X.atlas U₁ w₁} {β δ : MarkedConnection A' U' w'}
  {c₂ d₂ : MarkedConnection Y.atlas U₂ w₂} {c d : MarkedConnection Z.atlas U₃ w₃}

/-- **Isomorphisms of the parts** which have the same slice on the neck may be joined. -/
theorem exists_isBundleIso (hc : h.IsJoined c₁ β c₂ c) (hd : h.IsJoined d₁ δ d₂ d)
    {τ₁ : FrameZeroForm X.atlas} {τ₂ : FrameZeroForm Y.atlas} {σ : FrameZeroForm A'}
    (h₁ : c₁.bundle.IsBundleIso d₁.bundle τ₁) (h₂ : c₂.bundle.IsBundleIso d₂.bundle τ₂)
    (hσ : β.bundle.IsBundleIso δ.bundle σ) {r : ℝ}
    (hr₁ : ∀ i, ∀ t > r, ∀ x ∈ A'.domain i, τ₁ (X.right.index i) (timeCons t x) = σ i x)
    (hr₂ : ∀ i, ∀ t < -r, ∀ x ∈ A'.domain i, τ₂ (Y.left.index i) (timeCons t x) = σ i x) :
    ∃ τ, c.bundle.IsBundleIso d.bundle τ ∧
      (∀ i, ∀ z ∈ X.atlas.domain i, τ (h.index (.inl i)) z = τ₁ i z) ∧
      ∀ i, ∀ z ∈ Y.atlas.domain i, τ (h.index (.inr (.inl i))) z = τ₂ i z := by
  let ν (i : A'.Index) (z : Coord 4) : End3 :=
    if z 0 < 0 then τ₁ (X.right.index i) (timeCons (1 - (z 0)⁻¹) (spacePart z)) else
      if 0 < z 0 then τ₂ (Y.left.index i) (timeCons (-(z 0)⁻¹) (spacePart z)) else σ i (spacePart z)
  let τ : FrameZeroForm Z.atlas := fun b => Sum.elim τ₁ (Sum.elim τ₂ ν) (h.index.symm b)
  have hτ₁ (i : X.atlas.Index) : τ (h.index (.inl i)) = τ₁ i := by simp [τ]
  have hτ₂ (i : Y.atlas.Index) : τ (h.index (.inr (.inl i))) = τ₂ i := by simp [τ]
  have hν (i : A'.Index) : τ (h.index (.inr (.inr i))) = ν i := by simp [τ]
  -- the points of the neck on the ends of the two parts
  have hX {i : A'.Index} {s : ℝ} {x : Coord 3} (hs : s ∈ Ioo (-1) 0) (hx : x ∈ A'.domain i) :
      timeCons (1 - s⁻¹) x ∈ X.atlas.domain (X.right.index i) :=
    h.isPart_early.domain_eq _ ▸ (h.chart_early i hs hx).1
  have hY {i : A'.Index} {s : ℝ} {x : Coord 3} (hs : s ∈ Ioo 0 1) (hx : x ∈ A'.domain i) :
      timeCons (-s⁻¹) x ∈ Y.atlas.domain (Y.left.index i) :=
    h.isPart_late.domain_eq _ ▸ (h.chart_late i hs hx).1
  refine ⟨τ, ⟨fun b => ?_, fun b => ?_, ?_⟩, fun i z _ => congrFun (hτ₁ i) z,
    fun i z _ => congrFun (hτ₂ i) z⟩
  · obtain ⟨i | i | i, rfl⟩ := h.index.surjective b
    · rw [hτ₁, h.isPart_early.domain_eq]
      exact h₁.1 i
    · rw [hτ₂, h.isPart_late.domain_eq]
      exact h₂.1 i
    · rw [hν, h.isPiece_middle.domain_eq]
      intro z hz
      have h3 : ContDiff ℝ ∞ fun z : Coord 4 => (z 0, spacePart z) := timeEquiv.symm.contDiff
      have h4 : Continuous fun z : Coord 4 => z 0 := continuous_fst.comp h3.continuous
      refine ContDiffAt.contDiffWithinAt ?_
      rcases lt_trichotomy (z 0) 0 with h0 | h0 | h0
      · refine (((h₁.1 _).contDiffAt ((X.atlas.isOpen_domain _).mem_nhds
          (hX ⟨hz.1.1, h0⟩ hz.2))).comp z (timeEquiv.contDiff.contDiffAt.comp z
            ((contDiffAt_const.sub (h3.fst.contDiffAt.inv h0.ne)).prodMk
              h3.snd.contDiffAt))).congr_of_eventuallyEq ?_
        filter_upwards [h4.continuousAt.eventually_lt continuousAt_const h0] with y hy
          using if_pos hy
      · have h5 : 0 < (|r| + 1)⁻¹ := by positivity
        refine (((hσ.1 i).contDiffAt ((A'.isOpen_domain i).mem_nhds hz.2)).comp z
          h3.snd.contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [h3.snd.continuous.continuousAt.eventually_mem ((A'.isOpen_domain i).mem_nhds
          hz.2), h4.abs.continuousAt.eventually_lt continuousAt_const
            ((congrArg abs h0).trans_lt (abs_zero.trans_lt h5))] with y hy hy'
        rcases lt_trichotomy (y 0) 0 with h6 | h6 | h6
        · refine (if_pos h6).trans (hr₁ i _ ?_ _ hy)
          have h7 := (lt_inv_comm₀ (abs_pos.2 h6.ne) (by positivity)).1 hy'
          rw [abs_of_neg h6, inv_neg] at h7
          linarith [le_abs_self r]
        · refine (if_neg h6.not_lt).trans (if_neg h6.not_gt)
        · refine (if_neg h6.not_gt).trans ((if_pos h6).trans (hr₂ i _ ?_ _ hy))
          have h7 := (lt_inv_comm₀ (abs_pos.2 h6.ne') (by positivity)).1 hy'
          rw [abs_of_pos h6] at h7
          linarith [le_abs_self r]
      · refine (((h₂.1 _).contDiffAt ((Y.atlas.isOpen_domain _).mem_nhds
          (hY ⟨h0, hz.1.2⟩ hz.2))).comp z (timeEquiv.contDiff.contDiffAt.comp z
            ((h3.fst.contDiffAt.inv h0.ne').neg.prodMk
              h3.snd.contDiffAt))).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_const.eventually_lt h4.continuousAt h0] with y hy
          using (if_neg hy.not_gt).trans (if_pos hy)
  · obtain ⟨i | i | i, rfl⟩ := h.index.surjective b
    · rw [hτ₁, h.isPart_early.domain_eq]
      exact h₁.2.1 i
    · rw [hτ₂, h.isPart_late.domain_eq]
      exact h₂.2.1 i
    · rw [hν, h.isPiece_middle.domain_eq]
      intro z hz
      dsimp only [ν]
      split_ifs with h0 h0'
      · exact h₁.2.1 _ _ (hX ⟨hz.1.1, h0⟩ hz.2)
      · exact h₂.2.1 _ _ (hY ⟨h0', hz.1.2⟩ hz.2)
      · exact hσ.2.1 _ _ hz.2
  · have hreg {i : A'.Index} {s : ℝ} {x : Coord 3}
        (hz : Z.atlas.IsRegularPoint (h.index (.inr (.inr i))) (timeCons s x)) :
        s ∈ Ioo (-1) 1 ∧ A'.IsRegularPoint i x := by
      have h3 : s ∈ Ioo (-1) 1 ∧ x ∈ A'.domain i := (h.isPiece_middle.domain_eq i).le hz.1
      exact ⟨h3.1, h3.2, GaugeAnalysis.WebProductCylinder.isFree_map.1
        (h.isPiece_middle.axes_eq i ▸ hz.2)⟩
    have hid {b : Z.atlas.Index} {z : Coord 4} (hz : Z.atlas.IsRegularPoint b z) :
        d.bundle.transition b b z z * τ b z = τ b z * c.bundle.transition b b z z := by
      rw [c.bundle.transition_self _ _ hz, d.bundle.transition_self _ _ hz, one_mul, mul_one]
    have hν₀ (i : A'.Index) (x : Coord 3) :
        τ (h.index (.inr (.inr i))) (timeCons 0 x) = σ i x := by
      rw [hν]
      exact (if_neg (lt_irrefl _)).trans (if_neg (lt_irrefl _))
    intro b b' x y hx hy hxy
    rcases lt_trichotomy (Z.atlas.chart b x).1 (h.middle 0) with h0 | h0 | h0
    · refine law_of_part (O := {p | p.1 < h.middle 0}) h₁ (f := id) (fun i z hz => ⟨⟨
        h.isPart_early.domain_eq i ▸ hz.1, h.isPart_early.axes_eq i ▸ hz.2⟩,
          h.isPart_early.chart_eq i hz.1, congrFun (hτ₁ i) z⟩) h.isPart_early.injective
        (fun i j x y hx hy e => ⟨hc.isMarkedPart_early.transition_eq i j hx hy e,
          hd.isMarkedPart_early.transition_eq i j hx hy e⟩)
        (fun b z hz (hO : (Z.atlas.chart b z).1 < _) => ?_) hx hy hxy h0
      obtain ⟨i | i | i, rfl⟩ := h.index.surjective b
      · exact ⟨i, z, ⟨h.isPart_early.domain_eq i ▸ hz.1, h.isPart_early.axes_eq i ▸ hz.2⟩, rfl,
          hτ₁ i ▸ hid hz⟩
      · refine absurd hO ?_
        rw [h.isPart_late.chart_eq i (h.isPart_late.domain_eq i ▸ hz.1)]
        exact (h.middle_lt_late _).not_gt
      · obtain ⟨⟨s, x⟩, rfl⟩ := timeEquiv.surjective z
        obtain ⟨hs, hx⟩ := hreg hz
        rw [timeEquiv_apply, h.isPiece_middle.chart_timeCons i hs hx.1] at hO ⊢
        have h0 : s < 0 := (h.middle_lt_iff hs).1 hO
        refine ⟨X.right.index i, timeCons (1 - s⁻¹) x, ⟨hX ⟨hs.1, h0⟩ hx.1, ?_⟩,
          (h.chart_early i ⟨hs.1, h0⟩ hx.1).2.symm, ?_⟩
        · rw [X.right.axes_index]
          exact GaugeAnalysis.WebProductCylinder.isFree_map.2 hx.2
        · rw [id, hc.transition_early i ⟨hs.1, h0⟩ hx, hd.transition_early i ⟨hs.1, h0⟩ hx, one_mul,
            mul_one, hν]
          exact if_pos h0
    · have h1 : (0 : ℝ) ∈ Ioo (-1) 1 := by simp
      refine law_of_part (O := {p | p.1 = h.middle 0}) hσ (f := timeCons 0)
        (c := Prod.mk (h.middle 0)) (fun i z hz => ⟨⟨h.isPiece_middle.timeCons_mem h1 hz.1, ?_⟩,
          h.isPiece_middle.chart_timeCons i h1 hz.1, hν₀ i z⟩) (Prod.mk_right_injective _)
        (fun i j x y hx hy e => ⟨hc.isMarkedPullBack.1 i j x y hx hy e 0 h1,
          hd.isMarkedPullBack.1 i j x y hx hy e 0 h1⟩)
        (fun b z hz (hO : (Z.atlas.chart b z).1 = _) => ?_) hx hy hxy h0
      · rw [h.isPiece_middle.axes_eq]
        exact GaugeAnalysis.WebProductCylinder.isFree_map.2 hz.2
      obtain ⟨i | i | i, rfl⟩ := h.index.surjective b
      · refine absurd hO ?_
        rw [h.isPart_early.chart_eq i (h.isPart_early.domain_eq i ▸ hz.1)]
        exact (h.early_lt_middle _).ne
      · refine absurd hO ?_
        rw [h.isPart_late.chart_eq i (h.isPart_late.domain_eq i ▸ hz.1)]
        exact (h.middle_lt_late _).ne'
      · obtain ⟨⟨s, x⟩, rfl⟩ := timeEquiv.surjective z
        obtain ⟨hs, hx⟩ := hreg hz
        rw [timeEquiv_apply, h.isPiece_middle.chart_timeCons i hs hx.1] at hO
        obtain rfl : s = 0 := le_antisymm (not_lt.1 fun h2 => hO.not_gt ((h.lt_middle_iff hs).2 h2))
          (not_lt.1 fun h2 => hO.not_lt ((h.middle_lt_iff hs).2 h2))
        exact ⟨i, x, hx, rfl, hν₀ i x ▸ hid hz⟩
    · refine law_of_part (O := {p | h.middle 0 < p.1}) h₂ (f := id) (fun i z hz => ⟨⟨
        h.isPart_late.domain_eq i ▸ hz.1, h.isPart_late.axes_eq i ▸ hz.2⟩,
          h.isPart_late.chart_eq i hz.1, congrFun (hτ₂ i) z⟩) h.isPart_late.injective
        (fun i j x y hx hy e => ⟨hc.isMarkedPart_late.transition_eq i j hx hy e,
          hd.isMarkedPart_late.transition_eq i j hx hy e⟩)
        (fun b z hz (hO : _ < (Z.atlas.chart b z).1) => ?_) hx hy hxy h0
      obtain ⟨i | i | i, rfl⟩ := h.index.surjective b
      · refine absurd hO ?_
        rw [h.isPart_early.chart_eq i (h.isPart_early.domain_eq i ▸ hz.1)]
        exact (h.early_lt_middle _).not_gt
      · exact ⟨i, z, ⟨h.isPart_late.domain_eq i ▸ hz.1, h.isPart_late.axes_eq i ▸ hz.2⟩, rfl,
          hτ₂ i ▸ hid hz⟩
      · obtain ⟨⟨s, x⟩, rfl⟩ := timeEquiv.surjective z
        obtain ⟨hs, hx⟩ := hreg hz
        rw [timeEquiv_apply, h.isPiece_middle.chart_timeCons i hs hx.1] at hO ⊢
        have h0 : 0 < s := (h.lt_middle_iff hs).1 hO
        refine ⟨Y.left.index i, timeCons (-s⁻¹) x, ⟨hY ⟨h0, hs.2⟩ hx.1, ?_⟩,
          (h.chart_late i ⟨h0, hs.2⟩ hx.1).2.symm, ?_⟩
        · rw [Y.left.axes_index]
          exact GaugeAnalysis.WebProductCylinder.isFree_map.2 hx.2
        · rw [id, hc.transition_late i ⟨h0, hs.2⟩ hx, hd.transition_late i ⟨h0, hs.2⟩ hx, one_mul,
            mul_one, hν]
          exact (if_neg h0.not_gt).trans (if_pos h0)

end FurtherProofs.FoamMaps.Composite

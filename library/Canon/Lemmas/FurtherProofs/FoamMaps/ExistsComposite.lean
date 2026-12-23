/-
Composites of cobordisms of bifolds exist.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Isometry
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite
import Canon.Lemmas.FurtherProofs.FoamMaps.Neck
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# Composites exist

Two cobordisms of bifolds, of which the first ends where the second begins, may be joined.

## Main definition

* `FurtherProofs.FoamMaps.Joint.cobordism`: the composite.

## Main result

* `FurtherProofs.FoamMaps.exists_composite`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis
open GaugeAnalysis.WebProductCylinder

noncomputable section

namespace FurtherProofs.FoamMaps

/-- The times of the neck: the middle is at the time `1 / 2`. -/
def neckMiddle (ε s : ℝ) : ℝ := 1 / 2 + ε / 4 * s

@[simp]
theorem neckMiddle_zero (ε : ℝ) : neckMiddle ε 0 = 1 / 2 := by simp [neckMiddle]

theorem contDiff_neckMiddle (ε : ℝ) : ContDiff ℝ ∞ (neckMiddle ε) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem deriv_neckMiddle_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < deriv (neckMiddle ε) s := by
  have h1 : HasDerivAt (neckMiddle ε) (ε / 4 * 1) s :=
    ((hasDerivAt_id s).const_mul (ε / 4)).const_add (1 / 2)
  rw [h1.deriv, mul_one]
  exact div_pos hε four_pos

theorem strictMono_neckMiddle {ε : ℝ} (hε : 0 < ε) : StrictMono (neckMiddle ε) :=
  strictMono_of_deriv_pos (deriv_neckMiddle_pos hε)

section Parts

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} {A : BifoldAtlas n I W S} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] {S' : Set W'}
  {A' : BifoldAtlas n I' W' S'} {j : W' → W} {k : A'.Index → A.Index}

/-- A part of a bifold is in normal coordinates at the same points. -/
theorem IsPart.isConicalAt (h : IsPart A' A j k) (hj : IsLocalDiffeomorph I' I ∞ j) {p : W'}
    (hp : A'.IsConicalAt p) : A.IsConicalAt (j p) := by
  obtain ⟨i, φ, ψ, q, hd, rfl, hφ, hψ, hq, hc⟩ := hp
  refine ⟨k i, φ, j ∘ ψ, q, by rwa [h.domain_eq], h.chart_eq i hd, hφ, hψ.comp _ _ (hj _),
    by rwa [h.axes_eq], ?_⟩
  filter_upwards [hc, hφ.contMDiffAt.continuousAt.eventually ((A'.isOpen_domain i).mem_nhds hd)]
    with v hv hv'
  rw [h.chart_eq i hv', hv, Function.comp_apply]

/-- A part of a bifold with the same metric near a point is isometric to it there. -/
theorem IsPart.isIsometryAt (h : IsPart A' A j k) {g' : BifoldMetric A'} {g : BifoldMetric A}
    {p : W'} (hg : ∀ i, ∀ x ∈ A'.domain i, A'.chart i x = p →
      ∀ᶠ y in 𝓝 x, g.gram (k i) y = g'.gram i y) : g'.IsIsometryAt g j p := by
  obtain ⟨i, x, hx, hxp⟩ := A'.exists_chart p
  refine ⟨i, k i, id, x, hx, hxp, (h.domain_eq i).symm ▸ hx,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, ?_⟩
  filter_upwards [(A'.isOpen_domain i).mem_nhds hx, hg i x hx hxp] with y hy h1
  exact ⟨h.chart_eq i hy, by rw [jacobian_id, Matrix.transpose_one, one_mul, mul_one, id, h1]⟩

end Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A change of time with a positive derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ∀ t, 0 < deriv u t) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (Prod.map u (id : M → M)) := fun p =>
  (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Eventually.of_forall fun _ =>
    hu.contDiffAt) (hu.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt
      ⟨fun a b h => mul_right_cancel₀ (hu' p.1).ne' (by simpa using h),
        fun a => ⟨a / deriv u p.1, by simp [(hu' p.1).ne']⟩⟩).prodMap
    ((Diffeomorph.refl I M ∞).isLocalDiffeomorph p.2)

variable {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}

/-- The domains of the charts of the neck are open. -/
theorem isOpen_neckDomain (i : A.Index) :
    IsOpen {z : Coord 4 | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ A.domain i} :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((A.isOpen_domain i).preimage spaceProj.continuous)

section Joint

variable (X : CylinderCobordism g π g' π' S₁ U₁ w₁) (Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂)

/-- The charts of the composite are those of its two parts and of the neck. -/
abbrev JointIndex : Type := X.atlas.Index ⊕ Y.atlas.Index ⊕ A'.Index

/-- The axes of the charts of the composite. -/
def jointAxes : JointIndex X Y → Finset (Fin 4)
  | .inl i => X.atlas.axes i
  | .inr (.inl i) => Y.atlas.axes i
  | .inr (.inr i) => (A'.axes i).map (Fin.succEmb 3)

/-- The domains of the charts of the composite. -/
def jointDomain : JointIndex X Y → Set (Coord 4)
  | .inl i => X.atlas.domain i
  | .inr (.inl i) => Y.atlas.domain i
  | .inr (.inr i) => {z | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ A'.domain i}

/-- The charts of the composite, with the times `l` and `r` of its parts. -/
def jointChart (l r : ℝ → ℝ) (ε : ℝ) : JointIndex X Y → Coord 4 → ℝ × M
  | .inl i => Prod.map l id ∘ X.atlas.chart i
  | .inr (.inl i) => Prod.map r id ∘ Y.atlas.chart i
  | .inr (.inr i) => Prod.map (neckMiddle ε) id ∘ chartMap A' i

variable {X Y} in
/-- The Gram matrices of the composite. -/
def jointGram (h₁ : BifoldMetric X.atlas) (h₂ : BifoldMetric Y.atlas) :
    JointIndex X Y → Coord 4 → Matrix (Fin 4) (Fin 4) ℝ
  | .inl i => h₁.gram i
  | .inr (.inl i) => h₂.gram i
  | .inr (.inr i) => fun z => productGram (g'.gram i (spacePart z))

/-- What the composite is made of: the times of the two parts, the singular set, the slice between
them, with convex charts, and metrics whose ends are the sides of a neck. -/
structure Joint (S₃ : Set (ℝ × M)) (h₁ : BifoldMetric X.atlas) (h₂ : BifoldMetric Y.atlas)
    (l r : ℝ → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  early : IsEarlyTime ε l
  late : IsEarlyTime ε fun t => 1 - r (1 - t)
  isStacked : IsStacked l r (1 / 2) S₁ S' S₂ S₃
  convex (i : A'.Index) : Convex ℝ (A'.domain i)
  isNeckSide_early : IsNeckSide h₁ X.right l ε 1 (Ioo (-1) 0)
  isNeckSide_late : IsNeckSide h₂ Y.left r ε 0 (Ioo 0 1)
  gram_early (i : X.atlas.Index) {z : Coord 4} : z ∈ X.atlas.domain i →
    (X.atlas.chart i z).1 < 5 / 4 → h₁.gram i z = X.metric.gram i z
  gram_late (i : Y.atlas.Index) {z : Coord 4} : z ∈ Y.atlas.domain i →
    -(1 / 4) < (Y.atlas.chart i z).1 → h₂.gram i z = Y.metric.gram i z

namespace Joint

variable {X Y} {h₁ : BifoldMetric X.atlas} {h₂ : BifoldMetric Y.atlas} {l r : ℝ → ℝ} {ε : ℝ}
  (h : Joint X Y S₃ h₁ h₂ l r ε)
include h

theorem injective_early : Injective (Prod.map l (id : M → M)) :=
  (strictMono_of_deriv_pos h.early.deriv_pos).injective.prodMap injective_id

theorem injective_late : Injective (Prod.map r (id : M → M)) :=
  (strictMono_of_deriv_pos h.late.deriv_late_pos).injective.prodMap injective_id

theorem injective_middle : Injective (Prod.map (neckMiddle ε) (id : M → M)) :=
  (strictMono_neckMiddle h.pos).injective.prodMap injective_id

/-- The slices of the neck have the singular set of the slice in the middle. -/
theorem mem_iff {s : ℝ} (hs : s ∈ Ioo (-1) 1) (p : M) : (neckMiddle ε s, p) ∈ S₃ ↔ p ∈ S' := by
  rcases lt_trichotomy s 0 with h0 | rfl | h0
  · exact h.isNeckSide_early.mem_iff h.isStacked.1 ⟨hs.1, h0⟩ p
  · rw [← h.isStacked.2.2, neckMiddle, mul_zero, add_zero]
    rfl
  · exact h.isNeckSide_late.mem_iff h.isStacked.2.1 ⟨h0, hs.2⟩ p

theorem isChartSystem : IsChartSystem (𝓘(ℝ, ℝ).prod I) S₃ (jointAxes X Y) (jointDomain X Y)
    (jointChart X Y l r ε) (jointGram h₁ h₂) where
  isBifoldChart
    | .inl i => isBifoldChart X.atlas i (X.atlas.isOpen_domain i) subset_rfl
      (X.atlas.stable_domain i) h.injective_early
      (isLocalDiffeomorph_prodMap h.early.contDiff h.early.deriv_pos) fun x _ =>
        Set.ext_iff.1 h.isStacked.1 (X.atlas.chart i x)
    | .inr (.inl i) => isBifoldChart Y.atlas i (Y.atlas.isOpen_domain i) subset_rfl
      (Y.atlas.stable_domain i) h.injective_late
      (isLocalDiffeomorph_prodMap h.late.contDiff_late h.late.deriv_late_pos) fun x _ =>
        Set.ext_iff.1 h.isStacked.2.1 (Y.atlas.chart i x)
    | .inr (.inr i) => by
      refine isBifoldChart (atlas A') (none, i) ?_ (fun z hz => ⟨trivial, hz.2⟩) (fun s hs z hz =>
        ⟨?_, ((atlas A').stable_domain (none, i) s hs ⟨trivial, hz.2⟩).2⟩) h.injective_middle
        (isLocalDiffeomorph_prodMap (contDiff_neckMiddle ε) (deriv_neckMiddle_pos h.pos))
        fun z hz => (h.mem_iff hz.1 _).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
      · exact isOpen_neckDomain i
      · simpa [(mem_signGroup_map.1 hs).1] using hz.1
  exists_chart p := by
    rcases lt_trichotomy p.1 (1 / 2) with hp | hp | hp
    · obtain ⟨t, ht⟩ : p.1 ∈ range l := h.early.range_eq h.pos ▸ hp
      obtain ⟨i, x, hx, hxp⟩ := X.atlas.exists_chart (t, p.2)
      exact ⟨.inl i, x, hx, (congrArg (Prod.map l id) hxp).trans (Prod.ext ht rfl)⟩
    · obtain ⟨i, x, hx, hxp⟩ := A'.exists_chart p.2
      exact ⟨.inr (.inr i), timeCons 0 x, ⟨by simp [timeCons], hx⟩,
        Prod.ext ((neckMiddle_zero ε).trans hp.symm) hxp⟩
    · obtain ⟨t, ht⟩ : p.1 ∈ range r := h.late.range_late h.pos ▸ hp
      obtain ⟨i, x, hx, hxp⟩ := Y.atlas.exists_chart (t, p.2)
      exact ⟨.inr (.inl i), x, hx, (congrArg (Prod.map r id) hxp).trans (Prod.ext ht rfl)⟩
  contDiffOn_gram
    | .inl i => h₁.contDiffOn_gram i
    | .inr (.inl i) => h₂.contDiffOn_gram i
    | .inr (.inr i) => fun μ ν =>
      ((metric g').contDiffOn_gram (none, i) μ ν).mono fun z hz => ⟨trivial, hz.2⟩
  posDef_gram
    | .inl i => h₁.posDef_gram i _
    | .inr (.inl i) => h₂.posDef_gram i _
    | .inr (.inr i) => fun hz => posDef_blockOne (g'.posDef_gram i _ hz.2)
  exists_model p := by
    have h0 (i : X.atlas.Index) (x : Coord 4) : l (X.atlas.chart i x).1 < 1 / 2 :=
      (h.early.range_eq h.pos).subset (mem_range_self _)
    have h1 (i : Y.atlas.Index) (x : Coord 4) : 1 / 2 < r (Y.atlas.chart i x).1 :=
      (h.late.range_late h.pos).subset (mem_range_self _)
    have hm := strictMono_neckMiddle h.pos
    rcases lt_trichotomy p.1 (1 / 2) with hp | hp | hp
    · refine ⟨S₁, X.atlas, h₁, Prod.map l id, X.isOriented, h.injective_early, ?_⟩
      rintro (i | i | i) x hx rfl
      · exact ⟨.ofSubset i (X.atlas.isOpen_domain i) subset_rfl (fun _ _ => rfl) hx rfl⟩
      · exact absurd (h1 i x) hp.not_gt
      · exact h.isNeckSide_early.nonempty_localChart (D := jointDomain X Y (.inr (.inr i)))
          (fun z hz => ⟨⟨hz.1.1, hz.1.2.trans one_pos⟩, hz.2⟩) (fun _ => rfl) (fun _ => rfl)
            ⟨hx.1.1, hm.lt_iff_lt.1 (hp.trans_eq (neckMiddle_zero ε).symm)⟩ hx.2
    · refine ⟨univ ×ˢ S', atlas A', metric g', Prod.map (neckMiddle ε) id,
        isOriented (isOriented_of_productEnd X.right isOpen_Ioi (mem_Ioi.2 one_lt_two)
          X.isOriented), h.injective_middle, ?_⟩
      rintro (i | i | i) x hx rfl
      · exact absurd hp (h0 i x).ne
      · exact absurd hp (h1 i x).ne'
      · exact ⟨.ofSubset (A := atlas A') (none, i) (isOpen_neckDomain i)
          (fun z hz => ⟨trivial, hz.2⟩) (fun _ _ => rfl) hx rfl⟩
    · refine ⟨S₂, Y.atlas, h₂, Prod.map r id, Y.isOriented, h.injective_late, ?_⟩
      rintro (i | i | i) x hx rfl
      · exact absurd (h0 i x) hp.not_gt
      · exact ⟨.ofSubset i (Y.atlas.isOpen_domain i) subset_rfl (fun _ _ => rfl) hx rfl⟩
      · exact h.isNeckSide_late.nonempty_localChart (D := jointDomain X Y (.inr (.inr i)))
          (fun z hz => ⟨⟨neg_one_lt_zero.trans hz.1.1, hz.1.2⟩, hz.2⟩) (fun _ => rfl) (fun _ => rfl)
            ⟨hm.lt_iff_lt.1 ((neckMiddle_zero ε).trans_lt hp), hx.1.2⟩ hx.2

/-- **The composite.** -/
def cobordism (hU : IsStacked l r (1 / 2) U₁ U' U₂ U₃) (hw : IsStacked l r (1 / 2) w₁ w' w₂ w₃) :
    CylinderCobordism g π g'' π'' S₃ U₃ w₃ where
  atlas := h.isChartSystem.atlas
  isOriented := h.isChartSystem.isOriented
  convex_domain
    | .inl i => X.convex_domain i
    | .inr (.inl i) => Y.convex_domain i
    | .inr (.inr i) => ((convex_Ioo (-1) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 4)).toLinearMap).inter ((h.convex i).linear_preimage spaceProj.toLinearMap)
  metric := h.isChartSystem.metric
  left :=
    { index := fun i => .inl (X.left.index i)
      axes_index := X.left.axes_index
      domain_index := X.left.domain_index
      chart_index := fun i t ht x hx => (congrArg (Prod.map l id)
        (X.left.chart_index i t ht x hx)).trans (Prod.ext (h.early.eq_self (le_of_lt ht)) rfl)
      gram_index := fun i t ht x hx => by
        refine (h.gram_early (X.left.index i) ?_ ?_).trans (X.left.gram_index i t ht x hx)
        · rw [X.left.domain_index]
          exact ⟨ht, hx⟩
        · rw [X.left.chart_index i t ht x hx]
          exact lt_trans ht (by norm_num) }
  right :=
    { index := fun i => .inr (.inl (Y.right.index i))
      axes_index := Y.right.axes_index
      domain_index := Y.right.domain_index
      chart_index := fun i t ht x hx => (congrArg (Prod.map r id)
        (Y.right.chart_index i t ht x hx)).trans (Prod.ext (h.late.late_eq_self (le_of_lt ht)) rfl)
      gram_index := fun i t ht x hx => by
        refine (h.gram_late (Y.right.index i) ?_ ?_).trans (Y.right.gram_index i t ht x hx)
        · rw [Y.right.domain_index]
          exact ⟨ht, hx⟩
        · rw [Y.right.chart_index i t ht x hx]
          exact lt_trans (by norm_num) ht }
  marking_left t ht := by
    rw [← (X.marking_left t ht).1, ← (X.marking_left t ht).2, ← hU.1, ← hw.1]
    simp [h.early.eq_self ht.le]
  marking_right t ht := by
    rw [← (Y.marking_right t ht).1, ← (Y.marking_right t ht).2, ← hU.2.1, ← hw.2.1]
    simp [h.late.late_eq_self ht.le]
  leftCollar := X.leftCollar
  rightCollar := Y.rightCollar
  collar_pos := ⟨X.collar_pos.1, Y.collar_pos.2⟩
  leftPerturbation := X.leftPerturbation
  rightPerturbation := Y.rightPerturbation

/-- The composite consists of its two parts and of the neck. -/
def composite (hU : IsStacked l r (1 / 2) U₁ U' U₂ U₃) (hw : IsStacked l r (1 / 2) w₁ w' w₂ w₃) :
    Composite X Y (h.cobordism hU hw) where
  early := l
  late := r
  middle := neckMiddle ε
  index := .refl _
  isPart_early := ⟨h.injective_early, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  isPart_late := ⟨h.injective_late, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  isPiece_middle := ⟨isOpen_Ioo, h.injective_middle.injOn, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  index_left _ := rfl
  index_right _ := rfl
  range_early := by rw [neckMiddle_zero, h.early.range_eq h.pos]
  range_late := by rw [neckMiddle_zero, h.late.range_late h.pos]
  early_eq ht := by
    rw [h.early.eq_end ht.le, neckMiddle]
    ring
  late_eq {t} ht := by
    have h1 := h.late.eq_end (t := 1 - t) (by linarith)
    rw [sub_sub_cancel, sub_sub_cancel_left, inv_neg] at h1
    rw [neckMiddle]
    linarith
  isStacked_marking := (neckMiddle_zero ε).symm ▸ hU
  isStacked_dual := (neckMiddle_zero ε).symm ▸ hw

end Joint

end Joint

/-- **Cobordisms with a slice in common may be joined.** -/
theorem exists_composite (X : CylinderCobordism g π g' π' S₁ U₁ w₁)
    (Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂) {ε : ℝ} (hε : 0 < ε) {l r : ℝ → ℝ}
    (hl : IsEarlyTime ε l) (hr : IsEarlyTime ε fun t => 1 - r (1 - t))
    (hS : IsStacked l r (1 / 2) S₁ S' S₂ S₃) (hU : IsStacked l r (1 / 2) U₁ U' U₂ U₃)
    (hw : IsStacked l r (1 / 2) w₁ w' w₂ w₃) (hc : ∀ i, Convex ℝ (A'.domain i)) :
    ∃ (Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃) (h : Composite X Y Z),
      h.early = l ∧ h.late = r ∧
      (∀ p : ℝ × M, (X.atlas.IsConicalAt p → Z.atlas.IsConicalAt (Prod.map l id p)) ∧
        (Y.atlas.IsConicalAt p → Z.atlas.IsConicalAt (Prod.map r id p)) ∧
          (A'.IsConicalAt p.2 → Z.atlas.IsConicalAt (1 / 2, p.2))) ∧
      ∀ p : ℝ × M, p.1 ∈ Ioo 0 1 → X.metric.IsIsometryAt Z.metric (Prod.map l id) p ∧
        Y.metric.IsIsometryAt Z.metric (Prod.map r id) p := by
  obtain ⟨h₁, hs₁, hg₁⟩ := exists_isNeckSide_right hl X.right
  obtain ⟨h₂, hs₂, hg₂⟩ := exists_isNeckSide_left hr Y.left
  have h : Joint X Y S₃ h₁ h₂ l r ε :=
    ⟨hε, hl, hr, hS, hc, hs₁, hs₂, fun i z => hg₁ i z, fun i z => hg₂ i z⟩
  refine ⟨h.cobordism hU hw, h.composite hU hw, rfl, rfl, fun p =>
    ⟨(h.composite hU hw).isPart_early.isConicalAt
      (isLocalDiffeomorph_prodMap hl.contDiff hl.deriv_pos),
      (h.composite hU hw).isPart_late.isConicalAt
        (isLocalDiffeomorph_prodMap hr.contDiff_late hr.deriv_late_pos), fun hA => ?_⟩,
    fun p hp => ⟨(h.composite hU hw).isPart_early.isIsometryAt fun i x hx hxp => ?_,
      (h.composite hU hw).isPart_late.isIsometryAt fun i x hx hxp => ?_⟩⟩
  · rw [← neckMiddle_zero ε]
    exact StatementNotions.ConicalBifold.isConicalAt_line hA
      (isLocalDiffeomorph_prodMap (contDiff_neckMiddle ε) (deriv_neckMiddle_pos hε) (0, p.2))
        fun i x hx hxp => ⟨.inr (.inr i), rfl, ⟨by simp [joinTime], hx⟩,
          Eventually.of_forall fun _ => rfl⟩
  · filter_upwards [(X.atlas.isOpen_domain i).mem_nhds hx, (BifoldAtlas.continuousAt_chart hx).fst
      (Iio_mem_nhds (hxp ▸ hp.2))] with y h1 h2
    exact h.gram_early i h1 (lt_trans h2 (by norm_num))
  · filter_upwards [(Y.atlas.isOpen_domain i).mem_nhds hx, (BifoldAtlas.continuousAt_chart hx).fst
      (Ioi_mem_nhds (hxp ▸ hp.1))] with y h1 h2
    exact h.gram_late i h1 (lt_trans (by norm_num) h2)

end FurtherProofs.FoamMaps

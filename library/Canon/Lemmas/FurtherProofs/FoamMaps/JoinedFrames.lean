/-
The changes of frames of a marked bundle over a composite.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Marked
import Canon.Lemmas.FurtherProofs.FoamMaps.Joined
import Canon.Lemmas.FurtherProofs.FoamMaps.LocalBundles
import Canon.Lemmas.FurtherProofs.FoamMaps.Neck
import Canon.Lemmas.FurtherProofs.FoamMaps.Tube

/-!
# Changes of frames over a composite

Two marked bundles over cobordisms with the same limit at the ends which make up a neck have changes
of frames and lifts over the composite.  Near each point these are those of one of the bundles, or
of a product.

## Main definitions

* `FurtherProofs.FoamMaps.Composite.frames`: the changes of frames.
* `FurtherProofs.FoamMaps.Composite.pieces`, `FurtherProofs.FoamMaps.Composite.quaternions`: the
  lift.

## Main result

* `FurtherProofs.FoamMaps.Composite.hasLocalModels`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.WebProductCylinder
open FurtherProofs.Orbifold.Official (IsPiece)

noncomputable section

namespace FurtherProofs.FoamMaps

/-- The point of an end of a cobordism for a point of the neck. -/
def endPoint (a : ℝ) (z : Coord 4) : Coord 4 := timeCons (a - (z 0)⁻¹) (spacePart z)

/-- The slice of a product piece of the neck. -/
theorem slice_neck (D : Set (Coord 3)) :
    {x | timeCons 0 x ∈ {z : Coord 4 | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ D}} = D :=
  Set.ext fun x => and_iff_right (by simp [timeCons])

section

variable {ι ι' κ F : Type*}

/-- Changes of frames which are those of a part of a bifold or of the neck at its end. -/
def sideFrames (a : ℝ) (r : κ → ι) (t : ι → ι → Coord 4 → Coord 4 → F)
    (b : κ → κ → Coord 3 → Coord 3 → F) : ι ⊕ κ → ι ⊕ κ → Coord 4 → Coord 4 → F
  | .inl i, .inl j, x, y => t i j x y
  | .inl i, .inr j, x, y => t i (r j) x (endPoint a y)
  | .inr i, .inl j, x, y => t (r i) j (endPoint a x) y
  | .inr i, .inr j, x, y => b i j (spacePart x) (spacePart y)

/-- Changes of frames over a composite which are those of the two parts or of the neck. -/
def joinFrames [One F] (r : κ → ι) (r' : κ → ι') (t : ι → ι → Coord 4 → Coord 4 → F)
    (t' : ι' → ι' → Coord 4 → Coord 4 → F) (b : κ → κ → Coord 3 → Coord 3 → F) :
    ι ⊕ ι' ⊕ κ → ι ⊕ ι' ⊕ κ → Coord 4 → Coord 4 → F
  | .inl i, .inl j => t i j
  | .inl i, .inr (.inr j) => sideFrames 1 r t b (.inl i) (.inr j)
  | .inr (.inr i), .inl j => sideFrames 1 r t b (.inr i) (.inl j)
  | .inr i, .inr j => sideFrames 0 r' t' b i j
  | _, _ => 1

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section

variable {S R : Set (ℝ × M)} {S' : Set M} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S}
  {B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) R} {A' : BifoldAtlas 3 I M S'} {G : BifoldMetric A}
  {K : BifoldMetric B} {g' : BifoldMetric A'}

theorem chart_of_isPiece {T : Set ℝ} {c : ℝ × M → ℝ × M} {k : A'.Index → A.Index}
    (h : IsPiece G g' T c k) {i : A'.Index} {z : Coord 4} (hz : z 0 ∈ T)
    (hz' : spacePart z ∈ A'.domain i) : A.chart (k i) z = c (z 0, A'.chart i (spacePart z)) := by
  rw [← h.chart_timeCons i hz hz', show timeCons (z 0) (spacePart z) = z from joinTime_spaceProj z]

variable (B A') in
/-- The coordinates on a part which ends at a neck. -/
def sideMap (a : ℝ) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∉ J) :
    B.Index ⊕ A'.Index → OpenPartialHomeomorph (Coord 4) (Coord 4)
  | .inl i => .ofSet _ (B.isOpen_domain i)
  | .inr i => neckMap a hJ h0 (A'.isOpen_domain i)

variable {U w : Set (ℝ × M)} {U' w' : Set M} {c : MarkedConnection B U w}
  {β : MarkedConnection A' U' w'} {F : A.Index → A.Index → Coord 4 → Coord 4 → End3}
  {Q : Set (A.Index × Set (Coord 4))}
  {q : A.Index × Set (Coord 4) → A.Index × Set (Coord 4) → Coord 4 → Coord 4 → ℍ[ℝ]} {m : ℝ × M}
  {l p : ℝ → ℝ} {e : B.Index → A.Index} {n : A'.Index → A.Index} {r : A'.Index → B.Index}
  {T J : Set ℝ} {a : ℝ}

/-- The charts of a part and of the neck at its end are those of the part. -/
theorem isLocalCharts_side (h₁ : IsPart B A (Prod.map l id) e)
    (h₂ : IsPiece G g' (Ioo (-1) 1) (Prod.map p id) n) (h₃ : IsPiece K g' T id r) (hJ : IsOpen J)
    (h0 : (0 : ℝ) ∉ J) (hT : ∀ s ∈ J, s ∈ Ioo (-1) 1 ∧ a - s⁻¹ ∈ T ∧ l (a - s⁻¹) = p s) :
    IsLocalCharts A B (Sum.elim e n) (Sum.elim id r) (sideMap B A' a hJ h0) := by
  have h4 (b : B.Index ⊕ A'.Index) {x : Coord 4} (hx : x ∈ (sideMap B A' a hJ h0 b).source) :
      A.chart (Sum.elim e n b) x =
        Prod.map l id (B.chart (Sum.elim id r b) (sideMap B A' a hJ h0 b x)) := by
    rcases b with i | i
    · exact h₁.chart_eq i hx
    · obtain ⟨hx, hx'⟩ : x 0 ∈ J ∧ spacePart x ∈ A'.domain i := hx
      obtain ⟨h5, h6, h7⟩ := hT _ hx
      refine (chart_of_isPiece h₂ h5 hx').trans ?_
      rw [Sum.elim_inr, sideMap, neckMap_apply, h₃.chart_timeCons i h6 hx', id, Prod.map, Prod.map,
        h7]
  refine ⟨fun b => ?_, fun b => ?_, fun b x hx => ?_, fun {b x} hx hf => ?_,
    fun {b b' x y} hx hy e => h₁.injective ((h4 b hx).symm.trans (e.trans (h4 b' hy)))⟩
  · rcases b with i | i
    exacts [contDiffOn_id, contDiffOn_neckMap]
  · rcases b with i | i
    exacts [contDiffOn_id, contDiffOn_neckMap_symm]
  · rcases b with i | i
    · exact hx
    · obtain ⟨y, hy, rfl⟩ := (sideMap B A' a hJ h0 (.inr i)).image_source_eq_target.superset hx
      exact h₃.timeCons_mem (hT _ hy.1).2.1 hy.2
  · rcases b with i | i
    · exact h₁.axes_eq i ▸ hf
    · have h5 : IsFree ((A'.axes i).map (Fin.succEmb 3)) x := h₂.axes_eq i ▸ hf
      show IsFree (B.axes (r i)) _
      rw [h₃.axes_eq]
      exact isFree_map.2 ((isFree_map (z := x)).1 h5)

/-- Near the points of a part which ends at a neck, the marked bundle is that of the part. -/
theorem isLocalModel_side (h₁ : IsPart B A (Prod.map l id) e)
    (h₂ : IsPiece G g' (Ioo (-1) 1) (Prod.map p id) n) (h₃ : IsPiece K g' T id r) (hJ : IsOpen J)
    (h0 : (0 : ℝ) ∉ J) (hT : ∀ s ∈ J, s ∈ Ioo (-1) 1 ∧ a - s⁻¹ ∈ T ∧ l (a - s⁻¹) = p s)
    (hm : ∀ j x, x ∈ A.domain j → A.chart j x = m → (∃ i, e i = j) ∨ ∃ i, n i = j ∧ x 0 ∈ J)
    (hβ : IsMarkedPullBack c β T r)
    (hF : ∀ b b', F (Sum.elim e n b) (Sum.elim e n b') =
      sideFrames a r c.bundle.transition β.bundle.transition b b')
    (hQ : ∀ i V, (e i, V) ∈ Q → (i, V) ∈ c.spin.pieces)
    (hQ' : ∀ i V, (n i, V) ∈ Q → ∃ D, (i, D) ∈ β.spin.pieces ∧
      {z | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ D} = V)
    (hq : ∀ b b' V V', q (Sum.elim e n b, V) (Sum.elim e n b', V') =
      sideFrames a (fun p => (r p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})) c.spin.lift β.spin.lift
        (Sum.map (·, V) (·, {x | timeCons 0 x ∈ V}) b)
        (Sum.map (·, V') (·, {x | timeCons 0 x ∈ V'}) b')) :
    IsLocalModel F Q q m c (Sum.elim e n) (Sum.elim id r) (sideMap B A' a hJ h0)
      (Sum.elim (fun _ V => V)
        fun _ V => {z | z 0 ∈ T ∧ spacePart z ∈ {x | timeCons 0 x ∈ V}}) := by
  have h4 {i j : A'.Index} {x y : Coord 4} (hx : x 0 ∈ J ∧ spacePart x ∈ A'.domain i)
      (hy : y 0 ∈ J ∧ spacePart y ∈ A'.domain j) (e : A.chart (n i) x = A.chart (n j) y) :
      x 0 = y 0 ∧ A'.chart i (spacePart x) = A'.chart j (spacePart y) := by
    rw [chart_of_isPiece h₂ (hT _ hx.1).1 hx.2, chart_of_isPiece h₂ (hT _ hy.1).1 hy.2] at e
    exact Prod.ext_iff.1 (h₂.injOn ⟨(hT _ hx.1).1, trivial⟩ ⟨(hT _ hy.1).1, trivial⟩ e)
  refine ⟨isLocalCharts_side h₁ h₂ h₃ hJ h0 hT, fun {j x} hx hj => ?_,
    fun {b b' x y} hx hy hf hf' e => ?_, fun {b V} hV => ?_,
      fun {b b' V V' x y} hV hV' hx hy e => ?_⟩
  · rcases hm j x hx hj with ⟨i, rfl⟩ | ⟨i, rfl, hi⟩
    · exact ⟨.inl i, rfl, (h₁.domain_eq i).subset hx⟩
    · exact ⟨.inr i, rfl, hi, ((h₂.domain_eq i).subset hx).2⟩
  · rw [hF]
    rcases b with i | i <;> rcases b' with j | j
    · rfl
    · rfl
    · rfl
    · obtain ⟨h6, h7⟩ := h4 hx hy e
      have h8 {i : A'.Index} {x : Coord 4} (hf : IsFree (A.axes (n i)) x) :
          IsFree (A'.axes i) (spacePart x) := isFree_map.1 (h₂.axes_eq i ▸ hf)
      refine (hβ.1 i j (spacePart x) (spacePart y) ⟨hx.2, h8 hf⟩ ⟨hy.2, h8 hf'⟩ h7 (a - (x 0)⁻¹)
        (hT _ hx.1).2.1).symm.trans ?_
      rw [Sum.elim_inr, Sum.elim_inr, sideMap, sideMap, neckMap_apply, neckMap_apply, h6]
  · rcases b with i | i
    · exact ⟨hQ i V hV, fun x hx => hx.1⟩
    · obtain ⟨D, hD, rfl⟩ := hQ' i V hV
      simp only [Sum.elim_inr, slice_neck]
      exact ⟨hβ.2.1 _ hD, fun x hx => ⟨(hT _ hx.2.1).2.1, hx.1.2⟩⟩
  · rw [hq]
    rcases b with i | i <;> rcases b' with j | j
    · rfl
    · rfl
    · rfl
    · obtain ⟨h6, h7⟩ := h4 hx.2 hy.2 e
      obtain ⟨D, hD, rfl⟩ := hQ' i V hV
      obtain ⟨D', hD', rfl⟩ := hQ' j V' hV'
      simp only [Sum.elim_inr, Sum.map_inr, sideFrames, slice_neck]
      refine (hβ.2.2 _ hD _ hD' _ hx.1.2 _ hy.1.2 h7 (a - (x 0)⁻¹) (hT _ hx.2.1).2.1).symm.trans ?_
      rw [sideMap, sideMap, neckMap_apply, neckMap_apply, h6]

/-- The charts of a neck or of an end are those of a product. -/
theorem isLocalCharts_neck {f : ℝ × M → ℝ × M} (h : IsPiece G g' T f n) :
    IsLocalCharts A (atlas A') n (fun i => (none, i))
      fun i => .ofSet _ (A.isOpen_domain (n i)) := by
  have h1 {i : A'.Index} {x : Coord 4} (hx : x ∈ A.domain (n i)) :
      x 0 ∈ T ∧ spacePart x ∈ A'.domain i := (h.domain_eq i).subset hx
  refine ⟨fun _ => contDiffOn_id, fun _ => contDiffOn_id, fun i x hx => ⟨trivial, (h1 hx).2⟩,
    fun {i x} _ hf => ?_, fun {i j x y} hx hy e => ?_⟩
  · rwa [h.axes_eq] at hf
  · rw [chart_of_isPiece h (h1 hx).1 (h1 hx).2, chart_of_isPiece h (h1 hy).1 (h1 hy).2] at e
    exact h.injOn ⟨(h1 hx).1, trivial⟩ ⟨(h1 hy).1, trivial⟩ e

/-- Near the points of a slice of a neck the marked bundle is a product. -/
theorem isLocalModel_neck (h : IsPiece G g' (Ioo (-1) 1) (Prod.map p id) n)
    (hm : ∀ j x, x ∈ A.domain j → A.chart j x = m → ∃ i, n i = j)
    (hF : ∀ i j x y, F (n i) (n j) x y = β.bundle.transition i j (spacePart x) (spacePart y))
    (hQ : ∀ i V, (n i, V) ∈ Q → ∃ D, (i, D) ∈ β.spin.pieces ∧
      {z | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ D} = V)
    (hq : ∀ i j V V' x y, q (n i, V) (n j, V') x y = β.spin.lift (i, {x | timeCons 0 x ∈ V})
      (j, {x | timeCons 0 x ∈ V'}) (spacePart x) (spacePart y)) :
    IsLocalModel F Q q m (marked β) n (fun i => (none, i))
      (fun i => .ofSet _ (A.isOpen_domain (n i)))
        fun i V => (piece none (i, {x | timeCons 0 x ∈ V})).2 := by
  refine ⟨isLocalCharts_neck h, fun {j x} hx hj => ?_, fun {i j x y} _ _ _ _ _ => hF i j x y,
    fun {i V} hV => ?_, fun {i j V V' x y} hV hV' hx hy e => ?_⟩
  · obtain ⟨i, rfl⟩ := hm j x hx hj
    exact ⟨i, rfl, hx⟩
  · obtain ⟨D, hD, rfl⟩ := hQ i V hV
    rw [slice_neck]
    exact ⟨⟨none, _, hD, rfl⟩, fun x hx => ⟨trivial, hx.1.2⟩⟩
  · obtain ⟨D, -, rfl⟩ := hQ i V hV
    obtain ⟨D', -, rfl⟩ := hQ j V' hV'
    rw [hq, slice_neck, slice_neck]
    exact (congrArg₂ (fun p p' => β.spin.lift p p' (spacePart x) (spacePart y))
      (under_piece none (i, D)) (under_piece none (j, D'))).symm

end

variable {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃}

namespace Composite

variable (h : Composite X Y Z)

/-- The first half of the neck comes before its middle. -/
theorem middle_lt {s : ℝ} (hs : s ∈ Ioo (-1) 0) : h.middle s < h.middle 0 :=
  (h.middle_eq_early hs).2 ▸ h.early_lt _

/-- The second half of the neck comes after its middle. -/
theorem lt_middle {s : ℝ} (hs : s ∈ Ioo 0 1) : h.middle 0 < h.middle s :=
  (h.middle_eq_late hs).2 ▸ h.lt_late _

/-- The charts of the first part come before the middle of the neck. -/
theorem chart_early_lt {i : X.atlas.Index} {x : Coord 4}
    (hx : x ∈ Z.atlas.domain (h.index (.inl i))) :
    (Z.atlas.chart (h.index (.inl i)) x).1 < h.middle 0 := by
  rw [h.isPart_early.chart_eq i ((h.isPart_early.domain_eq i).subset hx)]
  exact h.early_lt _

/-- The charts of the second part come after the middle of the neck. -/
theorem lt_chart_late {i : Y.atlas.Index} {x : Coord 4}
    (hx : x ∈ Z.atlas.domain (h.index (.inr (.inl i)))) :
    h.middle 0 < (Z.atlas.chart (h.index (.inr (.inl i))) x).1 := by
  rw [h.isPart_late.chart_eq i ((h.isPart_late.domain_eq i).subset hx)]
  exact h.lt_late _

variable (c₁ : MarkedConnection X.atlas U₁ w₁) (β : MarkedConnection A' U' w')
  (c₂ : MarkedConnection Y.atlas U₂ w₂)

/-- The changes of frames of the bundle over the composite. -/
def frames (i j : Z.atlas.Index) : Coord 4 → Coord 4 → End3 :=
  joinFrames X.right.index Y.left.index c₁.bundle.transition c₂.bundle.transition
    β.bundle.transition (h.index.symm i) (h.index.symm j)

/-- The pieces of the lift over the composite. -/
def pieces : Set (Z.atlas.Index × Set (Coord 4)) :=
  (fun p => (h.index (.inl p.1), p.2)) '' c₁.spin.pieces ∪
    ((fun p => (h.index (.inr (.inl p.1)), p.2)) '' c₂.spin.pieces ∪
      (fun p => (h.index (.inr (.inr p.1)), {z | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ p.2})) ''
        β.spin.pieces)

/-- The unit quaternions of the lift over the composite. -/
def quaternions (p q : Z.atlas.Index × Set (Coord 4)) : Coord 4 → Coord 4 → ℍ[ℝ] :=
  joinFrames (fun p => (X.right.index p.1, {z | z 0 ∈ Ioi 1 ∧ spacePart z ∈ p.2}))
    (fun p => (Y.left.index p.1, {z | z 0 ∈ Iio 0 ∧ spacePart z ∈ p.2})) c₁.spin.lift c₂.spin.lift
      β.spin.lift (Sum.map (·, p.2) (Sum.map (·, p.2) (·, {x | timeCons 0 x ∈ p.2}))
        (h.index.symm p.1)) (Sum.map (·, q.2) (Sum.map (·, q.2) (·, {x | timeCons 0 x ∈ q.2}))
          (h.index.symm q.1))

variable {c₁ β c₂}

/-- The changes of frames in terms of the parts and the neck. -/
theorem frames_index (a b) : h.frames c₁ β c₂ (h.index a) (h.index b) = joinFrames X.right.index
    Y.left.index c₁.bundle.transition c₂.bundle.transition β.bundle.transition a b := by
  rw [frames, h.index.symm_apply_apply, h.index.symm_apply_apply]

/-- The lift in terms of the parts and the neck. -/
theorem quaternions_index (a b V V') : h.quaternions c₁ β c₂ (h.index a, V) (h.index b, V') =
    joinFrames (fun p => (X.right.index p.1, {z | z 0 ∈ Ioi 1 ∧ spacePart z ∈ p.2}))
      (fun p => (Y.left.index p.1, {z | z 0 ∈ Iio 0 ∧ spacePart z ∈ p.2})) c₁.spin.lift c₂.spin.lift
        β.spin.lift (Sum.map (·, V) (Sum.map (·, V) (·, {x | timeCons 0 x ∈ V})) a)
          (Sum.map (·, V') (Sum.map (·, V') (·, {x | timeCons 0 x ∈ V'})) b) := by
  rw [quaternions, h.index.symm_apply_apply, h.index.symm_apply_apply]

/-- **Near each point** the changes of frames are those of a marked bundle. -/
theorem hasLocalModels (h₁ : IsMarkedPullBack c₁ β (Ioi 1) X.right.index)
    (h₂ : IsMarkedPullBack c₂ β (Iio 0) Y.left.index) :
    HasLocalModels (h.frames c₁ β c₂) (h.pieces c₁ β c₂) (h.quaternions c₁ β c₂) := by
  have hQ (i V) (hV : (h.index (.inr (.inr i)), V) ∈ h.pieces c₁ β c₂) :
      ∃ D, (i, D) ∈ β.spin.pieces ∧ {z | z 0 ∈ Ioo (-1) 1 ∧ spacePart z ∈ D} = V := by
    simpa [pieces] using hV
  have hm {i : A'.Index} {x} (hx : x ∈ Z.atlas.domain (h.index (.inr (.inr i)))) :
      ((Z.atlas.chart (h.index (.inr (.inr i))) x).1 < h.middle 0 → x 0 ∈ Ioo (-1) 0) ∧
        (h.middle 0 < (Z.atlas.chart (h.index (.inr (.inr i))) x).1 → x 0 ∈ Ioo 0 1) := by
    rw [h.isPiece_middle.domain_eq] at hx
    obtain ⟨hs, hx⟩ := hx
    rw [chart_of_isPiece h.isPiece_middle hs hx, Prod.map]
    rcases lt_trichotomy (x 0) 0 with h1 | h1 | h1
    · exact ⟨fun _ => ⟨hs.1, h1⟩, fun h2 => absurd h2 (h.middle_lt ⟨hs.1, h1⟩).not_gt⟩
    · exact ⟨fun h2 => absurd h2 (h1 ▸ lt_irrefl _), fun h2 => absurd h2 (h1 ▸ lt_irrefl _)⟩
    · exact ⟨fun h2 => absurd h2 (h.lt_middle ⟨h1, hs.2⟩).not_gt, fun _ => ⟨h1, hs.2⟩⟩
  intro m
  rcases lt_trichotomy m.1 (h.middle 0) with h3 | h3 | h3
  · refine ⟨_, _, _, _, _, _, _, _, _, _, isLocalModel_side h.isPart_early h.isPiece_middle
      (X.right.isPiece isOpen_Ioi) (a := 1) (isOpen_Ioo (a := (-1 : ℝ)) (b := 0))
        (fun h => lt_irrefl _ h.2)
          (fun s hs => ⟨⟨hs.1, hs.2.trans one_pos⟩, one_lt_two.trans (h.middle_eq_early hs).1,
            (h.middle_eq_early hs).2.symm⟩)
            (fun j x hx e => ?_) h₁ ?_ (fun i V hV => by simpa [pieces] using hV) hQ ?_⟩
    · subst e
      obtain ⟨i | i | i, rfl⟩ := h.index.surjective j
      · exact .inl ⟨i, rfl⟩
      · exact absurd (h.lt_chart_late hx) h3.not_gt
      · exact .inr ⟨i, rfl, (hm hx).1 h3⟩
    · rintro (i | i) (j | j) <;> exact h.frames_index _ _
    · rintro (i | i) (j | j) V V' <;> exact h.quaternions_index _ _ _ _
  · refine ⟨_, _, _, _, _, _, _, _, _, _, isLocalModel_neck (β := β) h.isPiece_middle
      (fun j x hx e => ?_) (fun i j x y => congrFun₂ (h.frames_index _ _) x y) hQ
        fun i j V V' x y => congrFun₂ (h.quaternions_index _ _ _ _) x y⟩
    subst e
    obtain ⟨i | i | i, rfl⟩ := h.index.surjective j
    exacts [absurd h3 (h.chart_early_lt hx).ne, absurd h3 (h.lt_chart_late hx).ne', ⟨i, rfl⟩]
  · refine ⟨_, _, _, _, _, _, _, _, _, _, isLocalModel_side h.isPart_late h.isPiece_middle
      (Y.left.isPiece isOpen_Iio) (a := 0) (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
        (fun h => lt_irrefl _ h.1)
          (fun s hs => (zero_sub s⁻¹).symm ▸ ⟨⟨neg_one_lt_zero.trans hs.1, hs.2⟩,
            (h.middle_eq_late hs).1.trans neg_one_lt_zero, (h.middle_eq_late hs).2.symm⟩)
            (fun j x hx e => ?_) h₂ ?_ (fun i V hV => by simpa [pieces] using hV) hQ ?_⟩
    · subst e
      obtain ⟨i | i | i, rfl⟩ := h.index.surjective j
      · exact absurd (h.chart_early_lt hx) h3.not_gt
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨i, rfl, (hm hx).2 h3⟩
    · rintro (i | i) (j | j) <;> exact h.frames_index _ _
    · rintro (i | i) (j | j) V V' <;> exact h.quaternions_index _ _ _ _

end Composite

end FurtherProofs.FoamMaps

/-
Bounds of the pushed forward weights on patches.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeQuotient
import Canon.Lemmas.GaugeAnalysis.CritFinite.IntertwinerBounds
import Canon.Lemmas.GaugeAnalysis.CritFinite.PushBoundsFormula

/-!
# Bounds of pushed forward weights

Over a sequence of bundles with frames on the patches, the one-forms dual to cut-off weights are,
in the frames, bounded to the order to which the weights in the frames are bounded on the boxes and
the changes of frames on the overlaps are.  The same holds for quotients of differences by scalars;
without frames the values are bounded where the weights are.

## Main definitions

* `GaugeAnalysis.TorusBox.gaugedWeight`: a weight in the frame of the patch of a box.

## Main results

* `GaugeAnalysis.Patch.isBoundedFamily_boxTerm`: the summands of the formula.
* `GaugeAnalysis.isBoundedFamily_gaugedPush`, `GaugeAnalysis.isBoundedFamily_gaugedPush_sub`: the bounds in
  frames.
* `GaugeAnalysis.isBoundedFamily_push`, `GaugeAnalysis.isBoundedFamily_push_sub`: the bounds of the values.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {q : ℝ × Coord 2 → M}

/-- A weight along a box, conjugated into the frame `v` of the patch of the box. -/
def TorusBox.gaugedWeight (b : TorusBox A q) (Φ : ℝ × Coord 2 → A.Index → Coord 3 → End3)
    (v : Coord 3 → End3) (p : ℝ × Coord 2) : End3 :=
  star (v (b.lift p)) * Φ p b.patch.index (b.patch.toFun (b.lift p)) * v (b.lift p)

variable [IsManifold I ∞ M]

namespace Patch

variable (a : Patch A) {τ : Type*} {k : ℕ}

/-- The changes of smooth fields of rotations are bounded. -/
theorem isBoundedFamily_frameChange (b : Patch A) {P : τ → BifoldBundle A}
    {u : τ → Patch A → Coord 3 → End3} {r : ℝ} (hr : r ≤ 1)
    (hua : ∀ t, ContDiffOn ℝ ∞ (u t a) (cube 3 1) ∧ ∀ x ∈ cube 3 1, IsRotation (u t a x))
    (hub : ∀ t, ContDiffOn ℝ ∞ (u t b) (cube 3 1) ∧ ∀ x ∈ cube 3 1, IsRotation (u t b x)) :
    IsBoundedFamily 0 (fun t => a.frameChange b (P t) (u t)) (a.overlap b r hr).set :=
  .of_norm_le (a.overlap b r hr).isOpen_set
    (fun t => ((a.overlap b 1 le_rfl).contDiffOn_change (hua t).1 (hub t).1).mono
      (a.overlap_mono b hr le_rfl)) (C := 1)
    fun t _ hx => norm_le_one_of_isRotation ((a.overlap b 1 le_rfl).isRotation_change (hua t).2
      (hub t).2 (a.overlap_mono b hr le_rfl hx))

variable [T2Space M]

/-- **The summands of the formula.**  A fixed coefficient, a weight on the box and factors on the
overlap, bounded to some order, give a product bounded to that order on the cube. -/
theorem isBoundedFamily_boxTerm (b : TorusBox A q) {C : Set (ℝ × Coord 2)} (hC : IsCompact C)
    (hCb : C ⊆ b.set) {c : Coord 3 → ℝ} (hc : ContDiffOn ℝ ∞ c a.source)
    (hc0 : ∀ x, a.point x ∉ q '' C → c x = 0) {r r' : ℝ} (hr : r ≤ r') (hr' : r' ≤ 1)
    (h2 : 1 / 2 ≤ r') {W : τ → ℝ × Coord 2 → End3} (hW : IsBoundedFamily k W b.set)
    {G G' : τ → Coord 3 → End3} (hG : IsBoundedFamily k G (a.overlap b.patch r' hr').set)
    (hG' : IsBoundedFamily k G' (a.overlap b.patch r' hr').set) :
    IsBoundedFamily k
      (fun t x => c x • (G t x * W t (b.inv (a.overlapMap b.patch x)) * G' t x)) (cube 3 r) := by
  obtain ⟨V, hV, hCV, hVb, hVc⟩ := exists_open_between_and_isCompact_closure hC b.isOpen_set hCb
  have hVs : V ⊆ b.set := subset_closure.trans hVb
  have hliftV : IsOpen (b.lift '' V) := by
    rw [show b.lift '' V = b.lift '' b.set ∩ b.inv ⁻¹' V from Subset.antisymm
      (fun y => by
        rintro ⟨p, hp, rfl⟩
        exact ⟨mem_image_of_mem _ (hVs hp), by rwa [mem_preimage, b.inv_lift p (hVs hp)]⟩)
      fun y => by
        rintro ⟨⟨p, hp, rfl⟩, hpV⟩
        rw [mem_preimage, b.inv_lift p hp] at hpV
        exact mem_image_of_mem _ hpV]
    exact b.contDiffOn_inv.continuousOn.isOpen_inter_preimage b.isOpen_image hV
  have hqV : IsOpen (q '' V) := by
    rw [← b.image_point hVs]
    exact b.patch.isOpen_image hliftV ((image_mono hVs).trans b.image_subset_source)
  have hr1 : r ≤ 1 := hr.trans hr'
  have hcube : closure (cube 3 r) ⊆ a.source :=
    (closure_mono (cube_mono hr1)).trans a.closure_subset
  set D : Set (Coord 3) := cube 3 r ∩ a.point ⁻¹' (q '' V)
  have hD : IsOpen D :=
    (a.continuousOn_point.mono (a.cube_subset hr1)).isOpen_inter_preimage (isOpen_cube r) hqV
  set K : Set (Coord 3) := closure (cube 3 r) ∩ a.point ⁻¹' (q '' closure V)
  have hclV : IsCompact (q '' closure V) := by
    rw [← b.image_point hVb]
    exact (b.isCompact_image hVc hVb).image_of_continuousOn
      (b.patch.continuousOn_point.mono ((image_mono hVb).trans b.image_subset_source))
  have hK : IsCompact K := (isCompact_closure_cube r).of_isClosed_subset
    ((a.continuousOn_point.mono hcube).preimage_isClosed_of_isClosed isClosed_closure
      hclV.isClosed) inter_subset_left
  have hDK : D ⊆ K := inter_subset_inter subset_closure (preimage_mono (image_mono subset_closure))
  set O : Set (Coord 3) := a.source ∩ a.point ⁻¹' (q '' b.set)
  have hO : IsOpen O :=
    a.continuousOn_point.isOpen_inter_preimage a.isOpen_source b.isOpen_image_map
  have hKO : K ⊆ O := fun x hx => ⟨hcube hx.1, image_mono hVb hx.2⟩
  have hmap : ContDiffOn ℝ ∞ (fun x => b.inv (a.overlapMap b.patch x)) O := by
    refine b.contDiffOn_inv.comp ((a.contDiffOn_overlapMap b.patch).mono fun x hx => ⟨hx.1, ?_⟩)
      fun x hx => ?_
    · rw [mem_preimage]
      exact image_mono b.image_subset_source
        (show a.point x ∈ b.patch.point '' (b.lift '' b.set) by
          rw [b.image_point subset_rfl]; exact hx.2)
    · obtain ⟨p, hp, -, hmap⟩ := b.overlapMap_mem hx.2
      exact hmap ▸ mem_image_of_mem _ hp
  have hDV : MapsTo (fun x => b.inv (a.overlapMap b.patch x)) D b.set := fun x hx => by
    obtain ⟨p, hp, -, hpm⟩ := b.overlapMap_mem (image_mono hVs hx.2)
    show b.inv (a.overlapMap b.patch x) ∈ b.set
    rw [hpm, b.inv_lift p hp]
    exact hp
  have hDo : D ⊆ (a.overlap b.patch r' hr').set := fun x hx => by
    refine ⟨cube_mono hr hx.1, ?_⟩
    obtain ⟨p, hp, hpx⟩ := hx.2
    exact ⟨b.lift p, cube_mono h2 (b.mapsTo (hVs hp)), (b.point_eq p (hVs hp)).trans hpx⟩
  refine ((IsBoundedFamily.of_smooth hD a.isOpen_source hc hK hDK (inter_subset_left.trans hcube)
    ).bilinear (((hG.mono hD hDo).mul (hW.comp_right hD hO hmap hK hDK hKO hDV)).mul
      (hG'.mono hD hDo)) (ContinuousLinearMap.lsmul ℝ ℝ)).of_zero_outside (isOpen_cube r)
        fun t x hx hxD => ?_
  have hqC : IsClosed (q '' C) := by
    rw [← b.image_point hCb]
    exact ((b.isCompact_image hC hCb).image_of_continuousOn
      (b.patch.continuousOn_point.mono ((image_mono hCb).trans b.image_subset_source))).isClosed
  filter_upwards [(a.continuousOn_point.continuousAt
    (a.isOpen_source.mem_nhds (a.cube_subset hr1 hx))).preimage_mem_nhds
      (hqC.isOpen_compl.mem_nhds fun h => hxD ⟨hx, image_mono hCV h⟩)] with y hy
  show c y • _ = (0 : End3)
  rw [hc0 y hy]
  exact zero_smul ℝ _

omit [T2Space M] in
/-- A summand of the formula in frames. -/
theorem gauged_boxTerm (b : TorusBox A q) (P : BifoldBundle A)
    (Φ : ℝ × Coord 2 → A.Index → Coord 3 → End3) {u : Patch A → Coord 3 → End3}
    (hu : ∀ y ∈ cube 3 1, IsRotation (u b.patch y)) {x : Coord 3} {c : ℝ}
    (hc : a.point x ∉ q '' b.set → c = 0) :
    star (u a x) * (c • (star (P.transition a.index b.patch.index (a.toFun x)
          (b.patch.toFun (a.overlapMap b.patch x))) *
        Φ (b.inv (a.overlapMap b.patch x)) b.patch.index
          (b.patch.toFun (a.overlapMap b.patch x)) *
        P.transition a.index b.patch.index (a.toFun x)
          (b.patch.toFun (a.overlapMap b.patch x)))) * u a x =
      c • (star (a.frameChange b.patch P u x) *
        b.gaugedWeight Φ (u b.patch) (b.inv (a.overlapMap b.patch x)) *
          a.frameChange b.patch P u x) := by
  by_cases hb : a.point x ∈ q '' b.set
  · obtain ⟨p, hp, -, hmap⟩ := b.overlapMap_mem hb
    have h1 := mul_star_of_isRotation (hu _ (cube_mono (by norm_num) (b.mapsTo hp)))
    have hg : a.frameChange b.patch P u x = star (u b.patch (b.lift p)) *
        P.transition a.index b.patch.index (a.toFun x) (b.patch.toFun (b.lift p)) * u a x := by
      show star (u b.patch (a.overlapMap b.patch x)) * P.transition a.index b.patch.index
        (a.toFun x) (b.patch.toFun (a.overlapMap b.patch x)) * u a x = _
      rw [hmap]
    rw [hg, hmap, b.inv_lift p hp, TorusBox.gaugedWeight]
    simp only [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [star_mul, star_star, mul_assoc]
    simp only [← mul_assoc (u b.patch (b.lift p)) (star (u b.patch (b.lift p))), h1, one_mul]
  · simp [hc hb]

end Patch

variable [T2Space M] {τ : Type*} {ι : Type*} [Fintype ι] (g : BifoldMetric A)
  (b : ι → TorusBox A q) {ρ : ℝ × Coord 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
  (hρc : HasCompactSupport ρ) (hcover : tsupport ρ ⊆ ⋃ i, (b i).set)
  {P : τ → BifoldBundle A} {Φ Φ' : τ → ℝ × Coord 2 → A.Index → Coord 3 → End3}
  {O : Set (ℝ × Coord 2)} (hbO : ∀ i, (b i).set ⊆ O)
  (hw : ∀ t, IsTorusWeight (P t) q O (Φ t)) {ν ν' : τ → FrameOneForm A}
  (hν : ∀ t, IsPushForm g (P t) q ρ (Φ t) (ν t))
  (a : Patch A) {k : ℕ} {r r' : ℝ}

include hρ hρc hcover hbO hw hν

/-- **Pushed weights in frames are bounded to the order of the weights and the changes.** -/
theorem isBoundedFamily_gaugedPush (hr : r ≤ r') (hr' : r' ≤ 1) (h2 : 1 / 2 ≤ r')
    {u : τ → Patch A → Coord 3 → End3}
    (hu : ∀ t i, ∀ y ∈ cube 3 1, IsRotation (u t (b i).patch y))
    (hW : ∀ i, IsBoundedFamily k
      (fun t => (b i).gaugedWeight (Φ t) (u t (b i).patch)) (b i).set)
    (hG : ∀ i, IsBoundedFamily k (fun t => a.frameChange (b i).patch (P t) (u t))
      (a.overlap (b i).patch r' hr').set) (l : Fin 3) :
    IsBoundedFamily k (fun t => a.gaugedValue (ν t) (u t a) l) (cube 3 r) := by
  obtain ⟨C, c, hC, hc, hf⟩ := exists_pushFormula g b hρ hρc hcover
  refine (IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun i _ =>
    a.isBoundedFamily_boxTerm (b i) (hC i).1 (hC i).2 (hc i a l).1 (hc i a l).2 hr hr' h2 (hW i)
      ((hG i).clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap) (hG i)).congr
        fun t x hx => ?_
  have hxs := a.cube_subset (hr.trans hr') hx
  show star (u t a x) * ν t a.index (a.toFun x) l * u t a x = _
  rw [hf (P t) O (Φ t) (hw t) hbO (ν t) (hν t) a x hxs l, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => a.gauged_boxTerm (b i) (P t) (Φ t) (hu t i)
    fun h => (hc i a l).2 x fun h' => h (image_mono (hC i).2 h')

/-- **Quotients of differences of pushed weights in frames.** -/
theorem isBoundedFamily_gaugedPush_sub
    (hw' : ∀ t, IsTorusWeight (P t) q O (Φ' t))
    (hν' : ∀ t, IsPushForm g (P t) q ρ (Φ' t) (ν' t)) (s : τ → ℝ)
    (hr : r ≤ r') (hr' : r' ≤ 1) (h2 : 1 / 2 ≤ r')
    {u u' : τ → Patch A → Coord 3 → End3}
    (hu : ∀ t i, ∀ y ∈ cube 3 1, IsRotation (u t (b i).patch y))
    (hu' : ∀ t i, ∀ y ∈ cube 3 1, IsRotation (u' t (b i).patch y))
    (hW : ∀ i, IsBoundedFamily k
      (fun t => (b i).gaugedWeight (Φ t) (u t (b i).patch)) (b i).set)
    (hW' : ∀ i, IsBoundedFamily k
      (fun t => (b i).gaugedWeight (Φ' t) (u' t (b i).patch)) (b i).set)
    (hdW : ∀ i, IsBoundedFamily k (fun t p => s t •
      ((b i).gaugedWeight (Φ' t) (u' t (b i).patch) p -
      (b i).gaugedWeight (Φ t) (u t (b i).patch) p)) (b i).set)
    (hG : ∀ i, IsBoundedFamily k (fun t => a.frameChange (b i).patch (P t) (u t))
      (a.overlap (b i).patch r' hr').set)
    (hG' : ∀ i, IsBoundedFamily k (fun t => a.frameChange (b i).patch (P t) (u' t))
      (a.overlap (b i).patch r' hr').set)
    (hdG : ∀ i, IsBoundedFamily k (fun t x => s t • (a.frameChange (b i).patch (P t) (u' t) x -
      a.frameChange (b i).patch (P t) (u t) x)) (a.overlap (b i).patch r' hr').set) (l : Fin 3) :
    IsBoundedFamily k (fun t x => s t • (a.gaugedValue (ν' t) (u' t a) l x -
      a.gaugedValue (ν t) (u t a) l x)) (cube 3 r) := by
  obtain ⟨C, c, hC, hc, hf⟩ := exists_pushFormula g b hρ hρc hcover
  set σ := (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap
  refine (IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun i _ =>
    ((a.isBoundedFamily_boxTerm (b i) (hC i).1 (hC i).2 (hc i a l).1 (hc i a l).2 hr hr' h2
      (hW' i) ((hdG i).clm σ) (hG' i)).add
    ((a.isBoundedFamily_boxTerm (b i) (hC i).1 (hC i).2 (hc i a l).1 (hc i a l).2 hr hr' h2
      (hdW i) ((hG i).clm σ) (hG' i)).add
    (a.isBoundedFamily_boxTerm (b i) (hC i).1 (hC i).2 (hc i a l).1 (hc i a l).2 hr hr' h2
      (hW i) ((hG i).clm σ) (hdG i))))).congr fun t x hx => ?_
  have hxs := a.cube_subset (hr.trans hr') hx
  have hz : ∀ i, a.point x ∉ q '' (b i).set → c i a l x = 0 := fun i h =>
    (hc i a l).2 x fun h' => h (image_mono (hC i).2 h')
  show s t • (star (u' t a x) * ν' t a.index (a.toFun x) l * u' t a x -
    star (u t a x) * ν t a.index (a.toFun x) l * u t a x) = _
  rw [hf (P t) O (Φ t) (hw t) hbO (ν t) (hν t) a x hxs l,
    hf (P t) O (Φ' t) (hw' t) hbO (ν' t) (hν' t) a x hxs l, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a.gauged_boxTerm (b i) (P t) (Φ' t) (hu' t i) (hz i),
    a.gauged_boxTerm (b i) (P t) (Φ t) (hu t i) (hz i), ← smul_sub, smul_comm]
  show _ = c i a l x • _ + (c i a l x • _ + c i a l x • _)
  rw [← smul_add, ← smul_add]
  congr 1
  simp only [σ, ContinuousLinearEquiv.coe_coe, starL'_apply, star_smul, star_trivial, star_sub,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← smul_add]
  congr 1
  abel

/-- **The values of pushed weights are bounded where the weights are.** -/
theorem isBoundedFamily_push (hr : r ≤ 1)
    (hW : ∀ i, IsBoundedFamily 0
      (fun t p => Φ t p (b i).patch.index ((b i).patch.toFun ((b i).lift p))) (b i).set)
    (l : Fin 3) :
    IsBoundedFamily 0 (fun t x => ν t a.index (a.toFun x) l) (cube 3 r) := by
  have h1 : ∀ y ∈ cube 3 1, IsRotation ((fun _ => 1 : Coord 3 → End3) y) :=
    fun _ _ => ⟨by simp, det_one_end⟩
  refine (isBoundedFamily_gaugedPush g b hρ hρc hcover hbO hw hν a hr le_rfl (by norm_num)
    (u := fun _ _ _ => 1) (fun _ _ => h1) (fun i => (hW i).congr fun t p _ => ?_) (fun i =>
      a.isBoundedFamily_frameChange _ le_rfl (fun _ => ⟨contDiffOn_const, h1⟩)
        fun _ => ⟨contDiffOn_const, h1⟩) l).congr fun t x _ => ?_
  · simp [TorusBox.gaugedWeight]
  · show _ = star (1 : End3) * _ * 1
    simp

/-- **Quotients of differences of the values.** -/
theorem isBoundedFamily_push_sub (hr : r ≤ 1) (hw' : ∀ t, IsTorusWeight (P t) q O (Φ' t))
    (hν' : ∀ t, IsPushForm g (P t) q ρ (Φ' t) (ν' t)) (s : τ → ℝ)
    (hW : ∀ i, IsBoundedFamily 0
      (fun t p => Φ t p (b i).patch.index ((b i).patch.toFun ((b i).lift p))) (b i).set)
    (hW' : ∀ i, IsBoundedFamily 0
      (fun t p => Φ' t p (b i).patch.index ((b i).patch.toFun ((b i).lift p))) (b i).set)
    (hdW : ∀ i, IsBoundedFamily 0 (fun t p => s t •
      (Φ' t p (b i).patch.index ((b i).patch.toFun ((b i).lift p)) -
        Φ t p (b i).patch.index ((b i).patch.toFun ((b i).lift p)))) (b i).set)
    (l : Fin 3) :
    IsBoundedFamily 0 (fun t x => s t • (ν' t a.index (a.toFun x) l - ν t a.index (a.toFun x) l))
      (cube 3 r) := by
  have h1 : ∀ y ∈ cube 3 1, IsRotation ((fun _ => 1 : Coord 3 → End3) y) :=
    fun _ _ => ⟨by simp, det_one_end⟩
  have hG : ∀ i, IsBoundedFamily 0
      (fun t => a.frameChange (b i).patch (P t) fun _ _ => 1) (a.overlap
      (b i).patch 1 le_rfl).set :=
    fun i => a.isBoundedFamily_frameChange _ le_rfl (fun _ => ⟨contDiffOn_const, h1⟩)
      fun _ => ⟨contDiffOn_const, h1⟩
  refine (isBoundedFamily_gaugedPush_sub g b hρ hρc hcover hbO hw hν a hw' hν' s hr le_rfl
    (by norm_num)
    (u := fun _ _ _ => 1) (u' := fun _ _ _ => 1) (fun _ _ => h1) (fun _ _ => h1)
    (fun i => (hW i).congr fun t p _ => ?_) (fun i => (hW' i).congr fun t p _ => ?_)
    (fun i => (hdW i).congr fun t p _ => ?_) hG hG (fun i =>
      (IsBoundedFamily.const (a.overlap (b i).patch 1 le_rfl).isOpen_set 0).congr fun t x _ => by
        simp) l).congr fun t x _ => ?_
  · simp [TorusBox.gaugedWeight]
  · simp [TorusBox.gaugedWeight]
  · simp [TorusBox.gaugedWeight]
  · show _ = s t • (star (1 : End3) * _ * 1 - star (1 : End3) * _ * 1)
    simp

end GaugeAnalysis

end

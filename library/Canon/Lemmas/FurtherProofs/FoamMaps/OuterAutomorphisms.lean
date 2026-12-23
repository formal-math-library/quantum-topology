/-
Automorphisms of marked bundles over composites of foams without some points.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.NearCurve
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceIso
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion

/-!
# Automorphisms over composites without some points

Over a composite of two foams without some points an automorphism of a marked bundle is one of the
marked bundle on the neck, if it is so on the ends.  For the marked region can be moved to an end.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.slice_eq`: the slices of isomorphisms over an open set.
* `FurtherProofs.Orbifold.Official.IsPiece.IsProduct.turn_map`: the fibres over a product piece.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isIsoOver`: automorphisms without some
  points.
* `FurtherProofs.FoamMaps.Composite.comp_mem_endGroup`: automorphisms on the neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (imTurn_quaternionTurn quaternionTurn_mul
  quaternionTurn_mul_apply)

noncomputable section

namespace FurtherProofs

namespace Orbifold.Official

/-- An isomorphism of lifts only uses the rotations at the regular points. -/
private theorem isCompatible_congr_of_regular {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S U U' V : Set M} {A : BifoldAtlas n I M S}
    {P Q : BifoldBundle A} {L : SpinLift P U} {L' : SpinLift Q U'} {τ τ' : FrameZeroForm A}
    (h : L.IsCompatible L' V τ) (he : ∀ i x, A.IsRegularPoint i x → τ i x = τ' i x) :
    L.IsCompatible L' V τ' := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨u, fun p hp q hq x hx y hy e hm => ?_, h2, h3⟩
  rw [← he _ _ ((L.isOpen_piece p hp).2 x hx).1]
  exact h1 p hp q hq x hx y hy e hm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {g : BifoldMetric A}
  {P : BifoldBundle A}

/-- **The slices of an isomorphism** over an open set are known at the regular points if they are so
on the fibres over the orbifold. -/
theorem IsPiece.slice_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] [LindelofSpace M] [T2Space M] {S : Set M} {A' : BifoldAtlas 3 J M S}
    {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W} {k : A'.Index → A.Index}
    {Q : BifoldBundle A'} (h : IsPiece g g' T c k) (hP : IsPullBack P Q T k) {O : Set W}
    {τ : FrameZeroForm A} (hτ : IsIsoOver P P O τ) {σ : FrameZeroForm A'} (hσ : Q.IsBundleIso Q σ)
    {t : ℝ} (ht : t ∈ T) {i : A'.Index} {x : Coord 3} (hx : A'.IsRegularPoint i x)
    (hO : c (t, A'.chart i x) ∈ O)
    (hv : ∀ v, turn τ (c (t, A'.chart i x)) (pieceTurn P k (t, A'.chart i x) v) =
      pieceTurn P k (t, A'.chart i x) (turn σ (A'.chart i x) v)) :
    τ (k i) (timeCons t x) = σ i x := by
  have hz := isRegularPoint_chosen hx
  have h0 := chart_chosen i x
  set z := chosen i x
  have h2 {j y} (hy : A'.IsRegularPoint j y) : A.IsRegularPoint (k j) (timeCons t y) :=
    ⟨h.timeCons_mem ht hy.1, h.isFree_iff.2 hy.2⟩
  have h3 : A.chart (k z.index) (timeCons t z.coord) = c (t, A'.chart i x) :=
    (h.chart_timeCons _ ht hz.1).trans (congrArg (fun y => c (t, y)) h0)
  obtain ⟨U, f, hf, hU, hfx, hfr⟩ := exists_isFrameChange_toChosen P (h2 hz).1
  have hc := isRegularPoint_chosen (h2 hz)
  have h4 := hτ.transition_mul (h2 hz) hc (chart_chosen _ _).symm (h3 ▸ hO)
  rw [← hfx, ← hf.apply_eq hU (h2 hz).2, hfx, hfr] at h4
  have h5 := hfr ▸ hf.isRotation hU
  have h6 : τ (k z.index) (timeCons t z.coord) = σ z.index z.coord := by
    refine rotation_left_cancel h5 (h4.trans ?_)
    have h7 := hσ.2.1 _ _ hz.1
    have h8 := hτ.isRotation hc.1 ((chart_chosen (k z.index) _).trans h3 ▸ hO)
    rw [← imTurn_quaternionTurn (isRotation_mul h8 h5), ← imTurn_quaternionTurn
      (isRotation_mul h5 h7)]
    refine congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => InstantonKnot.Official.imTurn U)
      (LinearIsometryEquiv.ext fun v => ?_)
    rw [quaternionTurn_mul_apply h8 h5, quaternionTurn_mul_apply h5 h7]
    have h9 := hv v
    rw [← h3] at h9
    exact h9
  have h7 := hτ.transition_mul (h2 hz) (h2 hx) (h3.trans (h.chart_timeCons _ ht hx.1).symm)
    (h3 ▸ hO)
  rw [hP _ _ _ _ hz hx h0 t ht, h6, hσ.2.2 _ _ _ _ hz hx h0] at h7
  have h8 := congrArg (· * star (Q.transition z.index i z.coord x)) h7
  simpa only [mul_assoc, mul_star_of_isRotation (Q.isRotation _ _ _ _ hz hx h0), mul_one]
    using h8.symm

variable {κ : Type*} {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ} {m : D.Model ho hA S δ}

/-- At the regular points of a piece on which the model is a product the fibres are those of the
slices. -/
theorem IsPiece.IsProduct.turn_map {N' : BifoldSlice} {T : Set ℝ} {c : ℝ × N'.Space → W}
    {k : N'.atlas.Index → A.Index} {h : IsPiece g N'.metric T c k} (hm : h.IsProduct m)
    {q : ℝ × N'.Slice} (hq : q.1 ∈ T) (hR : (h.map q : W) ∉ R) :
    m.turn (h.map q) = pieceTurn P k q := by
  refine eq_of_im (m.isBundleMap.map_mul _) (quaternionTurn_mul _) fun v hv => ?_
  obtain ⟨σ, h1, h2⟩ := exists_toSection_eq g ho hA m.isConnection
    ((lift_mem_regular_iff_notMem _).2 hR)
    ((InstantonKnot.re_apply_of_map_mul (m.isBundleMap.map_mul _) v).trans hv)
  have h3 := hm.readSection_map h1 hq
  rw [BifoldEnds.Model.readSection, h2, LinearIsometryEquiv.symm_apply_apply] at h3
  rw [← h2, h.toSection_eq h1 hq, ← h3]

variable {ι : Type*} {N₀ : ι → SliceDatum (𝓡 3)} {q : ι → Bifold A} {O : Opens (Bifold A)}
  {K : Set (Bifold A)} {j : OpenPartialHomeomorph O (Bifold A)}
  {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4} {F₀ : QuaternionBundle T₀}
  {W₀ : F₀.Ends (Sum.elim (fun e => (N e).datum (S e)) N₀) (Sum.elim ε fun _ => 1)}

/-- **Automorphisms without some points** are automorphisms of the bifold bundle there. -/
theorem BifoldEnds.Model.exists_isIsoOver (p : QuaternionBundle.Ends.Puncture W₀ m.ends j q K)
    (hj : ∀ y, j y = y) {V : O → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : V ∈ F₀.automorphisms) :
    ∃ τ, IsIsoOver P P (O : Set (Bifold A)) τ ∧ ∀ y : O, (y : Bifold A) ∉ K →
      (y : Bifold A) ∉ R → ∀ v, Official.turn τ y (m.turn y v) = m.turn y (V y v) := by
  obtain ⟨b, hb⟩ := hV
  have h1 := ((((m.isBundleMap.symm m.isIsometry.isPositive).trans
    (p.isBundleMap.symm p.isPositive)).trans hb).trans p.isBundleMap).trans m.isBundleMap
  have hs : j.source = univ := p.source_eq
  have h2 (y : O) : j.symm y = y := by
    conv_lhs => rw [← hj y]
    exact j.left_inv (hs ▸ mem_univ y)
  have h3 (y : O) : (y : Bifold A) ∈ j.target := hj y ▸ j.map_source (hs ▸ mem_univ y)
  obtain ⟨τ, hτ, h4⟩ := Official.exists_isIsoOver g ho hA m.isConnection m.isConnection h1.map_mul
    (j := ((((OpenPartialHomeomorph.refl (Bifold A)).symm.trans j.symm).trans (.refl O)).trans
      j).trans (.refl (Bifold A))) (fun x hx => j.right_inv hx.1.1.1.2) h1.isCovered O.isOpen
        fun x hx => ⟨⟨⟨⟨mem_univ _, h3 ⟨x, hx⟩⟩, mem_univ _⟩, hs ▸ mem_univ _⟩, mem_univ _⟩
  refine ⟨τ, hτ, fun y hy hr v => ?_⟩
  rw [h4 y y.2 ((lift_mem_regular_iff_notMem _).2 hr)]
  change m.turn (j (j.symm y)) (p.turn (j.symm y) (V (j.symm y) ((p.turn (j.symm y)).symm
    ((m.turn y).symm (m.turn y v))))) = _
  rw [h2, (p.eq_of_notMem (hj y ▸ hy)).1, hj, LinearIsometryEquiv.symm_apply_apply]
  rfl

end Orbifold.Official

namespace FoamMaps.Composite

open QuaternionBundle.Ends InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {h : Composite X Y Z}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hd : ∀ i, Convex ℝ (d.atlas.domain i)} {hZ : ∀ i, Convex ℝ (Z.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {γ : MarkedConnection d.atlas U'' w''} {c₁ : MarkedConnection X.atlas U₁ w₁}
  {c₂ : MarkedConnection Y.atlas U₂ w₂} {c : MarkedConnection Z.atlas U₃ w₃}
  {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T'' : SliceTerm (markedSlice d.metric d.isOriented hd γ).quaternions} {δ : ℝ}
  {m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') δ}
  {ι : Type} {N₀ : ι → SliceDatum (𝓡 3)} {q : ι → Bifold Z.atlas} {O : Opens (Bifold Z.atlas)}
  {K C : Set (Bifold Z.atlas)} {j : OpenPartialHomeomorph O (Bifold Z.atlas)}
  {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4} {F₀ : QuaternionBundle T₀}
  {W₀ : F₀.Ends (Sum.elim (fun e => (Z.slices ha hd α γ e).datum (Z.sliceTerm ha hd T T'' e)) N₀)
    (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1)}

/-- **Automorphisms without some points** keep the marking on the neck. -/
theorem comp_mem_endGroup (hc : h.IsJoined c₁ β c₂ c) (haf : Official.IsFree a)
    (hbf : Official.IsFree b) (hdf : Official.IsFree d) (hC : Z.IsMarkedRegion C)
    (hm : IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle m)
    (p : Puncture W₀ m.ends j q K) (hj : ∀ y, j y = y) (hqC : ∀ i, q i ∉ C) (hCK : Disjoint C K)
    (hK : ∀ y, h.isPiece_middle.map (0, y) ∉ K)
    {V : O → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : V ∈ W₀.symmetries (outerGroups N₀ (Z.endGroup ha hd α γ)))
    {s : Bifold b.atlas → O} (hs : ∀ y, j (s y) = h.isPiece_middle.map (0, y)) :
    (fun y => V (s y)) ∈ X.endGroup ha hb α β (.inr 0) := by
  obtain ⟨τ, hτ, h1⟩ := m.exists_isIsoOver p hj hV.1
  have hCO {x : Bifold Z.atlas} (hx : x ∈ C) : x ∈ O := by
    have h2 : x ∈ j.target := p.target_eq.ge fun ⟨i, hi⟩ => hqC i (hi ▸ hx)
    obtain ⟨y, -, rfl⟩ := j.image_source_eq_target.ge h2
    exact hj y ▸ y.2
  -- far out on the left
  obtain ⟨r, hr⟩ := hV.2
  obtain ⟨t, ht, ht0, hδ⟩ : ∃ t, r < -1 * t ∧ 0 < -1 * t ∧ 0 < -1 * t + (0 + δ) :=
    ⟨-(|r| + |δ| + 1), by linarith [le_abs_self r, abs_nonneg δ],
      by linarith [abs_nonneg r, abs_nonneg δ], by linarith [neg_abs_le δ, abs_nonneg r]⟩
  set t' := (Z.bifoldEnds ha hd hα hγ).time δ (.inl 0) t
  have ht' : 0 < -1 * t' :=
    hδ.trans_eq ((Z.bifoldEnds ha hd hα hγ).sign_mul_time δ (.inl 0) t).symm
  have ht1 : t' < 0 := by linarith
  obtain ⟨σ, hσ, h2⟩ := (Z.mem_endGroup_iff haf hdf (e := .inl 0)).1 (hr (.inl (.inl 0)) t ht)
  have h3 {i x} (hx : a.atlas.IsRegularPoint i x) : τ (Z.left.index i) (timeCons t' x) = σ i x := by
    let y : Bifold a.atlas := a.atlas.chart i x
    set o : O := (W₀.endAt (.inl (.inl 0))).map (t, y)
    have h4 : (o : Bifold Z.atlas) = (m.ends.endAt (.inl 0)).map (t, y) :=
      (hj _).symm.trans (p.apply_inl (.inl 0) (t, y) ht0)
    have h5 : (o : Bifold Z.atlas) = (t', (y : M)) := h4.trans (m.map_eq (.inl 0) (t, y) ht0)
    have h6 : (o : Bifold Z.atlas) ∈ C := h5 ▸ hC.mem_of_lt (.inl ht1)
    refine (Z.left.isPiece isOpen_Iio).slice_eq hα.1 hτ hσ.1 ht1 hx (h5 ▸ hCO h6) fun v => ?_
    have h7 : (y : M) ∉ S := fun h7 => (a.atlas.chart_mem_iff i x hx.1).1 h7 hx.2
    have h8 := h1 o (disjoint_left.1 hCK h6) (fun h8 => h7 (((Z.left.isPiece isOpen_Iio).mem_iff
      ht1).1 (h5 ▸ h8))) v
    rw [h4, m.turn_map (e := .inl 0) ht0 ht' h7, ← h4, h5] at h8
    exact h8.trans (congrArg (fun u => pieceTurn c.bundle Z.left.index (t', y) (u v))
      (congrFun h2 y).symm)
  -- the marked region is moved there
  have h4 : c.spin.IsCompatible c.spin (U₃ \ (S₃ ∪ w₃)) τ := by
    have h5 := (Z.left.isPiece isOpen_Iio).isCompatible_of_slice (τ := τ) (O := U \ (S ∪ w)) ht1
      hα.1 ⟨hα.2.1, hα.2.2.1⟩ ⟨hα.2.1, hα.2.2.1⟩ (fun hx hy e ⟨z, hz, hz'⟩ =>
        hτ.transition_mul hx hy e (hz' ▸ hCO (hC.mem_of_lt (.inl (hz.1 ▸ ht1)))))
          (subset_inter subset_rfl subset_rfl)
            (isCompatible_congr_of_regular hσ.2 fun i x hx => (h3 hx).symm)
    obtain ⟨f, hf, hfm, hf'⟩ := hC.exists_motion t'
    refine isCompatible_of_forall_nhds (isOpen_of_spinLift c.spin) (subset_inter subset_rfl
      subset_rfl) (fun x hx => ?_) h5 hf hfm (fun x hx => (hf' x hx).1) fun x hx =>
        ⟨_, ⟨(hf' x hx).2, ?_⟩, rfl⟩
    · obtain ⟨N, G, hN, hxN, hG⟩ := exists_isFrameOver_nhds c.bundle fun h6 => hx.2 (.inl h6)
      have h6 := hG.mono (inter_subset_left : N ∩ (O : Set (Bifold Z.atlas)) ⊆ N)
      exact h6.exists_isLiftedIso_nhds (hτ.isFrameOver inter_subset_right h6) (hN.inter O.isOpen)
        c.spin c.spin ⟨hxN, hCO (hC.subset hx.1)⟩ hx hx
    · have h6 := hfm (x := (1, x)) ⟨⟨zero_le_one, le_rfl⟩, hx⟩
      have h7 := Z.marking_left t' ht1
      rw [← Prod.mk.eta (p := f (1, x)), (hf' x hx).2] at h6
      exact ⟨h7.1.le h6.1, fun h8 => h6.2 (h8.imp ((Z.left.isPiece isOpen_Iio).mem_iff ht1).2
        fun h8 => h7.2.ge h8)⟩
  -- the neck
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have h5 (y) : (s y : Bifold Z.atlas) = h.isPiece_middle.map (0, y) := (hj _).symm.trans (hs y)
  have h6 : (fun y => V (s y)) ∈
      (markedSlice b.metric b.isOriented hb β).quaternions.automorphisms := by
    have h6 := QuaternionBundle.slice_mem_automorphisms (hm.agreesAlong.trans
      p.isIdentification.symm.agreesAlong).isCovered (t := 0) (fun y => ⟨⟨h0, mem_univ _⟩, hK y,
        hs y ▸ j.map_source (p.source_eq.ge (mem_univ _))⟩) hV.1
    refine (congrArg (· ∈ _) (funext fun y => congrArg V ?_)).mp h6
    exact (congrArg j.symm (hs y)).symm.trans (j.left_inv (p.source_eq.ge (mem_univ _)))
  obtain ⟨ν, hν, h7⟩ := exists_turn_eq h6
  refine (X.mem_endGroup_iff haf hbf (e := .inr 0)).2 ⟨ν, ⟨hν, isCompatible_congr_of_regular
    (h.isPiece_middle.isCompatible_slice h0 hc.isMarkedPullBack.1 hc.isMarkedPullBack.2
      hc.isMarkedPullBack.2 (isCompatible_mono ?_ h4)) fun i x hx => ?_⟩, h7⟩
  · rintro _ ⟨⟨t, y⟩, ⟨rfl, hy⟩, rfl⟩
    exact ⟨h.isStacked_marking.2.2.ge hy.1, fun h8 => hy.2 (h8.imp (h.isPiece_middle.mem_iff h0).1
      fun h8 => h.isStacked_dual.2.2.le h8)⟩
  · let y : Bifold b.atlas := b.atlas.chart i x
    have h8 : (h.isPiece_middle.map (0, y) : ℝ × M) ∉ S₃ := fun h8 =>
      (b.atlas.chart_mem_iff i x hx.1).1 ((h.isPiece_middle.mem_iff h0).1 h8) hx.2
    have h9 : h.isPiece_middle.map (0, y) ∈ O := h5 y ▸ (s y).2
    refine h.isPiece_middle.slice_eq hc.isMarkedPullBack.1 hτ hν h0 hx h9 fun v => ?_
    have h10 := h1 (s y) (h5 y ▸ hK y) (h5 y ▸ h8) v
    rw [h5, hm.turn_map h0 h8] at h10
    exact h10.trans (congrArg (fun u => pieceTurn c.bundle _ (0, y) (u v)) (congrFun h7 y).symm)

end FoamMaps.Composite

end FurtherProofs

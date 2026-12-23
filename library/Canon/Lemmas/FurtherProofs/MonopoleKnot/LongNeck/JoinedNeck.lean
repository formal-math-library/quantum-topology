/-
The perturbation of the slices on the neck between two joined ends.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluePerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# Perturbations on a manifold with a long neck

Perturbations on necks of a half of a four-manifold with a long neck are perturbations on necks of
the whole.  The perturbations of two ends which are joined become one perturbation, on a neck of
finite length.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.IsHalf Q Q' j s r`: on the half `j` the
  perturbation `Q` is `Q'`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.IsInner.exists_isHalf`: perturbations on inner
  necks of a half.
* `FurtherProofs.MonopoleKnot.IsNeckOf.exists_map`: the neck as a part of a cylinder.
* `FurtherProofs.MonopoleKnot.IsNeckOf.exists_neckTerm`: the perturbation of two joined ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open PropertyP (lateTime lateTime_lt_iff lateTime_pos_iff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {s : L → ℝ} {r : ℝ} {j : OpenPartialHomeomorph L M}

namespace SpincBundle.NeckTerm

/-- On the half `j` of a manifold with a neck of length `2 r` the perturbation `Q` is `Q'`. -/
structure IsHalf (Q : S.NeckTerm) (Q' : S'.NeckTerm) (j : OpenPartialHomeomorph L M) (s : L → ℝ)
    (r : ℝ) : Prop where
  mem_support {x : L} : s x < 2 * r → j x ∈ Q.support → x ∈ Q'.support
  term_eq {u : L → PairSpace} {v : M → PairSpace} {b : ℝ} {x : L} : b ≤ 2 * r →
    (∀ x, s x < b → u x = v (j x)) → s x < b → Q.term Q.weight v (j x) = Q'.term Q'.weight u x

variable {Q : S.NeckTerm} {Q' : S'.NeckTerm} {J : Set ℝ}

/-- Perturbations of the same slices at times which differ by `c`. -/
private theorem isHalf_of_shift {φ : OpenPartialHomeomorph (ℝ × Q'.datum.Slice) M} {h₁ h₂ h₃}
    (hQ : Q.toNeck = ⟨Q'.datum, J, φ, h₁, h₂, h₃⟩) (hj : j.source = {x | s x < 2 * r}) (c : ℝ)
    (h : ∀ t ∈ tsupport Q'.weight, ∀ y, s (Q'.map (t, y)) < 2 * r →
      t + c ∈ J ∧ φ (t + c, y) = j (Q'.map (t, y)) ∧ Q.weight (t + c) = Q'.weight t)
    (h' : ∀ t ∈ tsupport Q.weight, ∀ y, φ (t, y) ∈ j.target →
      t - c ∈ tsupport Q'.weight ∧ s (Q'.map (t - c, y)) < 2 * r)
    (hs : ∀ t ∈ tsupport Q'.weight, ∀ y y', s (Q'.map (t, y)) = s (Q'.map (t, y'))) :
    Q.IsHalf Q' j s r := by
  obtain ⟨n, β, h4, h5, h6⟩ := Q
  obtain rfl : n = _ := hQ
  have hm {x : L} (hx : s x < 2 * r)
      (hx' : j x ∈ NeckTerm.support ⟨⟨Q'.datum, J, φ, h₁, h₂, h₃⟩, β, h4, h5, h6⟩) :
      x ∈ Q'.support := by
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h7⟩ := hx'
    have hxj : x ∈ j.source := hj ▸ hx
    obtain ⟨h8, h9⟩ := h' t ht y (h7 ▸ j.map_source hxj)
    have h10 := (h _ h8 y h9).2.1
    rw [sub_add_cancel] at h10
    exact ⟨_, ⟨h8, mem_univ y⟩, j.injOn (hj.symm.subset h9) hxj (h10.symm.trans h7)⟩
  refine ⟨hm, fun {u v b x} hb hu hx => ?_⟩
  by_cases hx' : x ∈ Q'.support
  · obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hx'
    have h7 (y') : s (Q'.map (t, y')) < b := (hs t ht y' y).trans_lt hx
    obtain ⟨h8, h9, h10⟩ := h t ht y (hx.trans_le hb)
    have h11 : (t + c, y) ∈ φ.source := h₁ ▸ ⟨h8, mem_univ y⟩
    have h12 : (t, y) ∈ Q'.map.source := Q'.source_map ▸ ⟨Q'.tsupport_weight_subset ht, mem_univ y⟩
    have h13 : (Q'.datum.pathEquiv.symm fun p => v (φ p)).2 (t + c) = Q'.slice u t :=
      SliceDatum.slices_congr fun y' => (congrArg v (h t ht y' ((h7 y').trans_le hb)).2.1).trans
        (hu _ (h7 y')).symm
    rw [← h9]
    refine (if_pos (φ.map_source h11)).trans (Eq.trans ?_ (if_pos (Q'.map.map_source h12)).symm)
    rw [φ.left_inv h11, Q'.map.left_inv h12]
    exact congrArg₂ (· • ·) h10 (congrArg (fun z : MonopoleFloer.Field Q'.datum.Slice =>
      Q'.datum.pathEquiv (0, fun _ => z) (t, y)) (congrArg Q'.datum.perturbation h13))
  · rw [Q'.term_eq_zero u hx']
    exact NeckTerm.term_eq_zero _ v fun h7 => hx' (hm (hx.trans_le hb) h7)

/-- The same perturbation of the same slices, off the neck. -/
theorem isHalf_of_eq {φ : OpenPartialHomeomorph (ℝ × Q'.datum.Slice) M} {h₁ h₂ h₃}
    (hQ : Q.toNeck = ⟨Q'.datum, J, φ, h₁, h₂, h₃⟩) (hw : Q.weight = Q'.weight)
    (hj : j.source = {x | s x < 2 * r}) (hr : 0 < r)
    (h : ∀ t ∈ tsupport Q'.weight, ∀ y, φ (t, y) = j (Q'.map (t, y)))
    (hs : ∀ x ∈ Q'.support, s x = -1) : Q.IsHalf Q' j s r ∧ Q.support = j '' Q'.support := by
  have hs' {t} (ht : t ∈ tsupport Q'.weight) (y) : s (Q'.map (t, y)) = -1 :=
    hs _ ⟨_, ⟨ht, mem_univ y⟩, rfl⟩
  refine ⟨isHalf_of_shift hQ hj 0 (fun t ht y _ => ?_) (fun t ht y _ => ?_) fun t ht y y' =>
    (hs' ht y).trans (hs' ht y').symm, ?_⟩
  · rw [add_zero]
    exact ⟨(congrArg Neck.times hQ).subset (Q.tsupport_weight_subset (hw ▸ ht)), h t ht y,
      congrFun hw t⟩
  · rw [hw] at ht
    rw [sub_zero]
    exact ⟨ht, (hs' ht y).trans_lt (by linarith)⟩
  · obtain ⟨n, β, h4, h5, h6⟩ := Q
    obtain rfl : n = _ := hQ
    obtain rfl : β = _ := hw
    exact (image_congr fun p hp => h p.1 hp.1 p.2).trans (image_comp j Q'.map _)

/-- **Perturbations on inner necks** of a half are perturbations on inner necks of the whole. -/
theorem IsInner.exists_isHalf [T2Space M] (hQ' : Q'.IsInner)
    (hp : S'.plus.IsIdentification S.plus j) (hm : S'.minus.IsIdentification S.minus j)
    (hj : j.source = {x | s x < 2 * r}) (hr : 0 < r) (hs : ∀ x ∈ Q'.support, s x = -1) :
    ∃ Q : S.NeckTerm, Q.IsInner ∧ Q.IsHalf Q' j s r ∧ Q.support = j '' Q'.support := by
  set e := Q'.map.trans j
  let J : Set ℝ := {t | ∀ y, (t, y) ∈ e.source}
  have hJ : IsOpen J := by
    have h2 : J = (Prod.fst '' e.sourceᶜ)ᶜ := by
      ext t
      simp [J]
    exact h2 ▸ (isClosedMap_fst_of_compactSpace _ e.open_source.isClosed_compl).isOpen_compl
  have hs' {x} (hx : x ∈ Q'.support) : x ∈ j.source := hj ▸ (hs x hx).trans_lt (by linarith)
  have hJQ (t) (ht : t ∈ tsupport Q'.weight) : t ∈ J := fun y =>
    ⟨Q'.source_map.symm.subset ⟨Q'.tsupport_weight_subset ht, mem_univ y⟩,
      hs' ⟨_, ⟨ht, mem_univ y⟩, rfl⟩⟩
  have hc : IsClosed (j '' Q'.support) := (hQ'.isCompact_support.image_of_continuousOn
    (j.continuousOn.mono fun _ => hs')).isClosed
  let Q : S.NeckTerm :=
    { datum := Q'.datum
      times := J
      map := e.restrOpen (J ×ˢ univ) (hJ.prod isOpen_univ)
      source_map := inter_eq_right.2 fun p hp => hp.1 p.2
      isIdentification_plus := (Q'.isIdentification_plus.trans hp).restrOpen _
      isIdentification_minus := (Q'.isIdentification_minus.trans hm).restrOpen _
      weight := Q'.weight
      contDiff_weight := Q'.contDiff_weight
      tsupport_weight_subset := hJQ
      isClosed_image := (image_comp j Q'.map _) ▸ hc }
  refine ⟨Q, ⟨hQ'.isBounded_times.subset fun t ht => ?_, hQ'.ordConnected⟩,
    isHalf_of_eq (Q := Q) rfl rfl hj hr (fun _ _ _ => rfl) hs⟩
  obtain ⟨y⟩ : Nonempty Q'.datum.Slice := inferInstance
  exact (Q'.source_map ▸ (ht y).1 : (t, y) ∈ Q'.times ×ˢ univ).1

/-- The perturbation on the neck between two ends is near one of them that of the end. -/
private theorem isHalf_endTerm {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W' : S'.Ends N ε}
    {k : κ} {φ : OpenPartialHomeomorph (ℝ × (N k).Slice) M} {h₁ h₂ h₃}
    (hQ : Q.toNeck = ⟨N k, J, φ, h₁, h₂, h₃⟩) (hj : j.source = {x | s x < 2 * r}) (hr : 0 < r)
    (hs : ∀ t y, 0 < ε k * t → s (W'.map k (t, y)) = lateTime (ε k * t - 1)) (c : ℝ)
    (hw : ∀ t, Q.weight t =
      smoothTransition (ε k * (t - c) - 1) * smoothTransition (2 * r + 5 - ε k * (t - c)))
    (hφ : ∀ t y, ε k * t ∈ Ioo 0 (2 * r + 3) →
      t + c ∈ J ∧ φ (t + c, y) = j (W'.map k (t, y)))
    (hφ' : ∀ t ∈ J, ∀ y, φ (t, y) ∈ j.target → ε k * (t - c) ∈ Ioo 0 (2 * r + 3)) :
    Q.IsHalf (W'.endTerm k) j s r := by
  have hlt (t y) (ht : 0 < ε k * t) : s (W'.map k (t, y)) < 2 * r ↔ ε k * t < 2 * r + 3 := by
    rw [hs t y ht, lateTime_lt_iff (mul_pos two_pos hr)]
    constructor <;> intro h <;> linarith
  have h0 (t) (ht : t ∈ tsupport (W'.endTerm k).weight) : 0 < ε k * t :=
    (W'.endTerm k).tsupport_weight_subset ht
  refine isHalf_of_shift (Q' := W'.endTerm k) hQ hj c (fun t ht y h => ?_) (fun t ht y h => ?_)
    fun t ht y y' => (hs t y (h0 t ht)).trans (hs t y' (h0 t ht)).symm
  · have h1 := (hlt t y (h0 t ht)).1 h
    refine ⟨(hφ t y ⟨h0 t ht, h1⟩).1, (hφ t y ⟨h0 t ht, h1⟩).2, (hw _).trans ?_⟩
    rw [add_sub_cancel_right, smoothTransition.one_of_one_le (x := 2 * r + 5 - ε k * t)
      (by linarith), mul_one]
    rfl
  · have h2 := hφ' t ((congrArg Neck.times hQ).subset (Q.tsupport_weight_subset ht)) y h
    refine ⟨?_, (hlt _ y h2.1).2 h2.2⟩
    rw [funext hw] at ht
    exact tsupport_comp_subset_preimage (W'.endTerm k).weight (continuous_sub_right c)
      (tsupport_mul_subset_left ht)

end SpincBundle.NeckTerm

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- The neck between two joined ends as a part of a cylinder. -/
theorem IsNeckOf.exists_map (hX : IsNeckOf X S W' W'') (k : K) :
    ∃ e : OpenPartialHomeomorph (ℝ × (N k).Slice) M,
      e.source = {t | ε k * t ∈ Ioo 0 (2 * r + 6)} ×ˢ univ ∧
      (N k).spinc.plus.IsIdentification S.plus e ∧ (N k).spinc.minus.IsIdentification S.minus e ∧
      (∀ t y, ε k * t ∈ Ioo 0 (2 * r + 3) → e (t, y) = X.left (W'.map (.inl k) (t, y))) ∧
      (∀ t y, ε k * t ∈ Ioo 3 (2 * r + 6) →
        e (t, y) = X.right (W''.map (.inl k) (t + -(ε k * (2 * r + 6)), y))) ∧
      ∀ t y, ε k * t ∈ Ioo 0 (2 * r + 6) →
        (e (t, y) ∈ X.left.target → ε k * t < 2 * r + 3) ∧
          (e (t, y) ∈ X.right.target → 3 < ε k * t) := by
  have hε : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
  set a := ε k * (2 * r + 6)
  have ha (t : ℝ) : ε' k * (t + -a) = 2 * r + 6 - ε k * t := by
    rw [hX.sign_eq]
    linear_combination (2 * r + 6) * hε
  have hlt {τ : ℝ} : lateTime (τ - 1) < 2 * r ↔ τ < 2 * r + 3 := by
    rw [lateTime_lt_iff (mul_pos two_pos X.pos)]
    constructor <;> intro h <;> linarith
  let φ : OpenPartialHomeomorph (ℝ × (N k).Slice) L := W'.map (.inl k)
  let φ' : OpenPartialHomeomorph (ℝ × (N k).Slice) R := W''.map (.inl k)
  have hφ (t y) : (t, y) ∈ φ.source ↔ 0 < ε k * t := W'.mem_source_map (.inl k) _
  have hφ' (t y) : (t, y) ∈ φ'.source ↔ 0 < ε' k * t := W''.mem_source_map (.inl k) _
  have hs (t y) (ht : 0 < ε k * t) : s (φ (t, y)) = lateTime (ε k * t - 1) :=
    hX.isEndTime_left.apply_map k (t, y) ((hφ t y).2 ht)
  have hs' (t y) (ht : 0 < ε' k * t) : s' (φ' (t, y)) = lateTime (ε' k * t - 1) :=
    hX.isEndTime_right.apply_map k (t, y) ((hφ' t y).2 ht)
  have hl (t y) (ht : 0 < ε k * t) : φ (t, y) ∈ X.left.source ↔ ε k * t < 2 * r + 3 := by
    rw [X.isNeckHalf_left.source_eq, mem_ofPred, hs t y ht, hlt]
  have hl' (t y) (ht : 0 < ε' k * t) : φ' (t, y) ∈ X.right.source ↔ ε' k * t < 2 * r + 3 := by
    rw [X.isNeckHalf_right.source_eq, mem_ofPred, hs' t y ht, hlt]
  let e₁ := φ.trans X.left
  let e₂ := (translate _ (-a)).trans (φ'.trans X.right)
  have h₁ (t y) : (t, y) ∈ e₁.source ↔ ε k * t ∈ Ioo 0 (2 * r + 3) :=
    (and_congr_left' (hφ t y)).trans (and_congr_right (hl t y))
  have h₂ (t y) : (t, y) ∈ e₂.source ↔ ε k * t ∈ Ioo 3 (2 * r + 6) := by
    refine (and_iff_right (mem_univ _)).trans ((and_congr_left' (hφ' (t + -a) y)).trans
      ((and_congr_right (hl' (t + -a) y)).trans ?_))
    rw [ha, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have heq (t y) (h : ε k * t ∈ Ioo 3 (2 * r + 3)) : e₁ (t, y) = e₂ (t, y) := by
    have h1 := hX.apply_neck k (ε k * t) y h
    rw [mul_sub, ← mul_assoc, hε, one_mul] at h1
    exact h1
  have hσ (t y) (ht : ε k * t ∈ Ioo 0 (2 * r + 3)) (h : e₁ (t, y) ∈ X.right.target) :
      3 < ε k * t := by
    have h1 := (X.mem_source_trans_iff.1 ⟨(hl t y ht.1).2 ht.2, h⟩).1
    linarith [lateTime_pos_iff.1 (h1.trans_eq (hs t y ht.1))]
  have hσ' (t y) (ht : ε k * t ∈ Ioo 3 (2 * r + 6)) (h : e₂ (t, y) ∈ X.left.target) :
      ε k * t < 2 * r + 3 := by
    have h0 : 0 < ε' k * (t + -a) := by linarith [ha t, ht.2]
    have h1 := (X.swap.mem_source_trans_iff.1 ⟨((h₂ t y).2 ht).2.2, h⟩).1
    have h2 : 2 < ε' k * (t + -a) - 1 := lateTime_pos_iff.1 (h1.trans_eq (hs' _ y h0))
    linarith [ha t]
  have hp₁ := (W'.isIdentification_plus (.inl k)).trans hX.isIdentification_plus_left
  have hm₁ := (W'.isIdentification_minus (.inl k)).trans hX.isIdentification_minus_left
  have hp₂ : (N k).spinc.plus.IsIdentification S.plus e₂ :=
    (MetricBundle.isIdentification_translate _ (-a)).trans
      ((W''.isIdentification_plus (.inl k)).trans hX.isIdentification_plus_right)
  have hm₂ : (N k).spinc.minus.IsIdentification S.minus e₂ :=
    (MetricBundle.isIdentification_translate _ (-a)).trans
      ((W''.isIdentification_minus (.inl k)).trans hX.isIdentification_minus_right)
  obtain ⟨e, he, -, he₁, he₂, -, -⟩ := exists_openPartialHomeomorph_union e₁ e₂ hp₁.contMDiffOn
    hp₁.contMDiffOn_symm hp₂.contMDiffOn hp₂.contMDiffOn_symm
      (fun p h h' => heq p.1 p.2 ⟨((h₂ _ _).1 h').1, ((h₁ _ _).1 h).2⟩) fun y h h' => by
        have h3 := (h₁ _ _).1 (e₁.map_target h)
        exact (h₂ _ _).2 ⟨hσ _ _ h3 ((e₁.right_inv h).symm ▸ h'.1.1), by linarith [h3.2]⟩
  have hid {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {F : MetricBundle (N k).metric.cylinder V} {F' : MetricBundle T V}
      (h3 : F.IsIdentification F' e₁) (h4 : F.IsIdentification F' e₂) : F.IsIdentification F' e :=
    .of_forall_exists fun p hp => (he.subset hp).elim
      (fun h => ⟨e₁, h3, h, he₁.eventuallyEq_of_mem (e₁.open_source.mem_nhds h)⟩)
      fun h => ⟨e₂, h4, h, he₂.eventuallyEq_of_mem (e₂.open_source.mem_nhds h)⟩
  have h3 (t y) (ht : ε k * t ∈ Ioo 0 (2 * r + 6)) : (t, y) ∈ e₁.source ∨ (t, y) ∈ e₂.source :=
    (lt_or_ge (ε k * t) (2 * r + 3)).imp (fun h => (h₁ t y).2 ⟨ht.1, h⟩)
      fun h => (h₂ t y).2 ⟨by linarith [X.pos], ht.2⟩
  refine ⟨e, ?_, hid hp₁ hp₂, hid hm₁ hm₂, fun t y ht => he₁ ((h₁ t y).2 ht),
    fun t y ht => he₂ ((h₂ t y).2 ht), fun t y ht => ?_⟩
  · rw [he]
    ext ⟨t, y⟩
    refine ⟨fun h => ⟨h.elim (fun h => ?_) fun h => ?_, mem_univ y⟩, fun h => h3 t y h.1⟩
    · exact ⟨((h₁ t y).1 h).1, by linarith [((h₁ t y).1 h).2]⟩
    · exact ⟨by linarith [((h₂ t y).1 h).1], ((h₂ t y).1 h).2⟩
  · rcases h3 t y ht with h | h
    · rw [he₁ h]
      exact ⟨fun _ => ((h₁ t y).1 h).2, hσ t y ((h₁ t y).1 h)⟩
    · rw [he₂ h]
      exact ⟨hσ' t y ((h₂ t y).1 h), fun _ => ((h₂ t y).1 h).1⟩

/-- **The perturbation of two joined ends** acts on the neck between them. -/
theorem IsNeckOf.exists_neckTerm [T2Space M] (hX : IsNeckOf X S W' W'') (k : K) :
    ∃ Q : S.NeckTerm, Q.IsInner ∧ Q.IsHalf (W'.endTerm (.inl k)) X.left s r ∧
      Q.IsHalf (W''.endTerm (.inl k)) X.right s' r := by
  have hε (t : ℝ) : ε k * (ε k * t) = t := by
    rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
  have hr := X.pos
  obtain ⟨e, hes, hp, hm, h₁, h₂, h₃⟩ := hX.exists_map k
  let β (t : ℝ) : ℝ := smoothTransition (ε k * t - 1) * smoothTransition (2 * r + 5 - ε k * t)
  have hβ : support β = (ε k * ·) '' Ioo 1 (2 * r + 5) := by
    ext t
    rw [mem_support, mul_ne_zero_iff, ne_eq, smoothTransition.zero_iff_nonpos, ne_eq,
      smoothTransition.zero_iff_nonpos]
    constructor
    · exact fun h => ⟨ε k * t, ⟨by linarith [not_le.1 h.1], by linarith [not_le.1 h.2]⟩, hε t⟩
    · rintro ⟨τ, h, rfl⟩
      rw [hε, not_le, not_le]
      constructor <;> linarith [h.1, h.2]
  have hβ' : tsupport β ⊆ (ε k * ·) '' Icc 1 (2 * r + 5) :=
    closure_minimal (hβ.subset.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image (continuous_const_mul _)).isClosed
  have hJ : tsupport β ⊆ {t | ε k * t ∈ Ioo 0 (2 * r + 6)} := fun t ht => by
    obtain ⟨τ, h, rfl⟩ := hβ' ht
    exact ⟨by linarith [h.1, hε τ], by linarith [h.2, hε τ]⟩
  let Q : S.NeckTerm :=
    { datum := N k
      times := {t | ε k * t ∈ Ioo 0 (2 * r + 6)}
      map := e
      source_map := hes
      isIdentification_plus := hp
      isIdentification_minus := hm
      weight := β
      contDiff_weight := (smoothTransition.contDiff.comp (by fun_prop)).mul
        (smoothTransition.contDiff.comp (by fun_prop))
      tsupport_weight_subset := hJ
      isClosed_image := ((((isCompact_Icc.image (continuous_const_mul _)).of_isClosed_subset
        (isClosed_tsupport β) hβ').prod isCompact_univ).image_of_continuousOn
          (e.continuousOn.mono (hes ▸ prod_mono_left hJ))).isClosed }
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (isCompact_Icc.image (continuous_const_mul (ε k))).isBounded.subset
      fun t ht => ⟨ε k * t, Ioo_subset_Icc_self ht, hε t⟩
  · show (closure (support β)).OrdConnected
    rw [hβ]
    exact (isPreconnected_Ioo.image _ (continuous_const_mul _).continuousOn).closure.ordConnected
  · refine SpincBundle.NeckTerm.isHalf_endTerm (Q := Q) rfl X.isNeckHalf_left.source_eq hr
      (fun t y ht => hX.isEndTime_left.apply_map k (t, y) ((W'.mem_source_map (.inl k) _).2 ht)) 0
      (fun t => (sub_zero t).symm ▸ rfl) (fun t y ht => ?_) fun t ht y h => ?_
    · rw [add_zero]
      exact ⟨⟨ht.1, ht.2.trans (by linarith)⟩, h₁ t y ht⟩
    · rw [sub_zero]
      exact ⟨ht.1, (h₃ t y ht).1 h⟩
  · have ha (t : ℝ) : ε' k * (t - ε k * (2 * r + 6)) = 2 * r + 6 - ε k * t := by
      rw [hX.sign_eq]
      linear_combination hε (2 * r + 6)
    refine SpincBundle.NeckTerm.isHalf_endTerm (Q := Q) rfl X.isNeckHalf_right.source_eq hr
      (fun t y ht => hX.isEndTime_right.apply_map k (t, y) ((W''.mem_source_map (.inl k) _).2 ht))
      (ε k * (2 * r + 6)) (fun t => ?_) (fun t y ht => ?_) fun t ht y h => ?_
    · show β t = smoothTransition (ε' k * (t - ε k * (2 * r + 6)) - 1) *
        smoothTransition (2 * r + 5 - ε' k * (t - ε k * (2 * r + 6)))
      rw [ha]
      refine (mul_comm _ _).trans ?_
      congr 2 <;> ring
    · have h4 : ε' k * t = 2 * r + 6 - ε k * (t + ε k * (2 * r + 6)) := by
        rw [← ha, add_sub_cancel_right]
      have h5 : 0 < ε' k * t ∧ ε' k * t < 2 * r + 3 := ht
      refine ⟨⟨by linarith, by linarith⟩, (h₂ _ y ⟨by linarith, by linarith⟩).trans ?_⟩
      rw [add_neg_cancel_right]
    · show ε' k * (t - ε k * (2 * r + 6)) ∈ Ioo 0 (2 * r + 3)
      rw [ha]
      exact ⟨by linarith [ht.2], by linarith [(h₃ t y ht).2 h]⟩

end FurtherProofs.MonopoleKnot

/-
Sweeps of a part between walls which are the given equations on a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.SingleData
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedCopies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Sweeps

/-!
# Sweeps which are given on a set

Let a set in a part between walls be far away from the walls.  There are families of equations on
the part whose metric is the given one on this set, and whose terms vanish there and do not depend
on the connection there.  Among them are sweeps with given data inside of two walls.

## Main definition

* `FurtherProofs.Orbifold.WallPart.dataOff X O`: equations which are the given ones on `O`.

## Main result

* `FurtherProofs.Orbifold.WallPart.exists_isSweep_dataOff`: **sweeps**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.SingularCube (faceTime faceMap)

noncomputable section

namespace FurtherProofs.Orbifold

section Ends

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ} {C D : Set M} {Q : Perturbation F}

/-- The data of `wallData` whose terms live on `C`. -/
def QuaternionBundle.Ends.livingData (W : F.Ends N ε) (R : ℝ) (D C : Set M) :
    Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z ∈ W.wallData R D | F.LivesOn C z.2}

variable (hR : 0 < R) (hC : ∀ x, R ≤ W.time x → x ∈ C)
include hR hC

/-- These data may be switched to late ones and shrunk. -/
theorem isPathClosed_livingData [∀ k, PreconnectedSpace (N k).Slice]
    (hQ : (1, Q.toFun) ∈ W.lateData R) : Q.IsPathClosed (W.livingData R D C) where
  switch_mem {_ τ τ' c} hz h hτ := ⟨(isPathClosed_wallData hR hQ).switch_mem hz.1 h hτ, by
    have h1 : τ' = fun A x => c • τ A x + (1 - c) • Q.toFun A x :=
      funext₂ fun A x => (hτ A x).trans (by module)
    exact h1 ▸ hz.2.smul_add_smul ((livesOn_of_mem_lateData hQ hR).mono hC) _ _⟩
  shrink_mem hz h hG := ⟨(isPathClosed_wallData hR hQ).shrink_mem hz.1 h hG,
    (livesOn_of_mem_lateData hQ hR).mono hC⟩

/-- The equations have unique continuation. -/
theorem isContinuationClass_livingData [T2Space M]
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    W.IsContinuationClass (W.livingData R D C) R where
  subset _ hz := (isContinuationClass_wallData hR hM).subset hz.1
  add_mem {_ τ q} hz hq hq' := ⟨(isContinuationClass_wallData hR hM).add_mem hz.1 hq hq', by
    have h1 : ((1 : T.Stretch), q.toFun) ∈ W.lateData R :=
      ⟨fun _ _ => rfl, fun _ _ hx => q.eq_zero fun h' => (hq _ h').not_gt hx, hq'⟩
    have h2 := hz.2.smul_add_smul ((livesOn_of_mem_lateData h1 hR).mono hC) 1 1
    simp only [one_smul] at h2
    exact h2⟩

end Ends

namespace WallPart

open QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {κ κ₁ κ₂ κ' κ'' : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {K : SliceDatum (𝓡 3)}
  {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ}
  {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂}
  {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {S : Slab r} {O : Set M}

variable (X) in
/-- The equations on the part whose metric near the walls and on `O` is the given one, and whose
terms live off `O`. -/
def dataOff (O : Set M) : Set (X.frame.Stretch × ((X.part → FormSpace) → X.part → FormSpace)) :=
  X.ends.livingData 1 {x | (∃ k, (x : M) ∈ (w k).core) ∨ (x : M) ∈ O} {x | (x : M) ∉ O}

omit [T2Space M] [Finite κ] in
/-- Near the walls these are the given data. -/
theorem dataOff_subset : X.dataOff O ⊆ X.data :=
  fun _ hz => ⟨hz.1.1, fun x hx => hz.1.2 x (.inl hx)⟩

omit [T2Space M] [Finite κ] in
/-- Points late on the ends are not in `O`. -/
theorem notMem_of_le_time (hr : 0 ≤ r) (hO : ∀ x ∈ O, ∀ k, x ∉ (w k).core) {x : X.part}
    (hx : 1 ≤ X.ends.time x) : (x : M) ∉ O := fun h => by
  obtain ⟨k, q, hq, rfl⟩ := X.ends.isEndSystem.exists_map_eq (one_pos.trans_le hx)
  exact hO _ h k (X.isPiece.mem_core k hr ((X.ends.endAt k).map.map_source hq))

/-- **Complete data** without parameters which are the given ones on a set. -/
theorem exists_isComplete_dataOff (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hr : 0 ≤ r) (hO : ∀ x ∈ O, ∀ k, x ∉ (w k).core) :
    ∃ Q : Family X.bundle Unit, X.IsComplete Q 4 ∧ ∀ l, (Q.metric l, Q.term l) ∈ X.dataOff O := by
  have _ (k) := (hN k).connectedSpace
  obtain ⟨Q, h1, h2, h3, h4, -⟩ := X.isLateTerm.exists_isComplete one_pos one_le_two
    X.isSliceTermAfter (fun U hU => X.exists_time_pos U (isClopenOnStrata hU)) hN h𝓣 (G := 1)
    (fun _ => .one) isCompact_empty (fun _ _ => rfl) (fun _ _ => rfl) one_pos
  norm_num at h2
  have h5 (l) : (Q.metric l, Q.term l) ∈ X.dataOff O :=
    ⟨⟨lateData_subset_layeredData one_pos (h1.mem l), fun x _ => by
      show (Q.metric ()).toFun x = 1
      rw [h4]
      rfl⟩, (livesOn_of_mem_lateData (h1.mem l) one_pos).mono fun x hx =>
        X.notMem_of_le_time hr hO hx⟩
  exact ⟨Q, ⟨⟨h1.toIsOver, fun l => dataOff_subset (h5 l)⟩, h2, h3⟩, h5⟩

variable {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family X.bundle Λ} {l : Λ}
  {V : Family Y.bundle Λ'} {l' : Λ'} {Q : Family Z.bundle Λ''} {l'' : Λ''} {t : ℝ}

omit [Finite κ] in
/-- **Joined data** are the given ones on a set after the neck if the second half is. -/
theorem Neck.Joins.mem_dataOff (h : n.Joins S t P l V l' Q l'') (hr : 2 ≤ r) (ht : 0 ≤ t)
    (hO : ∀ x ∈ O, x ∉ u.core) (hY : ∀ x ∈ O, x ∉ Y.part) (hP : (P.metric l, P.term l) ∈ X.data)
    (hQ : (Q.metric l'', Q.term l'') ∈ Z.dataOff O) : (P.metric l, P.term l) ∈ X.dataOff O := by
  have h1 : P.IsCopyAt l P l id {x | (x : M) ∈ Oᶜ} fun _ => 1 :=
    h.isCopyAt h hr ht u.isReplica_refl (fun x => ⟨mem_univ _, rfl⟩) (jY := id) (fun _ => rfl)
      (jZ := id) (fun _ => rfl) (D := fun _ => 1) (fun _ _ => rfl)
      ⟨fun x => (mul_one _).symm, fun {_ x} _ hx => (hx fun h => hY x h x.2).elim,
        fun {A B} x _ _ hAB => congrFun (congrArg _ (funext fun x => hAB x fun h => hY x h x.2)) x⟩
      ⟨fun x => (mul_one _).symm, hQ.2.eq_zero, fun {A B} x hA hB hAB =>
        congrFun (hQ.2.congr hA hB hAB) x⟩
  refine ⟨⟨hP.1, fun x hx => hx.elim (hP.2 x) fun hx => ?_⟩, fun hA hx => h1.eq_zero hA hx,
    fun hA hB hAB => funext fun x => h1.term_eq x hA hB hAB⟩
  -- the metric beyond the neck
  obtain ⟨q, ⟨c, -, hc, -, h2⟩, h3, -⟩ := h
  have h4 : r + 3 ≤ u.place x := not_lt.1 fun h => hY x hx (n.mem_left_iff.2 ⟨x.2, h⟩)
  let z : Z.part := ⟨x, n.mem_right_iff.2 ⟨x.2, by linarith⟩⟩
  have h5 : z ∈ n.neck.right.source := (n.mem_source_right z).2 (by show -u.place x < r; linarith)
  have h6 : n.neck.right z = x := Subtype.ext (n.coe_right z h5)
  have h7 : (q.metric ()).toFun x = 1 := by
    rw [← h6]
    refine (h2.metric_eq ?_).trans (hQ.1.2 z (.inr hx))
    exact (placeTime_of_le (by show -u.place x ≤ _; linarith)).trans_lt (by linarith)
  have h8 : (n.neck.longer S t).toFun x = 1 := n.neck.longer_eq_one S ht fun h => by
    have h9 : r ≤ n.neck.time x := not_lt.1 fun h => by linarith [(n.time_lt_iff x).1 h]
    linarith [h.2, S.le]
  have h9 := congrArg (fun G => G.toFun x) h3
  have h10 : (P.metric l).toFun x * (n.metric.toFun x)⁻¹ =
    (n.neck.longer S t).toFun x * (q.metric ()).toFun x := h9
  rwa [n.metric_eq, u.metric_eq_one (hO x hx), inv_one, mul_one, h7, h8, mul_one] at h10

/-- The line as the parameters near an end of it, in the direction of `σ`. -/
def line (σ : ℝ ≃L[ℝ] ℝ) : ((Unit × Unit) × ℝ) ≃L[ℝ] ℝ :=
  have : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  (ContinuousLinearEquiv.uniqueProd ℝ ℝ (Unit × Unit)).trans σ

/-- The points of the line. -/
theorem faceMap_line (σ : ℝ ≃L[ℝ] ℝ) (t : ℝ) (l : Unit × Unit) :
    faceMap (line σ) (fun _ => 0) t l = σ t := congrArg σ (add_zero t)

/-- The times of these points. -/
theorem faceTime_line (σ : ℝ ≃L[ℝ] ℝ) : faceTime (line σ) (fun _ => 0) = σ.symm :=
  funext fun _ => sub_zero _

/-- The line has two ends. -/
theorem cocompact_le_iSup_comap :
    cocompact ℝ ≤ ⨆ b : Bool, comap (b.rec (fun t => -t) id : ℝ → ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  exact sup_le (tendsto_neg_atBot_atTop.le_comap.trans (le_iSup_of_le false le_rfl))
    (tendsto_id.le_comap.trans (le_iSup_of_le true le_rfl))

omit [Finite κ] in
/-- Joined families without further parameters. -/
theorem Neck.isJoinedAlong_line_iff {P : Family X.bundle ℝ} {V : Family Y.bundle Unit}
    {Q : Family Z.bundle Unit} {σ : ℝ ≃L[ℝ] ℝ} : n.IsJoinedAlong S P V Q (line σ) (fun _ => 0) ↔
      ∀ᶠ t in atTop, n.Joins S t P (σ t) V () Q () := by
  rw [eventually_atTop]
  refine exists_congr fun a => forall₂_congr fun t _ => ⟨fun h => ?_, fun h l l' => ?_⟩
  · exact faceMap_line σ t ((), ()) ▸ h () ()
  · rw [faceMap_line]
    exact h

/-- **One end of a sweep**, which is the given data on a set after the neck. -/
theorem Neck.exists_dataOff [Finite κ₁] [Finite κ₂] (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hO : ∀ x ∈ O, x ∉ u.core) (hY : ∀ x ∈ O, x ∉ Y.part) {V : Family Y.bundle Unit}
    (hV : Y.IsComplete V c) {Q : Family Z.bundle Unit} (hQ : Z.IsComplete Q c)
    (hQO : ∀ l, (Q.metric l, Q.term l) ∈ Z.dataOff O) (σ : ℝ ≃L[ℝ] ℝ) :
    ∃ P : Family X.bundle ℝ, P.IsIn X.ends X.late (X.dataOff O) ∧
      P.IsCylindricalAfter X.ends (c + 5) ∧ P.IsCompleteAlong X.ends (comap σ.symm atTop) ∧
        ∀ᶠ t in atTop, n.Joins S t P (σ t) V () Q () := by
  obtain ⟨P, h1, h2, h3, h4⟩ := (n.hasFace hM hK hN hc hr hS hS' hV hQ (line σ)
    contDiff_const).exists_family
  obtain ⟨a, ha⟩ := eventually_atTop.1 (isJoinedAlong_line_iff.1 h4)
  rw [faceTime_line] at h3
  let b := max a 0
  let φ (t : ℝ) : ℝ := b + (t - b) * Real.smoothTransition (t - b)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hb (t) : b ≤ φ t := le_add_of_nonneg_right <| by
    rcases le_total (t - b) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]
    · exact mul_nonneg h (Real.smoothTransition.nonneg _)
  have hφ₁ {t} (ht : b + 1 ≤ t) : φ t = t := by
    show b + (t - b) * Real.smoothTransition (t - b) = t
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]
  have hf : ContDiff ℝ ∞ fun l => σ (φ (σ.symm l)) :=
    σ.contDiff.comp (hφ.comp σ.symm.contDiff)
  have h5 {l} (hl : b + 1 ≤ σ.symm l) : (P.comp hf).CoincidesAt l P l := by
    have h5 := (P.agreesAt_comp hf l).coincidesAt
    rwa [hφ₁ hl, σ.apply_symm_apply] at h5
  refine ⟨P.comp hf, ⟨h1.toIsOver.comp hf, fun l => ?_⟩, ⟨fun l => h2.isStraight _, h2.time_le,
    h2.isSliceTermAfter, h2.isLocalOver, h2.isLocalOver_localTerm⟩, ?_, ?_⟩
  · exact (ha _ ((le_max_left a 0).trans (hb _))).mem_dataOff (by linarith)
      ((le_max_right a 0).trans (hb _)) hO hY (h1.mem _) (hQO ())
  · refine h3.congr rfl ?_
    filter_upwards [tendsto_comap.eventually_gt_atTop (b + 1)] with l hl
    filter_upwards [σ.symm.continuous.continuousAt.eventually_const_lt hl] with m hm using h5 hm.le
  · exact isJoinedAlong_line_iff.1 (h4.congr ⟨b + 1, fun l hl => h5 (by rwa [faceTime_line] at hl)⟩)

omit [T2Space M] [Finite κ] in
/-- The slices in the part after the neck. -/
theorem Neck.forall_right (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) {p : SliceDatum (𝓡 3) → Prop}
    (hN : ∀ k, p (N k)) (hK : p K) (k : κ₂) : p (N₂ k) := by
  obtain ⟨k | k, rfl⟩ := i₂.surjective k
  · exact n.isReindexed_rightEnds.slice_eq (.inl ()) ▸ hK
  · exact (n.isReindexed_outerEnds.slice_eq (.inr k)).symm.trans
      (n.isReindexed_rightEnds.slice_eq (.inr k)) ▸ hN _

omit [T2Space M] [Finite κ] in
/-- The cores in the part after the neck. -/
theorem Neck.mem_core_of_right (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) {x : M} {k : κ₂}
    (hx : x ∈ (w₂ k).core) : x ∈ u.core ∨ ∃ k, x ∈ (w k).core := by
  obtain ⟨k | k, rfl⟩ := i₂.surjective k
  · exact .inl ((Wall.eq_of_heq (n.isReindexed_rightEnds.slice_eq (.inl ())).symm
      n.heq_right).2.subset hx)
  · exact .inr ⟨_, (Wall.eq_of_heq ((n.isReindexed_rightEnds.slice_eq (.inr k)).symm.trans
      (n.isReindexed_outerEnds.slice_eq (.inr k))) (n.heq_right_inr k)).2.subset hx⟩

variable {κ₃ κ₄ η η' : Type} {N₃ : κ₃ → SliceDatum (𝓡 3)} {N₄ : κ₄ → SliceDatum (𝓡 3)}
  {w₃ : ∀ k, Wall F (N₃ k) r} {w₄ : ∀ k, Wall F (N₄ k) r} {ε₃ : κ₃ → ℝ} {ε₄ : κ₄ → ℝ}
  {Y' : WallPart w₃ ε₃} {Z' : WallPart w₄ ε₄} {K' : SliceDatum (𝓡 3)} {u' : Wall F K' r}
  {L : η → SliceDatum (𝓡 3)} {L' : η' → SliceDatum (𝓡 3)} {δ : η → ℝ} {δ' : η' → ℝ} {a b d}
  {n' : X.Neck Y' Z' u' L L' δ δ' a b d}

/-- **Sweeps** with the given data `V` and `V'` inside of two walls, which are the given equations
on the set `O` outside of these walls. -/
theorem exists_isSweep_dataOff [Finite κ₁] [Finite κ₂] [Finite κ₃] [Finite κ₄]
    (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (n' : X.Neck Y' Z' u' L L' δ δ' a b d)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hN : ∀ k, (N k).IsMorse) (hK : K.IsMorse)
    (hK' : K'.IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣K : ∃ 𝓣 : Set (SliceTerm K.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣K' : ∃ 𝓣 : Set (SliceTerm K'.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hc : 4 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hO : ∀ x ∈ O, ∀ k, x ∉ (w k).core) (hu : ∀ x ∈ O, x ∉ u.core) (hu' : ∀ x ∈ O, x ∉ u'.core)
    (hY : ∀ x ∈ O, x ∉ Y.part) (hY' : ∀ x ∈ O, x ∉ Y'.part) {V : Family Y.bundle Unit}
    (hV : Y.IsComplete V c) {V' : Family Y'.bundle Unit} (hV' : Y'.IsComplete V' c) :
    ∃ (P : Family X.bundle ℝ) (Q : Family Z.bundle Unit) (Q' : Family Z'.bundle Unit),
      X.IsComplete P (c + 7) ∧ Z.IsComplete Q c ∧ Z'.IsComplete Q' c ∧
      (∀ l, (P.metric l, P.term l) ∈ X.dataOff O) ∧ (∀ l, (Q.metric l, Q.term l) ∈ Z.dataOff O) ∧
      (∀ l, (Q'.metric l, Q'.term l) ∈ Z'.dataOff O) ∧
      (∀ᶠ t in atTop, n.Joins S t P t V () Q ()) ∧
        ∀ᶠ t in atTop, n'.Joins S t P (-t) V' () Q' () := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) := (hN k).finite
  have hr₀ := n.neck.pos.le
  let p (L : SliceDatum (𝓡 3)) : Prop :=
    ∃ 𝓣 : Set (SliceTerm L.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣
  obtain ⟨Q, hQ, hQO⟩ := Z.exists_isComplete_dataOff (O := O) (n.forall_right hN hK)
    (n.forall_right (p := p) h𝓣 h𝓣K) hr₀ fun x hx k hk =>
      (n.mem_core_of_right hk).elim (hu x hx) fun ⟨k, hk⟩ => hO x hx k hk
  obtain ⟨Q', hQ', hQO'⟩ := Z'.exists_isComplete_dataOff (O := O) (n'.forall_right hN hK')
    (n'.forall_right (p := p) h𝓣 h𝓣K') hr₀ fun x hx k hk =>
      (n'.mem_core_of_right hk).elim (hu' x hx) fun ⟨k, hk⟩ => hO x hx k hk
  replace hQ := hQ.mono hc
  replace hQ' := hQ'.mono hc
  obtain ⟨P₁, h1, h2, h3, h4⟩ := n.exists_dataOff hM hK hN (by linarith) hr hS hS' hu hY hV hQ hQO
    (.refl ℝ ℝ)
  obtain ⟨P₂, h1', h2', h3', h4'⟩ := n'.exists_dataOff hM hK' hN (by linarith) hr hS hS' hu' hY' hV'
    hQ' hQO' (.neg ℝ)
  -- the two families are the ends of one family
  have hM' (U : Set X.part) (hU : IsClopen U) (hU' : U.Nonempty) : ∃ y ∈ U, 0 < X.ends.time y :=
    X.exists_time_pos U (isClopenOnStrata hU) hU'
  have hC (x : X.part) (hx : 1 ≤ X.ends.time x) : (x : M) ∉ O := X.notMem_of_le_time hr₀ hO hx
  have h₀ : (X.late.family ℝ).IsCylindricalAfter X.ends (c + 5) := ⟨fun _ _ => IsStraight.one,
    False.elim, fun k A hA t y ht => X.isSliceTermAfter k A hA t y (by linarith),
    X.isLateTerm.isLocalOver.mono fun x y h => by rw [h], Empty.rec⟩
  have hL : (1, X.late.toFun) ∈ X.ends.lateData 1 := ⟨fun _ _ => rfl, fun A x hx =>
    X.late.eq_zero fun h => (X.isLateTerm.le_time x h).not_gt hx, X.isLateTerm.isLate⟩
  have h5 : (X.late.family ℝ).IsIn X.ends X.late (X.dataOff O) :=
    ⟨⟨h₀.isCylindrical, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩, fun l => by
      rw [X.late.family_term]
      exact ⟨⟨lateData_subset_layeredData one_pos hL, fun _ _ => rfl⟩,
        (livesOn_of_mem_lateData hL one_pos).mono hC⟩⟩
  let f (b : Bool) : ℝ → ℝ := b.rec (fun t => -t) id
  obtain ⟨P, h6, h7, h8, e, h9⟩ := Family.exists_isComplete_of_coincidesAt (β := Bool) h5 h₀
    (isPathClosed_livingData one_pos hC hL)
    (fun h h' => ⟨⟨mem_layeredData_congr h.1.1 h', h.1.2⟩, h.2.of_forall_eq h'⟩)
    (isContinuationClass_livingData one_pos hC hM') (by linarith) (by linarith) hM'
    (fun k => (hN k).isRegular) h𝓣 (P := fun b => b.rec P₂ P₁) (f := f) (Bool.rec h1' h1)
    (Bool.rec h2' h2) (Bool.rec continuous_neg continuous_id) cocompact_le_iSup_comap
    (Bool.rec h3' h3) (a := 1) <| by
      rintro (_ | _) (_ | _) l hl hl'
      exacts [⟨rfl, fun _ _ => rfl⟩,
        (by linarith [show 1 ≤ -l from hl, show 1 ≤ l from hl'] : False).elim,
        (by linarith [show 1 ≤ l from hl, show 1 ≤ -l from hl'] : False).elim,
        ⟨rfl, fun _ _ => rfl⟩]
  refine ⟨P, Q, Q', ⟨⟨h6.toIsOver, fun l => dataOff_subset (h6.mem l)⟩, h7.mono (by linarith), h8⟩,
    hQ, hQ', h6.mem, hQO, hQO', ?_, ?_⟩
  · exact Neck.isJoinedAlong_line_iff.1 ((Neck.isJoinedAlong_line_iff.2 h4).congr ⟨e, fun l hl =>
      h9 true l (by rwa [faceTime_line] at hl)⟩)
  · exact Neck.isJoinedAlong_line_iff.1 ((Neck.isJoinedAlong_line_iff.2 h4').congr ⟨e, fun l hl =>
      h9 false l (by rwa [faceTime_line] at hl)⟩)

end WallPart

end FurtherProofs.Orbifold

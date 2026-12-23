/-
Complete families of equations on the parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Length
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Near
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Step
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LengthenedJoined
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.NeckPlaces

/-!
# Complete families on the parts between walls

A wall inside of a part is a neck between two smaller parts.  When this neck becomes longer along a
face of the parameters, a family of equations on the part is joined from families on the smaller
ones, and between complete families it looks complete.  Families which are given near several faces
and are the same where two faces meet are parts of one complete family.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.exists_isJoinedAlong`: joined families.
* `FurtherProofs.Orbifold.WallPart.Neck.IsJoinedAlong.hasDimensionsAlong`: the dimensions of their
  solutions.
* `FurtherProofs.Orbifold.WallPart.Neck.IsJoinedAlong.isCompleteAlong`: they look complete.
* `FurtherProofs.Orbifold.WallPart.exists_isComplete`: complete families with given faces.
-/

open scoped ContDiff
open Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.SingularCube (faceTime faceMap)

noncomputable section

namespace FurtherProofs.Orbifold.WallPart

open QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {κ κ₁ κ₂ κ' κ'' : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {K : SliceDatum (𝓡 3)}
  {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ}
  {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂}
  {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {S : Slab r} {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ'']
  {P : Family X.bundle Λ} {P' : Family Y.bundle Λ'} {P'' : Family Z.bundle Λ''}
  {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ} {g : Λ' × Λ'' → ℝ}

variable (X) in
/-- The equations on the part whose metric near the walls is the given one. -/
abbrev data : Set (X.frame.Stretch × ((X.part → FormSpace) → X.part → FormSpace)) :=
  X.ends.wallData 1 {x | ∃ k, (x : M) ∈ (w k).core}

section Reindexed

variable {κ₀ : Type} {N₀ : κ₀ → SliceDatum (𝓡 3)} {ε₀ : κ₀ → ℝ} {V : X.bundle.Ends N₀ ε₀}
  {j : κ₀ ≃ κ} (h : V.IsReindexed X.ends j)
include h

omit [T2Space M] [Finite κ] in
/-- The data of a part do not depend on the order of its ends. -/
private theorem isIn (hP : P.IsIn X.ends X.late X.data) :
    P.IsIn V X.late (V.wallData 1 {x | ∃ k, (x : M) ∈ (w k).core}) :=
  ⟨h.isOver_iff.2 hP.toIsOver, fun l => ⟨h.layeredData_subset (hP.mem l).1, (hP.mem l).2⟩⟩

end Reindexed

/-- **Joined families.**  Families on the halves of a neck, which becomes longer along a face of the
parameters, are parts of one family. -/
theorem Neck.exists_isJoinedAlong (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (S : Slab r)
    (hK : K.IsMorse) (hc : 0 < c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hX : ∀ k, (X.ends.toEnd k).IsSliceTermAfter X.late.toFun c)
    (hP' : P'.IsIn Y.ends Y.late Y.data) (hPc' : P'.IsCylindricalAfter Y.ends c)
    (hP'' : P''.IsIn Z.ends Z.late Z.data) (hPc'' : P''.IsCylindricalAfter Z.ends c)
    (e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ) (hg : ContDiff ℝ ∞ g) :
    ∃ P : Family X.bundle Λ, P.IsIn X.ends X.late X.data ∧ P.IsCylindricalAfter X.ends (c + 5) ∧
      n.IsJoinedAlong S P P' P'' e g := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) Y.part
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) Z.part
  have := hK.connectedSpace
  have : Finite (κ' ⊕ κ'') := .of_equiv _ i.symm
  have : Finite κ' := .sum_left κ''
  have : Finite κ'' := .sum_right κ'
  have hu {x : M} (hx : x ∉ u.core) : u.metric.toFun x = 1 := u.metric_eq_one hx
  have hl (x : Y.part) (hx : x ∈ n.neck.left.source) :
      n.metric.toFun (n.neck.left x) = 1 ∨ x ∈ {x : Y.part | ∃ k, (x : M) ∈ (w₁ k).core} := by
    by_cases h : (x : M) ∈ u.core
    · exact .inr (n.exists_mem_core_left x (.inl h))
    · exact .inl ((n.metric_eq _).trans (hu (n.coe_left x hx ▸ h)))
  have hr' (x : Z.part) (hx : x ∈ n.neck.right.source) :
      n.metric.toFun (n.neck.right x) = 1 ∨ x ∈ {x : Z.part | ∃ k, (x : M) ∈ (w₂ k).core} := by
    by_cases h : (x : M) ∈ u.core
    · exact .inr (n.exists_mem_core_right x (.inl h))
    · exact .inl ((n.metric_eq _).trans (hu (n.coe_right x hx ▸ h)))
  obtain ⟨P, hP, hPc, h⟩ := n.joinsEnds.exists_isJoinedTimes n.hasOuterEnds n.isReindexed_outerEnds
    S (fun a ha x => n.isStraight S ha x) (C := {x : X.part | ∃ k, (x : M) ∈ (w k).core}) hl hr'
    (fun x hx => (n.notMem_core x hx).imp_left fun h => (n.metric_eq x).trans (hu h))
    (fun x hx h => n.exists_mem_core_left x (.inr (n.coe_left x hx ▸ h)))
    (fun x hx h => n.exists_mem_core_right x (.inr (n.coe_right x hx ▸ h))) hc hr hS hS' one_pos
    (by norm_num) X.isLateTerm.le_time X.isLateTerm.isLocalOver hX (isIn n.isReindexed_leftEnds hP')
    (n.isReindexed_leftEnds.isCylindricalAfter hPc') (isIn n.isReindexed_rightEnds hP'')
    (n.isReindexed_rightEnds.isCylindricalAfter hPc'') e hg
  exact ⟨P, hP, hPc, 1, h⟩

omit [Finite κ] in
/-- Connections on both sides of a wall can be joined. -/
theorem Neck.canBeJoined (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (a : Y.part → FormSpace)
    (b : Z.part → FormSpace) : n.leftEnds.CanBeJoined n.rightEnds a b :=
  n.neck.canBeJoined (fun U hU hne => by
    obtain ⟨y, hy, h⟩ := X.exists_time_pos U hU hne
    exact ⟨y, hy, h.trans_eq
      ((congrFun n.isReindexed_outerEnds.time_eq y).trans (sub_zero _)).symm⟩)
    n.joinsEnds n.hasOuterEnds a b

namespace Neck.IsJoinedAlong

variable [Finite κ₁] [Finite κ₂] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  (h : n.IsJoinedAlong S P P' P'' e g)
  (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
  (hc : 0 < c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
  (hX : ∀ k, (X.ends.toEnd k).IsSliceTermAfter X.late.toFun c) (hP : P.IsOver X.ends X.late)
  (hg : ContDiff ℝ ∞ g)
include h hM hK hN hc hr hS hS' hX hP hg

/-- **The dimensions near a face** are at least the sums of those on both sides, and one more. -/
theorem hasDimensionsAlong (hP' : P'.IsIn Y.ends Y.late Y.data)
    (hPc' : P'.IsCylindricalAfter Y.ends c) (hP'' : P''.IsIn Z.ends Z.late Z.data)
    (hPc'' : P''.IsCylindricalAfter Z.ends c)
    {ℱ' : Filter Λ'} {ℱ'' : Filter Λ''} {m' m'' : ℤ} (h' : P'.HasDimensionsAlong Y.ends ℱ' m')
    (h'' : P''.HasDimensionsAlong Z.ends ℱ'' m'') :
    P.HasDimensionsAlong X.ends (comap (faceTime e g) atTop ⊓
      comap (fun l => (e.symm l).1) (ℱ' ×ˢ ℱ'')) (m' + m'' + 1) := by
  have := hK.connectedSpace
  have : Finite (κ' ⊕ κ'') := .of_equiv _ i.symm
  have : Finite κ' := .sum_left κ''
  have : Finite κ'' := .sum_right κ'
  have hN' (k) : (Sum.elim N' N'' k).IsMorse := n.isReindexed_outerEnds.slice_eq k ▸ hN _
  have hl := n.isReindexed_leftEnds
  have hr' := n.isReindexed_rightEnds
  obtain ⟨a, ha⟩ := h
  exact n.joinsEnds.hasDimensionsAlong hg (fun _ => hK) (fun k => hN' (.inl k))
    (fun k => hN' (.inr k)) (hM.hasIndexStep.openPart Y.part) (hM.hasIndexStep.openPart Z.part)
    (by rw [hl.time_eq]; exact Y.exists_time_pos) (by rw [hr'.time_eq]; exact Z.exists_time_pos)
    n.canBeJoined
    (fun l x hx => eq_one_of_mem_layeredData (hP'.mem l).1 (hl.time_eq ▸ hx))
    (fun l x hx => eq_one_of_mem_layeredData (hP''.mem l).1 (hr'.time_eq ▸ hx)) one_pos
    n.hasOuterEnds n.isReindexed_outerEnds hN X.isLateTerm.le_time X.isLateTerm.isLocalOver hX hP
    (hl.isCylindrical hP'.toIsCylindrical) (hr'.isCylindrical hP''.toIsCylindrical)
    (a := a) (fun t ht hat l' l'' => (ha t hat l' l'').isJoinedAt_lengthened ht hc hr hS hS'
      (hl.isCylindricalAfter hPc') (hr'.isCylindricalAfter hPc'')) (hl.hasDimensionsAlong h')
    (hr'.hasDimensionsAlong h'')

/-- **Near a face** between complete families a joined family looks complete. -/
theorem isCompleteAlong (hP' : Y.IsComplete P' c) (hP'' : Z.IsComplete P'' c) :
    P.IsCompleteAlong X.ends (comap (faceTime e g) atTop) := by
  have := hK.connectedSpace
  have : Finite (κ' ⊕ κ'') := .of_equiv _ i.symm
  have : Finite κ' := .sum_left κ''
  have : Finite κ'' := .sum_right κ'
  have hN' (k) : (Sum.elim N' N'' k).IsMorse := n.isReindexed_outerEnds.slice_eq k ▸ hN _
  have hl := n.isReindexed_leftEnds
  have hr' := n.isReindexed_rightEnds
  obtain ⟨a, ha⟩ := h
  exact n.joinsEnds.isCompleteAlong hg (fun _ => hK) (fun k => hN' (.inl k)) (fun k => hN' (.inr k))
    (hM.hasIndexStep.openPart Y.part) (hM.hasIndexStep.openPart Z.part)
    (by rw [hl.time_eq]; exact Y.exists_time_pos) (by rw [hr'.time_eq]; exact Z.exists_time_pos)
    n.canBeJoined
    (fun l x hx => eq_one_of_mem_layeredData (hP'.isIn.mem l).1 (hl.time_eq ▸ hx))
    (fun l x hx => eq_one_of_mem_layeredData (hP''.isIn.mem l).1 (hr'.time_eq ▸ hx)) one_pos
    n.hasOuterEnds n.isReindexed_outerEnds hN X.isLateTerm.le_time X.isLateTerm.isLocalOver hX hP
    (hl.isCylindrical hP'.isIn.toIsCylindrical) (hl.isComplete hP'.isComplete).isAlmostComplete
    (hr'.isCylindrical hP''.isIn.toIsCylindrical) (hr'.isComplete hP''.isComplete).isAlmostComplete
    (a := a) fun t ht hat l' l'' => (ha t hat l' l'').isJoinedAt_lengthened ht hc hr hS hS'
      (hl.isCylindricalAfter hP'.isCylindricalAfter)
      (hr'.isCylindricalAfter hP''.isCylindricalAfter)

end Neck.IsJoinedAlong

/-- **Complete families with given faces.**  The parameters tend to infinity only along finitely
many functions.  For each of them a family is given which looks complete there, and any two of them
are the same where both functions are large. -/
theorem exists_isComplete [FiniteDimensional ℝ Λ] (hc : 1 ≤ c)
    (hX : ∀ k, (X.ends.toEnd k).IsSliceTermAfter X.late.toFun c) (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    {β : Type} [Finite β] {P : β → Family X.bundle Λ} {f : β → Λ → ℝ}
    (hP : ∀ b, (P b).IsIn X.ends X.late X.data) (hPc : ∀ b, (P b).IsCylindricalAfter X.ends c)
    (hf : ∀ b, Continuous (f b)) (hΛ : cocompact Λ ≤ ⨆ b, comap (f b) atTop)
    (hP₁ : ∀ b, (P b).IsCompleteAlong X.ends (comap (f b) atTop)) {a : ℝ}
    (h : ∀ b b' l, a ≤ f b l → a ≤ f b' l → (P b).CoincidesAt l (P b') l) :
    ∃ Q : Family X.bundle Λ, X.IsComplete Q (c + 2) ∧
      ∃ a, ∀ b l, a ≤ f b l → Q.CoincidesAt l (P b) l := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) := (hN k).finite
  have hM (U : Set X.part) (hU : IsClopen U) (hU' : U.Nonempty) : ∃ y ∈ U, 0 < X.ends.time y :=
    X.exists_time_pos U (isClopenOnStrata hU) hU'
  have h0 : (X.late.family Λ).IsCylindricalAfter X.ends c := ⟨fun _ _ => IsStraight.one, False.elim,
    hX, X.isLateTerm.isLocalOver.mono fun x y h => by rw [h], Empty.rec⟩
  have hQ : (1, X.late.toFun) ∈ X.ends.lateData 1 := ⟨fun _ _ => rfl, fun A x hx =>
    X.late.eq_zero fun h => (X.isLateTerm.le_time x h).not_gt hx, X.isLateTerm.isLate⟩
  have h1 : (X.late.family Λ).IsIn X.ends X.late X.data :=
    ⟨⟨h0.isCylindrical, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩, fun l => by
      rw [X.late.family_term]
      exact ⟨lateData_subset_layeredData one_pos hQ, fun _ _ => rfl⟩⟩
  have h2 {G : X.frame.Stretch} {τ τ' : (X.part → FormSpace) → X.part → FormSpace}
      (h : (G, τ) ∈ X.data) (h' : ∀ A, X.bundle.IsConnection A → τ' A = τ A) : (G, τ') ∈ X.data :=
    ⟨mem_layeredData_congr h.1 h', h.2⟩
  obtain ⟨Q, h3, h4, h5, h6⟩ := Family.exists_isComplete_of_coincidesAt h1 h0
    (isPathClosed_wallData one_pos hQ) h2
    (isContinuationClass_wallData one_pos hM) (by linarith) (by linarith) hM
    (fun k => (hN k).isRegular) h𝓣 hP hPc hf hΛ hP₁ h
  exact ⟨Q, ⟨h3, h4, h5⟩, h6⟩

end FurtherProofs.Orbifold.WallPart

/-
A checked step of a scan splits the old stage.
-/
import Canon.Lemmas.Khovanov.ColourScan.Check

/-!
# Soundness of a checked step

The slots of a step are kept slots, sources and targets of pivots.  The coordinates at the targets
of a chain of the old stage are removed by boundaries of sources, in the order of the pivots, the
coordinates at the kept slots are read as a chain of the new stage and those at the sources are
solved backwards.  The map commutes with the differentials up to corrected sources, so, where the
differential of the old stage squares to zero, the map of a checked step splits the old stage.

* `KhovanovB.ColourScan.Step.rolesOK`: the check that every slot has one part.
* `KhovanovB.ColourScan.Step.isSplit`, `KhovanovB.ColourScan.Step.exists_isSplit`: a checked step
  splits.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle Equiv

/-- The check that two parts are one. -/
def Role.same : Role → Role → Bool
  | .keep a, .keep b => Nat.beq a b
  | .source a, .source b => Nat.beq a b
  | .target a, .target b => Nat.beq a b
  | _, _ => false

/-- The check that a list is one scalar. -/
def isScalarList (c : ℤ) : List (ℕ × Coefficient) → Bool
  | [(_, ⟨[], [(a, [])]⟩)] => decide (a = c)
  | _ => false

variable (T T' : Stage) (X : Step)

/-- The check that the part of a slot points back at it. -/
def Step.slotRoleOK (σ : ℕ) : Bool :=
  match X.role σ with
  | .keep j => Nat.blt j T'.size && Nat.beq (X.kept j).slot σ
  | .source i => Nat.blt i X.numPivots && Nat.beq (X.pivot i).src σ
  | .target i => Nat.blt i X.numPivots && Nat.beq (X.pivot i).tgt σ

/-- The check of one kept slot. -/
def Step.keptOK (j : ℕ) : Bool :=
  Nat.blt (X.kept j).slot X.numSlots && (X.role (X.kept j).slot).same (.keep j) &&
    !((X.kept j).scale == 0) && allOf (fun e => Nat.blt e.1 X.numPivots) (X.kept j).into &&
    sameMoves (T'.gen j).moves ((X.slots T T').gen (X.kept j).slot).moves &&
    decide (((X.slots T T').gen (X.kept j).slot).deg = (T'.gen j).deg) &&
    Nat.beq ((X.slots T T').gen (X.kept j).slot).height (T'.gen j).height

/-- The check that an entry of the boundary of a pivot misses the earlier targets. -/
def Step.imageEntryOK (i : ℕ) (e : ℕ × Coefficient) : Bool :=
  match X.role e.1 with
  | .target l => Nat.ble i l
  | _ => true

/-- The check of one pivot: its slots, its scalar and its corrections. -/
def Step.pairOK (i : ℕ) : Bool :=
  Nat.blt (X.pivot i).src X.numSlots && (X.role (X.pivot i).src).same (.source i) &&
    Nat.blt (X.pivot i).tgt X.numSlots && (X.role (X.pivot i).tgt).same (.target i) &&
    !((X.pivot i).srcScale == 0) && !((X.pivot i).scalar == 0) &&
    allOf (fun e => Nat.blt e.1 i) (X.pivot i).corr &&
    sameMoves ((X.sources T T').gen i).moves ((X.slots T T').gen (X.pivot i).tgt).moves &&
    decide (((X.slots T T').gen (X.pivot i).tgt).deg = ((X.sources T T').gen i).deg) &&
    Nat.beq ((X.slots T T').gen (X.pivot i).tgt).height (((X.sources T T').gen i).height + 1) &&
    allOf (X.imageEntryOK i) (X.pivot i).image &&
    isScalarList (X.pivot i).scalar
      ((X.pivot i).image.filter fun e => Nat.beq e.1 (X.pivot i).tgt)

/-- The check that every slot has one part and that the parts fit. -/
def Step.rolesOK : Bool :=
  (List.range X.numSlots).all (X.slotRoleOK T') && (List.range T'.size).all (X.keptOK T T') &&
    (List.range X.numPivots).all (X.pairOK T T')

variable {T T' X}

/-- Parts that are checked to be one are equal. -/
theorem Role.eq_of_same : ∀ {a b : Role}, a.same b = true → a = b
  | .keep _, .keep _, h => congrArg Role.keep (Nat.eq_of_beq_eq_true h)
  | .source _, .source _, h => congrArg Role.source (Nat.eq_of_beq_eq_true h)
  | .target _, .target _, h => congrArg Role.target (Nat.eq_of_beq_eq_true h)

/-- The value of a list that is one scalar. -/
theorem sum_value_of_isScalarList {c : ℤ} {l : List (ℕ × Coefficient)}
    (h : isScalarList c l = true) (k : ℕ → Bool) : (l.map fun e => e.2.value k).sum = (c : ℂ) := by
  unfold isScalarList at h
  split at h
  · rw [← of_decide_eq_true h]
    simp [Coefficient.value, monValue]
  · simp at h

/-- What the check of the parts gives. -/
structure Step.HasRoles (X : Step) (T T' : Stage) : Prop where
  /-- Every slot has a part. -/
  cover : ∀ σ < X.numSlots, (∃ j < T'.size, (X.kept j).slot = σ) ∨
    (∃ i < X.numPivots, (X.pivot i).src = σ) ∨ ∃ i < X.numPivots, (X.pivot i).tgt = σ
  /-- The part of a kept slot. -/
  role_slot : ∀ j < T'.size, (X.kept j).slot < X.numSlots ∧ X.role (X.kept j).slot = .keep j
  /-- The part of a source. -/
  role_src : ∀ i < X.numPivots, (X.pivot i).src < X.numSlots ∧ X.role (X.pivot i).src = .source i
  /-- The part of a target. -/
  role_tgt : ∀ i < X.numPivots, (X.pivot i).tgt < X.numSlots ∧ X.role (X.pivot i).tgt = .target i
  /-- A scale does not vanish. -/
  scale_ne : ∀ j < T'.size, (X.kept j).scale ≠ 0
  /-- The corrections of a kept slot are at sources. -/
  into_lt : ∀ j < T'.size, ∀ e ∈ (X.kept j).into, e.1 < X.numPivots
  /-- A kept slot is a new generator. -/
  kept_gen : ∀ j < T'.size,
    sameMoves (T'.gen j).moves ((X.slots T T').gen (X.kept j).slot).moves = true ∧
      ((X.slots T T').gen (X.kept j).slot).deg = (T'.gen j).deg ∧
      ((X.slots T T').gen (X.kept j).slot).height = (T'.gen j).height
  /-- The scale of a source does not vanish. -/
  srcScale_ne : ∀ i < X.numPivots, (X.pivot i).srcScale ≠ 0
  /-- A scalar does not vanish. -/
  scalar_ne : ∀ i < X.numPivots, (X.pivot i).scalar ≠ 0
  /-- The corrections of a source are at earlier sources. -/
  corr_lt : ∀ i < X.numPivots, ∀ e ∈ (X.pivot i).corr, e.1 < i
  /-- A target is a source one step up. -/
  tgt_gen : ∀ i < X.numPivots,
    sameMoves ((X.sources T T').gen i).moves ((X.slots T T').gen (X.pivot i).tgt).moves = true ∧
      ((X.slots T T').gen (X.pivot i).tgt).deg = ((X.sources T T').gen i).deg ∧
      ((X.slots T T').gen (X.pivot i).tgt).height = ((X.sources T T').gen i).height + 1
  /-- The boundary of a pivot misses the earlier targets. -/
  image_le : ∀ i < X.numPivots, ∀ e ∈ (X.pivot i).image, ∀ l, X.role e.1 = .target l → i ≤ l
  /-- The boundary of a pivot is its scalar at its target. -/
  image_tgt : ∀ i < X.numPivots, isScalarList (X.pivot i).scalar
    ((X.pivot i).image.filter fun e => Nat.beq e.1 (X.pivot i).tgt) = true

/-- A checked step has its parts. -/
theorem Step.hasRoles_of_rolesOK (h : X.rolesOK T T' = true) : X.HasRoles T T' := by
  simp only [Step.rolesOK, Step.keptOK, Step.pairOK, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Nat.blt_eq, Nat.beq_eq, allOf_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨hσ, hj⟩, hi⟩ := h
  refine
    { cover := fun σ hlt => ?_
      role_slot := fun j h => ⟨(hj j h).1.1.1.1.1.1, Role.eq_of_same (hj j h).1.1.1.1.1.2⟩
      scale_ne := fun j h => (hj j h).1.1.1.1.2
      into_lt := fun j h => (hj j h).1.1.1.2
      kept_gen := fun j h => ⟨(hj j h).1.1.2, (hj j h).1.2, (hj j h).2⟩
      role_src := fun i h => ?_
      role_tgt := fun i h => ?_
      srcScale_ne := fun i h => ?_
      scalar_ne := fun i h => ?_
      corr_lt := fun i h => ?_
      tgt_gen := fun i h => ?_
      image_le := fun i h e he l hl => ?_
      image_tgt := fun i h => (hi i h).2 }
  · have hr := hσ σ hlt
    unfold Step.slotRoleOK at hr
    cases hx : X.role σ <;> simp only [hx, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hr
    · exact Or.inl ⟨_, hr⟩
    · exact Or.inr (Or.inl ⟨_, hr⟩)
    · exact Or.inr (Or.inr ⟨_, hr⟩)
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hi i h
    exact ⟨h1, Role.eq_of_same h2⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hi i h
    exact ⟨h1, Role.eq_of_same h2⟩
  · exact (hi i h).1.1.1.1.1.1.1.2
  · exact (hi i h).1.1.1.1.1.1.2
  · exact (hi i h).1.1.1.1.1.2
  · exact ⟨(hi i h).1.1.1.1.2, (hi i h).1.1.1.2, (hi i h).1.1.2⟩
  · have := (hi i h).1.2 e he
    simpa only [Step.imageEntryOK, hl, Nat.ble_eq] using this

variable {N : ℕ} [NeZero N] {n : ℕ} {π : (ℕ → Bool) → Perm (Fin N)} {t₀ : List (ℕ × ℕ)}

/-! ### Combinations at one slot -/

/-- A combination at a slot, generator by generator. -/
theorem combine_apply (pl : ℕ → List (ℕ × Coefficient)) (m : ℕ) (v : Chain N) (σ : ℕ)
    (s : ℕ → Bool) (κ : Fin N → Bool) :
    combine pl m v σ s κ = ∑ j ∈ Finset.range m,
      (((pl j).filter fun e => Nat.beq e.1 σ).map fun e => e.2.value (onNumbers κ)).sum *
        v j s κ := by
  show ∑ j ∈ Finset.range m, _ = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_map_filter, ← List.sum_map_mul_right]
  refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e _ => ?_)
  simp only [Nat.beq_eq]
  split_ifs <;> simp

/-- A combination at a slot that only one generator reaches. -/
theorem combine_eq_smul {pl : ℕ → List (ℕ × Coefficient)} {m : ℕ} {v : Chain N} {σ j : ℕ}
    (hj : j < m) {c : ℂ}
    (hc : ∀ k, (((pl j).filter fun e => Nat.beq e.1 σ).map fun e => e.2.value k).sum = c)
    (h0 : ∀ i < m, i ≠ j → ∀ e ∈ pl i, e.1 = σ → v i = 0) :
    combine pl m v σ = c • v j := by
  funext s κ
  rw [combine_apply, Finset.sum_eq_single j (fun i hi hne => ?_)
    fun hne => absurd (Finset.mem_range.2 hj) hne, hc]
  · rfl
  by_cases he : ∃ e ∈ pl i, e.1 = σ
  · obtain ⟨e, he, heσ⟩ := he
    rw [h0 i (Finset.mem_range.1 hi) hne e he heσ]
    simp
  · rw [List.filter_eq_nil_iff.2 fun e h hb => he ⟨e, h, Nat.eq_of_beq_eq_true hb⟩]
    simp

/-- A combination at a slot that no generator reaches. -/
theorem combine_eq_zero {pl : ℕ → List (ℕ × Coefficient)} {m : ℕ} {v : Chain N} {σ : ℕ}
    (h0 : ∀ i < m, ∀ e ∈ pl i, e.1 = σ → v i = 0) : combine pl m v σ = 0 := by
  funext s κ
  rw [combine_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases he : ∃ e ∈ pl i, e.1 = σ
  · obtain ⟨e, he, heσ⟩ := he
    rw [h0 i (Finset.mem_range.1 hi) e he heσ]
    simp
  · rw [List.filter_eq_nil_iff.2 fun e h hb => he ⟨e, h, Nat.eq_of_beq_eq_true hb⟩]
    simp

namespace Step.HasRoles

variable (hR : X.HasRoles T T')

include hR

omit [NeZero N] in
/-- A target is no source. -/
theorem src_ne_tgt {i l : ℕ} (hi : i < X.numPivots) (hl : l < X.numPivots) :
    (X.pivot i).src ≠ (X.pivot l).tgt := fun e => by
  have := (hR.role_src i hi).2
  rw [e, (hR.role_tgt l hl).2] at this
  cases this

omit [NeZero N] in
/-- A kept slot is no source. -/
theorem src_ne_slot {i j : ℕ} (hi : i < X.numPivots) (hj : j < T'.size) :
    (X.pivot i).src ≠ (X.kept j).slot := fun e => by
  have := (hR.role_src i hi).2
  rw [e, (hR.role_slot j hj).2] at this
  cases this

omit [NeZero N] in
/-- Distinct pivots have distinct sources. -/
theorem src_injective {i l : ℕ} (hi : i < X.numPivots) (hl : l < X.numPivots)
    (e : (X.pivot i).src = (X.pivot l).src) : i = l := by
  have := (hR.role_src i hi).2
  rw [e, (hR.role_src l hl).2] at this
  cases this
  rfl

omit [NeZero N] in
/-- The slots of the corrected source of a pivot are sources. -/
theorem exists_src_of_mem_spreadList {i : ℕ} (hi : i < X.numPivots) {e : ℕ × Coefficient}
    (he : e ∈ X.spreadList i) : ∃ l ≤ i, (X.pivot l).src = e.1 := by
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨i, le_rfl, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact ⟨d.1, (hR.corr_lt i hi d hd).le, rfl⟩

/-- The corrected sources vanish at the targets. -/
theorem spread_tgt (a : Chain N) {l : ℕ} (hl : l < X.numPivots) :
    X.spread N a (X.pivot l).tgt = 0 :=
  combine_eq_zero fun i hi e he heσ => by
    obtain ⟨l', hle, hsrc⟩ := hR.exists_src_of_mem_spreadList hi he
    exact absurd (hsrc.trans heσ) (hR.src_ne_tgt (by omega) hl)

/-- The corrected sources vanish at the kept slots. -/
theorem spread_slot (a : Chain N) {j : ℕ} (hj : j < T'.size) :
    X.spread N a (X.kept j).slot = 0 :=
  combine_eq_zero fun i hi e he heσ => by
    obtain ⟨l', hle, hsrc⟩ := hR.exists_src_of_mem_spreadList hi he
    exact absurd (hsrc.trans heσ) (hR.src_ne_slot (by omega) hj)

/-- The corrected sources at a source with nothing later. -/
theorem spread_src {a : Chain N} {l : ℕ} (hl : l < X.numPivots)
    (ha : ∀ i < X.numPivots, l < i → a i = 0) :
    X.spread N a (X.pivot l).src = ((X.pivot l).srcScale : ℂ) • a l := by
  refine combine_eq_smul hl (fun k => ?_) fun i hi hne e he heσ => ?_
  · rw [Step.spreadList, List.filter_cons_of_pos (by simp),
      List.filter_eq_nil_iff.2 fun e he hb => ?_]
    · simp [value_scalarCoefficient]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    have hlt := hR.corr_lt l hl d hd
    exact absurd (hR.src_injective (hlt.trans hl) hl (Nat.eq_of_beq_eq_true hb)) hlt.ne
  · obtain ⟨l', hle, hsrc⟩ := hR.exists_src_of_mem_spreadList hi he
    have := hR.src_injective (by omega) hl (hsrc.trans heσ)
    exact ha i hi (by omega)

/-- The new generators vanish at the targets. -/
theorem place_tgt (v : Chain N) {l : ℕ} (hl : l < X.numPivots) :
    X.place T' N v (X.pivot l).tgt = 0 :=
  combine_eq_zero fun j hj e he heσ => by
    exfalso
    rcases List.mem_cons.1 he with rfl | he
    · have := (hR.role_slot j hj).2
      rw [show (X.kept j).slot = (X.pivot l).tgt from heσ, (hR.role_tgt l hl).2] at this
      cases this
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact hR.src_ne_tgt (hR.into_lt j hj d hd) hl heσ

/-- The new generators at a kept slot. -/
theorem place_slot (v : Chain N) {j : ℕ} (hj : j < T'.size) :
    X.place T' N v (X.kept j).slot = ((X.kept j).scale : ℂ) • v j := by
  refine combine_eq_smul hj (fun k => ?_) fun i hi hne e he heσ => ?_
  · rw [Step.placeList, List.filter_cons_of_pos (by simp),
      List.filter_eq_nil_iff.2 fun e he hb => ?_]
    · simp [value_scalarCoefficient]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact hR.src_ne_slot (hR.into_lt j hj d hd) hj (Nat.eq_of_beq_eq_true hb)
  · exfalso
    rcases List.mem_cons.1 he with rfl | he
    · have := (hR.role_slot i hi).2
      rw [show (X.kept i).slot = (X.kept j).slot from heσ, (hR.role_slot j hj).2] at this
      cases this
      exact hne rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact hR.src_ne_slot (hR.into_lt i hi d hd) hj heσ

end Step.HasRoles

/-! ### Chains at one generator -/

/-- The value of a chain of one generator as a chain of another like it. -/
theorem single_mem {A B : Stage} (hpos : B.pos = A.pos) (hdead : B.dead = A.dead) {a b : ℕ}
    (hb : b < B.size) (hperm : swapsPerm N (B.gen b).moves = swapsPerm N (A.gen a).moves)
    (hdeg : (B.gen b).deg = (A.gen a).deg) {h h' : ℤ}
    (hh : ((B.gen b).height : ℤ) + h = (A.gen a).height + h') {p : ℤ} {u : Chain N}
    (hu : u ∈ A.complex n π h p) : single b (u a) ∈ B.complex n π h' p := by
  rw [Stage.mem_complex] at hu ⊢
  intro g s
  by_cases e : g = b
  swap
  · rw [single_of_ne e]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  subst e
  rw [single_self]
  have hP : B.deadSet N = A.deadSet N := by rw [Stage.deadSet, Stage.deadSet, hdead]
  have hσ : B.perm π g s = A.perm π a s := by rw [Stage.perm, Stage.perm, hperm]
  by_cases hA : A.InPlace n h a s
  · refine ⟨fun _ => ?_, fun hB => absurd ⟨hb, hpos ▸ hA.2.1, ?_⟩ hB⟩
    · rw [hP, hσ, hdeg, hpos]
      exact (hu a s).1 hA
    · have := hA.2.2
      rw [hpos]
      omega
  · rw [(hu a s).2 hA]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩

/-- A chain of a stage vanishes past the generators. -/
theorem eq_zero_of_size_le {A : Stage} {h p : ℤ} {u : Chain N} (hu : u ∈ A.complex n π h p)
    {g : ℕ} (hg : A.size ≤ g) : u g = 0 :=
  funext fun s => (Stage.mem_complex.1 hu g s).2 fun hip => absurd hip.1 (by omega)

omit [NeZero N] in
/-- The value at a generator of a sum of chains at single generators. -/
theorem sum_single_apply (m : ℕ) (f : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ) (g : ℕ) :
    (∑ j ∈ Finset.range m, single j (f j)) g = if g < m then f g else 0 := by
  rw [Finset.sum_apply]
  simp [single, Finset.sum_ite_eq]

/-- A chain of a stage is the sum of its values at single generators. -/
theorem sum_single_eq {A : Stage} {h p : ℤ} {u : Chain N} (hu : u ∈ A.complex n π h p) :
    ∑ j ∈ Finset.range A.size, single j (u j) = u := by
  funext g
  rw [sum_single_apply]
  split_ifs with hg
  · rfl
  · rw [eq_zero_of_size_le hu (not_lt.1 hg)]

/-- Chains on the slots are determined by the chain that they give. -/
theorem Step.eq_zero_of_psi (hπ : IsSetting n t₀ π) (h : X.shapeOK T T' N n t₀ = true)
    {i p : ℤ} {η : Chain N} (hη : η ∈ (X.slots T T').complex n π i p) (h0 : X.psi T N η = 0) :
    η = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hslot⟩ := shape_spec h
  funext σ
  by_cases hσ : σ < X.numSlots
  · obtain ⟨ho, hoi, hfirst⟩ := hslot σ hσ
    rw [← hfirst]
    exact Step.eq_zero_of_psi_row hπ h hη ho (fun s _ _ => by rw [h0]; rfl) hoi
  · exact eq_zero_of_size_le hη (not_lt.1 hσ)

/-- **The boundary of a checked source at the targets up to its own.** -/
theorem Step.exists_boundary_tgt (hπ : IsSetting n t₀ π) (hT : stageOK N n T = true)
    (h : X.shapeOK T T' N n t₀ = true)
    (hsp : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 0 X.spreadList) = true)
    (him : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 1 fun i => (X.pivot i).image) = true)
    (hlk : X.linksOK T T' N t₀ = true) (hR : X.HasRoles T T') {k : ℕ} (hk : k < X.numPivots)
    {keep : ℕ} (hkeep : X.keepOK keep = true) (hchk : X.pivotOK T keep k =
        true) {i p : ℤ} {x : (ℕ → Bool) → (Fin N → Bool) → ℂ}
    (hx : single k x ∈ (X.sources T T').complex n π i p) :
    ∃ ζ ∈ (X.slots T T').complex n π (i + 1) p,
      X.psi T N ζ = T.diff n (X.psi T N (X.spread N (single k x))) ∧
      (∀ l < k, ζ (X.pivot l).tgt = 0) ∧
      ζ (X.pivot k).tgt = ((T.delta : ℂ)⁻¹ * (X.pivot k).scalar) • x := by
  obtain ⟨ζ, hζ, hpsi, hrow⟩ :=
    Step.exists_boundary_single hπ hT h hsp him hlk hk hkeep hchk hx
  obtain ⟨-, -, -, -, -, -, -, -, hslot⟩ := shape_spec h
  have key : ∀ l ≤ k, ζ (X.pivot l).tgt = (T.delta : ℂ)⁻¹ •
      combine (fun i => (X.pivot i).image) X.numPivots (single k x) (X.pivot l).tgt := by
    intro l hl
    have hl' : l < X.numPivots := by omega
    obtain ⟨ho, hoi, hfirst⟩ := hslot _ (hR.role_tgt l hl').1
    have := hrow _ _ ho hoi (List.any_eq_true.2 ⟨_, List.mem_range.2 hoi, by
      rw [hfirst, (hR.role_tgt l hl').2]
      exact Nat.ble_eq_true_of_le hl⟩)
    rw [hfirst] at this
    rw [this, Pi.add_apply, Pi.smul_apply, show (X.slots T T').outer n (X.spread N (single k x))
      (X.pivot l).tgt = 0 from ?_, zero_add]
    funext s κ
    show _ * edgeSum _ _ _ _ = (0 : ℂ)
    rw [edgeSum_eq_zero fun c _ _ => by rw [hR.spread_tgt _ hl']; rfl, mul_zero]
  refine ⟨ζ, hζ, hpsi, fun l hl => ?_, ?_⟩
  · rw [key l hl.le, combine_eq_zero fun j hj e he heσ => ?_, smul_zero]
    by_cases hjk : j = k
    · subst hjk
      have hle := hR.image_le j hk e he l (heσ ▸ (hR.role_tgt l (by omega)).2)
      omega
    · exact single_of_ne hjk x
  · rw [key k le_rfl, combine_eq_smul hk (sum_value_of_isScalarList (hR.image_tgt k hk))
      (fun j _ hne _ _ _ => single_of_ne hne x), single_self, smul_smul]

/-- **Chains on the slots that vanish off the sources are corrected sources.** -/
theorem Step.exists_spread_eq (hR : X.HasRoles T T') (h : X.shapeOK T T' N n t₀ = true)
    (hsp : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 0 X.spreadList) = true) {i p : ℤ} {θ : Chain N}
    (hθ : θ ∈ (X.slots T T').complex n π i p) (hslot : ∀ j < T'.size, θ (X.kept j).slot = 0)
    (htgt : ∀ l < X.numPivots, θ (X.pivot l).tgt = 0) :
    ∃ α ∈ (X.sources T T').complex n π i p, X.spread N α = θ := by
  have hmem : ∀ {α : Chain N}, α ∈ (X.sources T T').complex n π i p →
      X.spread N α ∈ (X.slots T T').complex n π i p := fun hα => by
    have h' := combine_mem (T' := T') (A := X.sources T T') h rfl rfl hsp hα
    rw [Nat.cast_zero, add_zero] at h'
    exact h'
  have hsolve : ∀ d ≤ X.numPivots, ∃ α ∈ (X.sources T T').complex n π i p,
      ∀ l < X.numPivots, X.numPivots ≤ l + d →
        X.spread N α (X.pivot l).src = θ (X.pivot l).src := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨0, Submodule.zero_mem _, fun l hl hle => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨α, hα, hsolved⟩ := ih (by omega)
      set k := X.numPivots - (d + 1) with hk
      have hk' : k < X.numPivots := by omega
      set c : ℂ := ((X.pivot k).srcScale : ℂ)⁻¹ with hc
      set x := (c • (θ - X.spread N α)) (X.pivot k).src with hxdef
      refine ⟨α + single k x, Submodule.add_mem _ hα
        (single_mem (A := X.slots T T') (B := X.sources T T') (a := (X.pivot k).src)
          (u := c • (θ - X.spread N α)) rfl rfl hk' rfl rfl rfl
          (Submodule.smul_mem _ c (Submodule.sub_mem _ hθ (hmem hα)))), fun l hl hle => ?_⟩
      rw [map_add, Pi.add_apply]
      by_cases hlk : l = k
      · subst hlk
        have hs : ((X.pivot k).srcScale : ℂ) ≠ 0 := by exact_mod_cast hR.srcScale_ne k hl
        rw [hR.spread_src (a := single k x) hl (fun j _ hj => single_of_ne (by omega) x),
          single_self, hxdef, Pi.smul_apply, smul_smul, hc, mul_inv_cancel₀ hs, one_smul]
        simp
      · rw [hR.spread_src (a := single k x) hl (fun j _ hj => single_of_ne (by omega) x),
          single_of_ne hlk, smul_zero, add_zero, hsolved l hl (by omega)]
  obtain ⟨α, hα, hsolved⟩ := hsolve X.numPivots le_rfl
  refine ⟨α, hα, funext fun σ => ?_⟩
  by_cases hσ : σ < X.numSlots
  · obtain ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ := hR.cover σ hσ
    · rw [hR.spread_slot _ hj, hslot j hj]
    · exact hsolved l hl (by omega)
    · rw [hR.spread_tgt _ hl, htgt l hl]
  · rw [eq_zero_of_size_le (hmem hα) (not_lt.1 hσ), eq_zero_of_size_le hθ (not_lt.1 hσ)]

/-- **A checked step commutes with the differentials up to corrected sources.** -/
theorem Step.defect_mem (hπ : IsSetting n t₀ π) (hT : stageOK N n T = true)
    (hT' : stageOK N n T' = true) (h : X.shapeOK T T' N n t₀ = true) (hR : X.HasRoles T T')
    (hpl : (List.range T'.size).all (X.combineOK T T' N T' 0 X.placeList) = true)
    (hsp : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 0 X.spreadList) = true)
    (hlk : X.linksOK T T' N t₀ = true) {keep : ℕ} (hkeep : X.keepOK keep = true)
    (hchain : ∀ j < T'.size, X.chainOK T T' keep j = true) {i p : ℤ} {v : Chain N}
    (hv : v ∈ T'.complex n π i p) :
    T.diff n (X.embed T T' N v) - X.embed T T' N (T'.diff n v) ∈
      ((X.sources T T').complex n π (i + 1) p).map (X.psi T N ∘ₗ X.spread N) := by
  obtain ⟨-, -, hpos', -, -, -, -, -, hslot⟩ := shape_spec h
  have hin : ∀ {i : ℤ} {w : Chain N}, w ∈ T'.complex n π i p →
      X.embed T T' N w ∈ T.complex n π i p := fun {i} {w} hw => by
    refine Step.psi_mem hπ h ?_
    simpa [Step.place] using combine_mem h hpos' rfl hpl hw
  obtain ⟨θ, hθ, hθD⟩ := Step.exists_psi hπ h (Submodule.sub_mem _
    ((isFiltered_of_stageOK hπ hT).map_mem _ _ _ (hin hv))
    (hin ((isFiltered_of_stageOK hπ hT').map_mem _ _ _ hv)))
  have hzero : ∀ σ < X.numSlots, (∀ l, X.role σ ≠ .source l) → θ σ = 0 := fun σ hσ hns => by
    obtain ⟨ho, hoi, hfirst⟩ := hslot σ hσ
    rw [← hfirst]
    refine Step.eq_zero_of_psi_row hπ h hθ ho (fun s hs _ => ?_) hoi
    rw [hθD]
    refine Step.diff_sub_embed_apply hπ hT hT' h hpl hlk hchain hv ?_
    rw [show 2 * ((X.origin σ).1 / 2) + bitOf s T.pos = (X.origin σ).1 by omega]
    exact bit_of_keepOK hkeep hσ hns
  obtain ⟨α, hα, hspr⟩ := Step.exists_spread_eq hR h hsp hθ
    (fun j hj => hzero _ (hR.role_slot j hj).1 fun l e => by
      rw [(hR.role_slot j hj).2] at e
      cases e)
    fun l hl => hzero _ (hR.role_tgt l hl).1 fun m e => by
      rw [(hR.role_tgt l hl).2] at e
      cases e
  exact ⟨α, hα, by rw [LinearMap.comp_apply, hspr, hθD]⟩

/-- **A checked step splits the old stage.** -/
theorem Step.isSplit (hπ : IsSetting n t₀ π) (hT : stageOK N n T = true)
    (hT' : stageOK N n T' = true) (h : X.shapeOK T T' N n t₀ = true)
    (hpl : (List.range T'.size).all (X.combineOK T T' N T' 0 X.placeList) = true)
    (hsp : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 0 X.spreadList) = true)
    (him : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 1 fun i => (X.pivot i).image) = true)
    (hlk : X.linksOK T T' N t₀ = true) (hroles : X.rolesOK T T' = true)
    {keep : ℕ} (hkeep : X.keepOK keep = true)
    (hchain : ∀ j < T'.size, X.chainOK T T' keep j = true)
    (hpivot : ∀ i < X.numPivots, X.pivotOK T keep i = true)
    (hdd : ∀ i p v, v ∈ T.complex n π i p → T.diff n (T.diff n v) = 0) :
    IsSplit (T.diff n) (T.complex n π) (T'.diff n) (T'.complex n π) (X.embed T T' N) := by
  have hR := Step.hasRoles_of_rolesOK hroles
  obtain ⟨hn, hpos, hpos', -, -, -, -, -, -⟩ := shape_spec h
  obtain ⟨-, -, hδ, -⟩ := stage_spec hT
  have hδc : (T.delta : ℂ) ≠ 0 := by exact_mod_cast hδ
  have hplace : ∀ {i p : ℤ} {v : Chain N}, v ∈ T'.complex n π i p →
      X.place T' N v ∈ (X.slots T T').complex n π i p := fun hv => by
    simpa [Step.place] using combine_mem h hpos' rfl hpl hv
  have hspread : ∀ {i p : ℤ} {a : Chain N}, a ∈ (X.sources T T').complex n π i p →
      X.spread N a ∈ (X.slots T T').complex n π i p := fun ha => by
    have h' := combine_mem (T' := T') (A := X.sources T T') h rfl rfl hsp ha
    rw [Nat.cast_zero, add_zero] at h'
    exact h'
  refine IsSplit.of_defect (isFiltered_of_stageOK hπ hT') hdd
    (fun i p v hv => Step.psi_mem hπ h (hplace hv))
    (fun i p => ((X.sources T T').complex n π i p).map (X.psi T N ∘ₗ X.spread N))
    (fun i p => ?_) (fun i p q hpq => Submodule.map_mono (complex_antitone _ i hpq))
    (fun i p u hu => ?_) (fun i p v a b hv ha hb hsum => ?_) fun i p v hv =>
      Step.defect_mem hπ hT hT' h hR hpl hsp hlk hkeep hchain hv
  · rintro _ ⟨a, ha, rfl⟩
    exact Step.psi_mem hπ h (hspread ha)
  · -- the targets are cleared in the order of the pivots
    have hclear : ∀ k ≤ X.numPivots, ∃ η ∈ (X.slots T T').complex n π i p,
        ∃ β ∈ (X.sources T T').complex n π (i - 1) p,
          u = X.psi T N η + T.diff n (X.psi T N (X.spread N β)) ∧
          ∀ l < k, η (X.pivot l).tgt = 0 := by
      intro k
      induction k with
      | zero =>
        obtain ⟨η, hη, rfl⟩ := Step.exists_psi hπ h hu
        exact fun _ => ⟨η, hη, 0, Submodule.zero_mem _, by simp, fun l hl => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨η, hη, β, hβ, hu', hzero⟩ := ih (by omega)
        set c : ℂ := (T.delta : ℂ) * ((X.pivot k).scalar : ℂ)⁻¹ with hc
        obtain ⟨hmoves, hdeg, hht⟩ := hR.tgt_gen k hk
        have hx : single k ((c • η) (X.pivot k).tgt) ∈
            (X.sources T T').complex n π (i - 1) p := by
          refine single_mem (A := X.slots T T') (B := X.sources T T') (a := (X.pivot k).tgt)
            (u := c • η) rfl rfl hk ?_ hdeg.symm ?_
            (Submodule.smul_mem _ c hη)
          · exact swapsPerm_eq_of_sameMoves (slot_gen_moves_lt h (hR.role_src k hk).1)
              (slot_gen_moves_lt h (hR.role_tgt k hk).1) hmoves
          · rw [hht]
            push_cast
            ring
        obtain ⟨ζ, hζ, hpsi, hlow, htop⟩ :=
          Step.exists_boundary_tgt hπ hT h hsp him hlk hR hk hkeep (hpivot k hk) hx
        rw [sub_add_cancel] at hζ
        refine ⟨η - ζ, Submodule.sub_mem _ hη hζ, β + _, Submodule.add_mem _ hβ hx, ?_,
          fun l hl => ?_⟩
        · rw [hu', map_sub, map_add, map_add, map_add, hpsi]
          abel
        · rw [Pi.sub_apply]
          obtain hl | rfl := (Nat.lt_succ_iff_lt_or_eq.1 hl)
          · rw [hzero l hl, hlow l hl, sub_zero]
          · have hs : ((X.pivot l).scalar : ℂ) ≠ 0 := by exact_mod_cast hR.scalar_ne l hk
            rw [htop, Pi.smul_apply, smul_smul, hc]
            field_simp
            simp
    obtain ⟨η, hη, β, hβ, hu', hzero⟩ := hclear X.numPivots le_rfl
    -- the kept slots give the chain of the new stage
    set v := ∑ j ∈ Finset.range T'.size,
      single j ((((X.kept j).scale : ℂ)⁻¹ • η) (X.kept j).slot) with hvdef
    have hv : v ∈ T'.complex n π i p := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      obtain ⟨hmoves, hdeg, hht⟩ := hR.kept_gen j hj
      have hdead : T'.dead = (X.slots T T').dead := rfl
      refine single_mem (A := X.slots T T') (a := (X.kept j).slot)
        (u := ((X.kept j).scale : ℂ)⁻¹ • η) hpos' hdead hj ?_ hdeg.symm (by rw [hht])
        (Submodule.smul_mem _ _ hη)
      refine swapsPerm_eq_of_sameMoves (fun q hq => ?_)
        (slot_gen_moves_lt h (hR.role_slot j hj).1) hmoves
      have := of_pairsBelow ((links_spec hlk).2.1 j hj).1 q hq
      omega
    have hslot : ∀ j < T'.size, (η - X.place T' N v) (X.kept j).slot = 0 := fun j hj => by
      have hs : ((X.kept j).scale : ℂ) ≠ 0 := by exact_mod_cast hR.scale_ne j hj
      rw [Pi.sub_apply, hR.place_slot v hj, hvdef, sum_single_apply, if_pos hj, Pi.smul_apply,
        smul_smul, mul_inv_cancel₀ hs, one_smul, sub_self]
    have htgt : ∀ l < X.numPivots, (η - X.place T' N v) (X.pivot l).tgt = 0 := fun l hl => by
      rw [Pi.sub_apply, hR.place_tgt v hl, hzero l hl, sub_zero]
    obtain ⟨α, hα, hspr⟩ :=
      Step.exists_spread_eq hR h hsp (Submodule.sub_mem _ hη (hplace hv)) hslot htgt
    refine ⟨v, hv, _, Submodule.mem_map_of_mem hα, _, Submodule.mem_map_of_mem hβ, ?_⟩
    simp only [Step.embed, LinearMap.comp_apply]
    rw [hspr, map_sub, add_sub_cancel, hu']
  · obtain ⟨α, hα, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨β, hβ, rfl⟩ := Submodule.mem_map.1 hb
    simp only [LinearMap.comp_apply, Step.embed] at hsum ⊢
    have hex : ∀ k < X.numPivots, ∃ ζ ∈ (X.slots T T').complex n π i p,
        X.psi T N ζ = T.diff n (X.psi T N (X.spread N (single k (β k)))) ∧
        (∀ l < k, ζ (X.pivot l).tgt = 0) ∧
        ζ (X.pivot k).tgt = ((T.delta : ℂ)⁻¹ * (X.pivot k).scalar) • β k := fun k hk => by
      have hx : single k (β k) ∈ (X.sources T T').complex n π (i - 1) p :=
        single_mem (A := X.sources T T') (B := X.sources T T') (a := k) (u := β) rfl rfl hk rfl rfl
          rfl hβ
      have := Step.exists_boundary_tgt hπ hT h hsp him hlk hR hk hkeep (hpivot k hk) hx
      rwa [sub_add_cancel] at this
    choose! ζ hζ hpsi hlow htop using hex
    have hsumζ : ∑ k ∈ Finset.range X.numPivots, ζ k ∈ (X.slots T T').complex n π i p :=
      Submodule.sum_mem _ fun k hk => hζ k (Finset.mem_range.1 hk)
    have hmem := Submodule.add_mem _ (Submodule.add_mem _ (hplace hv) (hspread hα)) hsumζ
    have hη0 : X.place T' N v + X.spread N α + ∑ k ∈ Finset.range X.numPivots, ζ k = 0 := by
      refine Step.eq_zero_of_psi hπ h hmem ?_
      rw [map_add, map_add, map_sum,
        Finset.sum_congr rfl fun k hk => hpsi k (Finset.mem_range.1 hk), ← map_sum, ← map_sum,
        ← map_sum, show X.numPivots = (X.sources T T').size from rfl, sum_single_eq hβ]
      exact hsum
    have hβ0 : ∀ l < X.numPivots, β l = 0 := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        intro hl
        have hat := congrFun hη0 (X.pivot l).tgt
        rw [Pi.add_apply, Pi.add_apply, hR.place_tgt v hl, hR.spread_tgt α hl, zero_add, zero_add,
          Finset.sum_apply, Finset.sum_eq_single l (fun k hk hne => ?_)
            (fun hne => absurd (Finset.mem_range.2 hl) hne), htop l hl] at hat
        · exact (smul_eq_zero.1 hat).resolve_left
            (mul_ne_zero (inv_ne_zero hδc) (by exact_mod_cast hR.scalar_ne l hl))
        rw [Finset.mem_range] at hk
        obtain hkl | hkl := Nat.lt_or_gt_of_ne hne
        · have h0 : X.psi T N (ζ k) = 0 := by
            rw [hpsi k hk, ih k hkl hk,
              show single k (0 : (ℕ → Bool) → (Fin N → Bool) → ℂ) = 0 from
                funext fun g => ite_self _, map_zero, map_zero, map_zero]
          rw [Step.eq_zero_of_psi hπ h (hζ k hk) h0]
          rfl
        · exact hlow k hk l hkl
    have hβz : β = 0 := funext fun l => if hl : l < X.numPivots then hβ0 l hl
      else eq_zero_of_size_le hβ (not_lt.1 hl)
    subst hβz
    simp only [map_zero, add_zero] at hsum
    rw [← map_add] at hsum
    have hη := Step.eq_zero_of_psi hπ h (Submodule.add_mem _ (hplace hv) (hspread hα)) hsum
    have hv0 : v = 0 := funext fun j => if hj : j < T'.size then by
        have hat := congrFun hη (X.kept j).slot
        rw [Pi.add_apply, hR.place_slot v hj, hR.spread_slot α hj, add_zero] at hat
        exact (smul_eq_zero.1 hat).resolve_left (by exact_mod_cast hR.scale_ne j hj)
      else eq_zero_of_size_le hv (not_lt.1 hj)
    subst hv0
    simp only [map_zero, zero_add] at hη
    exact ⟨rfl, by rw [hη, map_zero], by rw [map_zero, map_zero]⟩

/-- **A step all of whose checks pass splits the old stage**, the equations given as one check of
each kind. -/
theorem Step.exists_isSplit (hπ : IsSetting n t₀ π) (hT : stageOK N n T = true)
    (hT' : stageOK N n T' = true) (h : X.shapeOK T T' N n t₀ = true)
    (hpl : (List.range T'.size).all (X.combineOK T T' N T' 0 X.placeList) = true)
    (hsp : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 0 X.spreadList) = true)
    (him : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 1 fun i => (X.pivot i).image) = true)
    (hlk : X.linksOK T T' N t₀ = true) (hroles : X.rolesOK T T' = true)
    {keep : ℕ} (hkeep : X.keepOK keep = true)
    (hchain : (List.range T'.size).all (X.chainOK T T' keep) = true)
    (hpivot : (List.range X.numPivots).all (X.pivotOK T keep) = true)
    (hdd : ∀ i p v, v ∈ T.complex n π i p → T.diff n (T.diff n v) = 0) :
    ∃ ι, IsSplit (T.diff n) (T.complex n π) (T'.diff n) (T'.complex n π) ι :=
  ⟨_, X.isSplit hπ hT hT' h hpl hsp him hlk hroles hkeep
    (fun j hj => List.all_eq_true.1 hchain j (List.mem_range.2 hj))
    (fun i hi => List.all_eq_true.1 hpivot i (List.mem_range.2 hi)) hdd⟩

/-! ### Checks given in parts -/

/-- A check on a range of numbers from checks on its first `b` and on the others. -/
theorem all_range'_split {p : ℕ → Bool} {a m : ℕ} (b : ℕ) (hb : b ≤ m)
    (h : (List.range' a b).all p = true) (h' : (List.range' (a + b) (m - b)).all p = true) :
    (List.range' a m).all p = true := by
  rw [show m = b + (m - b) by omega, ← List.range'_append_1, List.all_append, h, h', Bool.and_self]

/-- A check on the numbers below `m` from one on the range from `0`. -/
theorem all_range_of_range' {p : ℕ → Bool} {m : ℕ} (h : (List.range' 0 m).all p = true) :
    (List.range m).all p = true := by
  rwa [List.range_eq_range']

omit [NeZero N] in
/-- The check of a stage in two parts. -/
theorem stageOK_intro (h : (Nat.ble (2 * n) N && Nat.ble T.pos n && !(T.delta == 0)) = true)
    (hgen : (List.range T.size).all (fun g₀ => force g₀ fun g =>
      pairsBelow (2 * T.pos) (T.gen g).moves &&
        allOf (fun e => force e.1 fun t => Nat.blt t T.size &&
          Nat.beq (T.gen t).height ((T.gen g).height + 1) &&
          entryOK N e.2 (T.gen g).moves (T.gen t).moves ((T.gen t).deg - (T.gen g).deg))
          (T.gen g).out) = true) : stageOK N n T = true := by
  rw [stageOK, h, hgen, Bool.and_self]

omit [NeZero N] in
/-- The check of the shape of a step in three parts. -/
theorem Step.shapeOK_intro
    (h : (Nat.ble (2 * n) N && Nat.blt T.pos n && Nat.beq T'.pos (T.pos + 1) &&
      decide (T'.dead = X.points ++ T.dead) && decide (T'.dead.Nodup) &&
      allOf (fun x => Nat.blt x N) T'.dead &&
      allOf (fun x => Nat.blt x (2 * (T.pos + 1))) X.points) = true)
    (hrow : (List.range (2 * T.size)).all (X.rowOK T t₀) = true)
    (hslot : (List.range X.numSlots).all (X.slotOK T) = true) :
    X.shapeOK T T' N n t₀ = true := by
  rw [Step.shapeOK, h, hrow, hslot, Bool.and_self, Bool.and_self]

omit [NeZero N] in
/-- The check of the roles of a step in three parts. -/
theorem Step.rolesOK_intro (hslot : (List.range X.numSlots).all (X.slotRoleOK T') = true)
    (hkept : (List.range T'.size).all (X.keptOK T T') = true)
    (hpair : (List.range X.numPivots).all (X.pairOK T T') = true) :
    X.rolesOK T T' = true := by
  rw [Step.rolesOK, hslot, hkept, hpair, Bool.and_self, Bool.and_self]

omit [NeZero N] in
/-- The check of the pairs of a step in three parts. -/
theorem Step.linksOK_intro
    (hrow : (List.range (2 * T.size)).all (fun r => pairsBelow (2 * (T.pos + 1)) (T.rowMoves r) &&
      pairsOK t₀ (2 * (T.pos + 1)) (T.rowMoves r) (X.rowPairs r)) = true)
    (hnew : (List.range T'.size).all (fun j => pairsBelow (2 * (T.pos + 1)) (T'.gen j).moves &&
      pairsOK t₀ (2 * (T.pos + 1)) (T'.gen j).moves (X.newPairs j) &&
      X.pairsAwayOK N (X.newPairs j) &&
      allOf (fun d => allOf (fun x => Nat.blt x N && allOf (fun z => !(Nat.beq z x)) X.points)
        d.2.points) (T'.gen j).out) = true)
    (hsrc : (List.range X.numPivots).all (fun i =>
      pairsBelow (2 * (T.pos + 1)) ((X.sources T T').gen i).moves &&
      pairsOK t₀ (2 * (T.pos + 1)) ((X.sources T T').gen i).moves (X.srcPairs i) &&
      X.pairsAwayOK N (X.srcPairs i)) = true) :
    X.linksOK T T' N t₀ = true := by
  rw [Step.linksOK, hrow, hnew, hsrc, Bool.and_self, Bool.and_self]

end ColourScan

end KhovanovB

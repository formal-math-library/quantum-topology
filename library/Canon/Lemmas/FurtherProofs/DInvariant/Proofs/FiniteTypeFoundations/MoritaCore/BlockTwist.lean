import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.HandleTwist

/-!
# Twists about blocks of handles

For a block `[p, p + h)` of the handles the conjugation of its generators by its product of
commutators fixes the surface word.  The blocks of one size are conjugate, and the blocks of three
neighbours satisfy the lantern relation.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.isConj_blockTwist`: blocks of one
  size give conjugate twists.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.blockTwist_lantern`: the lantern
  relation.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.handleTwist_eq_blockTwist`: the first
  handles. -/

open Matrix

open scoped commutatorElement

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

/-- The handle of a generator. -/
def handle : Fin g ⊕ Fin g → ℕ := Sum.elim Fin.val Fin.val

variable (g) in
/-- The commutator of the handle `j`, trivial when there is no such handle. -/
def handleWord (j : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  if h : j < g then ⁅genA ⟨j, h⟩, genB ⟨j, h⟩⁆ else 1

variable (g) in
/-- The product of the commutators of the handles `[p, p + h)`. -/
def blockWord (p h : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  ((List.range' p h).map (handleWord g)).prod

/-- Two neighbouring blocks. -/
theorem blockWord_add (p h k : ℕ) :
    blockWord g p (h + k) = blockWord g p h * blockWord g (p + h) k := by
  rw [blockWord, blockWord, blockWord, ← List.prod_append, ← List.map_append,
    List.range'_append_1]

/-- A block of one handle. -/
@[simp] theorem blockWord_one (p : ℕ) : blockWord g p 1 = handleWord g p := by simp [blockWord]

/-- The whole surface word. -/
theorem blockWord_self : blockWord g 0 g = Surface.surfaceRelator g := by
  rw [blockWord, Surface.surfaceRelator, ← List.range_eq_range', ← List.map_coe_finRange_eq_range,
    List.map_map, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [handleWord, commutatorElement_def]

/-- The images under the twist of a block, with a chosen conjugator. -/
def blockImages (p h : ℕ) (W : FreeGroup (Fin g ⊕ Fin g)) (a : Fin g ⊕ Fin g) :
    FreeGroup (Fin g ⊕ Fin g) :=
  if p ≤ handle a ∧ handle a < p + h then W * FreeGroup.of a * W⁻¹ else FreeGroup.of a

/-- A substitution that conjugates the handle of a commutator conjugates the commutator. -/
theorem lift_handleWord (f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g))
    (W : FreeGroup (Fin g ⊕ Fin g)) (j : ℕ)
    (hf : ∀ a, handle a = j → f a = W * FreeGroup.of a * W⁻¹) :
    FreeGroup.lift f (handleWord g j) = W * handleWord g j * W⁻¹ := by
  unfold handleWord
  split
  · simp [hf (.inl ⟨j, ‹_›⟩) rfl, hf (.inr ⟨j, ‹_›⟩) rfl,
      commutatorElement_def, mul_assoc]
  · simp

/-- A substitution that conjugates the handles of a block conjugates its word. -/
theorem lift_blockWord (f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g))
    (W : FreeGroup (Fin g ⊕ Fin g)) (p : ℕ) : ∀ h,
    (∀ a, p ≤ handle a → handle a < p + h → f a = W * FreeGroup.of a * W⁻¹) →
    FreeGroup.lift f (blockWord g p h) = W * blockWord g p h * W⁻¹
  | 0, _ => by simp [blockWord]
  | h + 1, hf => by
    rw [blockWord_add, map_mul, lift_blockWord f W p h fun a h₁ h₂ => hf a h₁ (by omega),
      blockWord_one, lift_handleWord f W (p + h) fun a ha => hf a (by omega) (by omega)]
    group

/-- A substitution that fixes the handles of a block fixes its word. -/
theorem lift_blockWord_eq_self (f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)) (p h : ℕ)
    (hf : ∀ a, p ≤ handle a → handle a < p + h → f a = FreeGroup.of a) :
    FreeGroup.lift f (blockWord g p h) = blockWord g p h := by
  simpa using lift_blockWord f 1 p h fun a h₁ h₂ => by simp [hf a h₁ h₂]

/-- The images under the twist and its inverse compose to the identity. -/
theorem lift_blockImages_blockImages (p h : ℕ) (n : ℤ) (a : Fin g ⊕ Fin g) :
    FreeGroup.lift (blockImages p h (blockWord g p h ^ n))
      (blockImages p h (blockWord g p h ^ (-n)) a) = FreeGroup.of a := by
  have hW : FreeGroup.lift (blockImages p h (blockWord g p h ^ n)) (blockWord g p h) =
      blockWord g p h := by
    rw [lift_blockWord _ (blockWord g p h ^ n) p h fun a h₁ h₂ => by simp [blockImages, h₁, h₂]]
    group
  by_cases ha : p ≤ handle a ∧ handle a < p + h
  · rw [blockImages, if_pos ha, map_mul, map_mul, map_inv, map_zpow, hW, FreeGroup.lift_apply_of,
      blockImages, if_pos ha]
    group
  · simp [blockImages, ha]

variable (g) in
/-- The automorphism conjugating the handles `[p, p + h)` by their word. -/
def blockTwistAut (p h : ℕ) : Aut g :=
  Surface.Johnson.autOfImages (blockImages p h (blockWord g p h ^ (1 : ℤ)))
    (blockImages p h (blockWord g p h ^ (-1 : ℤ)))
    (fun a => by simpa using lift_blockImages_blockImages p h (-1) a)
    (lift_blockImages_blockImages p h 1)

/-- The value on a generator. -/
theorem blockTwistAut_of (p h : ℕ) (a : Fin g ⊕ Fin g) :
    blockTwistAut g p h (FreeGroup.of a) = blockImages p h (blockWord g p h) a := by
  simp [blockTwistAut]

/-- The twist on a block inside. -/
theorem blockTwistAut_blockWord {p h q k : ℕ} (h₁ : p ≤ q) (h₂ : q + k ≤ p + h) :
    blockTwistAut g p h (blockWord g q k) =
      blockWord g p h * blockWord g q k * (blockWord g p h)⁻¹ :=
  lift_blockWord _ _ q k fun a ha ha' => by
    simp [blockImages, show p ≤ handle a ∧ handle a < p + h by omega]

/-- The twist on a block outside. -/
theorem blockTwistAut_blockWord_eq_self {p h q k : ℕ} (hd : q + k ≤ p ∨ p + h ≤ q) :
    blockTwistAut g p h (blockWord g q k) = blockWord g q k :=
  lift_blockWord_eq_self _ q k fun a ha ha' => by
    simp [blockImages, show ¬(p ≤ handle a ∧ handle a < p + h) by omega]

/-- The twist of a block fixes the surface word. -/
theorem blockTwistAut_mem {p h : ℕ} (hph : p + h ≤ g) :
    blockTwistAut g p h ∈ wordStabilizer g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hph
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← blockWord_self, blockWord_add,
    blockWord_add, zero_add, zero_add, map_mul, map_mul,
    blockTwistAut_blockWord_eq_self (Or.inl (zero_add p).le), blockTwistAut_blockWord le_rfl le_rfl,
    blockTwistAut_blockWord_eq_self (Or.inr le_rfl), mul_inv_cancel_right]

/-- **The twist of the handles `[p, p + h)`.** -/
def blockTwist (p h : ℕ) (hph : p + h ≤ g) : wordStabilizer g :=
  ⟨blockTwistAut g p h, blockTwistAut_mem hph⟩

/-- The twists of blocks act trivially on the classes and are killed by `k`. -/
theorem crossed_blockTwistAut {p h : ℕ} :
    classMatrix (blockTwistAut g p h) = 1 ∧ crossed (blockTwistAut g p h) = 0 := by
  have hW : cl (blockWord g p h) = 0 := by
    induction h with
    | zero => simp [blockWord]
    | succ h ih =>
      rw [blockWord_add, cl_mul, ih, zero_add, blockWord_one, handleWord]
      split <;> simp
  obtain ⟨h1, h2⟩ := crossed_eq_zero_of_conj (α := blockTwistAut g p h) fun a => by
    by_cases ha : p ≤ handle a ∧ handle a < p + h
    · refine ⟨(blockWord g p h)⁻¹, by simp [hW], ?_⟩
      simp [blockTwistAut, Surface.Johnson.autOfImages, MulAut.inv_def, blockImages, ha]
    · exact ⟨1, cl_one, by
        simp [blockTwistAut, Surface.Johnson.autOfImages, MulAut.inv_def, blockImages, ha]⟩
  refine ⟨?_, h2⟩
  have := classMatrix_mul (blockTwistAut g p h) (blockTwistAut g p h)⁻¹
  rw [mul_inv_cancel, classMatrix_one, h1, Matrix.mul_one] at this
  exact this.symm

/-- A block that already lies in fewer handles. -/
theorem blockWord_map {n p h : ℕ} (hph : p + h ≤ g) :
    blockWord (g + n) p h = FreeGroup.map (inclusion g n) (blockWord g p h) := by
  rw [blockWord, blockWord, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  have hj' : j < g := by have := List.mem_range'_1.1 hj; omega
  simp [handleWord, hj', show j < g + n by omega, map_commutatorElement, genA, genB, inclusion,
    Fin.castAdd, Fin.castLE]

/-- Adding handles does not change the twist of a block. -/
theorem addHandles_blockTwist {n p h : ℕ} (hph : p + h ≤ g) :
    addHandles g n (blockTwist p h hph) = blockTwist p h (by omega) := by
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (addHandlesAut g n (blockTwistAut g p h)).toMonoidHom
      (blockTwistAut (g + n) p h).toMonoidHom fun a => ?_) x)
  show addHandlesAut g n (blockTwistAut g p h) (FreeGroup.of a) =
    blockTwistAut (g + n) p h (FreeGroup.of a)
  rw [blockTwistAut_of, addHandlesAut_of, blockImages, blockWord_map hph]
  rcases a with j | j <;> induction j using Fin.addCases with
  | left i =>
    simp only [addImages, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left, genA, genB,
      blockTwistAut_of, blockImages, handle, Fin.val_castAdd]
    by_cases hc : p ≤ (i : ℕ) ∧ (i : ℕ) < p + h <;> simp [hc, inclusion]
  | right i =>
    simp [addImages, handle, genA, genB, show ¬g + (i : ℕ) < p + h by omega]

/-- The empty block. -/
theorem blockTwist_zero (p : ℕ) (hp : p + 0 ≤ g) : blockTwist p 0 hp = 1 := by
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (blockTwistAut g p 0).toMonoidHom (MonoidHom.id _) fun a => ?_) x)
  simp [blockTwistAut_of, blockImages, blockWord]

/-- The twist of the first handles. -/
theorem handleTwist_eq_blockTwist (h n : ℕ) :
    handleTwist h n = blockTwist 0 h (by omega) := by
  rw [handleTwist, ← addHandles_blockTwist (g := h) (zero_add h).le]
  refine congrArg _ (Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (relatorConj h : Aut h).toMonoidHom (blockTwistAut h 0 h).toMonoidHom
      fun a => ?_) x))
  show (relatorConj h : Aut h) (FreeGroup.of a) = blockTwistAut h 0 h (FreeGroup.of a)
  rw [blockTwistAut_of, blockImages, blockWord_self,
    if_pos ⟨Nat.zero_le _, by rcases a with j | j <;> simp [handle]⟩]
  rfl

/-- The exchange of two handles on a block that avoids them. -/
theorem map_blockWord_eq_self {β : Aut g} {q k : ℕ}
    (hβ : ∀ a, q ≤ handle a → handle a < q + k → β (FreeGroup.of a) = FreeGroup.of a) :
    β (blockWord g q k) = blockWord g q k := by
  have h := lift_blockWord_eq_self (fun a => β (FreeGroup.of a)) q k hβ
  rwa [show FreeGroup.lift (fun a => β (FreeGroup.of a)) = β.toMonoidHom from
    FreeGroup.ext_hom _ _ fun a => by simp] at h

/-- The generator of the same kind in the handle `i`. -/
def atHandle (i : Fin g) : Fin g ⊕ Fin g → Fin g ⊕ Fin g := Sum.map (fun _ => i) fun _ => i

/-- The handle of a moved generator. -/
@[simp] theorem handle_atHandle (i : Fin g) (a : Fin g ⊕ Fin g) : handle (atHandle i a) = i := by
  rcases a with j | j <;> rfl

/-- Moving twice. -/
@[simp] theorem atHandle_atHandle (i j : Fin g) (a : Fin g ⊕ Fin g) :
    atHandle i (atHandle j a) = atHandle i a := by
  rcases a with k | k <;> rfl

/-- Moving to the own handle. -/
theorem atHandle_eq_self {i : Fin g} {a : Fin g ⊕ Fin g} (h : handle a = i) :
    atHandle i a = a := by
  rcases a with j | j <;> simp [atHandle, Fin.ext h.symm]

/-- The exchange of two neighbouring handles fixes the surface word. -/
theorem exists_neighbourExchange {m : ℕ} (hm : m + 2 ≤ g) : ∃ β : wordStabilizer g,
    (∀ a, handle a ≠ m → handle a ≠ m + 1 → (β : Aut g) (FreeGroup.of a) = FreeGroup.of a) ∧
    (∀ a, handle a = m → (β : Aut g) (FreeGroup.of a) =
      handleWord g m * FreeGroup.of (atHandle ⟨m + 1, by omega⟩ a) * (handleWord g m)⁻¹) ∧
    ∀ a, handle a = m + 1 →
      (β : Aut g) (FreeGroup.of a) = FreeGroup.of (atHandle ⟨m, by omega⟩ a) := by
  obtain ⟨β, hAp, hBp, hAq, hBq, hne⟩ := Surface.Johnson.exists_exchange
    (p := (⟨m, by omega⟩ : Fin g)) (q := ⟨m + 1, by omega⟩) (by simp)
  have hother : ∀ a, handle a ≠ m → handle a ≠ m + 1 →
      β (FreeGroup.of a) = FreeGroup.of a := by
    rintro (j | j) h₁ h₂
    · exact (hne j (fun e => h₁ (by simp [handle, e])) fun e => h₂ (by simp [handle, e])).1
    · exact (hne j (fun e => h₁ (by simp [handle, e])) fun e => h₂ (by simp [handle, e])).2
  have hfix : ∀ q k, (q + k ≤ m ∨ m + 2 ≤ q) → β (blockWord g q k) = blockWord g q k :=
    fun q k hd => map_blockWord_eq_self fun a h₁ h₂ => hother a (by omega) (by omega)
  have hQ : β (handleWord g m) = handleWord g m * handleWord g (m + 1) * (handleWord g m)⁻¹ := by
    simp [handleWord, show m < g by omega, show m + 1 < g by omega, hAp,
      hBp, commutatorElement_def, mul_assoc]
  have hR : β (handleWord g (m + 1)) = handleWord g m := by
    simp [handleWord, show m < g by omega, show m + 1 < g by omega, map_commutatorElement, hAq,
      hBq]
  have hmem : β ∈ wordStabilizer g := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← blockWord_self,
      show blockWord g 0 g = blockWord g 0 (m + 1 + 1 + r) by congr 1, blockWord_add,
      blockWord_add, blockWord_add, blockWord_one, blockWord_one, map_mul, map_mul, map_mul,
      hfix 0 m (by omega), zero_add, zero_add, zero_add, hQ, hR, hfix _ r (by omega)]
    group
  refine ⟨⟨β, hmem⟩, hother, ?_, ?_⟩ <;> rintro (⟨j, hj⟩ | ⟨j, hj⟩) rfl
  · exact hAp.trans (by simp [handleWord, hj, atHandle, genA, handle])
  · exact hBp.trans (by simp [handleWord, hj, atHandle, genB, handle])
  · exact hAq
  · exact hBq

/-- Moving a block back by one handle, the handle before it going behind it. -/
theorem exists_moveBlock {p : ℕ} : ∀ h (_ : p + h < g), ∃ γ : wordStabilizer g,
    (∀ a, (handle a < p ∨ p + h < handle a) → (γ : Aut g) (FreeGroup.of a) = FreeGroup.of a) ∧
    (∀ a j (_ : j < h), handle a = p + 1 + j →
      (γ : Aut g) (FreeGroup.of a) = FreeGroup.of (atHandle ⟨p + j, by omega⟩ a)) ∧
    ∀ a, handle a = p → (γ : Aut g) (FreeGroup.of a) =
      blockWord g p h * FreeGroup.of (atHandle ⟨p + h, by omega⟩ a) * (blockWord g p h)⁻¹
  | 0, hp => ⟨1, fun a _ => rfl, fun a j hj => absurd hj j.not_lt_zero, fun a ha => by
      simp [blockWord, atHandle_eq_self (i := ⟨p, hp⟩) ha]⟩
  | h + 1, hp => by
    obtain ⟨γ, h1, h2, h3⟩ := exists_moveBlock (p := p) h (by omega)
    obtain ⟨β, hβo, hβ1, hβ2⟩ := exists_neighbourExchange (g := g) (m := p + h) (by omega)
    refine ⟨β * γ, fun a ha => ?_, fun a j hj ha => ?_, fun a ha => ?_⟩
    · rw [Subgroup.coe_mul, MulAut.mul_apply, h1 a (by omega), hβo a (by omega) (by omega)]
    · rw [Subgroup.coe_mul, MulAut.mul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · rw [h2 a j hj' ha, hβo]
        · simp only [handle_atHandle]; omega
        · simp only [handle_atHandle]; omega
      · rw [h1 a (by omega)]
        exact hβ2 a (by omega)
    · rw [Subgroup.coe_mul, MulAut.mul_apply, h3 a ha, map_mul, map_mul, map_inv,
        hβ1 _ (handle_atHandle _ a), atHandle_atHandle,
        map_blockWord_eq_self fun b hb1 hb2 => hβo b (by omega) (by omega),
        blockWord_add, blockWord_one]
      group

/-- **Blocks of one size give conjugate twists.** -/
theorem isConj_blockTwist {p h : ℕ} (hph : p + 1 + h ≤ g) :
    ∃ γ : wordStabilizer g, γ * blockTwist (p + 1) h hph * γ⁻¹ = blockTwist p h (by omega) := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_moveBlock (g := g) (p := p) h (by omega)
  refine ⟨γ, mul_inv_eq_of_eq_mul (Subtype.ext ?_)⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  show (γ : Aut g) * blockTwistAut g (p + 1) h = blockTwistAut g p h * γ
  have hW : (γ : Aut g) (blockWord g (p + 1) h) = blockWord g p h := by
    suffices ∀ k ≤ h, (γ : Aut g) (blockWord g (p + 1) k) = blockWord g p k from this h le_rfl
    intro k hk
    induction k with
    | zero => simp [blockWord]
    | succ k ih =>
      rw [blockWord_add, map_mul, ih (by omega), blockWord_add (g := g) p k 1, blockWord_one,
        blockWord_one]
      simp [handleWord, show p + 1 + k < g by omega, show p + k < g by omega,
        map_commutatorElement, genA, genB, atHandle, h2 (.inl ⟨p + 1 + k, by omega⟩) k hk rfl,
        h2 (.inr ⟨p + 1 + k, by omega⟩) k hk rfl]
  refine MulEquiv.ext fun x => DFunLike.congr_fun (FreeGroup.ext_hom
    ((γ : Aut g) * blockTwistAut g (p + 1) h).toMonoidHom
    (blockTwistAut g p h * (γ : Aut g)).toMonoidHom fun a => ?_) x
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  rcases (by omega : (handle a < p ∨ p + h < handle a) ∨ handle a = p ∨
      (p < handle a ∧ handle a ≤ p + h)) with ha | ha | ha
  · rw [blockTwistAut_of, blockImages, if_neg (by omega), h1 a ha, blockTwistAut_of, blockImages,
      if_neg (by omega)]
  · rw [blockTwistAut_of, blockImages, if_neg (by omega), h3 a ha, map_mul, map_mul, map_inv,
      blockTwistAut_blockWord le_rfl le_rfl, blockTwistAut_of, blockImages,
      if_neg (by simp only [handle_atHandle]; omega)]
    group
  · rw [blockTwistAut_of, blockImages, if_pos (by omega), map_mul, map_mul, map_inv, hW,
      h2 a (handle a - (p + 1)) (by omega) (by omega), blockTwistAut_of, blockImages,
      if_pos (by simp only [handle_atHandle]; omega)]

/-- **The lantern relation** of the handles before `m`, the handle `m` and the handle `m + 1`. -/
theorem blockTwist_lantern {m : ℕ} (hm : m + 2 ≤ g) : ∃ β : wordStabilizer g,
    blockTwist 0 (m + 2) (by omega) * blockTwist 0 m (by omega) * blockTwist m 1 (by omega) *
        blockTwist (m + 1) 1 (by omega) =
      blockTwist 0 (m + 1) (by omega) * (β * blockTwist 0 (m + 1) (by omega) * β⁻¹) *
        blockTwist m 2 (by omega) := by
  obtain ⟨⟨β, hmem⟩, hother, hp, hq⟩ := exists_neighbourExchange hm
  dsimp only at hother hp hq
  have hfix : ∀ q k, (q + k ≤ m ∨ m + 2 ≤ q) → β (blockWord g q k) = blockWord g q k :=
    fun q k hd => map_blockWord_eq_self fun a h₁ h₂ => hother a (by omega) (by omega)
  have hAp : β (genA ⟨m, by omega⟩) =
      handleWord g m * genA ⟨m + 1, by omega⟩ * (handleWord g m)⁻¹ := hp (.inl ⟨m, by omega⟩) rfl
  have hBp : β (genB ⟨m, by omega⟩) =
      handleWord g m * genB ⟨m + 1, by omega⟩ * (handleWord g m)⁻¹ := hp (.inr ⟨m, by omega⟩) rfl
  have hAq : β (genA ⟨m + 1, by omega⟩) = genA ⟨m, by omega⟩ := hq (.inl ⟨m + 1, by omega⟩) rfl
  have hBq : β (genB ⟨m + 1, by omega⟩) = genB ⟨m, by omega⟩ := hq (.inr ⟨m + 1, by omega⟩) rfl
  have hQ : β (handleWord g m) = handleWord g m * handleWord g (m + 1) * (handleWord g m)⁻¹ := by
    simp [handleWord, show m < g by omega, show m + 1 < g by omega, hAp,
      hBp, commutatorElement_def, mul_assoc]
  refine ⟨⟨β, hmem⟩, ?_⟩
  set t := blockTwistAut g 0 (m + 1)
  set X : Aut g := β * t * β⁻¹ with hXdef
  have hX : ∀ x, X (β x) = β (t x) := fun x => by simp [hXdef, MulAut.mul_apply]
  set W := blockWord g 0 m with hWdef
  set Q := handleWord g m with hQdef
  set R := handleWord g (m + 1) with hRdef
  have hZ : blockWord g 0 (m + 1) = W * Q := by
    rw [blockWord_add, blockWord_one, zero_add]
  have hU : blockWord g 0 (m + 2) = W * Q * R := by
    rw [show m + 2 = m + 1 + 1 from rfl, blockWord_add, blockWord_one, zero_add, hZ]
  have hQR : blockWord g m 2 = Q * R := by
    rw [show 2 = 1 + 1 from rfl, blockWord_add, blockWord_one, blockWord_one]
  have hV : β (W * Q) = W * (Q * R * Q⁻¹) := by rw [map_mul, hfix 0 m (by omega), hQ]
  -- the action of the conjugate twist
  have hXA : ∀ a, handle a < m →
      X (FreeGroup.of a) = β (W * Q) * FreeGroup.of a * (β (W * Q))⁻¹ := fun a ha => by
    have h := hX (FreeGroup.of a)
    rw [hother a (by omega) (by omega)] at h
    rw [h, blockTwistAut_of, blockImages, if_pos ⟨zero_le, by omega⟩, hZ]
    simp [hother a (by omega) (by omega)]
  have hXo : ∀ a, m + 2 ≤ handle a → X (FreeGroup.of a) = FreeGroup.of a := fun a ha => by
    have h := hX (FreeGroup.of a)
    rw [hother a (by omega) (by omega)] at h
    rw [h, blockTwistAut_of, blockImages, if_neg (by omega), hother a (by omega) (by omega)]
  have hXB : ∀ x, (x = genA ⟨m, by omega⟩ ∨ x = genB ⟨m, by omega⟩) → X x = x := by
    rintro x (rfl | rfl)
    · rw [← hAq, hX, blockTwistAut_of, blockImages, if_neg (by simp [handle])]
    · rw [← hBq, hX, blockTwistAut_of, blockImages, if_neg (by simp [handle])]
  have hXQ : X Q = Q := by
    simp [hQdef, handleWord, show m < g by omega, map_commutatorElement,
      hXB _ (Or.inl rfl), hXB _ (Or.inr rfl)]
  have hXC : ∀ a, handle a = m + 1 → X (FreeGroup.of a) =
      Q⁻¹ * β (W * Q) * Q * FreeGroup.of a * (Q⁻¹ * β (W * Q) * Q)⁻¹ := by
    intro a ha
    have key : ∀ u v, β u = Q * v * Q⁻¹ → t u = W * Q * u * (W * Q)⁻¹ →
        X v = Q⁻¹ * β (W * Q) * Q * v * (Q⁻¹ * β (W * Q) * Q)⁻¹ := fun u v hu ht => by
      have h := hX u
      rw [hu, ht, map_mul, map_mul, map_inv, map_mul β _ (W * Q)⁻¹, map_mul β (W * Q) u, map_inv,
        hXQ, hu] at h
      rw [show X v = Q⁻¹ * (Q * X v * Q⁻¹) * Q by group, h]
      group
    rcases a with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      obtain rfl : j = m + 1 := ha
    · refine key (genA ⟨m, by omega⟩) _ (by simp [hAp, hQdef, handleWord, show m < g by omega]) ?_
      rw [blockTwistAut_of, blockImages, if_pos (by simp [handle]), hZ]
    · refine key (genB ⟨m, by omega⟩) _ (by simp [hBp, hQdef, handleWord, show m < g by omega]) ?_
      rw [blockTwistAut_of, blockImages, if_pos (by simp [handle]), hZ]
  have tW : t W = (W * Q) * W * (W * Q)⁻¹ := by
    rw [← hZ]; exact blockTwistAut_blockWord le_rfl (by omega)
  have tQ : t Q = (W * Q) * Q * (W * Q)⁻¹ := by
    rw [← hZ, hQdef, ← blockWord_one]; exact blockTwistAut_blockWord (by omega) (by omega)
  have tR : t R = R := by
    rw [hRdef, ← blockWord_one]; exact blockTwistAut_blockWord_eq_self (Or.inr (by omega))
  have XR : X R = Q⁻¹ * β (W * Q) * Q * R * (Q⁻¹ * β (W * Q) * Q)⁻¹ := by
    simp [hRdef, handleWord, show m + 1 < g by omega, hXC (.inl ⟨m + 1, by omega⟩) rfl,
      hXC (.inr ⟨m + 1, by omega⟩) rfl, commutatorElement_def, mul_assoc]
  have uW : blockTwistAut g 0 (m + 2) W = (W * Q * R) * W * (W * Q * R)⁻¹ := by
    rw [← hU]; exact blockTwistAut_blockWord le_rfl (by omega)
  have uQ : blockTwistAut g 0 (m + 2) Q = (W * Q * R) * Q * (W * Q * R)⁻¹ := by
    rw [← hU, hQdef, ← blockWord_one]; exact blockTwistAut_blockWord (by omega) (by omega)
  have uR : blockTwistAut g 0 (m + 2) R = (W * Q * R) * R * (W * Q * R)⁻¹ := by
    rw [← hU, hRdef, ← blockWord_one]; exact blockTwistAut_blockWord (by omega) (by omega)
  have aQ : blockTwistAut g 0 m Q = Q := by
    rw [hQdef, ← blockWord_one]; exact blockTwistAut_blockWord_eq_self (Or.inr (by omega))
  have aR : blockTwistAut g 0 m R = R := by
    rw [hRdef, ← blockWord_one]; exact blockTwistAut_blockWord_eq_self (Or.inr (by omega))
  have bR : blockTwistAut g m 1 R = R := by
    rw [hRdef, ← blockWord_one]; exact blockTwistAut_blockWord_eq_self (Or.inr (by omega))
  refine Subtype.ext ?_
  show blockTwistAut g 0 (m + 2) * blockTwistAut g 0 m * blockTwistAut g m 1 *
    blockTwistAut g (m + 1) 1 = t * X * blockTwistAut g m 2
  refine MulEquiv.ext fun x => DFunLike.congr_fun (FreeGroup.ext_hom
    (blockTwistAut g 0 (m + 2) * blockTwistAut g 0 m * blockTwistAut g m 1 *
      blockTwistAut g (m + 1) 1).toMonoidHom
    (t * X * blockTwistAut g m 2).toMonoidHom fun a => ?_) x
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  rcases (by omega : handle a < m ∨ handle a = m ∨ handle a = m + 1 ∨ m + 2 ≤ handle a) with
    ha | ha | ha | ha
  · simp only [blockTwistAut_of, blockImages, show ¬m ≤ handle a by omega,
      show ¬m + 1 ≤ handle a by omega, false_and, if_false, hXA a ha, map_mul, map_inv, hV, tW,
      tQ, tR, uW, blockTwistAut_of, show handle a < 0 + m by omega,
      show handle a < 0 + (m + 2) by omega, zero_le,
      and_self, if_true, ← hWdef, hU]
    simp only [t, blockTwistAut_of, blockImages, zero_le, true_and,
      show handle a < 0 + (m + 1) by omega, if_true, hZ]
    group
  · have hXa : X (FreeGroup.of a) = FreeGroup.of a := by
      rcases a with ⟨j, hj⟩ | ⟨j, hj⟩ <;> obtain rfl : j = m := ha
      · exact hXB _ (Or.inl rfl)
      · exact hXB _ (Or.inr rfl)
    simp only [blockTwistAut_of, blockImages, ha, show ¬m + 1 ≤ m by omega, le_refl,
      false_and, if_false, if_true, show ¬m < 0 + m by omega, and_false,
      map_mul, map_inv, blockWord_one, ← hQdef, ← hRdef, aQ, uQ, hQR, hXQ, XR, hXa, hV, tW, tQ,
      tR, show m < m + 2 by omega, show m < 0 + (m + 2) by omega, zero_le, and_self, hU,
      show m < m + 1 from Nat.lt_add_one m]
    simp only [t, blockTwistAut_of, blockImages, zero_le, true_and, ha,
      show m < 0 + (m + 1) by omega, if_true, hZ]
    group
  · simp only [blockTwistAut_of, blockImages, ha, le_refl, Nat.le_add_right, if_true,
      map_mul, map_inv, blockWord_one, ← hQdef, ← hRdef, bR, aR, uR,
      show ¬m + 1 < m + 1 by omega, show ¬m + 1 < 0 + m by omega, and_false, if_false, hQR,
      hXC a ha, hXQ, XR, hV, tW, tQ, tR, show m + 1 < m + 2 by omega,
      show m + 1 < 0 + (m + 2) by omega, zero_le, and_self, hU]
    simp only [t, blockTwistAut_of, blockImages, zero_le, true_and, ha,
      show ¬m + 1 < 0 + (m + 1) by omega, if_false]
    group
  · simp only [blockTwistAut_of, blockImages, show ¬handle a < m + 1 + 1 by omega,
      show ¬handle a < m + 1 by omega, show ¬handle a < 0 + m by omega,
      show ¬handle a < 0 + (m + 2) by omega, and_false, if_false,
      hXo a ha]
    simp only [t, blockTwistAut_of, blockImages, show ¬handle a < 0 + (m + 1) by omega, and_false,
      if_false]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

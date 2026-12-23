import Canon.Braid.LabelledClosure
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Conjugation
import Canon.Lemmas.FurtherTheory.LinkAugmentation.NewStrand
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Augmentations of a link do not depend on the braid

A stabilisation does not change whether a link has an augmentation with given variables. By Markov's
theorem with numbered components two braids that close to the same link have augmentations for the
same variables.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact Equiv

variable {K : Type*} [Field K] {n m : ℕ}

/-- The strand of the braid before a stabilisation. -/
def oldStrand (m : ℕ) : Fin (m + 1 + 1) → Fin (m + 1) :=
  Fin.snoc (α := fun _ => Fin (m + 1)) id (Fin.last m)

/-- The word with a new strand, crossed with the last old one. -/
abbrev stabilisedWord (e : Bool) (w : List (Fin (m + 1 - 1) × Bool)) :
    List (Fin (m + 1 + 1 - 1) × Bool) :=
  (Fin.last m, e) :: w.map inclLetter

@[simp]
theorem oldStrand_castSucc (i : Fin (m + 1)) : oldStrand m i.castSucc = i := by simp [oldStrand]

@[simp]
theorem oldStrand_last : oldStrand m (Fin.last _) = Fin.last m := by simp [oldStrand]

theorem snoc_eq_comp_oldStrand {α : Type*} (f : Fin (m + 1) → α) :
    (Fin.snoc f (f (Fin.last m)) : Fin (m + 1 + 1) → α) = f ∘ oldStrand m := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- A property that is constant along a permutation is constant on its cycles. -/
theorem iff_of_sameCycle {α : Type*} [Finite α] {π : Perm α} {P : α → Prop}
    (h : ∀ x, P (π x) ↔ P x) {x y : α} (hxy : π.SameCycle x y) : P x ↔ P y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, h]
    exact ih ⟨k, by simp⟩

theorem sameComponent_stabilised (e : Bool) (w : List (Fin (m + 1 - 1) × Bool))
    (x y : Fin (m + 1 + 1)) :
    SameComponent (stabilisedWord e w) x y ↔ SameComponent w (oldStrand m x) (oldStrand m y) := by
  have hP : ∀ y, wordPerm (stabilisedWord e w) y =
      swap (Fin.last m).castSucc (Fin.last _) (wordPerm (w.map inclLetter) y) := fun y =>
    DFunLike.congr_fun (toPerm_cons (n := m + 1 + 1) (Fin.last m, e) (w.map inclLetter)) y
  have hr : ∀ y, oldStrand m (swap (Fin.last m).castSucc (Fin.last _) y) = oldStrand m y := by
    intro y
    rw [swap_apply_def]
    split_ifs with h₁ h₂ <;> simp [*]
  have hlast : wordPerm (stabilisedWord e w) (Fin.last _) = (Fin.last m).castSucc := by
    rw [hP, (wordPerm_inclWord w).2, swap_apply_right]
  have hold : ∀ z : Fin (m + 1), oldStrand m (wordPerm (stabilisedWord e w) z.castSucc) =
      wordPerm w z := fun z => by
    rw [hP, hr, (wordPerm_inclWord w).1, oldStrand_castSucc]
  have hx : ∀ x, SameComponent (stabilisedWord e w) x (oldStrand m x).castSucc := fun x => by
    induction x using Fin.lastCases with
    | last =>
      rw [oldStrand_last, ← hlast]
      exact Perm.sameCycle_apply_right.2 (.refl _ _)
    | cast x => rw [oldStrand_castSucc]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (iff_of_sameCycle (P := fun y => SameComponent w (oldStrand m x) (oldStrand m y))
      (fun y => ?_) h).1 (.refl _ _)
    induction y using Fin.lastCases with
    | last => rw [hlast]; simp
    | cast y =>
      rw [hold, oldStrand_castSucc]
      exact Perm.sameCycle_apply_right
  · refine (hx x).trans (((iff_of_sameCycle (P := fun z =>
      SameComponent (stabilisedWord e w) (oldStrand m x).castSucc z.castSucc) (fun z => ?_) h).1
        (.refl _ _)).trans (hx y).symm)
    have h' := hx (wordPerm (stabilisedWord e w) z.castSucc)
    rw [hold] at h'
    have h'' : SameComponent (stabilisedWord e w) z.castSucc (wordPerm w z).castSucc :=
      Perm.sameCycle_apply_left.1 h'
    exact ⟨fun h => h.trans h''.symm, fun h => h.trans h''⟩

variable {w : List (Fin (m + 1 - 1) × Bool)} {lam μ : Fin (m + 1) → Kˣ} {Q : Kˣ}

/-- A stabilisation multiplies the longitude of the component of the new strand. -/
theorem componentLongitude_stabilised (h : IsConstant w lam μ) (e : Bool) (x : Fin (m + 1 + 1)) :
    componentLongitude (stabilisedWord e w) (lam ∘ oldStrand m) (μ ∘ oldStrand m) Q x =
      componentLongitude w lam μ Q (oldStrand m x) *
        if SameComponent w (oldStrand m x) (Fin.last m) then newLongitude e (μ (Fin.last m)) Q
        else 1 := by
  have hs := sameComponent_stabilised e w x
  have h₁ : componentWrithe (stabilisedWord e w) x = (if e then 1 else -1) *
      (if SameComponent w (oldStrand m x) (Fin.last m) then 1 else 0) +
        componentWrithe w (oldStrand m x) := by
    have h' := Braid.weightedExponent_stab (fun p q : Bool => if p ∧ q then 1 else 0)
      (Nat.succ_pos m) w e (fun y => decide (SameComponent w (oldStrand m x) y))
      (fun y => decide (SameComponent (stabilisedWord e w) x y)) (fun k => by simp [hs])
      (by simp only [hs, oldStrand_last]; rfl)
    refine h'.trans (congrArg₂ _ (congrArg _ ?_) rfl)
    change (if decide (SameComponent w (oldStrand m x) (Fin.last m)) ∧
      decide (SameComponent w (oldStrand m x) (Fin.last m)) then 1 else 0) = _
    simp
  have h₂ : Nat.card {j // SameComponent (stabilisedWord e w) x j} =
      Nat.card {j // SameComponent w (oldStrand m x) j} +
        if SameComponent w (oldStrand m x) (Fin.last m) then 1 else 0 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fin.sum_univ_castSucc, hs, oldStrand_castSucc, oldStrand_last]
  simp only [componentLongitude, h₁, h₂, Function.comp_apply]
  by_cases hx : SameComponent w (oldStrand m x) (Fin.last m)
  · rw [if_pos hx, if_pos hx, if_pos hx, (h _ _ hx).2]
    generalize componentWrithe w (oldStrand m x) = E
    generalize Nat.card {j // SameComponent w (oldStrand m x) j} = c
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Nat.cast_add, Nat.cast_one,
      newLongitude, zpow_add]
    · rw [show -((-1 + E - (c + 1) + 1) / 2) = -((E - c + 1) / 2) + 1 by omega, zpow_add_one,
        div_eq_mul_inv, zpow_neg_one]
      ac_rfl
    · rw [show 1 + E - (c + 1) + 1 = E - c + 1 by ring, zpow_one, mul_comm (μ _), ← mul_assoc,
        mul_right_comm]
  · simp [hx]

/-- A stabilisation does not change whether a link has an augmentation. -/
theorem exists_augments_stabilised_iff (h : IsConstant w lam μ) (e : Bool) :
    (∃ a, Augments (stabilisedWord e w) (lam ∘ oldStrand m) (μ ∘ oldStrand m) Q a) ↔
      ∃ a, Augments w lam μ Q a := by
  have h' : IsConstant (stabilisedWord e w) (lam ∘ oldStrand m) (μ ∘ oldStrand m) := fun i j hij =>
    h _ _ ((sameComponent_stabilised e w i j).1 hij)
  rw [exists_augments_iff h (prod_linkLongitude h Q), ← exists_solves_stabilised_iff e, snocLast,
    snoc_eq_comp_oldStrand]
  refine exists_augments_iff h' fun x => ?_
  rw [componentLongitude_stabilised h, ← prod_linkLongitude h]
  simp only [Finset.prod_filter, Fin.prod_univ_castSucc, sameComponent_stabilised,
    oldStrand_castSucc, oldStrand_last, Fin.snoc_castSucc, Fin.snoc_last]

theorem isConstant_comp {ι : Type*} {w : List (Fin (n - 1) × Bool)} {lab : Fin n → ι}
    (h : ∀ k, lab (Braid.strandPerm w k) = lab k) (lam μ : ι → Kˣ) :
    IsConstant w (lam ∘ lab) (μ ∘ lab) := fun i j hij => by
  have h' : lab i = lab j := by
    rw [SameComponent, ← wordPerm, ← Perm.sameCycle_inv, ← strandPerm_eq] at hij
    exact ((iff_of_sameCycle (P := fun k => lab i = lab k) (fun k => by rw [h]) hij).1 rfl)
  simp [h']

/-- Whether a link has an augmentation with given variables on its components does not depend on the
braid. -/
theorem exists_augments_iff_of_lMarkovEquiv {ι : Type*} {n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)} {lab : Fin n → ι} {lab' : Fin n' → ι}
    (hlab : ∀ k, lab (Braid.strandPerm w k) = lab k)
    (h : Braid.LMarkovEquiv (⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × Braid.BraidGroup n × (Fin n → ι))
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w'), lab'⟩)
    (lam μ : ι → Kˣ) (Q : Kˣ) :
    (∃ a, Augments w (lam ∘ lab) (μ ∘ lab) Q a) ↔
      ∃ a, Augments w' (lam ∘ lab') (μ ∘ lab') Q a := by
  refine Braid.rel_of_lMarkovEquiv (fun x y => (∃ a, Augments x.2.1 (lam ∘ x.2.2) (μ ∘ x.2.2) Q a) ↔
    ∃ a, Augments y.2.1 (lam ∘ y.2.2) (μ ∘ y.2.2) Q a)
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun n w w' lab hw hmk => ?_)
    (fun n w₁ w₂ lab lab' h₁ h₂ => ?_) (fun n hn w e lab lab' h₁ h₂ h₃ => ?_) w w' lab lab' hlab h
  · exact exists_augments_of_mk_eq (isConstant_comp hw lam μ) hmk
  · have h₄ : lab' = lab ∘ wordPerm w₁ := funext fun k => by
      simpa [strandPerm_eq] using h₂ (wordPerm w₁ k)
    subst h₄
    exact exists_augments_append_comm_iff (isConstant_comp h₁ lam μ)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
    have h₄ : lab' = lab ∘ oldStrand m := by
      funext k
      induction k using Fin.lastCases with
      | last => rw [h₃, Function.comp_apply, oldStrand_last]; rfl
      | cast k => rw [h₂, Function.comp_apply, oldStrand_castSucc]
    subst h₄
    exact exists_augments_stabilised_iff (isConstant_comp h₁ lam μ) e

open scoped Manifold in
/-- Two braids that close to the same link, component by component, have augmentations for the same
variables of the components. -/
theorem exists_augments_iff_of_isLabelledClosure {n' l : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)} {f : Fin l → Fin n} {f' : Fin l → Fin n'}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : Braid.IsLabelledClosure w f L) (hL' : Braid.IsLabelledClosure w' f' L)
    {lam μ : Fin n → Kˣ} {lam' μ' : Fin n' → Kˣ} (h : IsConstant w lam μ)
    (h' : IsConstant w' lam' μ') (he : ∀ c, lam (f c) = lam' (f' c) ∧ μ (f c) = μ' (f' c))
    (Q : Kˣ) :
    (∃ a, Augments w lam μ Q a) ↔ ∃ a, Augments w' lam' μ' Q a := by
  have label : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin l → Fin n}
      {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l},
      Braid.IsClosedBraidFrom w f C → ∃ lab : Fin n → Fin l,
        (∀ k, lab (Braid.strandPerm w k) = lab k) ∧ (∀ c, lab (f c) = c) ∧
          ∀ k, SameComponent w (f (lab k)) k := fun {n w f C} hC => by
    choose lab hlab huniq using hC.1
    refine ⟨lab, fun k => (huniq _ _ ((hlab k).trans
      (Perm.sameCycle_apply_right.2 (.refl _ _)))).symm, fun c => (huniq _ c (.refl _ _)).symm,
      fun k => ?_⟩
    rw [SameComponent, ← wordPerm, ← Perm.sameCycle_inv, ← strandPerm_eq]
    exact hlab k
  obtain ⟨C, hC, hi⟩ := hL
  obtain ⟨C', hC', hi'⟩ := hL'
  obtain ⟨lab, h₁, h₂, h₃⟩ := label hC
  obtain ⟨lab', h₁', h₂', h₃'⟩ := label hC'
  have key := exists_augments_iff_of_lMarkovEquiv h₁ (Braid.lMarkovEquiv_of_isotopic_closedBraids
    hC hC' (hi.trans hi'.symm) h₁ h₂ h₁' h₂') (lam ∘ f) (μ ∘ f) Q
  have e₁ : (lam ∘ f) ∘ lab = lam ∧ (μ ∘ f) ∘ lab = μ :=
    ⟨funext fun k => (h _ _ (h₃ k)).1, funext fun k => (h _ _ (h₃ k)).2⟩
  have e₂ : (lam ∘ f) ∘ lab' = lam' ∧ (μ ∘ f) ∘ lab' = μ' :=
    ⟨funext fun k => (he _).1.trans (h' _ _ (h₃' k)).1,
      funext fun k => (he _).2.trans (h' _ _ (h₃' k)).2⟩
  rwa [e₁.1, e₁.2, e₂.1, e₂.2] at key

end FurtherTheory.LinkAugmentation

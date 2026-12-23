import Canon.Lemmas.FurtherTheory.LinkAugmentation.Chain
import Canon.Lemmas.FurtherTheory.LinkAugmentation.TwoStrands

/-!
# The Hopf link on three strands

Adding a third strand to the Hopf link by a crossing of either sign does not change its augmentation
variety. The second component has two strands then and a crossing with itself, which its longitude
takes into account.
-/

noncomputable section
namespace FurtherTheory.LinkAugmentation
open KnotContact

/-- The Hopf link on three strands, stabilised with either sign. -/
def stabilisedHopf (b : Bool) : List (Fin (3 - 1) × Bool) := [(0, true), (0, true), (1, b)]

theorem toPerm_stabilisedHopf (b : Bool) : Braid.BraidGroup.toPerm 3 (Braid.BraidGroup.mk 3
    (FreeGroup.mk (stabilisedHopf b))) = Equiv.swap 1 2 := by
  rw [stabilisedHopf, toPerm_cons, toPerm_cons, toPerm_cons, ← FreeGroup.one_eq_mk, map_one,
    map_one]
  revert b
  decide

theorem sameComponent_stabilisedHopf (b : Bool) (i j : Fin 3) :
    SameComponent (stabilisedHopf b) i j ↔ (i = 0 ↔ j = 0) := by
  rw [SameComponent, toPerm_stabilisedHopf]
  revert i j
  decide

theorem firstStrands_stabilisedHopf (b : Bool) : firstStrands 3 (stabilisedHopf b) = [0, 1] := by
  simp only [firstStrands, sameComponent_stabilisedHopf]
  decide

theorem linkLongitude_stabilisedHopf (b : Bool) (lam μ : Fin 3 → ℂˣ) (Q : ℂˣ) :
    linkLongitude (stabilisedHopf b) lam μ Q =
      ![lam 0, if b then lam 1 * μ 1 else lam 1 * (μ 1)⁻¹ * Q, 1] := by
  have hw : ∀ b i, selfWrithe (Equiv.swap 1 2) (stabilisedHopf b) 1 i =
      if i = 0 then 0 else if b then 1 else -1 := by
    decide
  have hcard : ∀ i, Nat.card {j // SameComponent (stabilisedHopf b) i j} =
      if i = 0 then 1 else 2 := by
    intro i
    simp only [sameComponent_stabilisedHopf, Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide
  funext i
  unfold linkLongitude
  rw [firstStrands_stabilisedHopf, toPerm_stabilisedHopf, hw, hcard]
  fin_cases i <;> cases b <;> simp

/-- The equations for a stabilised Hopf link. -/
theorem augments_stabilisedHopf_iff (b : Bool) {l₁ l₂ m₁ m₂ Q : ℂˣ}
    {a : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} → ℂ} :
    Augments (stabilisedHopf b) ![l₁, l₂, l₂] ![m₁, m₂, m₂] Q a ↔ AugmentsWith (stabilisedHopf b)
      ![l₁, if b then l₂ * m₂ else l₂ * m₂⁻¹ * Q, 1] ![m₁, m₂, m₂] Q a := by
  rw [Augments, linkLongitude_stabilisedHopf, comp_firstStrand fun i => by
    rw [toPerm_stabilisedHopf]
    fin_cases i <;> rfl]
  rfl

/-- The points for a stabilised Hopf link. -/
theorem mem_augmentationSet_stabilisedHopf (b : Bool) (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 3 (stabilisedHopf b) 5 ↔
      ∃ L₁ L₂ M₁ M₂ q : ℂˣ, l₁ = L₁ ∧ l₂ = L₂ ∧ m₁ = M₁ ∧ m₂ = M₂ ∧ Q = q ∧
        ∃ a, Augments (stabilisedHopf b) ![L₁, L₂, L₂] ![M₁, M₂, M₂] q a := by
  rw [mem_augmentationSet_iff (by decide), firstStrands_stabilisedHopf]
  constructor
  · rintro ⟨lam, μ, q, hc, he, h⟩
    have h12 := hc 1 2 ((sameComponent_stabilisedHopf b 1 2).2 (by decide))
    simp at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    refine ⟨lam 0, lam 1, μ 0, μ 1, q, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have e : ∀ f : Fin 3 → ℂˣ, f 1 = f 2 → ![f 0, f 1, f 1] = f := fun f hf => by
      funext i
      fin_cases i <;> simp [hf]
    rw [e _ h12.1, e _ h12.2]
    exact (hasAugmentation_iff _ _ _ _).1 h
  · rintro ⟨L₁, L₂, M₁, M₂, q, rfl, rfl, rfl, rfl, rfl, h⟩
    refine ⟨![L₁, L₂, L₂], ![M₁, M₂, M₂], q, fun i j hij => ?_, by simp,
      (hasAugmentation_iff _ _ _ _).2 h⟩
    rw [sameComponent_stabilisedHopf] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The equations for the Hopf link, with the values `x`, `y` of its cords. -/
def HopfSystem (l₁ l₂ m₁ m₂ Q x y : ℂ) : Prop :=
  x * (l₂ - m₁) = 0 ∧ y * (l₂ - m₁) = 0 ∧ x * (l₁ - m₂) = 0 ∧ y * (l₁ - m₂) = 0 ∧
    (Q - l₁ - m₁ + l₁ * m₁) * m₂ + l₁ * m₁ * x * y = 0 ∧
    Q - l₂ - m₂ + l₂ * m₂ + l₂ * x * y = 0

theorem hopfSystem_cases {l₁ l₂ m₁ m₂ Q x y : ℂ} (h : HopfSystem l₁ l₂ m₁ m₂ Q x y) :
    x = 0 ∧ y = 0 ∨ l₂ = m₁ ∧ l₁ = m₂ := by
  obtain ⟨e₁, e₂, e₃, e₄, -⟩ := h
  simp only [mul_eq_zero, sub_eq_zero] at e₁ e₂ e₃ e₄
  tauto

theorem exists_hopfSystem_iff {l₁ l₂ m₁ m₂ Q : ℂ} (h₃ : m₁ ≠ 0) (h₄ : m₂ ≠ 0) :
    (∃ x y, HopfSystem l₁ l₂ m₁ m₂ Q x y) ↔
      Q - l₁ - m₁ + l₁ * m₁ = 0 ∧ Q - l₂ - m₂ + l₂ * m₂ = 0 ∨ l₂ = m₁ ∧ l₁ = m₂ := by
  constructor
  · rintro ⟨x, y, e₁, e₂, e₃, e₄, e₅, e₆⟩
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      exact Or.inl ⟨by simpa [h₄] using e₅, by simpa using e₆⟩
    · rcases not_and_or.1 hxy with hx | hy
      · exact Or.inr ⟨sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_left hx),
          sub_eq_zero.1 ((mul_eq_zero.1 e₃).resolve_left hx)⟩
      · exact Or.inr ⟨sub_eq_zero.1 ((mul_eq_zero.1 e₂).resolve_left hy),
          sub_eq_zero.1 ((mul_eq_zero.1 e₄).resolve_left hy)⟩
  · rintro (⟨e₁, e₂⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by simp [HopfSystem, e₁, e₂]⟩
    · refine ⟨1, -(Q - l₁ - l₂ + l₁ * l₂) / l₂, by simp, by simp, by simp, by simp, ?_, ?_⟩ <;>
        field_simp <;> ring

theorem hopfSystem_of_augments_pos {l₁ l₂ m₁ m₂ Q : ℂˣ} {a : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} → ℂ}
    (h : Augments (stabilisedHopf true) ![l₁, l₂, l₂] ![m₁, m₂, m₂] Q a) :
    HopfSystem l₁ l₂ m₁ m₂ Q (a ⟨(0, 1), by decide⟩) (a ⟨(1, 0), by decide⟩) := by
  have h₁ := l₁.ne_zero
  have h₂ := l₂.ne_zero
  have h₃ := m₁.ne_zero
  have h₄ := m₂.ne_zero
  have h₅ := Q.ne_zero
  simp only [augments_stabilisedHopf_iff, AugmentsWith, Subtype.forall, Prod.forall,
    Fin.forall_fin_succ, ← Matrix.ext_iff] at h
  simp [linkMatrix, homologyBraidAction, homologyLetterAction, stabilisedHopf,
    homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
    homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
    Fin.sum_univ_three] at h
  obtain ⟨⟨⟨f₀₁, f₀₂⟩, ⟨f₁₀, f₁₂⟩, f₂₀, f₂₁⟩, ⟨⟨l₀₀, l₀₁, l₀₂⟩, ⟨l₁₀, l₁₁, l₁₂⟩, l₂₀, l₂₁, l₂₂⟩,
    ⟨r₀₀, r₀₁, r₀₂⟩, ⟨r₁₀, r₁₁, r₁₂⟩, r₂₀, r₂₁, r₂₂⟩ := h
  clear f₀₂ f₂₀ f₂₁ l₀₁ l₀₂ l₁₂ l₂₂ r₀₀ r₁₀ r₁₁ r₂₀ r₂₁ r₂₂
  unfold HopfSystem
  generalize a ⟨(0, 1), _⟩ = x, a ⟨(0, 2), _⟩ = u, a ⟨(1, 0), _⟩ = y, a ⟨(1, 2), _⟩ = s,
    a ⟨(2, 0), _⟩ = v, a ⟨(2, 1), _⟩ = t at *
  generalize (l₁ : ℂ) = l₁, (l₂ : ℂ) = l₂, (m₁ : ℂ) = m₁, (m₂ : ℂ) = m₂, (Q : ℂ) = Q at *
  obtain rfl : u = m₁ * x := by linear_combination r₀₂
  obtain rfl : v = y / m₁ := by field_simp; linear_combination -l₂₀
  obtain rfl : t = (x * y - 1 + m₂) / m₂ := by field_simp; linear_combination -l₂₁
  obtain rfl : s = m₁ * x * y + Q - m₂ := by linear_combination r₁₂
  field_simp at f₀₁ l₀₀ l₁₀ l₁₁ r₀₁ f₁₀ f₁₂
  have e₁ : x * (l₂ - m₁) = 0 := mul_left_cancel₀ h₄ (by linear_combination r₀₁)
  have e₂ : y * (l₂ - m₁) = 0 := by linear_combination l₁₀
  have e₃ : x * (l₁ - m₂) = 0 := mul_left_cancel₀ h₃ (by linear_combination m₂ * e₁ - f₀₁)
  have e₄ : y * (l₁ - m₂) = 0 := mul_left_cancel₀ h₃ (by linear_combination m₂ * e₂ + f₁₀)
  exact ⟨e₁, e₂, e₃, e₄, by linear_combination l₀₀, by linear_combination l₁₁⟩

theorem hopfSystem_of_augments_neg {l₁ l₂ m₁ m₂ Q : ℂˣ} {a : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} → ℂ}
    (h : Augments (stabilisedHopf false) ![l₁, l₂, l₂] ![m₁, m₂, m₂] Q a) :
    HopfSystem l₁ l₂ m₁ m₂ Q (a ⟨(0, 1), by decide⟩) (a ⟨(1, 0), by decide⟩) := by
  have h₁ := l₁.ne_zero
  have h₂ := l₂.ne_zero
  have h₃ := m₁.ne_zero
  have h₄ := m₂.ne_zero
  have h₅ := Q.ne_zero
  simp only [augments_stabilisedHopf_iff, AugmentsWith, Subtype.forall, Prod.forall,
    Fin.forall_fin_succ, ← Matrix.ext_iff] at h
  simp [linkMatrix, homologyBraidAction, homologyLetterAction, stabilisedHopf,
    homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
    homologyLift_cord, homologyCrossingImage, homologyInverseCrossingImage, blockMatrix,
    letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_three] at h
  obtain ⟨⟨⟨f₀₁, f₀₂⟩, ⟨f₁₀, f₁₂⟩, f₂₀, f₂₁⟩, ⟨⟨l₀₀, l₀₁, l₀₂⟩, ⟨l₁₀, l₁₁, l₁₂⟩, l₂₀, l₂₁, l₂₂⟩,
    ⟨r₀₀, r₀₁, r₀₂⟩, ⟨r₁₀, r₁₁, r₁₂⟩, r₂₀, r₂₁, r₂₂⟩ := h
  clear f₀₁ f₀₂ f₁₂ f₂₀ f₂₁ l₀₁ l₁₂ l₂₁ r₀₀ r₁₀ r₁₂ r₂₀ r₂₁ r₂₂
  unfold HopfSystem
  generalize a ⟨(0, 1), _⟩ = x, a ⟨(0, 2), _⟩ = u, a ⟨(1, 0), _⟩ = y, a ⟨(1, 2), _⟩ = s,
    a ⟨(2, 0), _⟩ = v, a ⟨(2, 1), _⟩ = t at *
  generalize (l₁ : ℂ) = l₁, (l₂ : ℂ) = l₂, (m₁ : ℂ) = m₁, (m₂ : ℂ) = m₂, (Q : ℂ) = Q at *
  obtain rfl : u = l₂ * x / m₂ := by field_simp at r₀₁ ⊢; linear_combination -r₀₁
  obtain rfl : s = l₂ * (1 - m₂) / m₂ := by field_simp at r₁₁ ⊢; linear_combination -r₁₁
  obtain rfl : v = m₂ * y / (l₂ * Q) := by field_simp at l₁₀ ⊢; linear_combination -l₁₀
  obtain rfl : t = (m₂ - Q) / (l₂ * Q) := by field_simp at l₁₁ ⊢; linear_combination l₁₁
  field_simp at l₀₀ l₀₂ l₂₀ l₂₂ r₀₂ f₁₀
  have e₅ : (Q - l₁ - m₁ + l₁ * m₁) * m₂ + l₁ * m₁ * x * y = 0 := by linear_combination l₀₀
  have e₆ : Q - l₂ - m₂ + l₂ * m₂ + l₂ * x * y = 0 :=
    mul_left_cancel₀ h₄ (by linear_combination l₂₂)
  have e₃ : x * (l₁ - m₂) = 0 := mul_left_cancel₀ h₃ (by linear_combination x * e₅ - l₀₂)
  have e₁ : x * (l₂ - m₁) = 0 := mul_left_cancel₀ h₄
    (by linear_combination m₂ * r₀₂ + x * e₅ - (m₁ * m₂ - m₂ + m₁ * x * y) * e₃)
  have e₂ : y * (l₂ - m₁) = 0 := mul_left_cancel₀ h₅ (by linear_combination l₂₀ - m₁ * y * e₆)
  have e₄ : y * (l₁ - m₂) = 0 := mul_left_cancel₀ h₃
    (by linear_combination f₁₀ - y * e₆ + (m₂ - 1 + x * y) * e₂)
  exact ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩

theorem augments_pos_of_hopfSystem {l₁ l₂ m₁ m₂ Q : ℂˣ} {x y : ℂ}
    (h : HopfSystem l₁ l₂ m₁ m₂ Q x y) :
    Augments (stabilisedHopf true) ![l₁, l₂, l₂] ![m₁, m₂, m₂] Q fun p =>
      !![0, x, m₁ * x; y, 0, m₁ * x * y + Q - m₂; y / m₁, (x * y - 1 + m₂) / m₂, 0]
        p.1.1 p.1.2 := by
  have h₁ := l₁.ne_zero
  have h₂ := l₂.ne_zero
  have h₃ := m₁.ne_zero
  have h₄ := m₂.ne_zero
  have h₅ := Q.ne_zero
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  simp only [augments_stabilisedHopf_iff, AugmentsWith, Subtype.forall, Prod.forall,
    Fin.forall_fin_succ, ← Matrix.ext_iff]
  simp [linkMatrix, homologyBraidAction, homologyLetterAction, stabilisedHopf,
    homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
    homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
    Fin.sum_univ_three]
  field_simp
  generalize (l₁ : ℂ) = l₁, (l₂ : ℂ) = l₂, (m₁ : ℂ) = m₁, (m₂ : ℂ) = m₂, (Q : ℂ) = Q at *
  rcases hopfSystem_cases ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [h₄] at e₅ e₆ ⊢
    grind
  · have e₇ : Q - l₁ - l₂ + l₁ * l₂ + l₂ * x * y = 0 := by linear_combination e₆
    clear e₁ e₂ e₃ e₄ e₅ e₆
    grind

theorem augments_neg_of_hopfSystem {l₁ l₂ m₁ m₂ Q : ℂˣ} {x y : ℂ}
    (h : HopfSystem l₁ l₂ m₁ m₂ Q x y) :
    Augments (stabilisedHopf false) ![l₁, l₂, l₂] ![m₁, m₂, m₂] Q fun p =>
      !![0, x, l₂ * x / m₂; y, 0, l₂ * (1 - m₂) / m₂; m₂ * y / (l₂ * Q), (m₂ - Q) / (l₂ * Q), 0]
        p.1.1 p.1.2 := by
  have h₁ := l₁.ne_zero
  have h₂ := l₂.ne_zero
  have h₃ := m₁.ne_zero
  have h₄ := m₂.ne_zero
  have h₅ := Q.ne_zero
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  simp only [augments_stabilisedHopf_iff, AugmentsWith, Subtype.forall, Prod.forall,
    Fin.forall_fin_succ, ← Matrix.ext_iff]
  simp [linkMatrix, homologyBraidAction, homologyLetterAction, stabilisedHopf,
    homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
    homologyLift_cord, homologyCrossingImage, homologyInverseCrossingImage, blockMatrix,
    letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_three]
  field_simp
  generalize (l₁ : ℂ) = l₁, (l₂ : ℂ) = l₂, (m₁ : ℂ) = m₁, (m₂ : ℂ) = m₂, (Q : ℂ) = Q at *
  rcases hopfSystem_cases ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [h₄] at e₅ e₆ ⊢
    grind
  · have e₇ : Q - l₁ - l₂ + l₁ * l₂ + l₂ * x * y = 0 := by linear_combination e₆
    clear e₁ e₂ e₃ e₄ e₅ e₆
    grind

/-- Stabilisation with either sign does not change the augmentation variety of the Hopf link. -/
theorem mem_augmentationSet_stabilisedHopf_iff (b : Bool) (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 3 (stabilisedHopf b) 5 ↔
      ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 2 [(0, true), (0, true)] 5 := by
  rw [mem_augmentationSet_stabilisedHopf, mem_augmentationSet_hopf_iff]
  constructor
  · rintro ⟨L₁, L₂, M₁, M₂, q, rfl, rfl, rfl, rfl, rfl, a, h⟩
    refine ⟨⟨L₁.ne_zero, L₂.ne_zero, M₁.ne_zero, M₂.ne_zero, q.ne_zero⟩,
      (exists_hopfSystem_iff M₁.ne_zero M₂.ne_zero).1 ?_⟩
    cases b
    · exact ⟨_, _, hopfSystem_of_augments_neg h⟩
    · exact ⟨_, _, hopfSystem_of_augments_pos h⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h⟩
    obtain ⟨x, y, h⟩ := (exists_hopfSystem_iff h₃ h₄).2 h
    refine ⟨Units.mk0 _ h₁, Units.mk0 _ h₂, Units.mk0 _ h₃, Units.mk0 _ h₄, Units.mk0 _ h₅,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    cases b
    · exact ⟨_, augments_neg_of_hopfSystem h⟩
    · exact ⟨_, augments_pos_of_hopfSystem h⟩

/-- Stabilisation with either sign does not change the values of the variables at which the DGA of
the Hopf link has an augmentation. -/
theorem hasAugmentation_stabilisedHopf_iff (b : Bool) (l₁ l₂ m₁ m₂ Q : ℂˣ) :
    HasAugmentation (linkDifferential 3 (stabilisedHopf b) ![l₁, l₂, l₂] ![m₁, m₂, m₂] Q) ↔
      HasAugmentation (linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q) := by
  have h := exists_hopfSystem_iff (l₁ := l₁) (l₂ := l₂) (Q := Q) m₁.ne_zero m₂.ne_zero
  simp only [Units.val_inj] at h
  rw [hasAugmentation_iff, hasAugmentation_hopf_iff, ← h]
  constructor
  · rintro ⟨a, ha⟩
    cases b
    · exact ⟨_, _, hopfSystem_of_augments_neg ha⟩
    · exact ⟨_, _, hopfSystem_of_augments_pos ha⟩
  · rintro ⟨x, y, hxy⟩
    cases b
    · exact ⟨_, augments_neg_of_hopfSystem hxy⟩
    · exact ⟨_, augments_pos_of_hopfSystem hxy⟩

end FurtherTheory.LinkAugmentation

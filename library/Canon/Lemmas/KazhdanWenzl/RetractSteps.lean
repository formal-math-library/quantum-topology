import Canon.Lemmas.KazhdanWenzl.RetractSystem
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Systems of retracts from steps of a fixed length

Let `Q a`, `a : ℕ`, be objects of a category with morphisms `s a : Q a ⟶ Q (n + a)` and
retractions `t a : Q (n + a) ⟶ Q a`, for a fixed `n ≥ 1`. Iterating the steps makes `Q a` a
retract of `Q b` whenever `b = a + j * n`, and this is a system of retracts
(`KazhdanWenzl.stepSystem`) over the relation `KazhdanWenzl.StepRel n`. Two indices have a
common upper bound for this relation exactly when they are congruent modulo `n`.

* `KazhdanWenzl.exists_linearMap_of_steps`: if objects with incongruent indices have no
  nonzero morphisms between them, algebra homomorphisms `ψ a : End (Q a) → End (Q' a)` that are
  compatible with the steps extend to linear maps of all morphism spaces, compatible with
  composition and matching the steps, which are bijective when the `ψ a` are.
-/

namespace KazhdanWenzl

open CategoryTheory

universe v u v' u'

/-- The index `a + j * n` reached from `a` by `j` steps of length `n`, defined so that
`stepIndex n (j + 1) a` is `n + stepIndex n j a` by definition. It is reducible, so that the two
are interchangeable in rewriting. -/
@[reducible]
def stepIndex (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j + 1, a => n + stepIndex n j a

/-- The index after `j` steps is `a + j n`. -/
theorem stepIndex_eq (n j a : ℕ) : stepIndex n j a = a + j * n := by
  induction j with
  | zero => simp [stepIndex]
  | succ j ih =>
    change n + stepIndex n j a = a + (j + 1) * n
    rw [ih]
    ring

/-- Steps add up. -/
theorem stepIndex_add (n j j' a : ℕ) :
    stepIndex n (j + j') a = stepIndex n j' (stepIndex n j a) := by
  simp only [stepIndex_eq]
  ring

/-- The number of steps is determined by the index. -/
theorem stepIndex_injective {n : ℕ} (hn : 0 < n) {j j' a : ℕ}
    (h : stepIndex n j a = stepIndex n j' a) : j = j' := by
  rw [stepIndex_eq, stepIndex_eq] at h
  exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel h)

/-- The relation "`b` is reached from `a` by steps of length `n`". -/
def StepRel (n a b : ℕ) : Prop :=
  ∃ j, stepIndex n j a = b

/-- The relation of steps is reflexive. -/
theorem StepRel.refl (n a : ℕ) : StepRel n a a :=
  ⟨0, rfl⟩

/-- The relation of steps is transitive. -/
theorem StepRel.trans {n a b c : ℕ} (h : StepRel n a b) (h' : StepRel n b c) : StepRel n a c := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨j', rfl⟩ := h'
  exact ⟨j + j', stepIndex_add n j j' a⟩

/-- One step is related. -/
theorem StepRel.step (n a : ℕ) : StepRel n a (n + a) :=
  ⟨1, rfl⟩

/-- Two indices above a common index have a common upper bound. -/
theorem StepRel.directed {n a b c : ℕ} (h : StepRel n a b) (h' : StepRel n a c) :
    ∃ d, StepRel n b d ∧ StepRel n c d := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨j', rfl⟩ := h'
  refine ⟨stepIndex n (j + j') a, ⟨j', (stepIndex_add n j j' a).symm⟩, ⟨j, ?_⟩⟩
  rw [add_comm j j', stepIndex_add]

/-- Congruent indices have a common upper bound. -/
theorem exists_stepRel_of_modEq {n a b : ℕ} (h : a ≡ b [MOD n]) :
    ∃ N, StepRel n a N ∧ StepRel n b N := by
  rcases le_total a b with hab | hab
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hab).1 h
    refine ⟨b, ⟨c, ?_⟩, StepRel.refl n b⟩
    rw [stepIndex_eq, mul_comm, ← hc]
    omega
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hab).1 h.symm
    refine ⟨a, StepRel.refl n a, ⟨c, ?_⟩⟩
    rw [stepIndex_eq, mul_comm, ← hc]
    omega

section Category

variable {C : Type u} [Category.{v} C] {Q : ℕ → C} {n : ℕ}

/-- The composite of `j` steps starting at `Q a`. -/
def stepUp (s : ∀ a, Q a ⟶ Q (n + a)) : ∀ j a : ℕ, Q a ⟶ Q (stepIndex n j a)
  | 0, _ => 𝟙 _
  | j + 1, a => stepUp s j a ≫ s (stepIndex n j a)

/-- The composite of `j` retractions ending at `Q a`. -/
def stepDown (t : ∀ a, Q (n + a) ⟶ Q a) : ∀ j a : ℕ, Q (stepIndex n j a) ⟶ Q a
  | 0, _ => 𝟙 _
  | j + 1, a => t (stepIndex n j a) ≫ stepDown t j a

/-- Steps commute with transports of the index. -/
theorem eqToHom_comp_step (s : ∀ a, Q a ⟶ Q (n + a)) {x y : ℕ} (h : x = y) :
    eqToHom (congrArg Q h) ≫ s y = s x ≫ eqToHom (congrArg (fun a => Q (n + a)) h) := by
  subst h
  simp

/-- Retractions commute with transports of the index. -/
theorem step_comp_eqToHom (t : ∀ a, Q (n + a) ⟶ Q a) {x y : ℕ} (h : x = y) :
    t x ≫ eqToHom (congrArg Q h) = eqToHom (congrArg (fun a => Q (n + a)) h) ≫ t y := by
  subst h
  simp

/-- Iterated steps compose. -/
theorem stepUp_add (s : ∀ a, Q a ⟶ Q (n + a)) (j j' a : ℕ) :
    stepUp s (j + j') a = stepUp s j a ≫ stepUp s j' (stepIndex n j a) ≫
      eqToHom (congrArg Q (stepIndex_add n j j' a).symm) := by
  induction j' with
  | zero =>
    change stepUp s j a = stepUp s j a ≫ 𝟙 _ ≫ 𝟙 _
    simp
  | succ j' ih =>
    change stepUp s (j + j') a ≫ s (stepIndex n (j + j') a) = _
    rw [ih]
    simp only [stepUp, Category.assoc]
    rw [eqToHom_comp_step s (stepIndex_add n j j' a).symm]

/-- Iterated retractions compose. -/
theorem stepDown_add (t : ∀ a, Q (n + a) ⟶ Q a) (j j' a : ℕ) :
    stepDown t (j + j') a = eqToHom (congrArg Q (stepIndex_add n j j' a)) ≫
      stepDown t j' (stepIndex n j a) ≫ stepDown t j a := by
  induction j' with
  | zero =>
    change stepDown t j a = 𝟙 _ ≫ 𝟙 _ ≫ stepDown t j a
    simp
  | succ j' ih =>
    change t (stepIndex n (j + j') a) ≫ stepDown t (j + j') a = _
    rw [ih]
    simp only [stepDown]
    rw [← Category.assoc, step_comp_eqToHom t (stepIndex_add n j j' a)]
    simp only [Category.assoc]

/-- Iterated retractions retract iterated steps. -/
theorem stepUp_comp_stepDown (s : ∀ a, Q a ⟶ Q (n + a)) (t : ∀ a, Q (n + a) ⟶ Q a)
    (hst : ∀ a, s a ≫ t a = 𝟙 (Q a)) (j a : ℕ) : stepUp s j a ≫ stepDown t j a = 𝟙 (Q a) := by
  induction j with
  | zero => exact Category.comp_id _
  | succ j ih =>
    simp only [stepUp, stepDown]
    rw [Category.assoc, ← Category.assoc (s _), hst, Category.id_comp, ih]

/-- The section `Q a ⟶ Q b` for `b` reached from `a` by steps. -/
noncomputable def stepSystemUp (s : ∀ a, Q a ⟶ Q (n + a)) {a b : ℕ} (h : StepRel n a b) :
    Q a ⟶ Q b :=
  stepUp s h.choose a ≫ eqToHom (congrArg Q h.choose_spec)

/-- The retraction `Q b ⟶ Q a` for `b` reached from `a` by steps. -/
noncomputable def stepSystemDown (t : ∀ a, Q (n + a) ⟶ Q a) {a b : ℕ} (h : StepRel n a b) :
    Q b ⟶ Q a :=
  eqToHom (congrArg Q h.choose_spec.symm) ≫ stepDown t h.choose a

/-- The inclusion of the system is the iterated step. -/
theorem stepSystemUp_eq (hn : 0 < n) (s : ∀ a, Q a ⟶ Q (n + a)) {a b : ℕ} (j : ℕ)
    (hj : stepIndex n j a = b) :
    stepSystemUp s ⟨j, hj⟩ = stepUp s j a ≫ eqToHom (congrArg Q hj) := by
  have h : StepRel n a b := ⟨j, hj⟩
  have hjj : h.choose = j := stepIndex_injective hn (h.choose_spec.trans hj.symm)
  have aux : ∀ (j' : ℕ) (hj' : stepIndex n j' a = b), j' = j →
      stepUp s j' a ≫ eqToHom (congrArg Q hj') = stepUp s j a ≫ eqToHom (congrArg Q hj) := by
    intro j' hj' e
    subst e
    rfl
  exact aux _ h.choose_spec hjj

/-- The retraction of the system is the iterated retraction. -/
theorem stepSystemDown_eq (hn : 0 < n) (t : ∀ a, Q (n + a) ⟶ Q a) {a b : ℕ} (j : ℕ)
    (hj : stepIndex n j a = b) :
    stepSystemDown t ⟨j, hj⟩ = eqToHom (congrArg Q hj.symm) ≫ stepDown t j a := by
  have h : StepRel n a b := ⟨j, hj⟩
  have hjj : h.choose = j := stepIndex_injective hn (h.choose_spec.trans hj.symm)
  have aux : ∀ (j' : ℕ) (hj' : stepIndex n j' a = b), j' = j →
      eqToHom (congrArg Q hj'.symm) ≫ stepDown t j' a =
        eqToHom (congrArg Q hj.symm) ≫ stepDown t j a := by
    intro j' hj' e
    subst e
    rfl
  exact aux _ h.choose_spec hjj

/-- The system of retracts obtained by iterating steps of length `n ≥ 1`. -/
noncomputable def stepSystem (hn : 0 < n) (s : ∀ a, Q a ⟶ Q (n + a))
    (t : ∀ a, Q (n + a) ⟶ Q a) (hst : ∀ a, s a ≫ t a = 𝟙 (Q a)) :
    RetractSystem (StepRel n) Q where
  up h := stepSystemUp s h
  down h := stepSystemDown t h
  up_comp := by
    rintro a b c ⟨j, rfl⟩ ⟨j', rfl⟩ h''
    rw [stepSystemUp_eq hn s j rfl, stepSystemUp_eq hn s j' rfl,
      stepSystemUp_eq hn s (j + j') (stepIndex_add n j j' a), stepUp_add]
    simp
  down_comp := by
    rintro a b c ⟨j, rfl⟩ ⟨j', rfl⟩ h''
    rw [stepSystemDown_eq hn t j rfl, stepSystemDown_eq hn t j' rfl,
      stepSystemDown_eq hn t (j + j') (stepIndex_add n j j' a), stepDown_add]
    simp
  up_down := by
    rintro a b ⟨j, rfl⟩
    rw [stepSystemUp_eq hn s j rfl, stepSystemDown_eq hn t j rfl]
    simp [stepUp_comp_stepDown s t hst]

/-- The system restricts to the given steps. -/
@[simp]
theorem stepSystem_up_step (hn : 0 < n) (s : ∀ a, Q a ⟶ Q (n + a))
    (t : ∀ a, Q (n + a) ⟶ Q a) (hst : ∀ a, s a ≫ t a = 𝟙 (Q a)) (a : ℕ) :
    (stepSystem hn s t hst).up (StepRel.step n a) = s a := by
  change stepSystemUp s ⟨1, rfl⟩ = s a
  rw [stepSystemUp_eq hn s 1 rfl]
  simp [stepUp, stepIndex]

/-- The system restricts to the given retractions. -/
@[simp]
theorem stepSystem_down_step (hn : 0 < n) (s : ∀ a, Q a ⟶ Q (n + a))
    (t : ∀ a, Q (n + a) ⟶ Q a) (hst : ∀ a, s a ≫ t a = 𝟙 (Q a)) (a : ℕ) :
    (stepSystem hn s t hst).down (StepRel.step n a) = t a := by
  change stepSystemDown t ⟨1, rfl⟩ = t a
  rw [stepSystemDown_eq hn t 1 rfl]
  simp [stepDown, stepIndex]

/-- The iterated steps, as a morphism of the system. -/
theorem stepSystem_up_eq (hn : 0 < n) (s : ∀ a, Q a ⟶ Q (n + a))
    (t : ∀ a, Q (n + a) ⟶ Q a) (hst : ∀ a, s a ≫ t a = 𝟙 (Q a)) (j a : ℕ) :
    (stepSystem hn s t hst).up ⟨j, rfl⟩ = stepUp s j a := by
  change stepSystemUp s ⟨j, rfl⟩ = stepUp s j a
  rw [stepSystemUp_eq hn s j rfl, eqToHom_refl, Category.comp_id]

/-- The iterated retractions, as a morphism of the system. -/
theorem stepSystem_down_eq (hn : 0 < n) (s : ∀ a, Q a ⟶ Q (n + a))
    (t : ∀ a, Q (n + a) ⟶ Q a) (hst : ∀ a, s a ≫ t a = 𝟙 (Q a)) (j a : ℕ) :
    (stepSystem hn s t hst).down ⟨j, rfl⟩ = stepDown t j a := by
  change stepSystemDown t ⟨j, rfl⟩ = stepDown t j a
  rw [stepSystemDown_eq hn t j rfl, eqToHom_refl, Category.id_comp]

section Linear

variable {k : Type*} [CommRing k] [Preadditive C] [Linear k C] {C' : Type u'} [Category.{v'} C']
  [Preadditive C'] [Linear k C'] {Q' : ℕ → C'}

/-- **Transfer of morphism spaces along steps.** Let `Q a` and `Q' a` be objects of two linear
categories with steps `s a : Q a ⟶ Q (n + a)`, `s' a : Q' a ⟶ Q' (n + a)` of length `n ≥ 1`
that have retractions `t a`, `t' a`, and let objects of the first family with incongruent indices
modulo `n` have no nonzero morphisms between them. Algebra homomorphisms
`ψ a : End (Q a) → End (Q' a)` with `ψ (n + a) (t a ≫ x ≫ s a) = t' a ≫ ψ a x ≫ s' a` extend
to linear maps `(Q a ⟶ Q b) → (Q' a ⟶ Q' b)` that respect composition and send `s a`, `t a` to
`s' a`, `t' a`. They are bijections when the `ψ a` are and objects of the second family with
incongruent indices have no nonzero morphisms between them either. -/
theorem exists_linearMap_of_steps (hn : 0 < n)
    (s : ∀ a, Q a ⟶ Q (n + a)) (t : ∀ a, Q (n + a) ⟶ Q a) (hst : ∀ a, s a ≫ t a = 𝟙 (Q a))
    (s' : ∀ a, Q' a ⟶ Q' (n + a)) (t' : ∀ a, Q' (n + a) ⟶ Q' a)
    (hst' : ∀ a, s' a ≫ t' a = 𝟙 (Q' a))
    (hzero : ∀ a b, ¬ a ≡ b [MOD n] → ∀ f : Q a ⟶ Q b, f = 0)
    (ψ : ∀ a, End (Q a) →ₐ[k] End (Q' a))
    (hψ : ∀ a (x : End (Q a)), ψ (n + a) (t a ≫ x ≫ s a) = t' a ≫ ψ a x ≫ s' a) :
    ∃ φ : ∀ a b, (Q a ⟶ Q b) →ₗ[k] (Q' a ⟶ Q' b),
      (∀ a (x : End (Q a)), φ a a x = ψ a x) ∧
      (∀ {a b c} (f : Q a ⟶ Q b) (g : Q b ⟶ Q c), φ a c (f ≫ g) = φ a b f ≫ φ b c g) ∧
      (∀ a, φ a (n + a) (s a) = s' a) ∧ (∀ a, φ (n + a) a (t a) = t' a) ∧
      ((∀ a, Function.Bijective (ψ a)) →
        (∀ a b, ¬ a ≡ b [MOD n] → ∀ f : Q' a ⟶ Q' b, f = 0) →
        ∀ a b, Function.Bijective (φ a b)) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := (stepSystem hn s t hst).exists_linearMap
    (stepSystem hn s' t' hst') ψ (StepRel.refl n) StepRel.trans StepRel.directed
    (fun a b h => hzero a b fun hab => h (exists_stepRel_of_modEq hab)) (by
      rintro a b ⟨j, rfl⟩ x
      rw [stepSystem_up_eq, stepSystem_down_eq, stepSystem_up_eq, stepSystem_down_eq]
      induction j with
      | zero =>
        change ψ a (𝟙 _ ≫ x ≫ 𝟙 _) = 𝟙 _ ≫ ψ a x ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
      | succ j ih =>
        change ψ (n + stepIndex n j a) ((t (stepIndex n j a) ≫ stepDown t j a) ≫ x ≫
          stepUp s j a ≫ s (stepIndex n j a)) =
          (t' (stepIndex n j a) ≫ stepDown t' j a) ≫ ψ a x ≫ stepUp s' j a ≫ s' (stepIndex n j a)
        have e := hψ (stepIndex n j a) (stepDown t j a ≫ x ≫ stepUp s j a)
        rw [ih] at e
        simp only [Category.assoc] at e ⊢
        exact e)
  refine ⟨φ, h1, h2, fun a => ?_, fun a => ?_, fun hb hzero' =>
    h5 hb fun a b h => hzero' a b fun hab => h (exists_stepRel_of_modEq hab)⟩
  · have h := h3 (StepRel.step n a)
    rwa [stepSystem_up_step, stepSystem_up_step] at h
  · have h := h4 (StepRel.step n a)
    rwa [stepSystem_down_step, stepSystem_down_step] at h

end Linear

end Category

end KazhdanWenzl

/-
Cylinders between smoothings with potentials are isomorphisms.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ClosedComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MarkInduction
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SameComponents

/-!
# Cylinders are isomorphisms

A surface without dots of Euler characteristic zero that connects its ends consists of cylinders.
Between circles without marks it takes discs to discs up to powers of `ω`, and marks cancel in
pairs.  So it is an isomorphism between smoothings with potentials, over every ring and for every
unit `ω`.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.IsCylinders`: the surfaces meant.
* `ClarkMorrisonWalker.DisorientedSurface.IsCylinders.isIso`: they are isomorphisms.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface PairCancel DisCob DottedDiscs

variable {S T U : DisorientedSmoothing}

/-- The surface consists of cylinders between the two ends, without dots. -/
structure DisorientedSurface.IsCylinders (Y : DisorientedSurface S T) : Prop
    extends Y.Connects where
  /-- There are no dots. -/
  dots : ∀ r, Y.dots r = 0
  /-- The Euler characteristic is zero. -/
  euler : Y.eulerChar = 0

namespace DisorientedSurface.IsCylinders

variable {Y : DisorientedSurface S T} {Y' : DisorientedSurface T U}

/-- Cylinders glued to cylinders are cylinders. -/
theorem comp (h : Y.IsCylinders) (h' : Y'.IsCylinders) : (Y.comp Y').IsCylinders where
  toConnects := h.toConnects.comp h'.toConnects
  dots := dots_comp h.dots h'.dots
  euler := by rw [eulerChar_comp, h.euler, h'.euler, add_zero]

/-- Cylinders are spherical. -/
theorem isSpherical (h : Y.IsCylinders) : Y.IsSpherical :=
  IsTight.isSpherical ⟨h.toConnects, h.dots, by
    rw [h.euler, h.toConnects.natCard_eq h.euler, sub_self, abs_zero, neg_zero]⟩

end DisorientedSurface.IsCylinders

/-- A unit multiple of an isomorphism is an isomorphism. -/
theorem isIso_unit_smul {R : Type} [CommRing R] {ω : Rˣ} {A B : DisCob R ω} (u : Rˣ) (f : A ⟶ B)
    [IsIso f] : IsIso ((u : R) • f) :=
  ⟨((u⁻¹ : Rˣ) : R) • inv f, by simp [smul_smul], by simp [smul_smul]⟩

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A morphism with a monomial matrix of units, between objects that are sums of copies of one
object, is an isomorphism. -/
theorem isIso_of_monomial {C : Type*} [Category C] [Preadditive C] [Linear R C] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X Y E : C} (f : X ⟶ Y) (a : ι → (E ⟶ X)) (α : ι → (X ⟶ E))
    (b : ι → (E ⟶ Y)) (β : ι → (Y ⟶ E)) (hX : 𝟙 X = ∑ i, α i ≫ a i) (hY : 𝟙 Y = ∑ i, β i ≫ b i)
    (u : ι → Rˣ) (hf : ∀ i j, a i ≫ f ≫ β j = if i = j then (u j : R) • 𝟙 E else 0) : IsIso f := by
  have hf' : ∀ i j {Z : C} (g : E ⟶ Z), a i ≫ f ≫ β j ≫ g = if i = j then (u j : R) • g else 0 :=
    fun i j Z g => by
      rw [← Category.assoc f, ← Category.assoc (a i), hf]
      split_ifs <;> simp
  refine ⟨∑ j, (((u j)⁻¹ : Rˣ) : R) • β j ≫ a j, ?_, ?_⟩
  · rw [← Category.id_comp f, hX]
    simp [Preadditive.sum_comp, Preadditive.comp_sum, hf', comp_ite, smul_smul]
  · rw [← Category.comp_id f, hY]
    simp [Preadditive.sum_comp, Preadditive.comp_sum, hf', comp_ite, smul_smul]

section circles

variable [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink]

/-- A fibre sum with one term. -/
theorem fiberSum_eq_single {α β M : Type*} [AddCommMonoid M] {e : α → M} {φ : α → β} {c : β}
    {a₀ : α} (h : ∀ a, φ a = c ↔ a = a₀) : fiberSum e φ c = e a₀ :=
  (finsum_eq_single _ a₀ fun a ha => if_neg fun e => ha ((h a).1 e)).trans (if_pos ((h a₀).2 rfl))

variable (S) in
/-- Without marks the circles are those without marks. -/
def circleCycle : S.Circle ≃ S.EndCycle where
  toFun c := Quot.mk _ (inl c)
  invFun := Quot.lift (Sum.elim id (Sum.elim isEmptyElim isEmptyElim))
    fun _ _ h => isEmptyElim h.choose.1
  left_inv _ := rfl
  right_inv := Quot.ind fun p => by
    rcases p with c | s | t
    exacts [rfl, isEmptyElim s, isEmptyElim t]

open scoped Classical in
/-- Cylinders between circles without marks, closed by discs with at most one dot, are a power of
`ω` if the discs on the two ends of each cylinder are the same, and vanish otherwise. -/
theorem DisorientedSurface.IsCylinders.exists_cups_comp_caps {Y : DisorientedSurface S T}
    (h : Y.IsCylinders) : ∃ σ : S.Circle ≃ T.Circle, ∃ n : (T.Circle → Bool) → ℤ, ∀ d e,
      (ofSurface (cups (dotsOf d)) : (of _ : DisCob R ω) ⟶ of S) ≫ ofSurface Y ≫
          ofSurface (caps (dotsOf fun c => !e c)) =
        if d = e ∘ σ then ((ω ^ n e : Rˣ) : R) • 𝟙 _ else 0 := by
  let σ : S.Circle ≃ T.Circle :=
    ((circleCycle S).trans (h.cycleEquiv h.euler)).trans (circleCycle T).symm
  obtain ⟨hl, hu⟩ := h.bijective h.euler
  have hσ : ∀ c, Y.upperComp (circleCycle T (σ c)) = Y.lowerComp (circleCycle S c) := fun c => by
    refine (congrArg Y.upperComp ((circleCycle T).apply_symm_apply _)).trans ?_
    exact (Equiv.ofBijective _ hu).apply_symm_apply _
  have hdots : ∀ (d : S.Circle → ℕ) (e : T.Circle → ℕ) c,
      Y.closeUpDots d e (Y.lowerComp (circleCycle S c)) = d c + e (σ c) := fun d e c => by
    refine (fiberSum_elim d e _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact fiberSum_eq_single fun a => (hl.1.comp (circleCycle S).injective).eq_iff
    · refine fiberSum_eq_single fun a => ?_
      rw [← hσ]
      exact (hu.1.comp (circleCycle T).injective).eq_iff
  have closed : ∀ d e, (ofSurface (cups d) ≫ ofSurface Y ≫ ofSurface (caps e) :
      (of _ : DisCob R ω) ⟶ of _) = ofSurface (Y.closeUp d e) := fun d e => by
    rw [← Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  have hn : ∀ e : T.Circle → Bool, ∃ n : ℤ,
      (ofSurface (Y.closeUp (dotsOf (e ∘ σ)) (dotsOf fun c => !e c)) :
        (of _ : DisCob R ω) ⟶ of _) = ((ω ^ n : Rˣ) : R) • 𝟙 _ := fun e => by
    refine exists_ofSurface_eq_zpow_smul _ (h.isSpherical.euler_closeUp _ _) fun k => ?_
    rw [dotsOn_closeUp _ _ h.dots]
    obtain ⟨c, hc⟩ := (hl.2.comp (circleCycle S).surjective) (Y.closeUpComponent _ _ k)
    refine (congrArg _ hc.symm).trans ((hdots _ _ c).trans ?_)
    show (if e (σ c) then 1 else 0) + (if !e (σ c) then 1 else 0) = 1
    cases e (σ c) <;> rfl
  choose n hn using hn
  refine ⟨σ, n, fun d e => (closed _ _).trans ?_⟩
  split_ifs with hd
  · rw [hd]
    exact hn e
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 hd
    refine ofSurface_eq_zero_of_component _
      ((Y.closeUpComponent _ _).symm (Y.lowerComp (circleCycle S c))) ?_
    rw [h.isSpherical.euler_closeUp, dotsOn_closeUp _ _ h.dots, Equiv.apply_symm_apply, hdots]
    show (2 : ℤ) ≠ 2 * (((if d c then 1 else 0) + (if !e (σ c) then 1 else 0) : ℕ) : ℤ)
    have hc : d c ≠ e (σ c) := hc
    cases h₁ : d c <;> cases h₂ : e (σ c) <;> simp_all

/-- Cylinders between circles without marks are an isomorphism. -/
theorem DisorientedSurface.IsCylinders.isIso_circles {Y : DisorientedSurface S T} (h : Y.IsCylinders) :
    IsIso (ofSurface Y : (of S : DisCob R ω) ⟶ of T) := by
  classical
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  obtain ⟨σ, n, hn⟩ := h.exists_cups_comp_caps (R := R) (ω := ω)
  refine isIso_of_monomial _ (fun e : T.Circle → Bool => ofSurface (cups (dotsOf (e ∘ σ))))
    (fun e => ofSurface (caps (dotsOf fun c => !e (σ c)))) (fun e => ofSurface (cups (dotsOf e)))
    (fun e => ofSurface (caps (dotsOf fun c => !e c))) ?_ id_eq_sum_caps_cups (fun e => ω ^ n e)
    fun e e' => (hn _ _).trans ?_
  · rw [id_eq_sum_caps_cups]
    exact (Fintype.sum_equiv (σ.arrowCongr (.refl Bool)).symm _ _ fun _ => rfl).symm
  · simp only [σ.surjective.injective_comp_right.eq_iff]

end circles

/-- **Cylinders between smoothings with potentials are an isomorphism.** -/
theorem DisorientedSurface.IsCylinders.isIso (hS : HasPotential S) (hT : HasPotential T)
    {Y : DisorientedSurface S T} (h : Y.IsCylinders) :
    IsIso (ofSurface Y : (of S : DisCob R ω) ⟶ of T) := by
  refine induction_marks (P := fun {S T} Y => Y.IsCylinders →
    IsIso (ofSurface Y : (of S : DisCob R ω) ⟶ of T))
    (fun Y h => h.isIso_circles) (fun Y x hx ih h => ?_) (fun Y x hx ih h => ?_) hS hT Y h
  · have := ih (h.comp ⟨connects_cap x hx, fun _ => rfl, eulerChar_cap x hx⟩)
    rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at this
    have : IsIso (_ ≫ (cancelIso x hx).hom) := this
    exact IsIso.of_isIso_comp_right _ (cancelIso x hx).hom
  · have := ih (.comp ⟨connects_cup x hx, fun _ => rfl, eulerChar_cup x hx⟩ h)
    rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at this
    have : IsIso ((cancelIso x hx (ω := ω)).inv ≫ ofSurface Y) := by
      show IsIso ((_ • _) ≫ _)
      rw [Linear.smul_comp]
      exact isIso_unit_smul _ _
    exact IsIso.of_isIso_comp_left (cancelIso x hx (ω := ω)).inv _

end ClarkMorrisonWalker

/-
The Euler characteristics of the components of a glued disoriented surface.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleSplitting
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Unmarking

/-!
# The components of a glued surface

The components of a glued surface consist of components of the two surfaces.  Their dots and their
Euler characteristics add up.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.componentEuler_comp`,
  `ClarkMorrisonWalker.DisorientedSurface.dotsOn_comp`.
-/

noncomputable section

namespace ClarkMorrisonWalker.DisorientedSurface

open Sum

variable {S T U : DisorientedSmoothing}

/-- The fibre sums of ones count the fibres. -/
theorem fiberSum_one {α β : Type*} [Finite α] (φ : α → β) (c : β) :
    fiberSum (fun _ => (1 : ℤ)) φ c = Nat.card {a // φ a = c} := by
  classical
  have := Fintype.ofFinite α
  simp [fiberSum, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The Euler characteristic of a component: that of its regions, less one for each sink of the
lower end on it and one for each source of the upper end. -/
theorem componentEuler_eq (Y : DisorientedSurface S T) (k : Y.Component) :
    Y.componentEuler k = fiberSum Y.euler Y.compOf k -
      fiberSum (fun _ => (1 : ℤ)) (fun t : S.Sink => Y.lowerPoint (inr (inr t))) k -
      fiberSum (fun _ => (1 : ℤ)) (fun s : T.Source => Y.upperPoint (inr (inl s))) k := by
  classical
  have h₁ : ∑ᶠ r : {r // Y.compOf r = k}, Y.euler r = fiberSum Y.euler Y.compOf k := by
    rw [fiberSum, finsum_subtype_eq_finsum_cond (f := Y.euler) (fun r => Y.compOf r = k)]
    exact finsum_congr fun r => finsum_eq_if
  have h₂ : Nat.card {m : EndMark S T // m.isEntry = true ∧ Y.seamComp (Y.seamOf m) = k} =
      Nat.card {t : S.Sink // Y.lowerPoint (inr (inr t)) = k} +
        Nat.card {s : T.Source // Y.upperPoint (inr (inl s)) = k} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun m => match m with
          | ⟨inl (inl _), h⟩ => absurd h.1 (by simp [EndMark.isEntry])
          | ⟨inl (inr t), h⟩ => inl ⟨t, h.2⟩
          | ⟨inr (inl s), h⟩ => inr ⟨s, h.2⟩
          | ⟨inr (inr _), h⟩ => absurd h.1 (by simp [EndMark.isEntry])
        invFun := Sum.elim (fun t => ⟨inl (inr t.1), rfl, t.2⟩) fun s => ⟨inr (inl s.1), rfl, s.2⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨(s | t) | (s | t), h⟩ <;> first | rfl | simp [EndMark.isEntry] at h
    · rintro (t | s) <;> rfl
  rw [componentEuler, h₁, h₂, fiberSum_one, fiberSum_one]
  push_cast
  ring

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The component of the glued surface with a component of the lower one. -/
def lowerPart (k : f.Component) : (f.comp g).Component :=
  (f.componentComp g).symm (Quot.mk _ (inl k))

/-- The component of the glued surface with a component of the upper one. -/
def upperPart (k : g.Component) : (f.comp g).Component :=
  (f.componentComp g).symm (Quot.mk _ (inr k))

/-- Along a middle circle the two surfaces are in one component. -/
theorem lowerPart_upperComp (c : T.EndCycle) :
    f.lowerPart g (f.upperComp c) = f.upperPart g (g.lowerComp c) :=
  congrArg _ (Quot.sound ⟨c, rfl, rfl⟩)

theorem endComp_comp_inl (c : S.EndCycle) :
    (f.comp g).endComp (inl c) = f.lowerPart g (f.lowerComp c) := by
  induction c using Quot.ind with | mk p => rcases p with p | p <;> rfl

theorem endComp_comp_inr (c : U.EndCycle) :
    (f.comp g).endComp (inr c) = f.upperPart g (g.upperComp c) := by
  induction c using Quot.ind with | mk p => rcases p with p | p <;> rfl

/-- Circles that are joined with one middle circle are joined. -/
theorem lowerComp_comp_eq {c : S.EndCycle} {e : T.EndCycle} {c' : U.EndCycle}
    (h : f.lowerComp c = f.upperComp e) (h' : g.lowerComp e = g.upperComp c') :
    (f.comp g).lowerComp c = (f.comp g).upperComp c' :=
  (endComp_comp_inl f g c).trans ((congrArg _ h).trans ((lowerPart_upperComp f g e).trans
    ((congrArg _ h').trans (endComp_comp_inr f g c').symm)))

/-- **The dots on the components of a glued surface add up.** -/
theorem dotsOn_comp (K : (f.comp g).Component) : (f.comp g).dotsOn K =
    fiberSum f.dotsOn (f.lowerPart g) K + fiberSum g.dotsOn (f.upperPart g) K := by
  refine (fiberSum_fiberSum _ _ _ K).trans ((fiberSum_elim _ _ _ K).trans ?_)
  exact congrArg₂ (· + ·) (fiberSum_fiberSum f.dots f.compOf (f.lowerPart g) K).symm
    (fiberSum_fiberSum g.dots g.compOf (f.upperPart g) K).symm

/-- **The Euler characteristics of the components of a glued surface add up.** -/
theorem componentEuler_comp (K : (f.comp g).Component) : (f.comp g).componentEuler K =
    fiberSum f.componentEuler (f.lowerPart g) K + fiberSum g.componentEuler (f.upperPart g) K := by
  let one {α : Type} (φ : α → (f.comp g).Component) : ℤ := fiberSum (fun _ => (1 : ℤ)) φ K
  have hf : fiberSum f.componentEuler (f.lowerPart g) K =
      fiberSum f.euler (f.lowerPart g ∘ f.compOf) K -
        one (fun t : S.Sink => f.lowerPart g (f.lowerPoint (inr (inr t)))) -
        one (fun s : T.Source => f.lowerPart g (f.upperPoint (inr (inl s)))) := by
    rw [funext f.componentEuler_eq, fiberSum_sub, fiberSum_sub, fiberSum_fiberSum,
      fiberSum_fiberSum, fiberSum_fiberSum]
    rfl
  have hg : fiberSum g.componentEuler (f.upperPart g) K =
      fiberSum g.euler (f.upperPart g ∘ g.compOf) K -
        one (fun t : T.Sink => f.upperPart g (g.lowerPoint (inr (inr t)))) -
        one (fun s : U.Source => f.upperPart g (g.upperPoint (inr (inl s)))) := by
    rw [funext g.componentEuler_eq, fiberSum_sub, fiberSum_sub, fiberSum_fiberSum,
      fiberSum_fiberSum, fiberSum_fiberSum]
    rfl
  have hc : fiberSum (f.comp g).euler (f.comp g).compOf K =
      fiberSum f.euler (f.lowerPart g ∘ f.compOf) K +
        fiberSum g.euler (f.upperPart g ∘ g.compOf) K -
          one (fun x : T.Source × Bool => f.lowerPart g (f.upperPoint (inr (inl x.1)))) := by
    refine (fiberSum_sub _ _ (f.comp g).compOf K).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (fiberSum_fiberSum _ _ _ K).trans (fiberSum_elim _ _ _ K)
    · refine (fiberSum_fiberSum _ _ _ K).trans (congrArg (fun φ => fiberSum _ φ K) ?_)
      funext x
      exact congrArg (f.lowerPart g) (f.compOf_side _ _)
  have two : ∀ {α : Type} [Finite α] (φ : α → (f.comp g).Component),
      one (fun x : α × Bool => φ x.1) = 2 * one φ := fun φ => by
    refine (fiberSum_one _ K).trans (Eq.trans ?_ (congrArg (2 * ·) (fiberSum_one φ K).symm))
    rw [Nat.card_congr (β := {a // φ a = K} × Bool)
      ⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), fun x => ⟨(x.1.1, x.2), x.1.2⟩, fun _ => rfl, fun _ => rfl⟩]
    simp [mul_comm]
  have hm : one (fun x : T.Source × Bool => f.lowerPart g (f.upperPoint (inr (inl x.1)))) =
      one fun y : T.Sink × Bool => f.upperPart g (g.lowerPoint (inr (inr y.1))) := by
    refine (fiberSum_one _ K).trans (Eq.trans ?_ (fiberSum_one _ K).symm)
    refine congrArg Nat.cast (Nat.card_congr (T.interval.subtypeEquiv fun x => ?_))
    rw [← show f.lowerPart g (f.upperPoint (inr (inl x.1))) =
        f.upperPart g (g.lowerPoint (inr (inr (T.interval x).1))) from
      (congrArg (fun c => f.lowerPart g (f.upperComp c)) (Quot.sound ⟨x, rfl, rfl⟩)).trans
        (f.lowerPart_upperComp g (Quot.mk _ (inr (inr (T.interval x).1))))]
  have h : (f.comp g).componentEuler K = fiberSum (f.comp g).euler (f.comp g).compOf K -
      one (fun t : S.Sink => f.lowerPart g (f.lowerPoint (inr (inr t)))) -
      one (fun s : U.Source => f.upperPart g (g.upperPoint (inr (inl s)))) :=
    (f.comp g).componentEuler_eq K
  have h₁ := two fun s : T.Source => f.lowerPart g (f.upperPoint (inr (inl s)))
  have h₂ := two fun t : T.Sink => f.upperPart g (g.lowerPoint (inr (inr t)))
  rw [h, hc, hf, hg]
  linarith

section parts

variable {f g}

/-- A component of the lower surface away from the middle is a component of the glued surface. -/
theorem lowerPart_eq_iff {k : f.Component} (hk : ∀ e, f.upperComp e ≠ k) :
    (∀ k', f.lowerPart g k' = f.lowerPart g k ↔ k' = k) ∧
      ∀ k', f.upperPart g k' ≠ f.lowerPart g k := by
  let F : Quot (f.ComponentJoined g) → Prop := Quot.lift (Sum.elim (· = k) fun _ => False) (by
    rintro _ _ ⟨e, rfl, rfl⟩
    exact propext ⟨hk e, False.elim⟩)
  have hF : ∀ {a b},
      (f.componentComp g).symm (Quot.mk _ a) = (f.componentComp g).symm (Quot.mk _ b) →
        F (Quot.mk _ a) = F (Quot.mk _ b) := fun h => congrArg F ((Equiv.injective _) h)
  exact ⟨fun k' => ⟨fun h => (hF h).mpr rfl, fun h => congrArg _ h⟩, fun k' h => (hF h).mpr rfl⟩

/-- A component of the upper surface away from the middle is a component of the glued surface. -/
theorem upperPart_eq_iff {k : g.Component} (hk : ∀ e, g.lowerComp e ≠ k) :
    (∀ k', f.upperPart g k' = f.upperPart g k ↔ k' = k) ∧
      ∀ k', f.lowerPart g k' ≠ f.upperPart g k := by
  let F : Quot (f.ComponentJoined g) → Prop := Quot.lift (Sum.elim (fun _ => False) (· = k)) (by
    rintro _ _ ⟨e, rfl, rfl⟩
    exact propext ⟨False.elim, hk e⟩)
  have hF : ∀ {a b},
      (f.componentComp g).symm (Quot.mk _ a) = (f.componentComp g).symm (Quot.mk _ b) →
        F (Quot.mk _ a) = F (Quot.mk _ b) := fun h => congrArg F ((Equiv.injective _) h)
  exact ⟨fun k' => ⟨fun h => (hF h).mpr rfl, fun h => congrArg _ h⟩, fun k' h => (hF h).mpr rfl⟩

/-- Two components that meet in the middle, and meet no others there, make up a component of the
glued surface. -/
theorem part_eq_iff {k : f.Component} {k' : g.Component} {e₀ : T.EndCycle} (h₀ : f.upperComp e₀ = k)
    (h : ∀ e, f.upperComp e = k ↔ g.lowerComp e = k') :
    (∀ j, f.lowerPart g j = f.lowerPart g k ↔ j = k) ∧
      ∀ j, f.upperPart g j = f.lowerPart g k ↔ j = k' := by
  let F : Quot (f.ComponentJoined g) → Prop := Quot.lift (Sum.elim (· = k) (· = k')) (by
    rintro _ _ ⟨e, rfl, rfl⟩
    exact propext (h e))
  have hF : ∀ {a b},
      (f.componentComp g).symm (Quot.mk _ a) = (f.componentComp g).symm (Quot.mk _ b) →
        F (Quot.mk _ a) = F (Quot.mk _ b) := fun h => congrArg F ((Equiv.injective _) h)
  refine ⟨fun j => ⟨fun h => (hF h).mpr rfl, fun h => congrArg _ h⟩,
    fun j => ⟨fun h => (hF h).mpr rfl, ?_⟩⟩
  rintro rfl
  rw [← h₀, lowerPart_upperComp, (h e₀).1 h₀]

end parts

section values

variable {f g}

/-- A fibre sum over an empty fibre. -/
theorem fiberSum_eq_zero {α β M : Type*} [AddCommMonoid M] {e : α → M} {φ : α → β} {c : β}
    (h : ∀ a, φ a ≠ c) : fiberSum e φ c = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun a => if_neg (h a)

/-- A component of the lower surface away from the middle keeps its Euler characteristic and its
dots. -/
theorem euler_dots_lowerPart {k : f.Component} (hk : ∀ e, f.upperComp e ≠ k) :
    (f.comp g).componentEuler (f.lowerPart g k) = f.componentEuler k ∧
      (f.comp g).dotsOn (f.lowerPart g k) = f.dotsOn k := by
  obtain ⟨h, h'⟩ := lowerPart_eq_iff (g := g) hk
  rw [componentEuler_comp, dotsOn_comp, fiberSum_eq_single h, fiberSum_eq_single h,
    fiberSum_eq_zero h', fiberSum_eq_zero h', add_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- A component of the upper surface away from the middle keeps its Euler characteristic and its
dots. -/
theorem euler_dots_upperPart {k : g.Component} (hk : ∀ e, g.lowerComp e ≠ k) :
    (f.comp g).componentEuler (f.upperPart g k) = g.componentEuler k ∧
      (f.comp g).dotsOn (f.upperPart g k) = g.dotsOn k := by
  obtain ⟨h, h'⟩ := upperPart_eq_iff (f := f) hk
  rw [componentEuler_comp, dotsOn_comp, fiberSum_eq_single h, fiberSum_eq_single h,
    fiberSum_eq_zero h', fiberSum_eq_zero h', zero_add, zero_add]
  exact ⟨rfl, rfl⟩

/-- Two components that meet in the middle, and no others there, add their Euler characteristics and
their dots. -/
theorem euler_dots_part {k : f.Component} {k' : g.Component} {e₀ : T.EndCycle}
    (h₀ : f.upperComp e₀ = k) (h : ∀ e, f.upperComp e = k ↔ g.lowerComp e = k') :
    (f.comp g).componentEuler (f.lowerPart g k) = f.componentEuler k + g.componentEuler k' ∧
      (f.comp g).dotsOn (f.lowerPart g k) = f.dotsOn k + g.dotsOn k' := by
  obtain ⟨h, h'⟩ := part_eq_iff h₀ h
  rw [componentEuler_comp, dotsOn_comp, fiberSum_eq_single h, fiberSum_eq_single h,
    fiberSum_eq_single h', fiberSum_eq_single h']
  exact ⟨rfl, rfl⟩

end values

/-- The surface has a closed component that is worth zero: its Euler characteristic is not twice the
number of its dots. -/
def HasNullBubble (Y : DisorientedSurface S T) : Prop :=
  ∃ k, (∀ c, Y.endComp c ≠ k) ∧ Y.componentEuler k ≠ 2 * (Y.dotsOn k : ℤ)

section bubble

variable {f g}

theorem HasNullBubble.comp (h : f.HasNullBubble) : (f.comp g).HasNullBubble := by
  obtain ⟨k, hk, hχ⟩ := h
  obtain ⟨h, h'⟩ := lowerPart_eq_iff (g := g) fun e => hk (inr e)
  obtain ⟨h₁, h₂⟩ := euler_dots_lowerPart (g := g) fun e => hk (inr e)
  refine ⟨f.lowerPart g k, ?_, by rwa [h₁, h₂]⟩
  rintro (c | c)
  · rw [endComp_comp_inl]
    exact fun e => hk (inl c) ((h _).1 e)
  · rw [endComp_comp_inr]
    exact h' _

theorem HasNullBubble.comp_left (h : g.HasNullBubble) : (f.comp g).HasNullBubble := by
  obtain ⟨k, hk, hχ⟩ := h
  obtain ⟨h, h'⟩ := upperPart_eq_iff (f := f) fun e => hk (inl e)
  obtain ⟨h₁, h₂⟩ := euler_dots_upperPart (f := f) fun e => hk (inl e)
  refine ⟨f.upperPart g k, ?_, by rwa [h₁, h₂]⟩
  rintro (c | c)
  · rw [endComp_comp_inl]
    exact h' _
  · rw [endComp_comp_inr]
    exact fun e => hk (inr c) ((h _).1 e)

/-- The Euler characteristic of a component of a closed surface is that of its regions. -/
theorem componentEuler_closed
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (k : Y.Component) : Y.componentEuler k = fiberSum Y.euler Y.compOf k := by
  have h : ∀ φ : PEmpty → Y.Component, fiberSum (fun _ => (1 : ℤ)) φ k = 0 := fun φ =>
    fiberSum_eq_zero fun t => t.elim
  exact (Y.componentEuler_eq k).trans ((congrArg₂ (· - ·) (congrArg (_ - ·) (h _)) (h _)).trans
    ((sub_zero _).trans (sub_zero _)))

variable {R : Type} [CommRing R] {ω : Rˣ}

open CategoryTheory DisCob DottedDiscs PairCancel

/-- **A surface with a closed component that is worth zero vanishes**, if its ends have
potentials. -/
theorem HasNullBubble.ofSurface_eq_zero (hS : HasPotential S) (hT : HasPotential T)
    {Y : DisorientedSurface S T} (h : Y.HasNullBubble) :
    (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = 0 := by
  obtain ⟨U, hU, hU', -, E, -, hE, -⟩ := exists_unmark hS ω
  obtain ⟨V, hV, hV', F, -, hF, -⟩ := exists_unmark hT ω
  have : IsIso (ofSurface E : (of U : DisCob R ω) ⟶ of S) :=
    hE.isIso (CircleSplit.hasPotential_of_isEmpty _) hS
  have : IsIso (ofSurface F : (of T : DisCob R ω) ⟶ of V) :=
    hF.isIso hT (CircleSplit.hasPotential_of_isEmpty _)
  rw [← cancel_epi (ofSurface E), ← cancel_mono (ofSurface F), Limits.comp_zero, Limits.zero_comp]
  refine hom_ext_circles fun d e => ?_
  obtain ⟨k, -, hk⟩ := (((h.comp_left (f := E)).comp (g := F)).comp (g := caps e)).comp_left
    (f := cups d)
  rw [Limits.zero_comp, Limits.comp_zero, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  exact ofSurface_eq_zero_of_component _ k (componentEuler_closed _ k ▸ hk)

end bubble

/-- On the circle `c` of one of its ends the surface has a disc without dots. -/
structure HasDiscAt (Y : DisorientedSurface S T) (c : S.EndCycle ⊕ T.EndCycle) : Prop where
  /-- The component at the circle is a disc. -/
  euler : Y.componentEuler (Y.endComp c) = 1
  /-- It has no dots. -/
  dots : Y.dotsOn (Y.endComp c) = 0
  /-- The circle is alone on its component. -/
  alone : ∀ c', Y.endComp c' = Y.endComp c → c' = c

/-- The circles `c` of the lower and `c'` of the upper end are joined by an annulus without dots. -/
structure HasAnnulusAt (Y : DisorientedSurface S T) (c : S.EndCycle) (c' : T.EndCycle) : Prop where
  /-- The circles are on one component. -/
  joined : Y.upperComp c' = Y.lowerComp c
  /-- This component is an annulus. -/
  euler : Y.componentEuler (Y.lowerComp c) = 0
  /-- It has no dots. -/
  dots : Y.dotsOn (Y.lowerComp c) = 0
  /-- No other circle of the lower end is on it. -/
  lower : ∀ e, Y.lowerComp e = Y.lowerComp c → e = c
  /-- No other circle of the upper end is on it. -/
  upper : ∀ e, Y.upperComp e = Y.lowerComp c → e = c'

section discs

variable {f g}

/-- **Discs on the two sides of a circle make a sphere.** -/
theorem HasDiscAt.hasNullBubble {c : T.EndCycle} (hf : f.HasDiscAt (inr c))
    (hg : g.HasDiscAt (inl c)) : (f.comp g).HasNullBubble := by
  have h : ∀ e, f.upperComp e = f.upperComp c ↔ g.lowerComp e = g.lowerComp c := fun e =>
    ⟨fun h => by rw [inr_injective (hf.alone (inr e) h)],
      fun h => by rw [inl_injective (hg.alone (inl e) h)]⟩
  obtain ⟨h₁, h₂⟩ := part_eq_iff rfl h
  obtain ⟨h₃, h₄⟩ := euler_dots_part rfl h
  refine ⟨f.lowerPart g (f.upperComp c), ?_, ?_⟩
  · rintro (e | e)
    · rw [endComp_comp_inl]
      exact fun h => inl_ne_inr (hf.alone (inl e) ((h₁ _).1 h))
    · rw [endComp_comp_inr]
      exact fun h => inr_ne_inl (hg.alone (inr e) ((h₂ _).1 h))
  · have e₁ : f.componentEuler (f.upperComp c) = 1 := hf.euler
    have e₂ : g.componentEuler (g.lowerComp c) = 1 := hg.euler
    have e₃ : f.dotsOn (f.upperComp c) = 0 := hf.dots
    have e₄ : g.dotsOn (g.lowerComp c) = 0 := hg.dots
    rw [h₃, h₄, e₁, e₂, e₃, e₄]
    decide

/-- A disc on a circle of the lower end stays. -/
theorem HasDiscAt.comp_inl {c : S.EndCycle} (hf : f.HasDiscAt (inl c)) :
    (f.comp g).HasDiscAt (inl c) := by
  have hk : ∀ e, f.upperComp e ≠ f.lowerComp c := fun e h => inr_ne_inl (hf.alone (inr e) h)
  obtain ⟨h₁, h₂⟩ := lowerPart_eq_iff (g := g) hk
  obtain ⟨h₃, h₄⟩ := euler_dots_lowerPart (g := g) hk
  refine ⟨?_, ?_, ?_⟩
  · rw [endComp_comp_inl, h₃]
    exact hf.euler
  · rw [endComp_comp_inl, h₄]
    exact hf.dots
  · rintro (e | e) h <;> rw [endComp_comp_inl] at h
    · rw [endComp_comp_inl] at h
      exact congrArg inl (inl_injective (hf.alone (inl e) ((h₁ _).1 h)))
    · rw [endComp_comp_inr] at h
      exact absurd h (h₂ _)

/-- A disc on a circle of the upper end stays. -/
theorem HasDiscAt.comp_inr {c : U.EndCycle} (hg : g.HasDiscAt (inr c)) :
    (f.comp g).HasDiscAt (inr c) := by
  have hk : ∀ e, g.lowerComp e ≠ g.upperComp c := fun e h => inl_ne_inr (hg.alone (inl e) h)
  obtain ⟨h₁, h₂⟩ := upperPart_eq_iff (f := f) hk
  obtain ⟨h₃, h₄⟩ := euler_dots_upperPart (f := f) hk
  refine ⟨?_, ?_, ?_⟩
  · rw [endComp_comp_inr, h₃]
    exact hg.euler
  · rw [endComp_comp_inr, h₄]
    exact hg.dots
  · rintro (e | e) h <;> rw [endComp_comp_inr] at h
    · rw [endComp_comp_inl] at h
      exact absurd h (h₂ _)
    · rw [endComp_comp_inr] at h
      exact congrArg inr (inr_injective (hg.alone (inr e) ((h₁ _).1 h)))

/-- A disc continued by an annulus is a disc. -/
theorem HasDiscAt.comp_annulus {c : T.EndCycle} {c' : U.EndCycle} (hf : f.HasDiscAt (inr c))
    (hg : g.HasAnnulusAt c c') : (f.comp g).HasDiscAt (inr c') := by
  have h : ∀ e, f.upperComp e = f.upperComp c ↔ g.lowerComp e = g.lowerComp c := fun e =>
    ⟨fun h => by rw [inr_injective (hf.alone (inr e) h)], fun h => by rw [hg.lower e h]⟩
  obtain ⟨h₁, h₂⟩ := part_eq_iff rfl h
  obtain ⟨h₃, h₄⟩ := euler_dots_part rfl h
  have e₀ : (f.comp g).endComp (inr c') = f.lowerPart g (f.upperComp c) := by
    rw [endComp_comp_inr, hg.joined, lowerPart_upperComp]
  have e₁ : f.componentEuler (f.upperComp c) = 1 := hf.euler
  have e₂ : f.dotsOn (f.upperComp c) = 0 := hf.dots
  refine ⟨by rw [e₀, h₃, e₁, hg.euler, add_zero], by rw [e₀, h₄, e₂, hg.dots], ?_⟩
  rintro (e | e) he <;> rw [e₀] at he
  · rw [endComp_comp_inl] at he
    exact absurd (hf.alone (inl e) ((h₁ _).1 he)) inl_ne_inr
  · rw [endComp_comp_inr] at he
    exact congrArg inr (hg.upper e ((h₂ _).1 he))

/-- An annulus closed by a disc is a disc. -/
theorem HasAnnulusAt.comp_disc {c : S.EndCycle} {c' : T.EndCycle} (hf : f.HasAnnulusAt c c')
    (hg : g.HasDiscAt (inl c')) : (f.comp g).HasDiscAt (inl c) := by
  have h : ∀ e, f.upperComp e = f.lowerComp c ↔ g.lowerComp e = g.lowerComp c' := fun e =>
    ⟨fun h => by rw [hf.upper e h], fun h => by rw [inl_injective (hg.alone (inl e) h), hf.joined]⟩
  obtain ⟨h₁, h₂⟩ := part_eq_iff hf.joined h
  obtain ⟨h₃, h₄⟩ := euler_dots_part hf.joined h
  have e₁ : g.componentEuler (g.lowerComp c') = 1 := hg.euler
  have e₂ : g.dotsOn (g.lowerComp c') = 0 := hg.dots
  refine ⟨by rw [endComp_comp_inl, h₃, e₁, hf.euler, zero_add],
    by rw [endComp_comp_inl, h₄, e₂, hf.dots], ?_⟩
  rintro (e | e) he <;> rw [endComp_comp_inl] at he
  · rw [endComp_comp_inl] at he
    exact congrArg inl (hf.lower e ((h₁ _).1 he))
  · rw [endComp_comp_inr] at he
    exact absurd (hg.alone (inr e) ((h₂ _).1 he)) inr_ne_inl

end discs

end ClarkMorrisonWalker.DisorientedSurface

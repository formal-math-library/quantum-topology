/-
Discs without dots among the components of disoriented surfaces.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentEuler
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentGluing

/-!
# Disc components

The components of a glued surface that come from discs without dots, and the discs of spherical
surfaces.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing}

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The component of a glued surface that holds a component of one of the two. -/
def glued (k : f.Component ⊕ g.Component) : (f.comp g).Component :=
  (f.componentComp g).symm (Quot.mk _ k)

variable {f g}

/-- Components that meet a middle circle come together there. -/
theorem glued_upperComp (c : T.EndCycle) :
    glued f g (inl (f.upperComp c)) = glued f g (inr (g.lowerComp c)) :=
  congrArg (f.componentComp g).symm (Quot.sound ⟨c, rfl, rfl⟩)

theorem lowerComp_comp (c : S.EndCycle) :
    (f.comp g).lowerComp c = glued f g (inl (f.lowerComp c)) := by
  induction c using Quot.ind with | mk p => ?_
  rcases p with p | p <;> rfl

theorem upperComp_comp (c : U.EndCycle) :
    (f.comp g).upperComp c = glued f g (inr (g.upperComp c)) := by
  induction c using Quot.ind with | mk p => ?_
  rcases p with p | p <;> rfl

/-- A component that meets no middle circle stays alone. -/
theorem glued_eq_iff {k₀ : f.Component ⊕ g.Component} (h : ∀ c, inl (f.upperComp c) ≠ k₀)
    (h' : ∀ c, inr (g.lowerComp c) ≠ k₀) (k) : glued f g k = glued f g k₀ ↔ k = k₀ := by
  refine ⟨fun e => ?_, congrArg _⟩
  have e := (f.componentComp g).symm.injective e
  refine (congrArg (Quot.lift (· = k₀) ?_) e).mpr rfl
  rintro _ _ ⟨c, rfl, rfl⟩
  exact propext (iff_of_false (h c) (h' c))

/-- The components of a spherical surface are spheres with holes. -/
theorem IsSpherical.componentEuler_add (hf : f.IsSpherical) (k : f.Component) :
    f.componentEuler k + Nat.card {c // f.endComp c = k} = 2 := by
  classical
  let _ : Fintype f.Component := Fintype.ofFinite _
  have h : ∑ k, (f.componentEuler k + Nat.card {c // f.endComp c = k}) = ∑ _k : f.Component, 2 := by
    rw [Finset.sum_add_distrib, f.sum_componentEuler, ← Nat.cast_sum, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_sigma,
      Nat.card_congr (Equiv.sigmaFiberEquiv f.endComp), Nat.card_sum]
    have := hf.euler
    push_cast
    rw [nsmul_eq_mul]
    linarith
  exact (Finset.sum_eq_sum_iff_of_le fun k _ => f.componentEuler_add_le k).1 h k (Finset.mem_univ k)

/-- A circle alone on its component of a spherical surface bounds a disc. -/
theorem IsSpherical.hasDiscAt (hf : f.IsSpherical) {c : S.EndCycle ⊕ T.EndCycle}
    (h : ∀ c', f.endComp c' = f.endComp c → c' = c) : f.HasDiscAt c where
  euler := by
    have h₁ : Nat.card {c' // f.endComp c' = f.endComp c} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩,
        ⟨⟨c, rfl⟩⟩⟩
    have := hf.componentEuler_add (f.endComp c)
    rw [h₁] at this
    exact add_right_cancel (b := (1 : ℤ)) (this.trans (by norm_num))
  dots := (finsum_eq_zero_of_forall_eq_zero fun r => by simp [hf.dots])
  alone := h

variable (f) in
/-- The surface has a closed component of a degree other than zero. -/
def HasClosedZero : Prop :=
  ∃ k, (∀ c, f.endComp c ≠ k) ∧ f.componentEuler k ≠ 2 * (f.dotsOn k : ℤ)

/-- The circle through the component at a circle of an end of a glued surface. -/
theorem endComp_comp (c : S.EndCycle ⊕ U.EndCycle) : (f.comp g).endComp c =
    glued f g (Sum.map f.lowerComp g.upperComp c) := by
  rcases c with c | c
  exacts [lowerComp_comp c, upperComp_comp c]

/-- A component that meets no middle circle keeps its Euler characteristic and its dots. -/
theorem glued_alone {k₀ : f.Component ⊕ g.Component} (h : ∀ c, inl (f.upperComp c) ≠ k₀)
    (h' : ∀ c, inr (g.lowerComp c) ≠ k₀) :
    (f.comp g).componentEuler (glued f g k₀) = Sum.elim f.componentEuler g.componentEuler k₀ ∧
      (f.comp g).dotsOn (glued f g k₀) = Sum.elim f.dotsOn g.dotsOn k₀ := by
  rcases k₀ with k | k
  · exact euler_dots_lowerPart (k := k) fun c e => h c (congrArg inl e)
  · exact euler_dots_upperPart (k := k) fun c e => h' c (congrArg inr e)

theorem HasClosedZero.comp (hf : f.HasClosedZero) : (f.comp g).HasClosedZero := by
  obtain ⟨k, hk, he⟩ := hf
  have h : ∀ c, inl (f.upperComp c) ≠ (inl k : f.Component ⊕ g.Component) := fun c e =>
    hk (inr c) (inl_injective e)
  have h' : ∀ c, inr (g.lowerComp c) ≠ (inl k : f.Component ⊕ g.Component) := fun _ => inr_ne_inl
  refine ⟨glued f g (inl k), fun c e => ?_, ?_⟩
  · rw [endComp_comp, glued_eq_iff h h'] at e
    rcases c with c | c
    exacts [hk (inl c) (inl_injective e), inr_ne_inl e]
  · rwa [(glued_alone h h').1, (glued_alone h h').2]

theorem HasClosedZero.comp_left (hg : g.HasClosedZero) : (f.comp g).HasClosedZero := by
  obtain ⟨k, hk, he⟩ := hg
  have h : ∀ c, inl (f.upperComp c) ≠ (inr k : f.Component ⊕ g.Component) := fun _ => inl_ne_inr
  have h' : ∀ c, inr (g.lowerComp c) ≠ (inr k : f.Component ⊕ g.Component) := fun c e =>
    hk (inl c) (inr_injective e)
  refine ⟨glued f g (inr k), fun c e => ?_, ?_⟩
  · rw [endComp_comp, glued_eq_iff h h'] at e
    rcases c with c | c
    exacts [inl_ne_inr e, hk (inr c) (inr_injective e)]
  · rwa [(glued_alone h h').1, (glued_alone h h').2]

/-- A disc at the lower end stays when a surface is glued to the upper end. -/
theorem HasDiscAt.comp {c : S.EndCycle} (hf : f.HasDiscAt (inl c)) :
    (f.comp g).HasDiscAt (inl c) := by
  have h : ∀ c', inl (f.upperComp c') ≠ (inl (f.lowerComp c) : f.Component ⊕ g.Component) :=
    fun c' e => inr_ne_inl (hf.alone (inr c') (inl_injective e))
  have h' : ∀ c', inr (g.lowerComp c') ≠ (inl (f.lowerComp c) : f.Component ⊕ g.Component) :=
    fun _ => inr_ne_inl
  have e : (f.comp g).endComp (inl c) = glued f g (inl (f.lowerComp c)) := endComp_comp _
  refine ⟨?_, ?_, fun c' hc => ?_⟩
  · rw [e, (glued_alone h h').1]
    exact hf.euler
  · rw [e, (glued_alone h h').2]
    exact hf.dots
  · rw [e, endComp_comp, glued_eq_iff h h'] at hc
    rcases c' with c' | c'
    · exact congrArg inl (inl_injective (hf.alone (inl c') (inl_injective hc)))
    · exact absurd hc inr_ne_inl

/-- A disc at the upper end stays when a surface is glued to the lower end. -/
theorem HasDiscAt.comp_left {c : U.EndCycle} (hg : g.HasDiscAt (inr c)) :
    (f.comp g).HasDiscAt (inr c) := by
  have h : ∀ c', inl (f.upperComp c') ≠ (inr (g.upperComp c) : f.Component ⊕ g.Component) :=
    fun _ => inl_ne_inr
  have h' : ∀ c', inr (g.lowerComp c') ≠ (inr (g.upperComp c) : f.Component ⊕ g.Component) :=
    fun c' e => inl_ne_inr (hg.alone (inl c') (inr_injective e))
  have e : (f.comp g).endComp (inr c) = glued f g (inr (g.upperComp c)) := endComp_comp _
  refine ⟨?_, ?_, fun c' hc => ?_⟩
  · rw [e, (glued_alone h h').1]
    exact hg.euler
  · rw [e, (glued_alone h h').2]
    exact hg.dots
  · rw [e, endComp_comp, glued_eq_iff h h'] at hc
    rcases c' with c' | c'
    · exact absurd hc inl_ne_inr
    · exact congrArg inr (inr_injective (hg.alone (inr c') (inr_injective hc)))

/-- A disc below a middle circle is glued to the component above it only, if no other middle circle
bounds this one. -/
theorem HasDiscAt.glued_eq_iff {c : T.EndCycle} (hf : f.HasDiscAt (inr c))
    (hg : ∀ c', g.lowerComp c' = g.lowerComp c → c' = c) (k) :
    glued f g k = glued f g (inl (f.upperComp c)) ↔
      k = inl (f.upperComp c) ∨ k = inr (g.lowerComp c) := by
  refine ⟨fun e => ?_, ?_⟩
  · have e := (f.componentComp g).symm.injective e
    refine (congrArg (Quot.lift (fun k => k = inl (f.upperComp c) ∨ k = inr (g.lowerComp c)) ?_)
      e).mpr (.inl rfl)
    rintro _ _ ⟨c', rfl, rfl⟩
    refine propext ⟨?_, ?_⟩
    · rintro (e | e)
      · obtain rfl := inr_injective (hf.alone (inr c') (inl_injective e))
        exact .inr rfl
      · exact absurd e inl_ne_inr
    · rintro (e | e)
      · exact absurd e inr_ne_inl
      · obtain rfl := hg c' (inr_injective e)
        exact .inl rfl
  · rintro (rfl | rfl)
    exacts [rfl, (glued_upperComp c).symm]

/-- The Euler characteristic and the dots of a disc and the component glued to it. -/
theorem HasDiscAt.componentEuler_glued {c : T.EndCycle} (hf : f.HasDiscAt (inr c))
    (hg : ∀ c', g.lowerComp c' = g.lowerComp c → c' = c) :
    (f.comp g).componentEuler (glued f g (inl (f.upperComp c))) =
        1 + g.componentEuler (g.lowerComp c) ∧
      (f.comp g).dotsOn (glued f g (inl (f.upperComp c))) = g.dotsOn (g.lowerComp c) := by
  have h : ∀ e, f.upperComp e = f.upperComp c ↔ g.lowerComp e = g.lowerComp c := fun e =>
    ⟨fun h => by rw [inr_injective (hf.alone (inr e) h)], fun h => by rw [hg e h]⟩
  have h₁ : f.componentEuler (f.upperComp c) = 1 := hf.euler
  have h₂ : f.dotsOn (f.upperComp c) = 0 := hf.dots
  obtain ⟨h₃, h₄⟩ := euler_dots_part rfl h
  exact ⟨h₃.trans (by rw [h₁]), h₄.trans (by rw [h₂, zero_add])⟩

/-- Two discs on the two sides of a middle circle make a sphere. -/
theorem HasDiscAt.hasClosedZero {c : T.EndCycle} (hf : f.HasDiscAt (inr c))
    (hg : g.HasDiscAt (inl c)) : (f.comp g).HasClosedZero := by
  have hc : ∀ c', g.lowerComp c' = g.lowerComp c → c' = c := fun c' e =>
    inl_injective (hg.alone (inl c') e)
  refine ⟨glued f g (inl (f.upperComp c)), fun c' e => ?_, ?_⟩
  · rw [endComp_comp, hf.glued_eq_iff hc] at e
    rcases c' with c' | c' <;> rcases e with e | e
    · exact inl_ne_inr (hf.alone (inl c') (inl_injective e))
    · exact inl_ne_inr e
    · exact inr_ne_inl e
    · exact inr_ne_inl (hg.alone (inr c') (inr_injective e))
  · rw [(hf.componentEuler_glued hc).1, (hf.componentEuler_glued hc).2, show g.componentEuler
      (g.lowerComp c) = 1 from hg.euler, show g.dotsOn (g.lowerComp c) = 0 from hg.dots]
    decide

end DisorientedSurface

open DisorientedSurface DisCob PairCancel DottedDiscs

/-- A surface between circles without marks vanishes if it has a closed component of a degree
other than zero. -/
theorem DisorientedSurface.HasClosedZero.ofSurface_eq_zero {S T : DisorientedSmoothing}
    (hS : HasPotential S) (hT : HasPotential T) {R : Type} [CommRing R] {ω : Rˣ}
    {Y : DisorientedSurface S T} (hY : Y.HasClosedZero) :
    (ofSurface Y : (of S : DisCob R ω) ⟶ of T) = 0 :=
  HasNullBubble.ofSurface_eq_zero hS hT hY

end ClarkMorrisonWalker

/-
Surfaces that close one circle of an end by a disc.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EndColours

/-!
# Surfaces that close one circle

A surface closes a circle of one of its ends if it is a disc there and leads every other circle of
this end to the other end.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DisCob PairCancel CircleSplit

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

/-- The surface closes the circle `c₀` of its lower end by a disc, and leads the other circles of
this end to the upper end. -/
structure ClosesBelow (P : DisorientedSurface S U) (c₀ : S.EndCycle) : Prop where
  /-- There is a disc at the circle. -/
  disc : P.HasDiscAt (inl c₀)
  /-- There are no dots. -/
  dots : ∀ r, P.dots r = 0
  /-- The Euler characteristic is that of a disc. -/
  euler : P.eulerChar = 1
  /-- Every component meets the lower end. -/
  lower : Function.Surjective P.lowerComp
  /-- The other circles lead to the upper end. -/
  others : ∀ c, c ≠ c₀ → P.lowerComp c ∈ Set.range P.upperComp
  /-- It takes all colours at the lower end. -/
  colours {a : S.Circle ⊕ S.Mark × Bool → Bool} :
    (DisorientationNumber.IsColouring fun q => a (inr q)) → ∃ b, P.IsColouredBy a b

/-- The surface closes the circle `c₀` of its upper end by a disc, and leads the other circles of
this end to the lower end. -/
structure ClosesAbove (Q : DisorientedSurface U S) (c₀ : S.EndCycle) : Prop where
  /-- There is a disc at the circle. -/
  disc : Q.HasDiscAt (inr c₀)
  /-- There are no dots. -/
  dots : ∀ r, Q.dots r = 0
  /-- The Euler characteristic is that of a disc. -/
  euler : Q.eulerChar = 1
  /-- Every component meets the upper end. -/
  upper : Function.Surjective Q.upperComp
  /-- The other circles lead to the lower end. -/
  others : ∀ c, c ≠ c₀ → Q.upperComp c ∈ Set.range Q.lowerComp
  /-- It takes all colours at the upper end. -/
  colours {a : S.Circle ⊕ S.Mark × Bool → Bool} :
    (DisorientationNumber.IsColouring fun q => a (inr q)) → ∃ b, Q.IsColouredBy b a

section region

variable {Y : DisorientedSurface S T} [IsEmpty Y.Seam]

theorem compOf_injective : Function.Injective Y.compOf := fun _ _ e =>
  congrArg (Quot.lift id fun a b (h : Y.Adjacent a b) => isEmptyElim h.choose) e

/-- Without seams the components are the regions. -/
theorem componentEuler_compOf (r : Y.Region) :
    Y.componentEuler (Y.compOf r) = Y.euler r ∧ Y.dotsOn (Y.compOf r) = Y.dots r := by
  have h : ∀ r', Y.compOf r' = Y.compOf r ↔ r' = r := fun r' => compOf_injective.eq_iff
  have : IsEmpty S.Sink := ⟨fun t => isEmptyElim (Y.seamOf (inl (inr t)))⟩
  have : IsEmpty T.Source := ⟨fun s => isEmptyElim (Y.seamOf (inr (inl s)))⟩
  rw [componentEuler_eq, fiberSum_eq_single h, fiberSum_eq_zero isEmptyElim,
    fiberSum_eq_zero isEmptyElim, sub_zero, sub_zero]
  exact ⟨rfl, fiberSum_eq_single h⟩

/-- A region that is a disc on a circle without marks. -/
theorem hasDiscAt_inl {c₀ : S.Circle}
    (h : ∀ p, Y.regionOf p = Y.regionOf (inl c₀) → p = inl c₀)
    (he : Y.euler (Y.regionOf (inl c₀)) = 1) (hd : Y.dots (Y.regionOf (inl c₀)) = 0) :
    Y.HasDiscAt (inl (Quot.mk _ (inl c₀))) where
  euler := (componentEuler_compOf _).1.trans he
  dots := (componentEuler_compOf _).2.trans hd
  alone := by
    rintro (⟨⟨c | m⟩⟩ | ⟨⟨c | m⟩⟩) e
    · exact congrArg (fun c => inl (Quot.mk _ (inl c))) (inl_injective (h _ (compOf_injective e)))
    · exact isEmptyElim (Y.seamOf (inl m))
    · exact absurd (h _ (compOf_injective e)) inr_ne_inl
    · exact isEmptyElim (Y.seamOf (inr m))

/-- A region that is a disc on a circle without marks. -/
theorem hasDiscAt_inr {c₀ : T.Circle}
    (h : ∀ p, Y.regionOf p = Y.regionOf (inr (inl c₀)) → p = inr (inl c₀))
    (he : Y.euler (Y.regionOf (inr (inl c₀))) = 1) (hd : Y.dots (Y.regionOf (inr (inl c₀))) = 0) :
    Y.HasDiscAt (inr (Quot.mk _ (inl c₀))) where
  euler := (componentEuler_compOf _).1.trans he
  dots := (componentEuler_compOf _).2.trans hd
  alone := by
    rintro (⟨⟨c | m⟩⟩ | ⟨⟨c | m⟩⟩) e
    · exact absurd (h _ (compOf_injective e)) inl_ne_inr
    · exact isEmptyElim (Y.seamOf (inl m))
    · exact congrArg (fun c => inr (Quot.mk _ (inl c)))
        (inl_injective (inr_injective (h _ (compOf_injective e))))
    · exact isEmptyElim (Y.seamOf (inr m))

end region

end DisorientedSurface

section cylinders

variable {f : DisorientedSurface S T}

/-- A surface without dots has none on its components. -/
theorem DisorientedSurface.dotsOn_eq_zero {Y : DisorientedSurface S T} (h : ∀ r, Y.dots r = 0)
    (k : Y.Component) : Y.dotsOn k = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun r => by simp [h r]

/-- Cylinders have an annulus at each circle. -/
theorem DisorientedSurface.IsCylinders.hasAnnulusAt (hf : f.IsCylinders) (c : S.EndCycle) :
    f.HasAnnulusAt c (hf.cycleEquiv hf.euler c) where
  joined := hf.upperComp_cycleEquiv hf.euler c
  euler := hf.componentEuler_eq_zero _
  dots := dotsOn_eq_zero hf.dots _
  lower _ he := (hf.bijective hf.euler).1.1 he
  upper _ he := (hf.bijective hf.euler).2.1 (he.trans (hf.upperComp_cycleEquiv hf.euler c).symm)

variable (hS : HasPotential S) (hT : HasPotential T)
include hS hT

/-- Cylinders under a surface that closes a circle. -/
theorem DisorientedSurface.ClosesBelow.comp_left (hf : f.IsCylinders) {P : DisorientedSurface T U}
    {c₀ : S.EndCycle} (h : P.ClosesBelow (hf.cycleEquiv hf.euler c₀)) :
    (f.comp P).ClosesBelow c₀ where
  disc := (hf.hasAnnulusAt c₀).comp_disc h.disc
  dots := dots_comp hf.dots h.dots
  euler := by rw [eulerChar_comp, hf.euler, h.euler, zero_add]
  lower k := by
    obtain ⟨c, hc⟩ := h.lower (hf.componentEquiv P hf.euler k)
    refine ⟨(hf.cycleEquiv hf.euler).symm c, (hf.componentEquiv P hf.euler).injective ?_⟩
    refine (hf.componentEquiv_endComp P hf.euler (inl _)).trans (Eq.trans ?_ hc)
    exact congrArg P.lowerComp (Equiv.apply_symm_apply _ _)
  others c hc := by
    obtain ⟨e, he⟩ := h.others (hf.cycleEquiv hf.euler c) fun e => hc (Equiv.injective _ e)
    exact ⟨e, (hf.endComp_comp_eq_iff P hf.euler (inr e) (inl c)).2 he⟩
  colours ha := by
    obtain ⟨b, hb⟩ := (hf.exists_isColouredBy hS hT).1 ha
    obtain ⟨c, hc⟩ := h.colours (isColouring_upper hb)
    exact ⟨c, hb.comp hc⟩

/-- Cylinders over a surface that closes a circle. -/
theorem DisorientedSurface.ClosesAbove.comp (hf : f.IsCylinders) {Q : DisorientedSurface U S}
    {c₀ : S.EndCycle} (h : Q.ClosesAbove c₀) :
    (Q.comp f).ClosesAbove (hf.cycleEquiv hf.euler c₀) where
  disc := h.disc.comp_annulus (hf.hasAnnulusAt c₀)
  dots := dots_comp h.dots hf.dots
  euler := by rw [eulerChar_comp, hf.euler, h.euler, add_zero]
  upper k := by
    obtain ⟨c, hc⟩ := h.upper (hf.componentEquivAbove Q hf.euler k)
    refine ⟨hf.cycleEquiv hf.euler c, (hf.componentEquivAbove Q hf.euler).injective ?_⟩
    refine (hf.componentEquivAbove_endComp Q hf.euler (inr _)).trans (Eq.trans ?_ hc)
    exact congrArg Q.upperComp (Equiv.symm_apply_apply _ _)
  others c hc := by
    obtain ⟨e, he⟩ := h.others ((hf.cycleEquiv hf.euler).symm c) fun e =>
      hc ((Equiv.symm_apply_eq _).1 e)
    exact ⟨e, (hf.endComp_comp_eq_iff_above Q hf.euler (inl e) (inr c)).2 he⟩
  colours ha := by
    obtain ⟨b, hb⟩ := (hf.exists_isColouredBy hS hT).2 ha
    obtain ⟨c, hc⟩ := h.colours (isColouring_lower hb)
    exact ⟨c, hc.comp hb⟩

/-- Cylinders over a surface that closes a circle of the lower end. -/
theorem DisorientedSurface.ClosesBelow.comp {P : DisorientedSurface U S} {c₀ : U.EndCycle}
    (h : P.ClosesBelow c₀) (hf : f.IsCylinders) : (P.comp f).ClosesBelow c₀ where
  disc := h.disc.comp_inl
  dots := dots_comp h.dots hf.dots
  euler := by rw [eulerChar_comp, hf.euler, h.euler, add_zero]
  lower k := by
    obtain ⟨c, hc⟩ := h.lower (hf.componentEquivAbove P hf.euler k)
    exact ⟨c, (hf.componentEquivAbove P hf.euler).injective
      ((hf.componentEquivAbove_endComp P hf.euler (inl _)).trans hc)⟩
  others c hc := by
    obtain ⟨e, he⟩ := h.others c hc
    exact ⟨hf.cycleEquiv hf.euler e, (lowerComp_comp_eq P f he.symm
      (hf.upperComp_cycleEquiv hf.euler e).symm).symm⟩
  colours ha := by
    obtain ⟨b, hb⟩ := h.colours ha
    obtain ⟨c, hc⟩ := (hf.exists_isColouredBy hS hT).1 (isColouring_upper hb)
    exact ⟨c, hb.comp hc⟩

/-- Cylinders under a surface that closes a circle of the upper end. -/
theorem DisorientedSurface.ClosesAbove.comp_left {Q : DisorientedSurface T U} {c₀ : U.EndCycle}
    (h : Q.ClosesAbove c₀) (hf : f.IsCylinders) : (f.comp Q).ClosesAbove c₀ where
  disc := h.disc.comp_inr
  dots := dots_comp hf.dots h.dots
  euler := by rw [eulerChar_comp, hf.euler, h.euler, zero_add]
  upper k := by
    obtain ⟨c, hc⟩ := h.upper (hf.componentEquiv Q hf.euler k)
    exact ⟨c, (hf.componentEquiv Q hf.euler).injective
      ((hf.componentEquiv_endComp Q hf.euler (inr _)).trans hc)⟩
  others c hc := by
    obtain ⟨e, he⟩ := h.others c hc
    exact ⟨(hf.cycleEquiv hf.euler).symm e, lowerComp_comp_eq f Q
      (hf.lowerComp_cycleEquiv_symm hf.euler e) he⟩
  colours ha := by
    obtain ⟨b, hb⟩ := h.colours ha
    obtain ⟨c, hc⟩ := (hf.exists_isColouredBy hS hT).2 (isColouring_lower hb)
    exact ⟨c, hc.comp hb⟩

omit hS hT

/-- A surface that splits a circle from another one, with this circle closed, consists of
cylinders. -/
theorem DisorientedSurface.ClosesBelow.isCylinders_comp {P : DisorientedSurface T U}
    {c₀ : T.EndCycle} (h : P.ClosesBelow c₀) (hf : f.Connects) (hd : ∀ r, f.dots r = 0)
    (hχ : f.eulerChar = -1) {c₁} (hne : c₁ ≠ c₀) (h₁ : f.upperComp c₀ = f.upperComp c₁) :
    (f.comp P).IsCylinders where
  toConnects := connects_comp_of hf.upper h.lower (fun c => ⟨c, .inl rfl, hf.lower _⟩) fun c => by
    by_cases hc : c = c₀
    · exact ⟨c₁, .inl (hc ▸ h₁), h.others c₁ hne⟩
    · exact ⟨c, .inl rfl, h.others c hc⟩
  dots := dots_comp hd h.dots
  euler := by rw [eulerChar_comp, hχ, h.euler]; rfl

/-- A surface that merges a circle with another one, with this circle closed, consists of
cylinders. -/
theorem DisorientedSurface.ClosesAbove.isCylinders_comp {Q : DisorientedSurface U S}
    {c₀ : S.EndCycle} (h : Q.ClosesAbove c₀) (hf : f.Connects) (hd : ∀ r, f.dots r = 0)
    (hχ : f.eulerChar = -1) {c₁} (hne : c₁ ≠ c₀) (h₁ : f.lowerComp c₀ = f.lowerComp c₁) :
    (Q.comp f).IsCylinders where
  toConnects := connects_comp_of h.upper hf.lower (fun c => by
    by_cases hc : c = c₀
    · exact ⟨c₁, .inr (hc ▸ h₁), h.others c₁ hne⟩
    · exact ⟨c, .inl rfl, h.others c hc⟩) fun c => ⟨c, .inl rfl, hf.upper _⟩
  dots := dots_comp h.dots hd
  euler := by rw [eulerChar_comp, hχ, h.euler]; rfl

end cylinders

namespace CircleSplit

variable [IsEmpty S.Source] [IsEmpty S.Sink] (c₀ : S.Circle)

instance (e : ℕ) : IsEmpty (cap c₀ e).Seam :=
  ⟨fun z => by
    rcases z with z | z
    exacts [z.elim PEmpty.elim PEmpty.elim, z.elim]⟩

instance (e : ℕ) : IsEmpty (cup c₀ e).Seam := ⟨fun z => Sum.elim PEmpty.elim PEmpty.elim z⟩

/-- The disc over a circle has no dots and Euler characteristic one. -/
theorem disc_cup : (cup c₀ 0).euler ((cup c₀ 0).regionOf (inr (inl c₀))) = 1 ∧
    (cup c₀ 0).dots ((cup c₀ 0).regionOf (inr (inl c₀))) = 0 := by
  have h₀ : (cup c₀ 0).regionOf (inr (inl c₀)) = none :=
    congrArg (fun x => (DeloopBeside.cupBeside _ 0).regionOf (inr (inl x))) (restIso_symm_self c₀)
  rw [h₀]
  exact ⟨congrArg (fun n : ℕ => (2 : ℤ) - n)
    ((Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans Nat.card_unique), rfl⟩

/-- The discs under and over a circle take all colours at the circles. -/
theorem exists_isColouredBy_disc (a : S.Circle ⊕ S.Mark × Bool → Bool) :
    (∃ b, (cap c₀ 0).IsColouredBy a b) ∧ ∃ b, (cup c₀ 0).IsColouredBy b a := by
  have : IsEmpty (Rest c₀).Mark := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  let col : (cap c₀ 0).Colouring := ⟨Sum.elim (Sum.elim (fun c => a (inl c.1)) fun x => x.1.elim)
    fun _ => a (inl c₀), isEmptyElim⟩
  let col' : (cup c₀ 0).Colouring := ⟨fun r => r.elim (a (inl c₀)) (Sum.elim (fun c => a (inl c.1))
    fun x => x.1.elim), isEmptyElim⟩
  refine ⟨⟨Sum.elim (fun c => col.1 ((cap c₀ 0).regionOf (inr (inl c)))) fun q => isEmptyElim q.1,
    col, ⟨fun c => ?_, isEmptyElim⟩, fun _ => rfl, fun m => isEmptyElim m⟩,
    Sum.elim (fun c => col'.1 ((cup c₀ 0).regionOf (inl c))) fun q => isEmptyElim q.1,
    col', ⟨fun _ => rfl, fun m => isEmptyElim m⟩, fun c => ?_, isEmptyElim⟩
  · by_cases hc : c = c₀
    · subst hc
      exact congrArg (fun x => col.1 ((DeloopBeside.capBeside _ 0).regionOf (inl x)))
        (restIso_symm_self c)
    · exact congrArg (fun x => col.1 ((DeloopBeside.capBeside _ 0).regionOf (inl x)))
        (restIso_symm_of_ne hc)
  · by_cases hc : c = c₀
    · subst hc
      exact congrArg (fun x => col'.1 ((DeloopBeside.cupBeside _ 0).regionOf (inr (inl x))))
        (restIso_symm_self c)
    · exact congrArg (fun x => col'.1 ((DeloopBeside.cupBeside _ 0).regionOf (inr (inl x))))
        (restIso_symm_of_ne hc)

/-- The disc under a circle closes it. -/
theorem closesBelow_cap : (cap c₀ 0).ClosesBelow (circleCycle S c₀) where
  disc := by
    have h₀ : (cap c₀ 0).regionOf (inl c₀) = inr () :=
      congrArg (fun x => (DeloopBeside.capBeside _ 0).regionOf (inl x)) (restIso_symm_self c₀)
    exact hasDiscAt_inl (regionOf_cap 0) (by rw [h₀]; rfl) (by rw [h₀]; rfl)
  dots := by rintro (r | r) <;> rfl
  euler := eulerChar_cap
  lower := surjective_cap c₀ 0
  others c hc := by
    obtain ⟨c, rfl⟩ := (circleCycle S).surjective c
    exact cap_lowerComp 0 fun e => hc (congrArg _ e)
  colours _ := (exists_isColouredBy_disc c₀ _).1

/-- The disc over a circle closes it. -/
theorem closesAbove_cup : (cup c₀ 0).ClosesAbove (circleCycle S c₀) where
  disc := hasDiscAt_inr (regionOf_cup 0) (disc_cup c₀).1 (disc_cup c₀).2
  dots := by rintro (_ | r) <;> rfl
  euler := eulerChar_cup
  upper := surjective_cup c₀ 0
  others c hc := by
    obtain ⟨c, rfl⟩ := (circleCycle S).surjective c
    exact cup_upperComp 0 fun e => hc (congrArg _ e)
  colours _ := (exists_isColouredBy_disc c₀ _).2

/-- **The two ways to close a circle of a smoothing with a potential**: `P` and `Q` are discs there
and cylinders elsewhere, and the identity is split by them. -/
theorem exists_closing {S : DisorientedSmoothing} (hS : HasPotential S) (c₀ : S.EndCycle)
    (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ (U : DisorientedSmoothing) (P : DisorientedSurface S U) (Q : DisorientedSurface U S)
      (p₁ : (of S : DisCob R ω) ⟶ of U) (q₁ : of U ⟶ of S), HasPotential U ∧ P.ClosesBelow c₀ ∧
        Q.ClosesAbove c₀ ∧ ofSurface P ≫ q₁ + p₁ ≫ ofSurface Q = 𝟙 _ := by
  obtain ⟨U, hU, hU', E, E', hE, hE', hk, u, hu, hu'⟩ := exists_unmark hS ω
  let e := hE.cycleEquiv hE.euler
  let e' := hE'.cycleEquiv hE'.euler
  have he : ∀ c, e' c = e.symm c := fun c => by
    refine (hE.bijective hE.euler).1.1 ?_
    rw [(hk (e' c) c).1 (hE'.upperComp_cycleEquiv hE'.euler c),
      hE.lowerComp_cycleEquiv_symm]
  let γ : U.Circle := (circleCycle U).symm (e c₀)
  have hγ : circleCycle U γ = e c₀ := (circleCycle U).apply_symm_apply _
  have : IsEmpty (Rest γ).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (Rest γ).Sink := inferInstanceAs (IsEmpty PEmpty)
  have hP := closesBelow_cap γ
  have pot := hasPotential_of_isEmpty U
  have hQ := (closesAbove_cup γ).comp pot hS hE'
  rw [hγ] at hP
  rw [hγ, show hE'.cycleEquiv hE'.euler (e c₀) = c₀ from
    (he _).trans (e.symm_apply_apply c₀)] at hQ
  refine ⟨Rest γ, E.comp (cap γ 0), (cup γ 0).comp E',
    ((u⁻¹ : Rˣ) : R) • ofSurface E ≫ ofSurface (cap γ 1),
    ((u⁻¹ : Rˣ) : R) • ofSurface (cup γ 1) ≫ ofSurface E', hasPotential_of_isEmpty _,
    hP.comp_left hS pot hE, hQ, ?_⟩
  have h₁ : (ofSurface E ≫ ofSurface (cap γ 0)) ≫ ofSurface (cup γ 1) ≫ ofSurface E' +
      (ofSurface E ≫ ofSurface (cap γ 1)) ≫ ofSurface (cup γ 0) ≫ ofSurface E' =
        (ofSurface E : (of S : DisCob R ω) ⟶ of U) ≫ ofSurface E' := by
    have h := congrArg (fun f => (ofSurface E : (of S : DisCob R ω) ⟶ of U) ≫ f ≫ ofSurface E')
      (id_eq (R := R) (ω := ω) γ)
    simpa only [Category.id_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      using h.symm
  rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), Linear.comp_smul, Linear.smul_comp,
    ← smul_add, h₁, hu, smul_smul, Units.inv_mul, one_smul]

end CircleSplit

end ClarkMorrisonWalker

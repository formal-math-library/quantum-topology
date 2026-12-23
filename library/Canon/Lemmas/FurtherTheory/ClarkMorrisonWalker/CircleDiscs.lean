/-
The discs at a circle of a smoothing with marks.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleSplitting
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Unmarking

/-!
# The discs at a circle

A smoothing with a potential is, up to isomorphism, circles without marks.  So each of its circles,
with marks or without, can be capped off by a disc without a dot or with one, and the identity is
the sum of the two ways to put one dot on the discs under and over the circle.

## Main results

* `ClarkMorrisonWalker.CircleSplit.comp_cap_eq_zero_of_isSpherical`,
  `ClarkMorrisonWalker.CircleSplit.cup_comp_eq_zero_of_isSpherical`: discs with seams make spheres.
* `ClarkMorrisonWalker.CircleSplit.exists_discs`: the discs at a circle.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DisCob PairCancel

namespace CircleSplit

open DottedDiscs

variable {S A : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty A.Source]
  [IsEmpty A.Sink] {c₀ : S.Circle} {R : Type} [CommRing R] {ω : Rˣ}

/-- The disc over a circle has no dots and Euler characteristic one. -/
theorem disc_cup : (cup c₀ 0).euler ((cup c₀ 0).regionOf (inr (inl c₀))) = 1 ∧
    (cup c₀ 0).dots ((cup c₀ 0).regionOf (inr (inl c₀))) = 0 := by
  have h₀ : (cup c₀ 0).regionOf (inr (inl c₀)) = none :=
    congrArg (fun x => (DeloopBeside.cupBeside _ 0).regionOf (inr (inl x))) (restIso_symm_self c₀)
  rw [h₀]
  exact ⟨congrArg (fun n : ℕ => (2 : ℤ) - n)
    ((Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans Nat.card_unique), rfl⟩

omit [IsEmpty S.Source] [IsEmpty S.Sink] in
/-- The disc at a circle has no dot if the choice is false there. -/
theorem dotsOf_eq_zero {f : S.Circle → Bool} (h : f c₀ = false) : dotsOf f c₀ = 0 :=
  if_neg (by simp [h])

/-- A surface closed by discs vanishes if one of its circles is alone on its component and has a
disc without dots. -/
theorem ofSurface_closeUp_eq_zero {x : DisorientedSurface A S} (hx : x.IsSpherical)
    {d : A.Circle → ℕ} {e : S.Circle → ℕ} (a₀ : A.Circle ⊕ S.Circle) (h₀ : Sum.elim d e a₀ = 0)
    (h : ∀ c, x.endComp c = x.endComp (Sum.map (circleCycle A) (circleCycle S) a₀) →
      c = Sum.map (circleCycle A) (circleCycle S) a₀) :
    (ofSurface (cups d) : (of _ : DisCob R ω) ⟶ of A) ≫ ofSurface x ≫ ofSurface (caps e) = 0 := by
  rw [← Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  refine ofSurface_eq_zero_of_component _ ((x.closeUpComponent d e).symm
    (x.endComp (Sum.map (circleCycle A) (circleCycle S) a₀))) ?_
  rw [hx.euler_closeUp, dotsOn_closeUp _ _ hx.dots, Equiv.apply_symm_apply]
  have : x.closeUpDots d e (x.endComp (Sum.map (circleCycle A) (circleCycle S) a₀)) = 0 := by
    refine (fiberSum_eq_single fun a => ⟨fun e => ?_, fun e => congrArg _ (congrArg _ e)⟩).trans h₀
    exact (Sum.map_injective.2 ⟨(circleCycle A).injective, (circleCycle S).injective⟩) (h _ e)
  rw [this]
  simp

/-- A disc with seams over a circle makes a sphere with the disc under it. -/
theorem comp_cap_eq_zero_of_isSpherical {x : DisorientedSurface A S} (hx : x.IsSpherical)
    (h : ∀ c, x.endComp c = x.upperComp (circleCycle S c₀) → c = inr (circleCycle S c₀)) :
    (ofSurface x : (of A : DisCob R ω) ⟶ of S) ≫ ofSurface (cap c₀ 0) = 0 := by
  classical
  let _ : Fintype S.Circle := Fintype.ofFinite _
  have : IsEmpty (Rest c₀).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (Rest c₀).Sink := inferInstanceAs (IsEmpty PEmpty)
  refine hom_ext_circles fun d e => ?_
  have key : ∀ b : S.Circle → Bool, (ofSurface (cups d) ≫ ofSurface x ≫
      ofSurface (caps (dotsOf fun c => !b c))) ≫ ofSurface (cups (dotsOf b)) ≫
        ofSurface (cap c₀ 0) = (0 : (of _ : DisCob R ω) ⟶ _) := fun b => by
    cases hb : b c₀
    · rw [comp_cap_eq_zero (cups (dotsOf b)) (fun p hp => ?_) rfl, Limits.comp_zero]
      · exact dotsOf_eq_zero hb
      · rcases p with p | p | ⟨z, -⟩
        exacts [p.elim, congrArg (fun c => inr (inl c)) hp, z.elim]
    · rw [ofSurface_closeUp_eq_zero (d := d) (e := dotsOf fun c => !b c) hx (inr c₀)
        (dotsOf_eq_zero (f := fun c => !b c) (by simp [hb])) h, Limits.zero_comp]
  rw [Limits.zero_comp, Limits.comp_zero, ← Category.comp_id (ofSurface x), id_eq_sum_caps_cups]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := congrArg (· ≫ ofSurface (caps e)) (key b)
  simpa only [Category.assoc, Limits.zero_comp] using this

/-- A disc with seams under a circle makes a sphere with the disc over it. -/
theorem cup_comp_eq_zero_of_isSpherical {y : DisorientedSurface S A} (hy : y.IsSpherical)
    (h : ∀ c, y.endComp c = y.lowerComp (circleCycle S c₀) → c = inl (circleCycle S c₀)) :
    (ofSurface (cup c₀ 0) : (of _ : DisCob R ω) ⟶ of S) ≫ ofSurface y = 0 := by
  classical
  let _ : Fintype S.Circle := Fintype.ofFinite _
  have : IsEmpty (Rest c₀).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (Rest c₀).Sink := inferInstanceAs (IsEmpty PEmpty)
  refine hom_ext_circles fun d e => ?_
  have key : ∀ b : S.Circle → Bool, (ofSurface (cup c₀ 0) ≫
      ofSurface (caps (dotsOf fun c => !b c))) ≫ ofSurface (cups (dotsOf b)) ≫
        ofSurface y ≫ ofSurface (caps e) = (0 : (of _ : DisCob R ω) ⟶ _) := fun b => by
    cases hb : b c₀
    · rw [ofSurface_closeUp_eq_zero (d := dotsOf b) (e := e) hy (inl c₀) (dotsOf_eq_zero hb) h,
        Limits.comp_zero]
    · have h' : (ofSurface (cup c₀ 0) : (of _ : DisCob R ω) ⟶ of S) ≫
          ofSurface (caps (dotsOf fun c => !b c)) = 0 := by
        refine comp_eq_zero_of_discs (regionOf_cup 0) (fun p hp => ?_) disc_cup.1 rfl disc_cup.2
          (dotsOf_eq_zero (c₀ := c₀) (f := fun c => !b c) (by simp [hb]))
        rcases p with p | p | ⟨z, -⟩
        exacts [congrArg inl hp, p.elim, z.elim]
      rw [h', Limits.zero_comp]
  rw [Limits.zero_comp, Limits.comp_zero, ← Category.id_comp (ofSurface y), id_eq_sum_caps_cups]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := congrArg (ofSurface (cups d) ≫ ·) (key b)
  simpa only [Category.assoc, Limits.comp_zero] using this

/-- **The discs at a circle of a smoothing with a potential**: `p` and `q` are the discs without
dots under and over the circle, `p₁` and `q₁` those with one.  Where a surface splits the circle
from another one, the disc `p` leaves an isomorphism, and where a surface has a disc over the
circle, `p` makes a sphere. -/
theorem exists_discs {S : DisorientedSmoothing} (hS : HasPotential S) (c₀ : S.EndCycle) (ω : Rˣ) :
    ∃ (Z : DisCob R ω) (p p₁ : of S ⟶ Z) (q q₁ : Z ⟶ of S), q ≫ p = 0 ∧ p ≫ q₁ + p₁ ≫ q = 𝟙 _ ∧
      (∀ {A : DisorientedSmoothing}, HasPotential A → ∀ {s : DisorientedSurface A S}, s.Connects →
        (∀ r, s.dots r = 0) → s.eulerChar = -1 → ∀ c₁, c₁ ≠ c₀ → s.upperComp c₀ = s.upperComp c₁ →
          IsIso (ofSurface s ≫ p)) ∧
      (∀ {B : DisorientedSmoothing}, HasPotential B → ∀ {t : DisorientedSurface S B}, t.Connects →
        (∀ r, t.dots r = 0) → t.eulerChar = -1 → ∀ c₁, c₁ ≠ c₀ → t.lowerComp c₀ = t.lowerComp c₁ →
          IsIso (q ≫ ofSurface t)) ∧
      (∀ {A : DisorientedSmoothing}, HasPotential A → ∀ {x : DisorientedSurface A S},
        x.IsSpherical → (∀ c, x.endComp c = x.upperComp c₀ → c = inr c₀) →
          ofSurface x ≫ p = 0) ∧
      ∀ {B : DisorientedSmoothing}, HasPotential B → ∀ {y : DisorientedSurface S B},
        y.IsSpherical → (∀ c, y.endComp c = y.lowerComp c₀ → c = inl c₀) →
          q ≫ ofSurface y = 0 := by
  obtain ⟨U, hU, hU', E, E', hE, hE', hk, u, hu, hu'⟩ := exists_unmark hS ω
  let e := hE.cycleEquiv hE.euler
  let e' := hE'.cycleEquiv hE'.euler
  have he : ∀ c, e' c = e.symm c := fun c => by
    refine (hE.bijective hE.euler).1.1 ?_
    rw [(hk (e' c) c).1 (hE'.upperComp_cycleEquiv hE'.euler c),
      hE.lowerComp_cycleEquiv_symm]
  let γ : S.EndCycle ≃ U.Circle := e.trans (circleCycle U).symm
  have hγ : ∀ c, Quot.mk _ (inl (γ c)) = e c := fun c => (circleCycle U).apply_symm_apply _
  have : IsEmpty (Rest (γ c₀)).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (Rest (γ c₀)).Sink := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨of (Rest (γ c₀)), ofSurface E ≫ ofSurface (cap (γ c₀) 0),
    ((u⁻¹ : Rˣ) : R) • ofSurface E ≫ ofSurface (cap (γ c₀) 1),
    ofSurface (cup (γ c₀) 0) ≫ ofSurface E',
    ((u⁻¹ : Rˣ) : R) • ofSurface (cup (γ c₀) 1) ≫ ofSurface E', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (ofSurface E'), hu', Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, cup_cap, smul_zero]
  · have h₁ : (ofSurface E ≫ ofSurface (cap (γ c₀) 0)) ≫ ofSurface (cup (γ c₀) 1) ≫ ofSurface E' +
        (ofSurface E ≫ ofSurface (cap (γ c₀) 1)) ≫ ofSurface (cup (γ c₀) 0) ≫ ofSurface E' =
          (ofSurface E : (of S : DisCob R ω) ⟶ of U) ≫ ofSurface E' := by
      have h := congrArg (fun f => (ofSurface E : (of S : DisCob R ω) ⟶ of U) ≫ f ≫ ofSurface E')
        (id_eq (R := R) (ω := ω) (γ c₀))
      simpa only [Category.id_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        using h.symm
    rw [Linear.comp_smul, Linear.smul_comp, ← smul_add, h₁, hu, smul_smul, Units.inv_mul, one_smul]
  · intro A hA s hs hd hχ c₁ hc h
    have := (isCylinders_comp_cap (c₀ := γ c₀) (c₁ := γ c₁) (hs.comp hE.toConnects)
      (dots_comp hd hE.dots) (by rw [eulerChar_comp, hχ, hE.euler, add_zero]) (γ.injective.ne hc)
      (by
        rw [hγ, hγ]
        refine (hE.endComp_comp_eq_iff_above s hE.euler (inr _) (inr _)).2 ?_
        simpa [endComp, e] using h)).isIso (R := R) (ω := ω) hA (hasPotential_of_isEmpty _)
    rwa [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), Category.assoc] at this
  · intro B hB t ht hd hχ c₁ hc h
    have := (isCylinders_cup_comp (c₀ := γ c₀) (c₁ := γ c₁) (hE'.toConnects.comp ht)
      (dots_comp hE'.dots hd) (by rw [eulerChar_comp, hχ, hE'.euler, zero_add]) (γ.injective.ne hc)
      (by
        rw [hγ, hγ]
        refine (hE'.endComp_comp_eq_iff t hE'.euler (inl _) (inl _)).2 ?_
        simpa [endComp, he, e'] using h)).isIso (R := R) (ω := ω) (hasPotential_of_isEmpty _) hB
    rwa [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), ← Category.assoc] at this
  · intro A hA x hx h
    obtain ⟨V, hV, hV', -, F, -, hF, -⟩ := exists_unmark hA ω
    have : IsIso (ofSurface F : (of V : DisCob R ω) ⟶ of A) :=
      hF.isIso (hasPotential_of_isEmpty _) hA
    have key := comp_cap_eq_zero_of_isSpherical (c₀ := γ c₀) (R := R) (ω := ω)
      ((hx.comp_left hF.toConnects hF.euler hF.dots).comp hE.toConnects hE.euler hE.dots)
      fun c hc => by
        have h₁ := h _ ((hF.endComp_comp_eq_iff x hF.euler _ (inr c₀)).1
          (((hE.endComp_comp_eq_iff_above _ hE.euler c (inr _)).1 hc).trans
            (congrArg (fun c => (F.comp x).endComp (inr c))
              ((congrArg e.symm (hγ c₀)).trans (e.symm_apply_apply c₀)))))
        rcases c with c | c
        · exact absurd h₁ inl_ne_inr
        · exact congrArg inr ((e.symm_apply_eq.1 (inr_injective h₁)).trans (hγ c₀).symm)
    rw [← cancel_epi (ofSurface F), Limits.comp_zero, ← key,
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
    simp only [Category.assoc]
  · intro B hB y hy h
    obtain ⟨V, hV, hV', F, -, hF, -⟩ := exists_unmark hB ω
    have : IsIso (ofSurface F : (of B : DisCob R ω) ⟶ of V) :=
      hF.isIso hB (hasPotential_of_isEmpty _)
    have key := cup_comp_eq_zero_of_isSpherical (c₀ := γ c₀) (R := R) (ω := ω)
      ((hy.comp hF.toConnects hF.euler hF.dots).comp_left hE'.toConnects hE'.euler hE'.dots)
      fun c hc => by
        have h₁ := h _ ((hF.endComp_comp_eq_iff_above y hF.euler _ (inl c₀)).1
          (((hE'.endComp_comp_eq_iff _ hE'.euler c (inl _)).1 hc).trans
            (congrArg (fun c => (y.comp F).endComp (inl c))
              ((he _).trans ((congrArg e.symm (hγ c₀)).trans (e.symm_apply_apply c₀))))))
        rcases c with c | c
        · exact congrArg inl ((e.symm_apply_eq.1 ((he c).symm.trans (inl_injective h₁))).trans
            (hγ c₀).symm)
        · exact absurd h₁ inr_ne_inl
    rw [← cancel_mono (ofSurface F), Limits.zero_comp, ← key,
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
    simp only [Category.assoc]

end CircleSplit

end ClarkMorrisonWalker

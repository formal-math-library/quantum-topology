import Canon.Lemmas.FurtherNotions.CouponTurn.Coupons

/-!
# A ribbon diagram with other parameters on its coupons

Two ribbon diagrams with the same ribbons and the same coupons, as subsets of space with their
structure, have the same coloured graph up to numbering, and one is the other with new parameters on
its coupons.

## Main definitions

* `FurtherNotions.CouponTurn.IsTurn`: changes of parameters of the coupons of a diagram.
* `FurtherNotions.CouponTurn.turn`: the diagram with the new parameters.

## Main results

* `FurtherNotions.CouponTurn.exists_turn`: two diagrams whose figures differ by the parameters of their
  coupons only.
* `FurtherNotions.CouponTurn.eq_of_isotopicB`: what depends on the coloured graph of a diagram and is kept
  by maps of space is invariant under isotopy.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Changes of parameters, one for each coupon of a diagram, after which the coupons still climb. -/
structure IsTurn (D : Diagram A B) (ρ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ) : Prop where
  isSquareMap (c : Fin D.graph.coupons) : IsSquareMap (ρ c)
  upward (c : Fin D.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun p => D.plaque c (ρ c p)) q (0, 1)).2.2

variable (D : Diagram A B) {ρ ρ' : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ}

/-- A ribbon diagram with new parameters on its coupons. -/
def turn (H : IsTurn D ρ) : Diagram A B where
  __ := D
  plaque c q := D.plaque c (ρ c q)
  plaque_upward := H.upward
  plaque_contDiff c := (D.plaque_contDiff c).comp (H.isSquareMap c).smooth
  plaque_immersion c q hq := by
    have hd := (H.isSquareMap c).smooth.differentiable (by simp) q
    rw [fderiv_fun_comp q ((D.plaque_contDiff c).differentiable (by simp) _) hd]
    exact (D.plaque_immersion c _ ((H.isSquareMap c).bijOn.mapsTo hq)).comp
      ((injective_fderiv_pair_iff hd.fst hd.snd).2 ((H.isSquareMap c).jac_pos q hq).ne')
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨rfl, e⟩ := D.plaque_injective c c' _ _ ((H.isSquareMap c).bijOn.mapsTo hq)
      ((H.isSquareMap c').bijOn.mapsTo hq') h
    exact ⟨rfl, (H.isSquareMap c).bijOn.injOn hq hq' e⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, hl, hse, hp⟩ :=
      D.strand_plaque r c s _ hs ((H.isSquareMap c).bijOn.mapsTo hq) h
    have h1 := (H.isSquareMap c).snd_iff q hq
    exact ⟨e, top, hl, hse, by cases top; exacts [h1.1.1 hp, h1.2.1 hp]⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    exact (H.isSquareMap c).exists_positions (fun b _ _ =>
      (H.isSquareMap c).isLegAt (D.plaque_contDiff c) (γ := D.strand b.1) (ν := D.framing b.1)
        (e := b.2)) h1 h2 h3
  plaque_mem_openCube c q hq := D.plaque_mem_openCube c _ ((H.isSquareMap c).bijOn.mapsTo hq)

/-- The figure of a diagram depends on the parameters of its coupons on the unit square only. -/
theorem figure_turn_eq (H : IsTurn D ρ) (H' : IsTurn D ρ') (h : ∀ c, EqOn (ρ c) (ρ' c) unitSquare) :
    (turn D H).figure = (turn D H').figure :=
  Prod.ext rfl (congrArg range (funext fun c =>
    Prod.ext (funext fun q => congrArg (D.plaque c) (h c q.2)) rfl))

/-- Two squares are the same coupon when a change of parameters that keeps the bases turns one into
the other. -/
theorem isSameCoupon_iff {X : Type*} {w w' : unitSquare → X} :
    IsSameCoupon w w' ↔ ∃ ρ, KeepsBases ρ ∧ w ∘ ρ = w' := by
  refine exists_congr fun ρ => ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · refine ⟨⟨fun q top => ?_, fun q q' top hq hq' => h3 q q' (hq.trans hq'.symm) ?_⟩,
      (funext h1).symm⟩ <;> cases top
    exacts [(h2 q).1, (h2 q).2, .inl hq, .inr hq]
  · refine ⟨fun q => (congrFun h2 q).symm, fun q => ⟨h1.1 q false, h1.1 q true⟩,
      fun q q' hq hq' => ?_⟩
    rcases hq' with h | h
    exacts [h1.2 q q' false h (hq.symm.trans h), h1.2 q q' true h (hq.symm.trans h)]

/-- **Two ribbon diagrams with the same ribbons and the same coupons**, with the same colours, differ
by the parameters of their coupons and by the numbering and the parameters of their ribbons. -/
theorem exists_turn_of_isSameCoupon {D D' : Diagram A B} (h : D.figure.1 = D'.figure.1)
    (hc : ∀ w ∈ D.figure.2, ∃ w' ∈ D'.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (hc' : ∀ w' ∈ D'.figure.2, ∃ w ∈ D.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    ∃ ρ, ∃ H : IsTurn D ρ, (turn D H).figure = D'.figure := by
  have h1 : ∀ c, ∃ c', Arrow.mk (D.colouring.coupon c) = Arrow.mk (D'.colouring.coupon c') ∧
      IsSameCoupon (unitSquare.domRestrict (D.plaque c))
        (unitSquare.domRestrict (D'.plaque c')) := fun c => by
    obtain ⟨_, ⟨c', rfl⟩, h2⟩ := hc _ ⟨c, rfl⟩
    exact ⟨c', h2⟩
  choose f hf hfs using h1
  have hd : ∀ (E : Diagram A B) c, ∀ q ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (E.plaque c) q) := fun E c q hq => by
    rw [mfderiv_eq_fderiv]
    exact E.plaque_immersion c q hq
  choose ρ hρ hρD using fun c => exists_isSquareMap (D.plaque_contDiff c).contMDiff (hd D c)
    (D'.plaque_contDiff (f c)).contMDiff (hd D' (f c)) (hfs c)
  have H : IsTurn D ρ := ⟨hρ, fun c q hq => by
    have e : fderiv ℝ (D'.plaque (f c)) q = fderiv ℝ (fun p => D.plaque c (ρ c p)) q :=
      fderiv_eq_of_eqOn ((D'.plaque_contDiff (f c)).differentiable (by simp) q)
        (((D.plaque_contDiff c).comp (hρ c).smooth).differentiable (by simp) q) (hρD c) hq
    exact e ▸ D'.plaque_upward (f c) q hq⟩
  refine ⟨ρ, H, Prod.ext h ?_⟩
  have hfig : ∀ c, unitSquare.domRestrict ((turn D H).plaque c) =
      unitSquare.domRestrict (D'.plaque (f c)) := fun c => funext fun q => (hρD c q q.2).symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨f c, Prod.ext (hfig c).symm (hf c).symm⟩
  · rintro _ ⟨c', rfl⟩
    obtain ⟨_, ⟨c, rfl⟩, h2, h3⟩ := hc' _ ⟨c', rfl⟩
    have h4 : f c = c' := by
      obtain ⟨σ, hσ, -⟩ := (hfs c).symm.trans h3
      exact (D'.plaque_injective c' (f c) _ _ (Subtype.prop _) (Subtype.prop _)
        (hσ ⟨(0, 0), by simp [unitSquare]⟩)).1.symm
    exact ⟨c, Prod.ext (h4 ▸ hfig c) h2⟩

/-- **Two ribbon diagrams whose figures differ by the parameters of their coupons only**: the second
is the first with new parameters on its coupons, up to the numbering and the parameters of its
ribbons. -/
theorem exists_turn {D D' : Diagram A B}
    (h : forgetParameters D.figure = forgetParameters D'.figure) :
    ∃ ρ, ∃ H : IsTurn D ρ, (turn D H).figure = D'.figure := by
  obtain ⟨h1, h2, h3⟩ := forgetParameters_eq_iff.1 h
  refine exists_turn_of_isSameCoupon h1 (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨ρ, hρ, hw'⟩ := h2 w hw
    exact ⟨_, hw', rfl, isSameCoupon_iff.2 ⟨ρ, hρ, rfl⟩⟩
  · obtain ⟨ρ, hρ, hw'⟩ := h3 w hw
    exact ⟨_, hw', rfl, (isSameCoupon_iff.2 ⟨ρ, hρ, rfl⟩).symm⟩

/-- An isotopy carries the figure of a diagram onto the figure of a diagram, which is the end of the
isotopy after a change of the parameters of its coupons. -/
theorem exists_turn_of_isIsotopy {D D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : D.IsIsotopy H D') :
    ∃ E : Diagram A B, D.IsIsotopy H E ∧ E.figure = D.figure.map (H 1) ∧
      ∃ ρ, ∃ T : IsTurn E ρ, (turn E T).figure = D'.figure := by
  obtain ⟨E, hE, hEf, h⟩ := exists_image_of_isIsotopy h
  exact ⟨E, hE, hEf, exists_turn h⟩

/-- **What depends on the coloured graph of a diagram and is kept by maps of space is invariant under
isotopy.** -/
theorem eq_of_isotopicB {α : Sort*} {f : Diagram A B → α}
    (hf : ∀ {H} {D D' : Diagram A B}, D.IsIsotopy H D' → D'.figure = D.figure.map (H 1) → f D = f D')
    (hf' : ∀ (D : Diagram A B) {ρ} (T : IsTurn D ρ), f (turn D T) = f D)
    (hf'' : ∀ {E E' : Diagram A B}, E.IsDeformationStep E' → f E = f E') {D D' : Diagram A B}
    (h : D.IsotopicB D') : f D = f D' := by
  have key : ∀ {E E' : Diagram A B}, E'.figure = E.figure → f E = f E' := fun h =>
    hf (isIsotopy_id h) (h.trans (Figure.map_id _).symm)
  obtain ⟨H, h⟩ | ⟨E, E', hE, h, hE'⟩ := h
  · obtain ⟨E, hE, hEf, ρ, T, hT⟩ := exists_turn_of_isIsotopy h
    exact (hf hE hEf).trans ((hf' E T).symm.trans (key hT.symm))
  · exact (key hE).trans ((hf'' h).trans (key hE'.symm))

end FurtherNotions.CouponTurn

end

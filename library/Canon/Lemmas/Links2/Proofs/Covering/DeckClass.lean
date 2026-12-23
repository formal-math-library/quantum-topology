import Canon.Bridge.Proofs.Surface.FlatCover.Decks
import Canon.Lemmas.Covering.LoopLines
import Canon.Published2.Covering.DeckClass

/-!
# Deck transformations of a class of simple closed curves

Let a surface `S` be the quotient of a covering `p : X → S` by a group `G`. The proofs attach to an
isotopy class of essential simple closed curves the set of the elements of `G` that move a lift of
such a curve along itself by one period. Officially such a set of deck transformations belongs to a
free homotopy class of closed curves with a direction. The set of the proofs is the union of two
official ones, for the two directions of a curve of the isotopy class.

* `Published2.Links.Covering.deckEquiv`: the group `G` is the official group of deck
  transformations.
* `Published2.Links.Covering.deckSet_eq`: the comparison of the sets.
-/

open Set Function

namespace Published2.Links.Covering

variable {G X S : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  {p : X → S}

/-- A group `G` whose quotient map is the covering `p` acts by deck transformations. -/
def deckHom (hp : IsQuotientCoveringMap p G) : G →* deckTransformations p :=
  have := hp.toContinuousConstSMul
  { toFun := fun γ => ⟨Homeomorph.smul γ, funext fun _ => hp.map_smul γ⟩
    map_one' := Subtype.ext (Homeomorph.ext fun x => one_smul G x)
    map_mul' := fun γ γ' => Subtype.ext (Homeomorph.ext fun x => mul_smul γ γ' x) }

/-- If a covering `p` with connected total space is the quotient by a group `G`, then `G` is the
official group of deck transformations of `p`. -/
noncomputable def deckEquiv [ConnectedSpace X] (hp : IsQuotientCoveringMap p G) :
    G ≃* deckTransformations p :=
  MulEquiv.ofBijective (deckHom hp) ⟨fun γ γ' h => by
    obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ x
      (DFunLike.congr_fun (congrArg Subtype.val h : (deckHom hp γ : X ≃ₜ X) = deckHom hp γ') x),
    fun D => by
      obtain ⟨γ, h⟩ := hp.exists_smul_eq_of_comp_eq (f₁ := (D : X ≃ₜ X)) (f₂ := id)
        (D : X ≃ₜ X).continuous continuous_id fun x => congrFun D.2 x
      exact ⟨γ, Subtype.ext (Homeomorph.ext fun x => (h x).symm)⟩⟩

/-- A group element acts on the total space as the deck transformation that belongs to it. -/
theorem deckEquiv_apply [ConnectedSpace X] (hp : IsQuotientCoveringMap p G) (γ : G) (x : X) :
    (deckEquiv hp γ : X ≃ₜ X) x = γ • x :=
  rfl

/-- A line over a simple closed curve is a lift in the sense of the proofs. -/
theorem isDeckLift_of_line {c : C(Circle, S)} (hc : Injective c) {L : ℝ → X} {γ : G}
    (hL : Continuous L) (hγ : ∀ t, L (t + 1) = γ • L t)
    (hp : ∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t))) :
    Surface.IsDeckLift G p (range c) L γ where
  continuous := hL
  map_add_one := hγ
  range_eq := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (hp t).symm⟩)
      (range_subset_iff.2 fun w => ?_)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    refine ⟨s / (2 * Real.pi), ?_⟩
    rw [comp_apply, hp, mul_div_cancel₀ _ (by positivity)]
  eq_imp t t' e := by
    rw [hp, hp] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc e.symm)
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩

/-- **Deck transformations of an isotopy class of curves.** Let a covering `p` with connected total
space be the quotient by a group `G`, and let the simple closed curve `c` belong to the isotopy
class `v` of essential curves. An element of `G` is a deck transformation of `v`, as the proofs
understand it, exactly if it belongs, in the official sense, to the free homotopy class of `c` or to
that of `c` run backwards. -/
theorem deckSet_eq [ConnectedSpace X] [T2Space S] (hp : IsQuotientCoveringMap p G)
    {v : Surface.EssentialCurveClass S} {c : C(Circle, S)} (hc : Injective c) (hv : range c ∈ v) :
    Surface.deckSet G p v = deckEquiv hp ⁻¹'
      (Covering.deckClass p (.mk c) ∪
        Covering.deckClass p (.mk (c.comp ⟨_, continuous_inv⟩))) := by
  have := hp.toContinuousConstSMul
  ext γ
  constructor
  · rintro ⟨C, hC, L, h⟩
    obtain ⟨L₀, γ₀, hL₀, hγ₀, hp₀⟩ := hp.exists_loopLine c
    obtain ⟨j, rfl | rfl⟩ := (isDeckLift_of_line hc hL₀ hγ₀ hp₀).exists_conj_eq_of_mem h hp hv hC
    · refine .inl ⟨c, ⟨fun t => j • L₀ t, by fun_prop⟩, rfl, fun t => ?_, fun t => ?_⟩
      · exact (hp.map_smul j).trans (hp₀ t)
      · change j • L₀ (t + 1) = (j * γ₀ * j⁻¹) • j • L₀ t
        rw [hγ₀, smul_smul, smul_smul, inv_mul_cancel_right]
    · refine .inr ⟨_, ⟨fun t => j • L₀ (-t), by fun_prop⟩, rfl, fun t => ?_, fun t => ?_⟩
      · refine (hp.map_smul j).trans ((hp₀ _).trans ?_)
        rw [mul_neg, Circle.exp_neg]
        rfl
      · change j • L₀ (-(t + 1)) = (j * γ₀⁻¹ * j⁻¹) • j • L₀ (-t)
        have h1 := hγ₀ (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at h1
        rw [h1, smul_smul, smul_smul, inv_mul_cancel_right, mul_assoc, inv_mul_cancel, mul_one]
  · have key : ∀ c' : C(Circle, S), Injective c' → range c' ∈ v →
        deckEquiv hp γ ∈ Covering.deckClass p (.mk c') → γ ∈ Surface.deckSet G p v := by
      rintro c' hc' hv' ⟨c'', δ, e, hδ, hγ⟩
      obtain ⟨L, hL, hLγ, hLp⟩ :=
        hp.exists_loopLine_of_homotopic (Quotient.exact e) δ.continuous hγ hδ
      exact ⟨range c', hv', L, isDeckLift_of_line hc' hL hLγ hLp⟩
    rintro (h | h)
    · exact key c hc hv h
    · have hr : range (c.comp ⟨_, continuous_inv⟩) = range c := inv_surjective.range_comp c
      exact key (c.comp ⟨_, continuous_inv⟩) (hc.comp inv_injective) (hr.symm ▸ hv) h

end Published2.Links.Covering

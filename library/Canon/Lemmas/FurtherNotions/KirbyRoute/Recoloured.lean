/-
Ribbon diagrams with other colours.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.TwoCoupons
import Canon.Lemmas.RibbonGraph.EvalLaws.Recolour

/-!
# Ribbon diagrams with other colours

The ribbons and coupons of a ribbon diagram may have other colours, if the ribbons that end at the
boundary keep theirs.  The value of the diagram depends on the colours of disjoint pairs of coupons
only through their tensor products.

## Main definitions

* `FurtherNotions.KirbyRoute.recoloured`: a ribbon diagram with another colouring.

## Main results

* `FurtherNotions.KirbyRoute.presentedVal_recoloured_eq_of_tensorHom_eq`: pairs of coupons of a ribbon
  diagram.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DefectTQFT.RT FurtherNotions.KirbyPlug

universe v u

noncomputable section

namespace FurtherNotions.KirbyRoute

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Two colourings are equal if the ribbons and the coupons have the same colours. -/
theorem colouring_ext {Γ : RibbonGraphB} {κ κ' : Γ.Colouring V} (h : κ.ribbon = κ'.ribbon)
    (h' : ∀ d, Arrow.mk (κ.coupon d) = Arrow.mk (κ'.coupon d)) : κ = κ' := by
  obtain ⟨x, f⟩ := κ
  obtain ⟨_, f'⟩ := κ'
  obtain rfl := h
  exact congrArg _ (funext fun d => (Arrow.mk_inj _ _).1 (h' d))

variable {A B : Boundary V} (D : Diagram A B)

/-- The ribbon diagram `D` with another colouring.  The ribbons that end at the boundary keep their
colours. -/
def recoloured (κ : D.graph.Colouring V)
    (h : ∀ b, D.graph.IsFree b → κ.ribbon b.1 = D.colouring.ribbon b.1) : Diagram A B :=
  { D with
    colouring := κ
    free_end := fun b hb => by
      obtain ⟨top, a, ha, h₁, h₂⟩ := D.free_end b hb
      exact ⟨top, a, ha, (h b hb).trans h₁, h₂⟩ }

/-- The diagram with another colouring is a recoloured diagram in the sense of `Diagram.recolour`.
-/
theorem exists_recolour_eq (κ : D.graph.Colouring V)
    (h : ∀ b, D.graph.IsFree b → κ.ribbon b.1 = D.colouring.ribbon b.1) :
    ∃ hcov hfree, D.recolour (A' := A) (B' := B) κ hcov hfree = recoloured D κ h := by
  refine ⟨fun top a ha => ⟨a, ha, rfl⟩, fun top a₀ ha₀ b hb hs => ?_, rfl⟩
  obtain ⟨top', a, ha, hcol, -, hv⟩ := D.free_end b hb
  have e := hs.symm.trans hv.1
  simp only [Prod.mk.injEq] at e
  obtain rfl : top = top' := by
    have := e.2.2
    cases top <;> cases top' <;> simp [level] at this ⊢
  obtain rfl := (if top then B else A).position_injective a₀ ha₀ a ha (Prod.ext e.1 e.2.1)
  rw [h b hb, hcol]
  exact ha₀

variable [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)

/-- The value of a ribbon diagram depends on the colours of disjoint pairs of coupons only through
their tensor products. -/
theorem presentedVal_recoloured_eq_of_tensorHom_eq {N : ℕ}
    {foot : Fin N × Bool → Fin D.graph.coupons} (hf : Function.Injective foot)
    {x : Fin D.graph.ribbons → V}
    {f g : ∀ c, D.graph.baseColour x c false ⟶ D.graph.baseColour x c true}
    (h : ∀ b, D.graph.IsFree b → x b.1 = D.colouring.ribbon b.1)
    (hc : ∀ c, (∀ i, foot i ≠ c) → f c = g c)
    (hj : ∀ j, f (foot (j, false)) ⊗ₘ f (foot (j, true)) =
      g (foot (j, false)) ⊗ₘ g (foot (j, true))) :
    (recoloured D ⟨x, f⟩ h).presentedVal hθ hA hB =
      (recoloured D ⟨x, g⟩ h).presentedVal hθ hA hB := by
  classical
  let F : Finset (Fin N) → ∀ c, D.graph.baseColour x c false ⟶ D.graph.baseColour x c true :=
    fun J c => if ∃ j ∈ J, ∃ e, foot (j, e) = c then g c else f c
  have key : ∀ J, (recoloured D ⟨x, F J⟩ h).presentedVal hθ hA hB =
      (recoloured D ⟨x, f⟩ h).presentedVal hθ hA hB := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have e : F ∅ = f := funext fun c => if_neg (by simp)
      rw [e]
    | insert j J hjJ ih =>
      rw [← ih]
      have hne : foot (j, true) ≠ foot (j, false) := fun e => by simpa using hf e
      have hF : ∀ (c c') (a a'),
          recoloured D ⟨x, Function.update (Function.update (F J) c a) c' a'⟩ h =
            withCoupon (withCoupon (recoloured D ⟨x, F J⟩ h) c a) c' a' := fun _ _ _ _ => rfl
      have h₁ : F (insert j J) = Function.update (Function.update (F J) (foot (j, false))
          (g (foot (j, false)))) (foot (j, true)) (g (foot (j, true))) := by
        funext c
        by_cases h₀ : c = foot (j, true)
        · subst h₀
          rw [Function.update_self]
          exact if_pos ⟨j, Finset.mem_insert_self j J, true, rfl⟩
        by_cases h₁ : c = foot (j, false)
        · subst h₁
          rw [Function.update_of_ne h₀, Function.update_self]
          exact if_pos ⟨j, Finset.mem_insert_self j J, false, rfl⟩
        rw [Function.update_of_ne h₀, Function.update_of_ne h₁]
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro ⟨i, hi, e, rfl⟩
          obtain rfl | hi := Finset.mem_insert.1 hi
          · cases e
            exacts [absurd rfl h₁, absurd rfl h₀]
          · exact ⟨i, hi, e, rfl⟩
        · rintro ⟨i, hi, he⟩
          exact ⟨i, Finset.mem_insert_of_mem hi, he⟩
      have h₂ : F J = Function.update (Function.update (F J) (foot (j, false))
          (f (foot (j, false)))) (foot (j, true)) (f (foot (j, true))) := by
        have hFj : ∀ e, f (foot (j, e)) = F J (foot (j, e)) := fun e => (if_neg (by
          rintro ⟨i, hi, e', he⟩
          obtain ⟨rfl, -⟩ := Prod.mk.inj (hf he)
          exact hjJ hi)).symm
        rw [hFj, hFj, Function.update_eq_self, Function.update_eq_self]
      rw [h₁, hF]
      conv_rhs => rw [h₂, hF]
      exact presentedVal_withCoupon_congr (recoloured D ⟨x, F J⟩ h) hθ hA hB hne.symm
        (hj j).symm
  have e : F Finset.univ = g := funext fun c => by
    by_cases h : ∃ i, foot i = c
    · obtain ⟨⟨j, e⟩, he⟩ := h
      exact if_pos ⟨j, Finset.mem_univ j, e, he⟩
    · refine (if_neg ?_).trans (hc c (not_exists.1 h))
      rintro ⟨j, -, e, he⟩
      exact h ⟨_, he⟩
  rw [← key Finset.univ, e]

end FurtherNotions.KirbyRoute

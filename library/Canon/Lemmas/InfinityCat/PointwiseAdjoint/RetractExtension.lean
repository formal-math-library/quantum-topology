import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesEnd
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase

/-!
# Extension of maps out of triples from a retract

Let a square over a map of bases send the triples over the new base to some of those over the old
one, and let all of these deform onto the image.  Then a map into a left fibration extends from the
image triples and from the triples over a subcomplex to all triples.

## Main results

* `InfinityCat.LocalComma.exists_extension_pushTriples`: the extension.
* `InfinityCat.trivialFibrations_of_exists_lift`: lifts relative to subcomplexes suffice for a
  trivial fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet
  SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A map with lifts relative to subcomplexes is a trivial fibration. -/
theorem trivialFibrations_of_exists_lift {P Q : SSet.{u}} {f : P ⟶ Q}
    (h : ∀ {L : SSet.{u}} (C : L.Subcomplex) (a : (C : SSet.{u}) ⟶ P) (b : L ⟶ Q),
      a ≫ f = C.ι ≫ b → ∃ l, C.ι ≫ l = a ∧ l ≫ f = b) : trivialFibrations f := by
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hl, hl'⟩ := h _ a b sq.w
  exact ⟨⟨⟨l, hl, hl'⟩⟩⟩

namespace LocalComma

variable {K K' Z Z' L E A : SSet.{u}} {g : K' ⟶ K} {z : Z ⟶ K} {z' : Z' ⟶ K'} {gZ : Z' ⟶ Z}
  (w : gZ ≫ z = z' ≫ g) {p : E ⟶ A} {τ : L ⟶ K'} {C : L.Subcomplex}

/-- The triples over a subcomplex among all of them. -/
abbrev subTriples (z : Z ⟶ K) : arrowTriples ((C.ι ≫ τ) ≫ g) z ⟶ arrowTriples (τ ≫ g) z :=
  arrowTriplesMap C.ι (Category.assoc _ _ _).symm z

/-- Maps that agree on the image triples over a subcomplex agree where these meet. -/
theorem app_eq_of_pushTriples {F : arrowTriples ((C.ι ≫ τ) ≫ g) z ⟶ E}
    {a : arrowTriples τ z' ⟶ E}
    (hFa : pushTriples w (C.ι ≫ τ) ≫ F = arrowTriplesMap C.ι rfl z' ≫ a) (d : SimplexCategoryᵒᵖ)
    (x : (arrowTriples ((C.ι ≫ τ) ≫ g) z).obj d) (y : (arrowTriples τ z').obj d)
    (e : (subTriples z).app d x = (pushTriples w τ).app d y) : F.app d x = a.app d y := by
  have hj : subTriples (C := C) (τ := τ) (g := g) z ≫ triplePoint _ _ = triplePoint _ _ ≫ C.ι :=
    arrowTriplesMap_point _ _ _
  have hy : (triplePoint τ z').app d y ∈ C.obj d := by
    have e₁ : (triplePoint (τ ≫ g) z).app d ((pushTriples w τ).app d y) =
        (triplePoint τ z').app d y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pushTriples_point w τ) d) y
    have e₂ : (triplePoint (τ ≫ g) z).app d ((subTriples z).app d x) =
        C.ι.app d ((triplePoint ((C.ι ≫ τ) ≫ g) z).app d x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hj d) x
    exact (congrArg (· ∈ C.obj d) (e₁.symm.trans ((congrArg _ e.symm).trans e₂))).mpr
      ((triplePoint _ _).app d x).2
  obtain ⟨y', rfl⟩ := mem_range_arrowTriplesMap τ C hy
  have hx : (pushTriples w (C.ι ≫ τ)).app d y' = x := by
    have : Mono (subTriples (C := C) (τ := τ) (g := g) z) := mono_arrowTriplesMap _ _ _
    refine (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app
      (subTriples (C := C) (τ := τ) (g := g) z)).1 inferInstance d) (Eq.trans ?_ e.symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (pushTriples_naturality w C.ι (σ := τ) rfl).symm d) y'
  rw [← hx]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hFa d) y'

/-- **Extension from a retract.** If the triples over a map of bases deform onto the image triples,
over their points and over `π`, then a map into a left fibration extends to all of them from the
image triples and from the triples over a subcomplex. -/
theorem exists_extension_pushTriples (hp : leftFibrations p) (π : arrowTriples (τ ≫ g) z ⟶ A)
    [Mono (pushTriples w τ)] (F : arrowTriples ((C.ι ≫ τ) ≫ g) z ⟶ E)
    (hF : F ≫ p = subTriples z ≫ π) (a : arrowTriples τ z' ⟶ E) (ha : a ≫ p = pushTriples w τ ≫ π)
    (hFa : pushTriples w (C.ι ≫ τ) ≫ F = arrowTriplesMap C.ι rfl z' ≫ a)
    (Φ : arrowTriples (τ ≫ g) z ⊗ Δ[1] ⟶ arrowTriples (τ ≫ g) z) (h₁ : ι₁ ≫ Φ = 𝟙 _)
    (h₀ : Subcomplex.range (ι₀ ≫ Φ) ≤ Subcomplex.range (pushTriples w τ))
    (hi : Subcomplex.range (pushTriples w τ ▷ Δ[1] ≫ Φ) ≤ Subcomplex.range (pushTriples w τ))
    (hπ : Φ ≫ π = fst _ _ ≫ π) (hpoint : Φ ≫ triplePoint _ _ = fst _ _ ≫ triplePoint _ _) :
    ∃ G : arrowTriples (τ ≫ g) z ⟶ E, G ≫ p = π ∧ subTriples z ≫ G = F ∧
      pushTriples w τ ≫ G = a := by
  let i := pushTriples w τ
  let j : arrowTriples ((C.ι ≫ τ) ≫ g) z ⟶ arrowTriples (τ ≫ g) z := subTriples z
  let N : (arrowTriples (τ ≫ g) z).Subcomplex := Subcomplex.range j ⊔ Subcomplex.range i
  have : Mono j := mono_arrowTriplesMap _ _ _
  have hj : j ≫ triplePoint _ _ = triplePoint _ _ ≫ C.ι := arrowTriplesMap_point _ _ _
  obtain ⟨v, hv₁, hv₂⟩ := ArrowRetraction.exists_glue j i N le_rfl F a
    (app_eq_of_pushTriples w hFa)
  obtain ⟨G, hG, hGv⟩ := exists_extension_of_vertical_contraction hp π N Φ hπ h₁
    (h₀.trans le_sup_right) (by
      rintro d _ ⟨⟨⟨y, hy⟩, t⟩, rfl⟩
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hy
      · have e : (triplePoint (τ ≫ g) z).app d (Φ.app d (j.app d x, t)) =
            (triplePoint (τ ≫ g) z).app d (j.app d x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hpoint d)
            ((j.app d x, t) : (arrowTriples (τ ≫ g) z ⊗ Δ[1]).obj d)
        have e' : (triplePoint (τ ≫ g) z).app d (j.app d x) =
            C.ι.app d ((triplePoint _ _).app d x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hj d) x
        exact Or.inl (mem_range_arrowTriplesMap (τ ≫ g) C
          ((congrArg (· ∈ C.obj d) (e.trans e')).mpr ((triplePoint _ _).app d x).2))
      · exact Or.inr (hi d ⟨(x, t), rfl⟩)) v (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
      change p.app d (v.app d y) = π.app d y.1
      obtain ⟨x, hx⟩ | ⟨x, hx⟩ := y.2
      · rw [hv₁ d y x hx, ← hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d) x
      · rw [hv₂ d y x hx, ← hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ha d) x)
  refine ⟨G, hG, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGv d)
      ⟨j.app d x, Or.inl ⟨x, rfl⟩⟩).trans (hv₁ d _ x rfl)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGv d)
      ⟨i.app d x, Or.inr ⟨x, rfl⟩⟩).trans (hv₂ d _ x rfl)

end LocalComma

end InfinityCat

end

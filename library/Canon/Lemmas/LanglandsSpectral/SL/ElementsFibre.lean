import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver

/-!
# Pulling elements back to a category

Let `f : G ⟶ K` be a map of functors to sets on `C` and `Φ` a functor from `D` to the elements
of `K`.  The functor on `D` of the fibres of `f` over `Φ` has as elements the pullback of those
of `G`, also on nerves.  So a simplicial set over `N D`, pulled back to the elements of `G`, has
a strongly initial vertex over an initial element of the fibres as soon as this lies over a
vertex initial over `N D`.

## Main results

* `LanglandsSpectral.isPullback_nerveMap_elementsFibre`: the pullback;
* `LanglandsSpectral.isStronglyInitial_of_isPullback_elements`: strongly initial vertices.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {G K : C ⥤ Type u} (f : G ⟶ K)
  (Φ : D ⥤ K.Elements)

/-- The fibre of `f` over the element given by `Φ`. -/
def elementsFibre : D ⥤ Type u where
  obj d := {y : G.obj (Φ.obj d).1 // f.app _ y = (Φ.obj d).2}
  map m := ↾fun y => ⟨G.map (Φ.map m).1 y.1,
    (NatTrans.naturality_apply f (Φ.map m).1 y.1).trans
      ((congrArg (K.map (Φ.map m).1) y.2).trans (Φ.map m).2)⟩
  map_id d := by
    ext y
    simp
  map_comp m m' := by
    ext y
    simp

/-- An element of a fibre, as an element of the functor. -/
def elementsFibreMap : (elementsFibre f Φ).Elements ⥤ G.Elements where
  obj p := ⟨(Φ.obj p.1).1, p.2.1⟩
  map m := CategoryOfElements.homMk _ _ (Φ.map m.1).1 (congrArg Subtype.val m.2)
  map_id _ := CategoryOfElements.ext _ _ _ ((congrArg Subtype.val (Φ.map_id _) :))
  map_comp _ _ := CategoryOfElements.ext _ _ _ ((congrArg Subtype.val (Φ.map_comp _ _) :))

/-- The elements of the fibres lie over the elements given by `Φ`. -/
theorem elementsFibreMap_comp :
    elementsFibreMap f Φ ⋙ CategoryOfElements.map f =
      CategoryOfElements.π (elementsFibre f Φ) ⋙ Φ := by
  have h : ∀ {a b a' b' : K.Elements} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
      HEq g.1 g'.1 → HEq g g' := by
    rintro a b _ _ g g' rfl rfl hg
    exact heq_of_eq (Subtype.ext (eq_of_heq hg))
  exact CategoryTheory.Functor.hext (fun p => Sigma.ext rfl (heq_of_eq p.2.2)) fun p p' m =>
    h _ _ (Sigma.ext rfl (heq_of_eq p.2.2)) (Sigma.ext rfl (heq_of_eq p'.2.2)) HEq.rfl

/-- **The nerve of the elements of the fibres is a pullback.** -/
theorem isPullback_nerveMap_elementsFibre :
    IsPullback (nerveMap (elementsFibreMap f Φ) :
        (nerve (elementsFibre f Φ).Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
      (nerveMap (CategoryOfElements.π (elementsFibre f Φ))) (nerveMap (CategoryOfElements.map f))
      (nerveMap Φ) := by
  have hw := elementsFibreMap_comp f Φ
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext s
    exact congrArg (fun F => (show ComposableArrows _ Δ.unop.len from s) ⋙ F) hw
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows (elementsFibre f Φ).Elements Δ.unop.len at s t
    change s ⋙ elementsFibreMap f Φ = t ⋙ elementsFibreMap f Φ at h₁
    change s ⋙ CategoryOfElements.π _ = t ⋙ CategoryOfElements.π _ at h₂
    refine elementsChain_ext s t h₂ ?_
    have e₁ : (s.obj 0).1 = (t.obj 0).1 := congrArg (fun c : ComposableArrows D _ => c.obj 0) h₂
    have e₂ : (elementsFibreMap f Φ).obj (s.obj 0) = (elementsFibreMap f Φ).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows G.Elements _ => c.obj 0) h₁
    revert e₁ e₂
    generalize s.obj 0 = x, t.obj 0 = y
    obtain ⟨d, x⟩ := x
    obtain ⟨d', y⟩ := y
    intro e₁ e₂
    obtain rfl : d = d' := e₁
    exact congrArg (Sigma.mk d) (Subtype.ext (eq_of_heq (Sigma.mk.inj e₂).2))
  · intro s τ hst
    change ComposableArrows G.Elements Δ.unop.len at s
    change ComposableArrows D Δ.unop.len at τ
    change s ⋙ CategoryOfElements.map f = τ ⋙ Φ at hst
    have e : (CategoryOfElements.map f).obj (s.obj 0) = Φ.obj (τ.obj 0) :=
      congrArg (fun c : ComposableArrows K.Elements _ => c.obj 0) hst
    have hy : ∃ y : (elementsFibre f Φ).obj (τ.obj 0),
        (elementsFibreMap f Φ).obj ⟨τ.obj 0, y⟩ = s.obj 0 := by
      revert e
      generalize s.obj 0 = x
      obtain ⟨c, x⟩ := x
      intro e
      have ec : (Φ.obj (τ.obj 0)).1 = c := (congrArg Sigma.fst e).symm
      subst ec
      exact ⟨⟨x, eq_of_heq (Sigma.ext_iff.1 e).2⟩, rfl⟩
    obtain ⟨y, hy⟩ := hy
    obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := elementsFibre f Φ) τ y
    have hz₁ : z ⋙ elementsFibreMap f Φ ⋙ CategoryOfElements.map f =
        s ⋙ CategoryOfElements.map f := by
      rw [hw, hst]
      exact congrArg (· ⋙ Φ) hz
    refine ⟨z, elementsChain_ext _ _ ?_ ?_, hz⟩
    · exact congrArg (· ⋙ CategoryOfElements.π K) hz₁
    · exact (congrArg (elementsFibreMap f Φ).obj hz₀).trans hy

variable {f Φ}

/-- **Strongly initial vertices of pullbacks to elements.**  Let `X` lie over `N D`, let `F` be
its pullback to the elements of `G` along `Φ`, and let `p` be initial among the elements of the
fibres.  A vertex of `X` over the object of `p` that is initial over `N D` lifts to a strongly
initial vertex of `F`. -/
theorem isStronglyInitial_of_isPullback_elements {X F : SSet.{u + 1}} {a : F ⟶ nerve G.Elements}
    {ρ : F ⟶ X} {π : X ⟶ nerve D}
    (sq : IsPullback a ρ (nerveMap (CategoryOfElements.map f)) (π ≫ nerveMap Φ)) {s : X _⦋0⦌}
    (hs : IsInitialOver π s) {p : (elementsFibre f Φ).Elements} (hp : Nonempty (IsInitial p))
    (hps : π.app _ s = nerveEquiv.symm p.1) :
    ∃ v : F _⦋0⦌, IsStronglyInitial v ∧ ρ.app _ v = s := by
  have hh := isPullback_nerveMap_elementsFibre f Φ
  let u := hh.lift a (ρ ≫ π) (sq.w.trans (Category.assoc _ _ _).symm)
  have squ : IsPullback u ρ (nerveMap (CategoryOfElements.π (elementsFibre f Φ))) π :=
    IsPullback.of_right ((hh.lift_fst _ _ _).symm ▸ sq) (hh.lift_snd _ _ _) hh
  obtain ⟨v, hv₁, hv₂⟩ := ((Types.isPullback_iff _ _ _ _).1
    (squ.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 (nerveEquiv.symm p) s
      ((ComposableArrows.ext₀ rfl).trans hps.symm)
  refine ⟨v, fun n σ hσ => ?_, hv₂⟩
  obtain ⟨l, hl⟩ := nerve_boundary_extension_of_isInitial (Classical.choice hp) n (σ ≫ u)
    ((congrArg (u.app _) hσ).trans hv₁)
  obtain ⟨L, hL, -⟩ := IsInitialOver.of_isPullback squ
    ((congrArg (IsInitialOver π) hv₂).mpr hs) n σ l hl.symm hσ
  exact ⟨L, hL⟩

end LanglandsSpectral

end

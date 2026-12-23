import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.RowPresentationInvariance

/-!
# Functors that preserve objectwise weak equivalences

An objectwise weak homotopy equivalence of diagrams of simplicial sets is a monomorphism into its
mapping cylinder followed by a retraction. The retraction has as a section the inclusion of the
target, again a monomorphism and an objectwise weak homotopy equivalence. So a functor on
diagrams that sends the monomorphisms among the objectwise weak homotopy equivalences to weak
homotopy equivalences sends all of them to weak homotopy equivalences, as in the lemma of
K. S. Brown.

## Main results

* `HigherCat.exists_factorization`
* `HigherCat.isWeakEquivalence_map_of_objectwise`
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace HigherCat

namespace ObjectwiseCylinder

variable {J : Type v} [Category.{w} J] (W : J ⥤ SSet.{u})

/-- The cylinders on the values of a diagram. -/
noncomputable abbrev cylinders : J ⥤ SSet.{u} :=
  W ⋙ tensorRight Δ[1]

/-- The ends `1` of the cylinders. -/
noncomputable def endOne : W ⟶ cylinders W where
  app _ := SSet.ι₁
  naturality _ _ _ := rfl

/-- The ends `0` of the cylinders. -/
noncomputable def endZero : W ⟶ cylinders W where
  app _ := SSet.ι₀
  naturality _ _ _ := rfl

/-- The projections of the cylinders. -/
noncomputable def projection : cylinders W ⟶ W where
  app a := fst (W.obj a) Δ[1]
  naturality _ _ _ := rfl

end ObjectwiseCylinder

open ObjectwiseCylinder

/-- An objectwise weak homotopy equivalence of diagrams is an objectwise monomorphism and weak
homotopy equivalence into the mapping cylinder, followed by a map with such a map as a section. -/
theorem exists_factorization {J : Type v} [Category.{w} J] {W Z : J ⥤ SSet.{u}} (α : W ⟶ Z)
    (h : ∀ a, IsWeakEquivalence (α.app a)) :
    ∃ (M : J ⥤ SSet.{u}) (i : W ⟶ M) (s : Z ⟶ M) (r : M ⟶ Z), i ≫ r = α ∧ s ≫ r = 𝟙 Z ∧
      (∀ a, Mono (i.app a)) ∧ (∀ a, IsWeakEquivalence (i.app a)) ∧
      (∀ a, Mono (s.app a)) ∧ ∀ a, IsWeakEquivalence (s.app a) := by
  let inl := pushout.inl (endOne W) α
  let inr := pushout.inr (endOne W) α
  let r : pushout (endOne W) α ⟶ Z :=
    pushout.desc (projection W ≫ α) (𝟙 Z) (by ext a l x; rfl)
  have hr : inr ≫ r = 𝟙 Z := pushout.inr_desc _ _ _
  have hsr : (endZero W ≫ inl) ≫ r = α := by
    rw [Category.assoc, show inl ≫ r = projection W ≫ α from pushout.inl_desc _ _ _]
    rfl
  have sq a : IsPushout (SSet.ι₁ : W.obj a ⟶ _) (α.app a) (inl.app a) (inr.app a) :=
    (IsPushout.of_hasPushout (endOne W) α).map ((evaluation _ SSet.{u}).obj a)
  have : ∀ a, Mono (inr.app a) := fun a ↦
    mono_of_mono_fac (show inr.app a ≫ r.app a = 𝟙 (Z.obj a) from NatTrans.congr_app hr a)
  have hinr a : IsWeakEquivalence (inr.app a) :=
    have : Mono (SSet.ι₁ : W.obj a ⟶ W.obj a ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
    isWeakEquivalence_inr_of_isPushout (sq a) (isWeakEquivalence_ι₁ _)
  have hs a : IsWeakEquivalence ((endZero W ≫ inl).app a) := by
    refine ((hinr a).of_comp_left (?_ : IsWeakEquivalence (inr.app a ≫ r.app a))).of_comp_right ?_
    · rw [← NatTrans.comp_app, hr]
      exact isWeakEquivalence_id _
    · rw [← NatTrans.comp_app, hsr]
      exact h a
  have : ∀ a, Mono ((endZero W ≫ inl).app a) := fun a ↦ by
    have : ∀ l, Mono (((endZero W ≫ inl).app a).app l) := fun l ↦ by
      -- the coordinate at the first vertex separates the end `0` from the end `1`
      let f : (W.obj a ⊗ Δ[1]).obj l ⟶ Option ((W.obj a).obj l) :=
        ↾fun z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 0 then some z.1 else none
      obtain ⟨d, hd, -⟩ := ((sq a).map ((evaluation _ (Type u)).obj l)).exists_desc f
        (↾fun _ ↦ none) (by
          refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
          exact if_neg (t := some w) (show ¬ ((1 : Fin 2) = 0) by decide))
      refine (mono_iff_injective _).2 fun x y e ↦ Option.some_injective _ ?_
      have key : ∀ w, d (((endZero W ≫ inl).app a).app l w) = some w := fun w ↦
        (ConcreteCategory.congr_hom hd _).trans (if_pos (e := none) (show (0 : Fin 2) = 0 from rfl))
      exact (key x).symm.trans ((congrArg (fun z ↦ d z) e).trans (key y))
    exact NatTrans.mono_of_mono_app _
  exact ⟨_, endZero W ≫ inl, inr, r, hsr, hr, inferInstance, hs, inferInstance, hinr⟩

/-- A functor on diagrams of simplicial sets that sends every monomorphism which is a weak
homotopy equivalence at every object to a weak homotopy equivalence does so for every map which
is a weak homotopy equivalence at every object. -/
theorem isWeakEquivalence_map_of_objectwise {J : Type v} [Category.{w} J]
    (G : (J ⥤ SSet.{u}) ⥤ SSet.{u})
    (hG : ∀ {W Z : J ⥤ SSet.{u}} (α : W ⟶ Z) [∀ a, Mono (α.app a)],
      (∀ a, IsWeakEquivalence (α.app a)) → IsWeakEquivalence (G.map α))
    {W Z : J ⥤ SSet.{u}} (α : W ⟶ Z) (h : ∀ a, IsWeakEquivalence (α.app a)) :
    IsWeakEquivalence (G.map α) := by
  obtain ⟨M, i, s, r, hir, hsr, hi, hiw, hs, hsw⟩ := exists_factorization α h
  have hdr : IsWeakEquivalence (G.map r) :=
    (hG s hsw).of_comp_left (by
      rw [← Functor.map_comp, hsr, G.map_id]
      exact isWeakEquivalence_id _)
  rw [← hir, Functor.map_comp]
  exact (hG _ hiw).comp hdr

end HigherCat

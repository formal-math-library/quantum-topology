import Canon.Lemmas.InfinityCat.CoherentIndexed
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.UniversalSimplicialFunctor
import Canon.Lemmas.SSet.CoskeletalMaps

/-!
# The simplicial functor of coskeleta

The coskeleta of Kan complexes form a simplicial functor: its values are found by their universal
property, as the mapping spaces to a coskeletal Kan complex do not see the map to a coskeleton.  The
degree of the coskeleton may depend on an index; in the degree `∞` it is the complex itself.

## Main results

* `CoherentNerve.exists_coskeletonFunctor`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet
open InfinityCat FurtherTheory

namespace CoherentNerve

/-- Composition with a map that is bijective up to degree `N` is bijective on the simplices of the
mapping objects to an `N`-coskeletal Kan complex. -/
theorem bijective_sComp_of_isCoskeletal {N : ℕ} {X Q Y : Kan.{u}}
    [SimplicialObject.IsCoskeletal Y.obj N] (f : X ⟶ Q)
    (hf : ∀ m ≤ N, Function.Bijective (f.hom.app (op ⦋m⦌))) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun t : (sHom Q Y).obj d => sComp (constSimplex f d) t := by
  let A : SSet.{u} := coyoneda.obj (op d) ⋙ uliftFunctor.{u}
  have key : Function.Bijective fun τ : Q.obj ⊗ A ⟶ Y.obj => f.hom ▷ A ≫ τ :=
    bijective_precomp_of_isCoskeletal (N := N) _ fun m hm =>
      (hf m hm).prodMap Function.bijective_id
  -- a simplex of a mapping object is a map out of a product
  let e (Z : Kan.{u}) : (sHom Z Y).obj d ≃ (Z.obj ⊗ A ⟶ Y.obj) :=
    { toFun := fun s =>
        { app := fun c => ↾fun p => (show Functor.HomObj Z.obj Y.obj _ from s).app c p.2.down p.1
          naturality := fun c c' g => by
            ext ⟨x, φ⟩
            exact ConcreteCategory.congr_hom
              ((show Functor.HomObj Z.obj Y.obj _ from s).naturality g φ.down) x }
      invFun := fun τ => (show Functor.HomObj Z.obj Y.obj _ from
        { app := fun c φ => ↾fun x => τ.app c (x, ⟨φ⟩)
          naturality := fun g φ => by
            ext x
            exact ConcreteCategory.congr_hom (τ.naturality g)
              (show (Z.obj ⊗ A : SSet.{u}).obj _ from (x, ⟨φ⟩)) })
      left_inv := fun s => rfl
      right_inv := fun τ => rfl }
  exact (e X).symm.bijective.comp (key.comp (e Q).bijective)

/-- A Kan complex maps to its coskeleton of a degree `r`, which is the complex itself for
`r = ∞`. -/
theorem exists_coskeleton (X : Kan.{u}) (r : ℕ∞) :
    ∃ (Q : Kan.{u}) (u : X ⟶ Q), (r = ⊤ → (⟨Q, u⟩ : Σ Z, X ⟶ Z) = ⟨X, 𝟙 X⟩) ∧
      (∀ N : ℕ, r = N → SimplicialObject.IsCoskeletal Q.obj N) ∧
        ∀ m : ℕ, m ≤ r → Function.Bijective (u.hom.app (op ⦋m⦌)) := by
  induction r using WithTop.recTopCoe with
  | top => exact ⟨X, 𝟙 X, fun _ => rfl, fun N h => (ENat.natCast_ne_top N h.symm).elim,
      fun m _ => Function.bijective_id⟩
  | coe N =>
    have : KanComplex X.obj := X.property
    refine ⟨⟨(SimplicialObject.cosk N).obj X.obj, kanComplex_cosk⟩,
      ObjectProperty.homMk (coskUnit N X.obj), fun h => (ENat.natCast_ne_top N h).elim,
      fun M h => ?_, fun m h => bijective_coskUnit N X.obj (Nat.cast_le.1 h)⟩
    obtain rfl : N = M := Nat.cast_injective h
    exact isCoskeletal_cosk N X.obj

/-- **Coskeleta of degrees that depend on an index**, as a simplicial functor: where there is a
morphism of indices the degree does not grow. -/
theorem exists_coskeletonFunctor {F : Type (u + 1)} [Category.{0} F] (r : F → ℕ∞)
    (hr : ∀ {i j : F}, (i ⟶ j) → r j ≤ r i) :
    ∃ (P : EnrichedFunctor SSet.{u} (Indexed Kan.{u} F) Kan.{u})
      (η : ∀ a : Indexed Kan.{u} F, a.fst ⟶ P.obj a),
      IsNatural (F₀ := Indexed.fstFunctor Kan.{u} F) (F₁ := P) η ∧ ∀ a : Indexed Kan.{u} F,
        (r a.snd = ⊤ → (⟨P.obj a, η a⟩ : Σ Z, a.fst ⟶ Z) = ⟨a.fst, 𝟙 _⟩) ∧
          (∀ N : ℕ, r a.snd = N → SimplicialObject.IsCoskeletal (P.obj a).obj N) ∧
            ∀ m : ℕ, m ≤ r a.snd → Function.Bijective ((η a).hom.app (op ⦋m⦌)) := by
  choose Q u h₁ h₂ h₃ using fun a : Indexed Kan.{u} F => exists_coskeleton a.fst (r a.snd)
  obtain ⟨P, η, hη, h⟩ := exists_isNatural_of_bijective (Indexed.fstFunctor Kan.{u} F) Q u
    fun a b d ⟨x⟩ => by
      have hab : r b.snd ≤ r a.snd := hr x.2.down
      generalize hN : r b.snd = N at hab
      induction N using WithTop.recTopCoe with
      | top =>
        have key : ∀ z : Σ Z, a.fst ⟶ Z, z = ⟨a.fst, 𝟙 _⟩ → Function.Bijective
            fun t : (sHom z.1 (Q b)).obj d => sComp (constSimplex z.2 d) t := by
          rintro _ rfl
          convert Function.bijective_id using 1
          exact funext fun t =>
            (congrArg (sComp · t) (constSimplex_id a.fst d)).trans (sId_comp t)
        exact key _ (h₁ a (top_le_iff.1 hab))
      | coe N =>
        have := h₂ b N hN
        exact bijective_sComp_of_isCoskeletal (N := N) (u a)
          (fun m hm => h₃ a m ((Nat.cast_le.2 hm).trans hab)) d
  refine ⟨P, η, hη, fun a => ?_⟩
  have key : ∀ z : Σ Z, a.fst ⟶ Z, z = ⟨Q a, u a⟩ → (r a.snd = ⊤ → z = ⟨a.fst, 𝟙 _⟩) ∧
      (∀ N : ℕ, r a.snd = N → SimplicialObject.IsCoskeletal z.1.obj N) ∧
        ∀ m : ℕ, m ≤ r a.snd → Function.Bijective (z.2.hom.app (op ⦋m⦌)) := by
    rintro z rfl
    exact ⟨h₁ a, h₂ a, h₃ a⟩
  exact key _ (h a)

end CoherentNerve

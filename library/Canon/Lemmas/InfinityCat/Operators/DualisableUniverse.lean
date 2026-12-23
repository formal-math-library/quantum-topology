import Canon.InfinityCat.Dualisable
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Dualisable objects in a larger universe

An object of a symmetric monoidal infinity-category is dualisable if it is so in a larger universe:
the homotopy categories agree, and so do the categories of pointed finite sets.

## Main results

* `InfinityCat.Operators.isDualPair_changeUniverse`: dual pairs.
* `InfinityCat.isDualisable_of_ulift`: dualisable objects.
-/

universe w w' u v u' v'

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

namespace Operators

section Isomorphic

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E'] {B : Type*} [Category* B]

/-- An arrow lifts `f` along a composite if its image lifts `f`. -/
theorem isHomLift_comp_of_map (F : E ⥤ E') (G : E' ⥤ B) {R S : B} (f : R ⟶ S) {a b : E}
    (φ : a ⟶ b) (h : G.IsHomLift f (F.map φ)) : (F ⋙ G).IsHomLift f φ := by
  subst_hom_lift G f (F.map φ)
  exact IsHomLift.map (F ⋙ G) φ

/-- An isomorphism of categories over a base keeps coCartesian arrows. -/
theorem isStronglyCocartesian_map_of_inverse {Φ : E ⥤ E'} {Ψ : E' ⥤ E} (h₁ : Φ ⋙ Ψ = 𝟭 E)
    (h₂ : Ψ ⋙ Φ = 𝟭 E') (P : E' ⥤ B) {R S : B} (f : R ⟶ S) {a b : E} (φ : a ⟶ b)
    (h : (Φ ⋙ P).IsStronglyCocartesian f φ) : P.IsStronglyCocartesian f (Φ.map φ) := by
  have : Φ.IsEquivalence :=
    (CategoryTheory.Equivalence.mk Φ Ψ (eqToIso h₁.symm) (eqToIso h₂)).isEquivalence_functor
  have := h.toIsHomLift
  have := isHomLift_map_of_comp Φ P f φ
  refine { universal_property' := fun {b'} g φ' hφ' => ?_ }
  obtain ⟨b', rfl⟩ : ∃ c, Φ.obj c = b' := ⟨Ψ.obj b', Functor.congr_obj h₂ b'⟩
  obtain ⟨ψ, rfl⟩ := Φ.map_surjective φ'
  have := isHomLift_comp_of_map Φ P (f ≫ g) ψ hφ'
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := h.universal_property' g ψ
  refine ⟨Φ.map χ, ⟨isHomLift_map_of_comp Φ P g χ, by rw [← Φ.map_comp, hc]⟩, ?_⟩
  rintro θ ⟨hθ, hθc⟩
  obtain ⟨θ, rfl⟩ := Φ.map_surjective θ
  exact congrArg Φ.map (hu θ ⟨isHomLift_comp_of_map Φ P g θ hθ,
    Φ.map_injective ((Φ.map_comp _ _).trans hθc)⟩)

end Isomorphic

section Universe

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- Lifts of a pointed map do not depend on the universe. -/
theorem isHomLift_changeUniverse {R S : FinPtd.{w}} {f : R ⟶ S} {a b : E} {φ : a ⟶ b}
    (h : P.IsHomLift f φ) :
    (P ⋙ FinPtd.changeUniverse.{w', w}).IsHomLift (FinPtd.changeUniverse.{w', w}.map f) φ := by
  subst_hom_lift P f φ
  exact IsHomLift.map (P ⋙ FinPtd.changeUniverse.{w', w}) φ

/-- CoCartesian lifts of a pointed map do not depend on the universe. -/
theorem isStronglyCocartesian_changeUniverse {R S : FinPtd.{w}} {f : R ⟶ S} {a b : E} {φ : a ⟶ b}
    (h : P.IsStronglyCocartesian f φ) : (P ⋙ FinPtd.changeUniverse.{w', w}).IsStronglyCocartesian
      (FinPtd.changeUniverse.{w', w}.map f) φ := by
  have := isHomLift_changeUniverse.{w, w'} h.toIsHomLift
  refine { universal_property' := fun {b'} g φ' hφ' => ?_ }
  have h' : P.IsHomLift (f ≫ (show S ⟶ P.obj b' from g)) φ' :=
    isHomLift_changeUniverse.{w', w} hφ'
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := h.universal_property' (show S ⟶ P.obj b' from g) φ'
  exact ⟨χ, ⟨isHomLift_changeUniverse.{w, w'} hχ, hc⟩, fun θ hθ =>
    hu θ ⟨isHomLift_changeUniverse.{w', w} hθ.1, hθ.2⟩⟩

/-- Zigzags do not depend on the universe of pointed finite sets. -/
theorem isZigzag_changeUniverse {x y z u t p q : E} {h : z ⟶ u} {π : ∀ i : Fin 2, p ⟶ ![x, y] i}
    {κ : ∀ i : Fin 2, q ⟶ ![y, x] i} {c : p ⟶ t} {η : z ⟶ t} {ε : q ⟶ u}
    (H : IsZigzag P h π κ c η ε) :
    IsZigzag (P ⋙ FinPtd.changeUniverse.{w', w}) h π κ c η ε := by
  obtain ⟨w, tx, xu, ω, τ, σ, e, e', a, b, o, ι, j, r, k, ⟨hω, hτ, hσ⟩, ⟨he, he'⟩, ⟨hf, hf'⟩,
    ⟨ha, ha'⟩, ⟨hb, hb'⟩, ho, ⟨hι, hι'⟩, ⟨hj, hj'⟩, ⟨hr, hr'⟩, ⟨hk, hk'⟩⟩ := H
  exact ⟨w, tx, xu, ω, τ, σ, e, e', a, b, o, ι, j, r, k,
    ⟨fun i => isStronglyCocartesian_changeUniverse (hω i),
      fun i => isStronglyCocartesian_changeUniverse (hτ i),
      fun i => isStronglyCocartesian_changeUniverse (hσ i)⟩,
    ⟨isHomLift_changeUniverse he, he'⟩, ⟨isHomLift_changeUniverse hf, hf'⟩,
    ⟨isHomLift_changeUniverse ha, ha'⟩, ⟨isHomLift_changeUniverse hb, hb'⟩,
    isHomLift_changeUniverse ho, ⟨isHomLift_changeUniverse hι, hι'⟩,
    ⟨isHomLift_changeUniverse hj, hj'⟩, ⟨isHomLift_changeUniverse hr, hr'⟩,
    ⟨isHomLift_changeUniverse hk, hk'⟩⟩

/-- **Dual pairs do not depend on the universe** of pointed finite sets. -/
theorem isDualPair_changeUniverse {x y : E} (H : IsDualPair P x y) :
    IsDualPair (P ⋙ FinPtd.changeUniverse.{w', w}) x y := by
  obtain ⟨hx, hy, z, u, q, h, κ, ε, t, p, π, c, η, s, s', ⟨hπ, hκ⟩, hh, hc, hη, hε, ⟨hs, hs₀⟩,
    ⟨hs', hs'₀⟩, hz, hz'⟩ := H
  exact ⟨congrArg FinPtd.changeUniverse.obj hx, congrArg FinPtd.changeUniverse.obj hy, z, u, q, h,
    κ, ε, t, p, π, c, η, s, s', ⟨fun i => isStronglyCocartesian_changeUniverse (hπ i),
      fun i => isStronglyCocartesian_changeUniverse (hκ i)⟩,
    isStronglyCocartesian_changeUniverse hh, isStronglyCocartesian_changeUniverse hc,
    isHomLift_changeUniverse hη, isHomLift_changeUniverse hε, ⟨isHomLift_changeUniverse hs, hs₀⟩,
    ⟨isHomLift_changeUniverse hs', hs'₀⟩, isZigzag_changeUniverse hz, isZigzag_changeUniverse hz'⟩

end Universe

end Operators

open Truncated (HomotopyCategory)
open Operators

section HomotopyCategory

variable (X : SSet.{u})

variable {X} in
/-- An edge of a lift to a larger universe, as an edge of the simplicial set. -/
def edgeDown {a b : (uliftFunctor.{v}.obj X) _⦋0⦌} (f : Edge a b) : Edge a.down b.down :=
  Edge.mk f.edge.down (congrArg ULift.down f.src_eq) (congrArg ULift.down f.tgt_eq)

/-- The homotopy category of a lift to a larger universe maps to that of the simplicial set. -/
def hoDown : ((truncation 2).obj (uliftFunctor.{v}.obj X)).HomotopyCategory ⥤
    ((truncation 2).obj X).HomotopyCategory :=
  HomotopyCategory.lift (V := (truncation 2).obj (uliftFunctor.{v}.obj X))
    (fun a => .mk a.down)
    (fun f => HomotopyCategory.homMk (edgeDown (Edge.ofTruncated f)).toTruncated)
    (fun a => HomotopyCategory.homMk_id (V := (truncation 2).obj X) a.down)
    (fun {_ _ _ f g k} s =>
      let t : Edge.CompStruct (X := uliftFunctor.{v}.obj X) (Edge.ofTruncated f)
        (Edge.ofTruncated g) (Edge.ofTruncated k) := s
      HomotopyCategory.homMk_comp_homMk (V := (truncation 2).obj X)
        (Edge.CompStruct.mk (e₀₁ := edgeDown (Edge.ofTruncated f))
          (e₁₂ := edgeDown (Edge.ofTruncated g)) (e₀₂ := edgeDown (Edge.ofTruncated k))
          t.simplex.down (congrArg ULift.down t.d₂) (congrArg ULift.down t.d₀)
          (congrArg ULift.down t.d₁)).toTruncated)

/-- The classes of edges go down. -/
theorem hoDown_homMk {a b : (uliftFunctor.{v}.obj X) _⦋0⦌} (f : Edge a b) :
    (hoDown.{u, v} X).map (HomotopyCategory.homMk f.toTruncated) =
      HomotopyCategory.homMk (edgeDown f).toTruncated := by
  unfold hoDown
  exact Category.id_comp _

/-- The homotopy category of a simplicial set maps to that of its lift to a larger universe. -/
def hoUp : ((truncation 2).obj X).HomotopyCategory ⥤
    ((truncation 2).obj (uliftFunctor.{v}.obj X)).HomotopyCategory :=
  HomotopyCategory.lift (V := (truncation 2).obj X)
    (fun a => HomotopyCategory.mk (V := (truncation 2).obj (uliftFunctor.{v}.obj X)) (ULift.up a))
    (fun f => HomotopyCategory.homMk (Ulift.edgeUp.{v} (Edge.ofTruncated f)).toTruncated)
    (fun a => HomotopyCategory.homMk_id (V := (truncation 2).obj (uliftFunctor.{v}.obj X))
      (ULift.up a))
    (fun {_ _ _ f g k} s =>
      let t : Edge.CompStruct (X := X) (Edge.ofTruncated f) (Edge.ofTruncated g)
        (Edge.ofTruncated k) := s
      HomotopyCategory.homMk_comp_homMk (V := (truncation 2).obj (uliftFunctor.{v}.obj X))
        (Edge.CompStruct.mk (e₀₁ := Ulift.edgeUp.{v} (Edge.ofTruncated f))
          (e₁₂ := Ulift.edgeUp.{v} (Edge.ofTruncated g))
          (e₀₂ := Ulift.edgeUp.{v} (Edge.ofTruncated k)) (ULift.up t.simplex)
          (congrArg ULift.up t.d₂) (congrArg ULift.up t.d₀) (congrArg ULift.up t.d₁)).toTruncated)

/-- The classes of edges go up. -/
theorem hoUp_homMk {a b : X _⦋0⦌} (f : Edge a b) :
    (hoUp.{u, v} X).map (HomotopyCategory.homMk f.toTruncated) =
      HomotopyCategory.homMk (Ulift.edgeUp.{v} f).toTruncated := by
  unfold hoUp
  exact Category.id_comp _

/-- Going down and up again is the identity. -/
theorem hoDown_hoUp : hoDown.{u, v} X ⋙ hoUp.{u, v} X = 𝟭 _ := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (hoUp.{u, v} X).map (hoDown_homMk X (Edge.ofTruncated e))).trans
    (hoUp_homMk X _)

/-- Going up and down again is the identity. -/
theorem hoUp_hoDown : hoUp.{u, v} X ⋙ hoDown.{u, v} X = 𝟭 _ := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (hoDown.{u, v} X).map (hoUp_homMk X (Edge.ofTruncated e))).trans
    (hoDown_homMk X _)

end HomotopyCategory

variable {V : SSet.{u}} (p : V ⟶ NFin.{u})

/-- The functors to pointed finite sets do not depend on the universe. -/
theorem hoDown_comp_homotopyIndex : hoDown.{u, u + 1} V ⋙ homotopyIndex p =
    homotopyIndex (uliftFunctor.{u + 1}.map p ≫ NFin.ofULift) ⋙ FinPtd.changeUniverse := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₁ := (congrArg (homotopyIndex p).map (hoDown_homMk V (Edge.ofTruncated e))).trans
    (indexFunctor_map p (edgeDown (Edge.ofTruncated e)))
  have h₂ := indexFunctor_map (uliftFunctor.{u + 1}.map p ≫ NFin.ofULift) (Edge.ofTruncated e)
  refine h₁.trans (Eq.trans ?_ (congrArg FinPtd.changeUniverse.map h₂).symm)
  refine Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective ?_)
  refine (mk₁_arrowBelow p (edgeDown (Edge.ofTruncated e))).trans (Eq.symm ?_)
  have h₃ := congrArg (fun s : ComposableArrows FinPtd.{u + 1} 1 =>
    (s ⋙ FinPtd.changeUniverse.{u, u + 1} : ComposableArrows FinPtd.{u} 1))
      (mk₁_arrowBelow (uliftFunctor.{u + 1}.map p ≫ NFin.ofULift) (Edge.ofTruncated e))
  refine Eq.trans ?_ (h₃.trans ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rfl

variable {p}

/-- **An object that is dualisable in a larger universe is dualisable.** -/
theorem isDualisable_of_ulift {x : (underlying p : SSet.{u}) _⦋0⦌}
    {x' : (underlying (uliftFunctor.{u + 1}.map p ≫ NFin.ofULift) : SSet.{u + 1}) _⦋0⦌}
    (hx : x'.1 = ULift.up x.1)
    (h : IsDualisable (uliftFunctor.{u + 1}.map p ≫ NFin.ofULift) x') : IsDualisable p x := by
  obtain ⟨y, hy⟩ := h
  have h' := isDualPair_map (P' := homotopyIndex p) (hoDown.{u, u + 1} V)
    (fun f _ _ φ =>
      isStronglyCocartesian_map_of_inverse (hoDown_hoUp V) (hoUp_hoDown V) _ f φ)
    (hoDown_comp_homotopyIndex p ▸ isDualPair_changeUniverse.{u + 1, u} hy)
  refine ⟨⟨y.1.down, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective h'.2.1)⟩, ?_⟩
  rw [hx] at h'
  exact h'

end InfinityCat

end

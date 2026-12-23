import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Sheafification with a parameter

Pairing the map to the associated sheaf with any presheaf of parameters gives a locally bijective
map, so maps to a sheaf out of the pairs of a parameter and a section of the associated sheaf are
given by their values on the pairs of a parameter and a section.

## Main results

* `FurtherTheory.QuasiSmooth.pairLift`: the extension to the associated sheaf.
* `FurtherTheory.QuasiSmooth.pairLift_apply`, `pair_ext`: its values and its uniqueness.
-/

universe w v u

open CategoryTheory Opposite

namespace FurtherTheory.QuasiSmooth

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Pairs of sections of two presheaves. -/
abbrev pairPresheaf (A F : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj T := A.obj T × F.obj T
  map {T T'} g := ↾fun (p : A.obj T × F.obj T) => ((A.map g p.1, F.map g p.2) : A.obj T' × F.obj T')
  map_id T := ConcreteCategory.hom_ext _ _ fun p => by simp
  map_comp g g' := ConcreteCategory.hom_ext _ _ fun p => by simp

/-- A map of presheaves paired with the parameters. -/
abbrev pairMap (A : Cᵒᵖ ⥤ Type w) {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G) :
    pairPresheaf A F ⟶ pairPresheaf A G where
  app T := ↾fun (p : A.obj T × F.obj T) => ((p.1, η.app T p.2) : A.obj T × G.obj T)
  naturality T T' g := ConcreteCategory.hom_ext _ _ fun p => by
    simp [NatTrans.naturality_apply]

variable {J}

/-- Pairing with parameters keeps local injectivity. -/
theorem isLocallyInjective_pairMap (A : Cᵒᵖ ⥤ Type w) {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    [Presheaf.IsLocallyInjective J η] : Presheaf.IsLocallyInjective J (pairMap A η) where
  equalizerSieve_mem {T} p q h :=
    J.superset_covering (S := Presheaf.equalizerSieve p.2 q.2)
      (fun _ g hg => by
        have h₁ : p.1 = q.1 := by simpa using congrArg Prod.fst h
        simp only [Presheaf.equalizerSieve_apply] at hg ⊢
        exact Prod.ext (by simp [h₁]) (by simpa using hg))
      (Presheaf.equalizerSieve_mem J η p.2 q.2 (by simpa using congrArg Prod.snd h))

/-- Pairing with parameters keeps local surjectivity. -/
theorem isLocallySurjective_pairMap (A : Cᵒᵖ ⥤ Type w) {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)
    [Presheaf.IsLocallySurjective J η] : Presheaf.IsLocallySurjective J (pairMap A η) where
  imageSieve_mem {T} p :=
    J.superset_covering (S := Presheaf.imageSieve η p.2)
      (fun _ g ⟨x, hx⟩ => ⟨(A.map g.op p.1, x), by simp [hx]⟩)
      (Presheaf.imageSieve_mem J η p.2)

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- Pairing the map to the associated sheaf with parameters is inverted by sheafification. -/
theorem W_pairMap (A F : Cᵒᵖ ⥤ Type w) : J.W (pairMap A (toSheafify J F)) :=
  have := isLocallyInjective_pairMap (J := J) A (toSheafify J F)
  have := isLocallySurjective_pairMap (J := J) A (toSheafify J F)
  J.W_of_isLocallyBijective _

/-- A map to a sheaf from pairs of a parameter and a section, extended to the associated sheaf. -/
noncomputable def pairLift {A F G : Cᵒᵖ ⥤ Type w} (hG : Presheaf.IsSheaf J G)
    (f : pairPresheaf A F ⟶ G) : pairPresheaf A (sheafify J F) ⟶ G :=
  ((W_pairMap (J := J) A F G hG).2 f).choose

/-- The extension on a section of the presheaf. -/
theorem pairLift_apply {A F G : Cᵒᵖ ⥤ Type w} (hG : Presheaf.IsSheaf J G)
    (f : pairPresheaf A F ⟶ G) {T : Cᵒᵖ} (a : A.obj T) (x : F.obj T) :
    (pairLift hG f).app T (a, (toSheafify J F).app T x) = f.app T (a, x) := by
  have h := congrArg (fun m => m.app T (a, x)) ((W_pairMap (J := J) A F G hG).2 f).choose_spec
  simpa [pairLift] using h

/-- Maps to a sheaf agree when they agree on the sections of the presheaf. -/
theorem pair_ext {A F G : Cᵒᵖ ⥤ Type w} (hG : Presheaf.IsSheaf J G)
    {f g : pairPresheaf A (sheafify J F) ⟶ G}
    (h : ∀ (T : Cᵒᵖ) (a : A.obj T) (x : F.obj T),
      f.app T (a, (toSheafify J F).app T x) = g.app T (a, (toSheafify J F).app T x)) : f = g :=
  (W_pairMap (J := J) A F G hG).1
    (NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _ fun p => by
      simpa using h T p.1 p.2))

end FurtherTheory.QuasiSmooth

import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.TwoCat
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# The ends of the equivalences in a linear 2-category

Both the source and the target are strict 2-functors from the 2-category of equivalences of `B` to
`B`, with the constant equivalences as a common section, and all three are equivalences.

## Main results

* `FurtherNotions.PathGray.source`, `FurtherNotions.PathGray.target`, `FurtherNotions.PathGray.constant`: the
  2-functors.
* `FurtherNotions.PathGray.isEquivalence_source`, `FurtherNotions.PathGray.isEquivalence_target`,
  `FurtherNotions.PathGray.isEquivalence_constant`: they are equivalences.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] (B : LinearTwoCat.{w, u} k)

/-- The source of an equivalence, as a 2-functor. -/
def source : LinearTwoFun (pathTwoCat B) B Path.src where
  map _ _ :=
    { obj := fun f => Path.Hom.src f
      map := fun η => η.1.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The target of an equivalence, as a 2-functor. -/
def target : LinearTwoFun (pathTwoCat B) B Path.tgt where
  map _ _ :=
    { obj := fun f => Path.Hom.tgt f
      map := fun η => η.1.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {B}

/-- The constant equivalence at an object. -/
@[simps]
def constObj (b : B) : Path B := ⟨b, b, 𝟙 b, IsEquivalence.id b⟩

/-- The constant square on a 1-morphism. -/
@[simps]
def constHom {a b : B} (f : a ⟶ b) : constObj a ⟶ constObj b := ⟨f, f, idNat f⟩

/-- The composite of transports between equal squares does not change the components. -/
theorem eq_conj {x y : Path B} {f f' g g' : x ⟶ y} (hf : f = f') (hg : g' = g)
    {η : f ⟶ g} {θ : f' ⟶ g'} (hs : cell η.1.1 = cell θ.1.1) (ht : cell η.1.2 = cell θ.1.2) :
    η = eqToHom hf ≫ θ ≫ eqToHom hg := by
  subst hf hg
  simpa using Path.Hom.hom_ext (eq_of_cell hs) (eq_of_cell ht)

variable (B)

/-- The constant equivalences, as a 2-functor. -/
def constant : LinearTwoFun B (pathTwoCat B) constObj where
  map _ _ :=
    { obj := constHom
      map := fun η => Path.Hom.homMk η η (LegsComm.idNat η)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id a := Path.Hom.ext_legsComm (σ := 𝟙 (𝟙 a)) (τ := 𝟙 (𝟙 a)) (by
    change LegsComm (idNat (𝟙 a)) (λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm) _ _
    simp [LegsComm, idNat]) rfl rfl rfl rfl
  map_comp p q := Path.Hom.ext_legsComm (σ := 𝟙 (p ≫ q)) (τ := 𝟙 (p ≫ q)) (by
    change LegsComm (idNat (p ≫ q)) (sqVPaste (idNat p) (idNat q)) _ _
    simp [LegsComm, sqVPaste, idNat]) rfl rfl rfl rfl
  map_whiskerLeft _ _ _ _ := eq_conj _ _ rfl rfl
  map_whiskerRight _ _ := eq_conj _ _ rfl rfl

/-- The source is an equivalence. -/
theorem isEquivalence_source : (source B).IsEquivalence := by
  refine ⟨fun x y => ?_, fun b => ⟨constObj b, ⟨Bicategory.Equivalence.id b⟩⟩⟩
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := x.isEquivalence
  let E := precompEquivalenceOfIso η ε y.tgt
  exact
    { faithful := ⟨fun {f _ θ θ'} h => Path.Hom.hom_ext h (E.functor.map_injective
        ((cancel_epi (Path.Hom.iso f).hom).1
          (θ.2.symm.trans ((congrArg (fun a => a ▷ y.mor ≫ _) h).trans θ'.2))))⟩
      full := ⟨fun {f f'} θ => by
        obtain ⟨τ, hτ⟩ := E.functor.map_surjective
          ((Path.Hom.iso f).inv ≫ θ ▷ y.mor ≫ (Path.Hom.iso f').hom)
        exact ⟨Path.Hom.homMk θ τ ((Iso.inv_comp_eq _).1 hτ.symm), rfl⟩⟩
      essSurj := ⟨fun s => ⟨⟨s, E.functor.objPreimage (s ≫ y.mor),
        (E.functor.objObjPreimageIso (s ≫ y.mor)).symm⟩, ⟨Iso.refl _⟩⟩⟩ }

/-- The target is an equivalence. -/
theorem isEquivalence_target : (target B).IsEquivalence := by
  refine ⟨fun x y => ?_, fun b => ⟨constObj b, ⟨Bicategory.Equivalence.id b⟩⟩⟩
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := y.isEquivalence
  let E := postcompEquivalenceOfIso η ε x.src
  exact
    { faithful := ⟨fun {_ f θ θ'} h => Path.Hom.hom_ext (E.functor.map_injective
        ((cancel_mono (Path.Hom.iso f).hom).1
          (θ.2.trans ((congrArg (fun a => _ ≫ x.mor ◁ a) h).trans θ'.2.symm)))) h⟩
      full := ⟨fun {f f'} θ => by
        obtain ⟨σ, hσ⟩ := E.functor.map_surjective
          ((Path.Hom.iso f).hom ≫ x.mor ◁ θ ≫ (Path.Hom.iso f').inv)
        exact ⟨Path.Hom.homMk σ θ ((Iso.eq_comp_inv _).1 (hσ.trans (Category.assoc _ _ _).symm)),
          rfl⟩⟩
      essSurj := ⟨fun t => ⟨⟨E.functor.objPreimage (x.mor ≫ t), t,
        E.functor.objObjPreimageIso (x.mor ≫ t)⟩, ⟨Iso.refl _⟩⟩⟩ }

/-- The constant equivalences are all of them up to equivalence. -/
theorem isEquivalence_constant : (constant B).IsEquivalence := by
  have h := isEquivalence_source B
  refine ⟨fun a b => ?_, fun x => ⟨x.src, ShortProofs.HigherFusion.nonempty_equivalence_of_map
    (ShortProofs.WeakEquivalence.toPseudofunctor (source B)) h.1 (Bicategory.Equivalence.id x.src)⟩⟩
  have := h.1 (constObj a) (constObj b)
  have : ((constant B).map a b ⋙ (source B).map _ _).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  exact Functor.isEquivalence_of_comp_right _ ((source B).map (constObj a) (constObj b))

end FurtherNotions.PathGray

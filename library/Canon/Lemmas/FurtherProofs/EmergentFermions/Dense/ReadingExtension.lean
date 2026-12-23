/-
Pseudofunctors on given objects extend to the objects with covered readings.
-/
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.OverTransformation
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingTrans
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Extension of pseudofunctors by readings

Let `K` be a linear pseudofunctor to `D` on the values of `J : B ⥤ᵖ M`. If every object of `M` has a
reading that the given objects cover, then `K` extends to `M`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Reading.IsCovered`: covered readings.
* `FurtherProofs.EmergentFermions.Reading.isEquivalence_coveredSource`: their 1- and 2-morphisms
  are those of the objects that are read.
* `FurtherProofs.EmergentFermions.exists_extension_of_covered`: the extension.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

/-- The transformation from a homomorphism to the image of its lift. -/
def CategoryTheory.Pseudofunctor.Ends.trans {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {C : Type u₃} [Bicategory.{w₃, v₃} C] {F : A ⥤ᵖ D} {G : C ⥤ᵖ D}
    [∀ a b : A, (F.mapFunctor a b).IsEquivalence] (E : Pseudofunctor.Ends F G) :
    G ⟶ E.lift.comp F where
  app := E.app
  naturality := E.square
  naturality_naturality η := E.overCell_map₂ η
  naturality_id a := Pseudofunctor.overCell_idOver_iff.1 (E.overCell_mapId a)
  naturality_comp f g := Pseudofunctor.overCell_compOver_iff.1 (E.overCell_mapComp f g)

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]

section Legs

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] {a a' b b' : M} {x : a ⟶ b} {x' : a' ⟶ b'} {u u' : a ⟶ a'} {v v' : b ⟶ b'}
  {n : u ≫ x' ≅ x ≫ v} {m : u' ≫ x' ≅ x ≫ v'}

include k in
/-- Sums of 2-morphisms that commute with squares. -/
theorem legsComm_add {s t : u ⟶ u'} {s' t' : v ⟶ v'} (h : LegsComm n m s s')
    (h' : LegsComm n m t t') : LegsComm n m (s + t) (s' + t') := by
  rw [LegsComm, LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, h, h',
    LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]

/-- Multiples of 2-morphisms that commute with squares. -/
theorem legsComm_smul (r : k) {s : u ⟶ u'} {s' : v ⟶ v'} (h : LegsComm n m s s') :
    LegsComm n m (r • s) (r • s') := by
  rw [LegsComm, LocallyLinear.smul_whiskerRight, Linear.smul_comp, h,
    LocallyLinear.whiskerLeft_smul, Linear.comp_smul]

end Legs

namespace Reading

variable {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D} [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)]

/-- A reading that the given objects cover. -/
def IsCovered (P : Reading K) : Prop :=
  ∃ c : ObjectCover (ofObject K) P, c.Splits (source K) ∧ c.Splits (target K)

variable (K) in
/-- The bicategory of covered readings. -/
abbrev Covered := InducedBicategory (Reading K) (Subtype.val : {P : Reading K // IsCovered P} → _)

variable (K) in
/-- The objects that are read by covered readings. -/
abbrev coveredSource : Covered K ⥤ᵖ M := InducedBicategory.forget.toPseudofunctor.comp (source K)

variable (K) in
/-- The images of covered readings. -/
abbrev coveredTarget : Covered K ⥤ᵖ D := InducedBicategory.forget.toPseudofunctor.comp (target K)

variable (k : Type w) [Field k] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

include k in
/-- 1- and 2-morphisms of covered readings are those of the objects that are read. -/
theorem isEquivalence_coveredSource (hK : ∀ i j, (K.map i j).Additive)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (P Q : Covered K) : ((coveredSource K).mapFunctor P Q).IsEquivalence := by
  obtain ⟨c, hc, hc'⟩ := P.2
  obtain ⟨d, -, hd⟩ := Q.2
  exact
    { faithful := ⟨fun {f g s t} h => InducedBicategory.hom₂_ext (cell_ext k c hc' h)⟩
      full := ⟨fun {f g} u => by
        obtain ⟨s, hs⟩ := exists_cell_map_eq k c hc' (f := f.hom) (g := g.hom) u
        exact ⟨⟨s⟩, hs⟩⟩
      essSurj := ⟨fun g => by
        obtain ⟨f, hf⟩ := exists_hom k c hc' hc (additive_point k d hd hK) hD g
        exact ⟨InducedBicategory.mkHom f, ⟨eqToIso hf⟩⟩⟩ }

include k in
/-- 2-morphisms of readings can be added. -/
theorem exists_add {P Q : Reading K} (hQ : ∀ i, (Q.point i).Additive) {f g : P ⟶ Q}
    (s t : f ⟶ g) : ∃ u : f ⟶ g, Cell.map u = Cell.map s + Cell.map t ∧
      Cell.image u = Cell.image s + Cell.image t :=
  ⟨⟨Cell.map s + Cell.map t, Cell.image s + Cell.image t, fun {i} x => by
    have := hQ i
    rw [LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Cell.comm, Cell.comm,
      LocallyLinear.whiskerLeft_add (k := k), CategoryTheory.Functor.map_add,
      Preadditive.comp_add]⟩, rfl, rfl⟩

/-- 2-morphisms of readings can be multiplied with scalars. -/
theorem exists_smul {P Q : Reading K} (hQ : ∀ i, (Q.point i).Linear k) {f g : P ⟶ Q} (r : k)
    (s : f ⟶ g) : ∃ u : f ⟶ g, Cell.map u = r • Cell.map s ∧ Cell.image u = r • Cell.image s :=
  ⟨⟨r • Cell.map s, r • Cell.image s, fun {i} x => by
    have := hQ i
    rw [LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Cell.comm,
      LocallyLinear.whiskerLeft_smul, CategoryTheory.Functor.map_smul, Linear.comp_smul]⟩, rfl, rfl⟩

/-- The given objects are covered. -/
theorem isCovered_ofObject (i : ι) : IsCovered (ofObject K i) :=
  ⟨{ index := Unit
     obj := fun _ => i
     point := fun _ => 𝟙 _
     back := fun _ => 𝟙 _
     sec := fun _ => (λ_ (𝟙 (ofObject K i))).inv
     ret := fun _ => (λ_ (𝟙 (ofObject K i))).hom }, by
    simp [ObjectCover.Splits, ObjectCover.part]
    rfl, by
    simp [ObjectCover.Splits, ObjectCover.part]
    rfl⟩

end Reading

open Reading

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D] {B : Type u₃} [Bicategory.{w₃, v₃} B] {J : B ⥤ᵖ M}
  (K : ObjectFunctor J.obj D)

include k in
/-- **Extension of pseudofunctors** from given objects to the objects with covered readings. -/
theorem exists_extension_of_covered (hK : ∀ i j, (K.map i j).Additive)
    (hK' : ∀ i j, (K.map i j).Linear k) (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))
    [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (hM : ∀ X : M, ∃ P : Reading K, IsCovered P ∧ Nonempty (Bicategory.Equivalence X P.obj)) :
    ∃ (G : M ⥤ᵖ D) (τ : K.along ⟶ J.comp G), G.LocallyLinear k ∧
      ∀ b, Bicategory.IsEquivalence (τ.app b) := by
  have := isEquivalence_coveredSource k hK hD
  choose P hP e using hM
  let E : Pseudofunctor.Ends (coveredSource K) (Pseudofunctor.id M) :=
    { obj := fun X => ⟨P X, hP X⟩
      app := fun X => (e X).some.hom
      isEquivalence := fun X => ⟨(e X).some.inv, ⟨(e X).some.unit⟩, ⟨(e X).some.counit⟩⟩ }
  let L : M ⥤ᵖ Reading K := E.lift.comp InducedBicategory.forget.toPseudofunctor
  have hε : ∃ ε : J ⟶ (J.comp L).comp (source K), ∀ b, Bicategory.IsEquivalence (ε.app b) := by
    have h : ∃ ε : J.comp (Pseudofunctor.id M) ⟶ J.comp (E.lift.comp (coveredSource K)),
        ∀ b, Bicategory.IsEquivalence (ε.app b) :=
      ⟨Pseudofunctor.StrongTrans.preWhisker J E.trans, fun b => E.isEquivalence (J.obj b)⟩
    rwa [Pseudofunctor.comp_id, ← Pseudofunctor.comp_assoc, ← Pseudofunctor.comp_assoc,
      Pseudofunctor.comp_assoc J] at h
  obtain ⟨ε, hε⟩ := hε
  obtain ⟨τ, hτ⟩ := exists_trans ε
  have hτ' (b : B) : Bicategory.IsEquivalence (τ.app b) := by
    let X : Covered K := ⟨ofObject K b, isCovered_ofObject b⟩
    let p : X ⟶ E.obj (J.obj b) := InducedBicategory.mkHom (ofPoint (P (J.obj b)) (ε.app b))
    have hid (X : M) : Bicategory.IsEquivalence (𝟙 X) := ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
    have hp : Bicategory.IsEquivalence p := (coveredSource K).isEquivalence_of_over
      (hid _) (hid _) (hε b) (ρ_ _ ≪≫ (λ_ _).symm)
    obtain ⟨q, ⟨u⟩, ⟨v⟩⟩ := hp
    rw [hτ b]
    exact ⟨(coveredTarget K).map q, ⟨(coveredTarget K).map₂Iso u⟩,
      ⟨(coveredTarget K).map₂Iso v⟩⟩
  have h : ∃ τ : K.along ⟶ J.comp (L.comp (target K)), ∀ b, Bicategory.IsEquivalence (τ.app b) := by
    rw [← Pseudofunctor.comp_assoc]
    exact ⟨τ, hτ'⟩
  obtain ⟨τ, hτ⟩ := h
  refine ⟨L.comp (target K), τ, ⟨fun {X Y f g} η θ => ?_, fun {X Y f g} r η => ?_⟩, hτ⟩
  · obtain ⟨c, -, hc⟩ := hP Y
    obtain ⟨u, hu, hu'⟩ := exists_add k (additive_point k c hc hK) (E.lift.map₂ η).hom
      (E.lift.map₂ θ).hom
    have h : E.lift.map₂ (η + θ) = ⟨u⟩ := Pseudofunctor.OverCell.unique (E.isEquivalence X)
      (E.overCell_map₂ (η + θ)) ((legsComm_add k (E.overCell_map₂ η) (E.overCell_map₂ θ)).of_eq
        rfl hu.symm) rfl
    exact (congrArg (fun z => Cell.image z.hom) h).trans hu'
  · obtain ⟨c, -, hc⟩ := hP Y
    obtain ⟨u, hu, hu'⟩ := exists_smul k (linear_point k c hc hK') r (E.lift.map₂ η).hom
    have h : E.lift.map₂ (r • η) = ⟨u⟩ := Pseudofunctor.OverCell.unique (E.isEquivalence X)
      (E.overCell_map₂ (r • η)) ((legsComm_smul k r (E.overCell_map₂ η)).of_eq rfl hu.symm) rfl
    exact (congrArg (fun z => Cell.image z.hom) h).trans hu'

end FurtherProofs.EmergentFermions

end

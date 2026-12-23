/-
Associators, unitors and braidings of a tensor product on a bicategory by their components.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Total

/-!
# Structure equivalences by their components

An associator for a tensor product `T : M × M ⥤ᵖ M` is an adjoint equivalence between two
homomorphisms on `(M × M) × M`.  Here it is given by its components at objects and 1-morphisms, with
the laws written out in terms of `T`; in the same way the unitors and the braidings.

## Main definitions

* `AssocData T`, `LeftData T I`, `RightData T I`, `BraidData T`: the components of an associator, of
  the unitors for a unit object `I` and of a braiding.
* `AssocData.IsLawful` and its analogues: the laws of the components.
* `AssocData.toEquivalence`, `AssocData.ofEquivalence` and their analogues: equivalences and their
  components.
* `AssocData.mk_rules` and its analogues: the components as operations on cells with boundaries.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M] (T : M × M ⥤ᵖ M)

/-- The tensor product of two 2-morphisms. -/
abbrev tensorCell {a b a' b' : M} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g') :
    T.map (f ×ₘ g) ⟶ T.map (f' ×ₘ g') :=
  T.map₂ (η ×ₘ θ)

/-- Two 1-morphisms, as a 1-morphism of the square of `M`. -/
abbrev homPair {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') : (A, B) ⟶ (A', B') :=
  f ×ₘ g

/-- Two 2-morphisms, as a 2-morphism of the square of `M`. -/
abbrev cellPair {A B A' B' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') :
    homPair f g ⟶ homPair f' g' :=
  η ×ₘ θ

/-- Three 1-morphisms, as a 1-morphism of the cube of `M`. -/
abbrev homTriple {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ((A, B), C) ⟶ ((A', B'), C') :=
  (f ×ₘ g) ×ₘ h

/-- Three 2-morphisms, as a 2-morphism of the cube of `M`. -/
abbrev cellTriple {A B C A' B' C' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'} {h h' : C ⟶ C'}
    (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') : homTriple f g h ⟶ homTriple f' g' h' :=
  (η ×ₘ θ) ×ₘ ι

/-- The tensor product of two 1-morphisms, with its ends. -/
def TotalHom.tensor (x y : TotalHom M) : TotalHom M := ⟨T.map (x.hom ×ₘ y.hom)⟩

/-- The tensor product of two 2-morphisms, with its boundary. -/
def TotalCell.tensor (x y : TotalCell M) : TotalCell M := ⟨tensorCell T x.cell y.cell⟩

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙`, with its boundary. -/
def TotalIso.tensorId (a b : M) : TotalIso M := ⟨T.mapId (a, b)⟩

/-- `z` is the comparison of the tensor product of composites with the composite. -/
inductive TotalIso.IsTensorComp :
    TotalHom M → TotalHom M → TotalHom M → TotalHom M → TotalIso M → Prop
  | mk {a b c a' b' c' : M} (f : a ⟶ b) (f' : a' ⟶ b') (g : b ⟶ c) (g' : b' ⟶ c') :
    IsTensorComp ⟨f⟩ ⟨f'⟩ ⟨g⟩ ⟨g'⟩ ⟨T.mapComp (f ×ₘ f') (g ×ₘ g')⟩

/-- The comparison `(f ≫ g) ⊗ (f' ≫ g') ≅ (f ⊗ f') ≫ (g ⊗ g')`, with its boundary. -/
def TotalIso.tensorComp (x x' y y' : TotalHom M) : TotalIso M :=
  ofGraph (IsTensorComp T x x' y y') (leftUnitor x)

/-- The tensor product `T`, with boundaries, as operations on cells with boundaries. -/
theorem tensor_mk_rules :
    (∀ {a b a' b' : M} (f : a ⟶ b) (f' : a' ⟶ b'),
      TotalHom.mk (T.map (f ×ₘ f')) = .tensor T ⟨f⟩ ⟨f'⟩) ∧
    (∀ {a b a' b' : M} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (θ : f' ⟶ g'),
      TotalCell.mk (tensorCell T η θ) = .tensor T ⟨η⟩ ⟨θ⟩) ∧
    (∀ a b : M, TotalIso.mk (T.mapId (a, b)) = .tensorId T a b) ∧
    ∀ {a b c a' b' c' : M} (f : a ⟶ b) (f' : a' ⟶ b') (g : b ⟶ c) (g' : b' ⟶ c'),
      TotalIso.mk (T.mapComp (f ×ₘ f') (g ×ₘ g')) = .tensorComp T ⟨f⟩ ⟨f'⟩ ⟨g⟩ ⟨g'⟩ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun f f' g g' => (ofGraph_eq (.mk f f' g g') (by rintro _ ⟨⟩; rfl)).symm⟩

/-- The components of an associator for `T`. -/
structure AssocData where
  /-- `(A ⊗ B) ⊗ C ⟶ A ⊗ (B ⊗ C)`. -/
  app (A B C : M) : T.obj (T.obj (A, B), C) ⟶ T.obj (A, T.obj (B, C))
  /-- `A ⊗ (B ⊗ C) ⟶ (A ⊗ B) ⊗ C`. -/
  invApp (A B C : M) : T.obj (A, T.obj (B, C)) ⟶ T.obj (T.obj (A, B), C)
  /-- The naturality of `app`. -/
  nat {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    T.map (T.map (f ×ₘ g) ×ₘ h) ≫ app A' B' C' ≅ app A B C ≫ T.map (f ×ₘ T.map (g ×ₘ h))
  /-- The naturality of `invApp`. -/
  invNat {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    T.map (f ×ₘ T.map (g ×ₘ h)) ≫ invApp A' B' C' ≅ invApp A B C ≫ T.map (T.map (f ×ₘ g) ×ₘ h)
  /-- The unit of the equivalence. -/
  unit (A B C : M) : 𝟙 (T.obj (T.obj (A, B), C)) ≅ app A B C ≫ invApp A B C
  /-- The counit of the equivalence. -/
  counit (A B C : M) : invApp A B C ≫ app A B C ≅ 𝟙 (T.obj (A, T.obj (B, C)))

namespace AssocData

variable {T}

/-- The laws of the components of an associator for `T`: both families of 2-morphisms are natural
and respect identities and composites, the unit and the counit are modifications, and a triangle
identity holds. -/
structure IsLawful (d : AssocData T) : Prop where
  cell {A B C A' B' C' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'} {h h' : C ⟶ C'} (η : f ⟶ f')
    (θ : g ⟶ g') (ι : h ⟶ h') :
    tensorCell T (tensorCell T η θ) ι ▷ d.app A' B' C' ≫ (d.nat f' g' h').hom =
      (d.nat f g h).hom ≫ d.app A B C ◁ (tensorCell T η (tensorCell T θ ι))
  id (A B C : M) :
    (d.nat (𝟙 A) (𝟙 B) (𝟙 C)).hom ≫
      d.app A B C ◁ (tensorCell T (𝟙 (𝟙 A)) (tensorCell T (𝟙 (𝟙 B)) (𝟙 (𝟙 C))) ≫
      tensorCell T (𝟙 (𝟙 A)) (T.mapId (B, C)).hom ≫ (T.mapId (A, T.obj (B, C))).hom) =
      (tensorCell T (T.mapId (A, B)).hom (𝟙 (𝟙 C)) ≫
        (T.mapId (T.obj (A, B), C)).hom) ▷ d.app A B C ≫ (λ_ (d.app A B C)).hom ≫
        (ρ_ (d.app A B C)).inv
  comp {A B C A' B' C' A'' B'' C'' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') (h' : C' ⟶ C'') :
    (d.nat (f ≫ f') (g ≫ g') (h ≫ h')).hom ≫
      d.app A B C ◁ (tensorCell T (𝟙 (f ≫ f')) (tensorCell T (𝟙 (g ≫ g')) (𝟙 (h ≫ h'))) ≫
      tensorCell T (𝟙 (f ≫ f')) (T.mapComp (g ×ₘ h) (g' ×ₘ h')).hom ≫
      (T.mapComp (f ×ₘ T.map (g ×ₘ h)) (f' ×ₘ T.map (g' ×ₘ h'))).hom) =
      (tensorCell T (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom (𝟙 (h ≫ h')) ≫
        (T.mapComp (T.map (f ×ₘ g) ×ₘ h) (T.map (f' ×ₘ g') ×ₘ h')).hom) ▷ d.app A'' B'' C'' ≫
        (α_ (T.map (T.map (f ×ₘ g) ×ₘ h)) (T.map (T.map (f' ×ₘ g') ×ₘ h'))
        (d.app A'' B'' C'')).hom ≫ T.map (T.map (f ×ₘ g) ×ₘ h) ◁ (d.nat f' g' h').hom ≫
        (α_ (T.map (T.map (f ×ₘ g) ×ₘ h)) (d.app A' B' C') (T.map (f' ×ₘ T.map (g' ×ₘ h')))).inv ≫
        (d.nat f g h).hom ▷ (T.map (f' ×ₘ T.map (g' ×ₘ h'))) ≫
        (α_ (d.app A B C) (T.map (f ×ₘ T.map (g ×ₘ h))) (T.map (f' ×ₘ T.map (g' ×ₘ h')))).hom
  inv_cell {A B C A' B' C' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'} {h h' : C ⟶ C'} (η : f ⟶ f')
    (θ : g ⟶ g') (ι : h ⟶ h') :
    tensorCell T η (tensorCell T θ ι) ▷ d.invApp A' B' C' ≫ (d.invNat f' g' h').hom =
      (d.invNat f g h).hom ≫ d.invApp A B C ◁ (tensorCell T (tensorCell T η θ) ι)
  inv_id (A B C : M) :
    (d.invNat (𝟙 A) (𝟙 B) (𝟙 C)).hom ≫
      d.invApp A B C ◁ (tensorCell T (T.mapId (A, B)).hom (𝟙 (𝟙 C)) ≫
      (T.mapId (T.obj (A, B), C)).hom) =
      (tensorCell T (𝟙 (𝟙 A)) (tensorCell T (𝟙 (𝟙 B)) (𝟙 (𝟙 C))) ≫ tensorCell T (𝟙 (𝟙 A))
        (T.mapId (B, C)).hom ≫ (T.mapId (A, T.obj (B, C))).hom) ▷ d.invApp A B C ≫
        (λ_ (d.invApp A B C)).hom ≫ (ρ_ (d.invApp A B C)).inv
  inv_comp {A B C A' B' C' A'' B'' C'' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') (h' : C' ⟶ C'') :
    (d.invNat (f ≫ f') (g ≫ g') (h ≫ h')).hom ≫
      d.invApp A B C ◁ (tensorCell T (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom (𝟙 (h ≫ h')) ≫
      (T.mapComp (T.map (f ×ₘ g) ×ₘ h) (T.map (f' ×ₘ g') ×ₘ h')).hom) =
      (tensorCell T (𝟙 (f ≫ f')) (tensorCell T (𝟙 (g ≫ g')) (𝟙 (h ≫ h'))) ≫
        tensorCell T (𝟙 (f ≫ f')) (T.mapComp (g ×ₘ h) (g' ×ₘ h')).hom ≫
        (T.mapComp (f ×ₘ T.map (g ×ₘ h)) (f' ×ₘ T.map (g' ×ₘ h'))).hom) ▷ d.invApp A'' B'' C'' ≫
        (α_ (T.map (f ×ₘ T.map (g ×ₘ h))) (T.map (f' ×ₘ T.map (g' ×ₘ h')))
        (d.invApp A'' B'' C'')).hom ≫ T.map (f ×ₘ T.map (g ×ₘ h)) ◁ (d.invNat f' g' h').hom ≫
        (α_ (T.map (f ×ₘ T.map (g ×ₘ h))) (d.invApp A' B' C')
        (T.map (T.map (f' ×ₘ g') ×ₘ h'))).inv ≫
        (d.invNat f g h).hom ▷ (T.map (T.map (f' ×ₘ g') ×ₘ h')) ≫
        (α_ (d.invApp A B C) (T.map (T.map (f ×ₘ g) ×ₘ h)) (T.map (T.map (f' ×ₘ g') ×ₘ h'))).hom
  unit_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    T.map (T.map (f ×ₘ g) ×ₘ h) ◁ (d.unit A' B' C').hom ≫
      (pasteNat (d.nat f g h) (d.invNat f g h)).hom =
      (idNat (T.map (T.map (f ×ₘ g) ×ₘ h))).hom ≫ (d.unit A B C).hom ▷ (T.map (T.map (f ×ₘ g) ×ₘ h))
  counit_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    T.map (f ×ₘ T.map (g ×ₘ h)) ◁ (d.counit A' B' C').hom ≫
      (idNat (T.map (f ×ₘ T.map (g ×ₘ h)))).hom =
      (pasteNat (d.invNat f g h) (d.nat f g h)).hom ≫
        (d.counit A B C).hom ▷ (T.map (f ×ₘ T.map (g ×ₘ h)))
  left_triangle (A B C : M) :
    leftZigzag (d.unit A B C).hom (d.counit A B C).hom = (λ_ (d.app A B C)).hom ≫
      (ρ_ (d.app A B C)).inv

variable {d : AssocData T} (hd : d.IsLawful)

/-- The transformation with the given components. -/
def homTrans : tensorLeftAssoc T ⟶ tensorRightAssoc T where
  app X := d.app X.1.1 X.1.2 X.2
  naturality f := d.nat f.1.1 f.1.2 f.2
  naturality_naturality η := hd.cell η.1.1 η.1.2 η.2
  naturality_id X := hd.id X.1.1 X.1.2 X.2
  naturality_comp f g := hd.comp f.1.1 f.1.2 f.2 g.1.1 g.1.2 g.2

/-- The transformation in the other direction. -/
def invTrans : tensorRightAssoc T ⟶ tensorLeftAssoc T where
  app X := d.invApp X.1.1 X.1.2 X.2
  naturality f := d.invNat f.1.1 f.1.2 f.2
  naturality_naturality η := hd.inv_cell η.1.1 η.1.2 η.2
  naturality_id X := hd.inv_id X.1.1 X.1.2 X.2
  naturality_comp f g := hd.inv_comp f.1.1 f.1.2 f.2 g.1.1 g.1.2 g.2

/-- The equivalence with the given components. -/
def toEquivalence : Bicategory.Equivalence (tensorLeftAssoc T) (tensorRightAssoc T) where
  hom := homTrans hd
  inv := invTrans hd
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => d.unit X.1.1 X.1.2 X.2)
    fun f => hd.unit_naturality f.1.1 f.1.2 f.2
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => d.counit X.1.1 X.1.2 X.2)
    fun f => hd.counit_naturality f.1.1 f.1.2 f.2
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
    hd.left_triangle X.1.1 X.1.2 X.2)

/-- The components of an equivalence. -/
def ofEquivalence (e : Bicategory.Equivalence (tensorLeftAssoc T) (tensorRightAssoc T)) :
    AssocData T where
  app A B C := e.hom.app ((A, B), C)
  invApp A B C := e.inv.app ((A, B), C)
  nat f g h := e.hom.naturality (homTriple f g h)
  invNat f g h := e.inv.naturality (homTriple f g h)
  unit A B C :=
    { hom := e.unit.hom.as.app ((A, B), C)
      inv := e.unit.inv.as.app ((A, B), C)
      hom_inv_id := congrArg (fun m => m.as.app ((A, B), C)) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app ((A, B), C)) e.unit.inv_hom_id }
  counit A B C :=
    { hom := e.counit.hom.as.app ((A, B), C)
      inv := e.counit.inv.as.app ((A, B), C)
      hom_inv_id := congrArg (fun m => m.as.app ((A, B), C)) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app ((A, B), C)) e.counit.inv_hom_id }

/-- The components of an equivalence satisfy the laws. -/
theorem isLawful_ofEquivalence
    (e : Bicategory.Equivalence (tensorLeftAssoc T) (tensorRightAssoc T)) :
    (ofEquivalence e).IsLawful where
  cell η θ ι := e.hom.naturality_naturality (cellTriple η θ ι)
  id A B C := e.hom.naturality_id ((A, B), C)
  comp f g h f' g' h' := e.hom.naturality_comp (homTriple f g h) (homTriple f' g' h')
  inv_cell η θ ι := e.inv.naturality_naturality (cellTriple η θ ι)
  inv_id A B C := e.inv.naturality_id ((A, B), C)
  inv_comp f g h f' g' h' := e.inv.naturality_comp (homTriple f g h) (homTriple f' g' h')
  unit_naturality f g h := e.unit.hom.as.naturality (homTriple f g h)
  counit_naturality f g h := e.counit.hom.as.naturality (homTriple f g h)
  left_triangle A B C := (e.appAdjunction ((A, B), C)).left_triangle

/-! The components, with their boundaries. -/

variable (d : AssocData T)

/-- The component at objects. -/
def totalApp (A B C : M) : TotalHom M := ⟨d.app A B C⟩

/-- The component in the other direction. -/
def totalInvApp (A B C : M) : TotalHom M := ⟨d.invApp A B C⟩

/-- The naturality 2-morphism. -/
def totalNat (x y z : TotalHom M) : TotalIso M := ⟨d.nat x.hom y.hom z.hom⟩

/-- The naturality 2-morphism in the other direction. -/
def totalInvNat (x y z : TotalHom M) : TotalIso M := ⟨d.invNat x.hom y.hom z.hom⟩

/-- The unit. -/
def totalUnit (A B C : M) : TotalIso M := ⟨d.unit A B C⟩

/-- The counit. -/
def totalCounit (A B C : M) : TotalIso M := ⟨d.counit A B C⟩

/-- The components, with their boundaries, are operations on cells with boundaries. -/
theorem mk_rules :
    (∀ A B C : M, TotalHom.mk (d.app A B C) = d.totalApp A B C) ∧
    (∀ A B C : M, TotalHom.mk (d.invApp A B C) = d.totalInvApp A B C) ∧
    (∀ {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
      TotalIso.mk (d.nat f g h) = d.totalNat ⟨f⟩ ⟨g⟩ ⟨h⟩) ∧
    (∀ {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
      TotalIso.mk (d.invNat f g h) = d.totalInvNat ⟨f⟩ ⟨g⟩ ⟨h⟩) ∧
    (∀ A B C : M, TotalIso.mk (d.unit A B C) = d.totalUnit A B C) ∧
    ∀ A B C : M, TotalIso.mk (d.counit A B C) = d.totalCounit A B C :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

end AssocData

/-- The components of a left unitor for `T` with the unit object `I`. -/
structure LeftData (I : M) where
  /-- `I ⊗ A ⟶ A`. -/
  app (A : M) : T.obj (I, A) ⟶ A
  /-- `A ⟶ I ⊗ A`. -/
  invApp (A : M) : A ⟶ T.obj (I, A)
  /-- The naturality of `app`. -/
  nat {A A' : M} (f : A ⟶ A') :
    T.map (𝟙 I ×ₘ f) ≫ app A' ≅ app A ≫ f
  /-- The naturality of `invApp`. -/
  invNat {A A' : M} (f : A ⟶ A') :
    f ≫ invApp A' ≅ invApp A ≫ T.map (𝟙 I ×ₘ f)
  /-- The unit of the equivalence. -/
  unit (A : M) : 𝟙 (T.obj (I, A)) ≅ app A ≫ invApp A
  /-- The counit of the equivalence. -/
  counit (A : M) : invApp A ≫ app A ≅ 𝟙 A

namespace LeftData

variable {T} {I : M}

/-- The laws of the components of a left unitor for `T` with the unit object `I`: both families of
2-morphisms are natural and respect identities and composites, the unit and the counit are
modifications, and a triangle identity holds. -/
structure IsLawful (d : LeftData T I) : Prop where
  cell {A A' : M} {f f' : A ⟶ A'} (η : f ⟶ f') :
    tensorCell T (𝟙 (𝟙 I)) η ▷ d.app A' ≫ (d.nat f').hom =
      (d.nat f).hom ≫ d.app A ◁ η
  id (A : M) :
    (d.nat (𝟙 A)).hom ≫ d.app A ◁ (𝟙 (𝟙 A)) =
      (tensorCell T (𝟙 (𝟙 I)) (𝟙 (𝟙 A)) ≫ (T.mapId (I, A)).hom) ▷ d.app A ≫ (λ_ (d.app A)).hom ≫
        (ρ_ (d.app A)).inv
  comp {A A' A'' : M} (f : A ⟶ A') (f' : A' ⟶ A'') :
    (d.nat (f ≫ f')).hom ≫ d.app A ◁ (𝟙 (f ≫ f')) =
      (tensorCell T (ρ_ (𝟙 I)).inv (𝟙 (f ≫ f')) ≫
        (T.mapComp (𝟙 I ×ₘ f) (𝟙 I ×ₘ f')).hom) ▷ d.app A'' ≫
        (α_ (T.map (𝟙 I ×ₘ f)) (T.map (𝟙 I ×ₘ f')) (d.app A'')).hom ≫
        T.map (𝟙 I ×ₘ f) ◁ (d.nat f').hom ≫ (α_ (T.map (𝟙 I ×ₘ f)) (d.app A') f').inv ≫
        (d.nat f).hom ▷ f' ≫ (α_ (d.app A) f f').hom
  inv_cell {A A' : M} {f f' : A ⟶ A'} (η : f ⟶ f') :
    η ▷ d.invApp A' ≫ (d.invNat f').hom =
      (d.invNat f).hom ≫ d.invApp A ◁ (tensorCell T (𝟙 (𝟙 I)) η)
  inv_id (A : M) :
    (d.invNat (𝟙 A)).hom ≫ d.invApp A ◁ (tensorCell T (𝟙 (𝟙 I)) (𝟙 (𝟙 A)) ≫ (T.mapId (I, A)).hom) =
      (𝟙 (𝟙 A)) ▷ d.invApp A ≫ (λ_ (d.invApp A)).hom ≫ (ρ_ (d.invApp A)).inv
  inv_comp {A A' A'' : M} (f : A ⟶ A') (f' : A' ⟶ A'') :
    (d.invNat (f ≫ f')).hom ≫
      d.invApp A ◁ (tensorCell T (ρ_ (𝟙 I)).inv (𝟙 (f ≫ f')) ≫
      (T.mapComp (𝟙 I ×ₘ f) (𝟙 I ×ₘ f')).hom) =
      (𝟙 (f ≫ f')) ▷ d.invApp A'' ≫ (α_ f f' (d.invApp A'')).hom ≫ f ◁ (d.invNat f').hom ≫
        (α_ f (d.invApp A') (T.map (𝟙 I ×ₘ f'))).inv ≫ (d.invNat f).hom ▷ (T.map (𝟙 I ×ₘ f')) ≫
        (α_ (d.invApp A) (T.map (𝟙 I ×ₘ f)) (T.map (𝟙 I ×ₘ f'))).hom
  unit_naturality {A A' : M} (f : A ⟶ A') :
    T.map (𝟙 I ×ₘ f) ◁ (d.unit A').hom ≫ (pasteNat (d.nat f) (d.invNat f)).hom =
      (idNat (T.map (𝟙 I ×ₘ f))).hom ≫ (d.unit A).hom ▷ (T.map (𝟙 I ×ₘ f))
  counit_naturality {A A' : M} (f : A ⟶ A') :
    f ◁ (d.counit A').hom ≫ (idNat f).hom =
      (pasteNat (d.invNat f) (d.nat f)).hom ≫ (d.counit A).hom ▷ f
  left_triangle (A : M) :
    leftZigzag (d.unit A).hom (d.counit A).hom = (λ_ (d.app A)).hom ≫ (ρ_ (d.app A)).inv

variable {d : LeftData T I} (hd : d.IsLawful)

/-- The transformation with the given components. -/
def homTrans : (Bicategory.Prod.sectR I M).toPseudofunctor.comp T ⟶ Pseudofunctor.id M where
  app X := d.app X
  naturality f := d.nat f
  naturality_naturality η := hd.cell η
  naturality_id X := hd.id X
  naturality_comp f g := hd.comp f g

/-- The transformation in the other direction. -/
def invTrans : Pseudofunctor.id M ⟶ (Bicategory.Prod.sectR I M).toPseudofunctor.comp T where
  app X := d.invApp X
  naturality f := d.invNat f
  naturality_naturality η := hd.inv_cell η
  naturality_id X := hd.inv_id X
  naturality_comp f g := hd.inv_comp f g

/-- The equivalence with the given components. -/
def toEquivalence :
    Bicategory.Equivalence ((Bicategory.Prod.sectR I M).toPseudofunctor.comp T)
      (Pseudofunctor.id M) where
  hom := homTrans hd
  inv := invTrans hd
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => d.unit X)
    fun f => hd.unit_naturality f
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => d.counit X)
    fun f => hd.counit_naturality f
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
    hd.left_triangle X)

/-- The components of an equivalence. -/
def ofEquivalence
    (e : Bicategory.Equivalence ((Bicategory.Prod.sectR I M).toPseudofunctor.comp T)
      (Pseudofunctor.id M)) :
    LeftData T I where
  app A := e.hom.app A
  invApp A := e.inv.app A
  nat f := e.hom.naturality f
  invNat f := e.inv.naturality f
  unit A :=
    { hom := e.unit.hom.as.app A
      inv := e.unit.inv.as.app A
      hom_inv_id := congrArg (fun m => m.as.app A) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app A) e.unit.inv_hom_id }
  counit A :=
    { hom := e.counit.hom.as.app A
      inv := e.counit.inv.as.app A
      hom_inv_id := congrArg (fun m => m.as.app A) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app A) e.counit.inv_hom_id }

/-- The components of an equivalence satisfy the laws. -/
theorem isLawful_ofEquivalence
    (e : Bicategory.Equivalence ((Bicategory.Prod.sectR I M).toPseudofunctor.comp T)
      (Pseudofunctor.id M)) :
    (ofEquivalence e).IsLawful where
  cell η := e.hom.naturality_naturality η
  id A := e.hom.naturality_id A
  comp f f' := e.hom.naturality_comp f f'
  inv_cell η := e.inv.naturality_naturality η
  inv_id A := e.inv.naturality_id A
  inv_comp f f' := e.inv.naturality_comp f f'
  unit_naturality f := e.unit.hom.as.naturality f
  counit_naturality f := e.counit.hom.as.naturality f
  left_triangle A := (e.appAdjunction A).left_triangle

/-! The components, with their boundaries. -/

variable (d : LeftData T I)

/-- The component at objects. -/
def totalApp (A : M) : TotalHom M := ⟨d.app A⟩

/-- The component in the other direction. -/
def totalInvApp (A : M) : TotalHom M := ⟨d.invApp A⟩

/-- The naturality 2-morphism. -/
def totalNat (x : TotalHom M) : TotalIso M := ⟨d.nat x.hom⟩

/-- The naturality 2-morphism in the other direction. -/
def totalInvNat (x : TotalHom M) : TotalIso M := ⟨d.invNat x.hom⟩

/-- The unit. -/
def totalUnit (A : M) : TotalIso M := ⟨d.unit A⟩

/-- The counit. -/
def totalCounit (A : M) : TotalIso M := ⟨d.counit A⟩

/-- The components, with their boundaries, are operations on cells with boundaries. -/
theorem mk_rules :
    (∀ A : M, TotalHom.mk (d.app A) = d.totalApp A) ∧
    (∀ A : M, TotalHom.mk (d.invApp A) = d.totalInvApp A) ∧
    (∀ {A A' : M} (f : A ⟶ A'),
      TotalIso.mk (d.nat f) = d.totalNat ⟨f⟩) ∧
    (∀ {A A' : M} (f : A ⟶ A'),
      TotalIso.mk (d.invNat f) = d.totalInvNat ⟨f⟩) ∧
    (∀ A : M, TotalIso.mk (d.unit A) = d.totalUnit A) ∧
    ∀ A : M, TotalIso.mk (d.counit A) = d.totalCounit A :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end LeftData

/-- The components of a right unitor for `T` with the unit object `I`. -/
structure RightData (I : M) where
  /-- `A ⊗ I ⟶ A`. -/
  app (A : M) : T.obj (A, I) ⟶ A
  /-- `A ⟶ A ⊗ I`. -/
  invApp (A : M) : A ⟶ T.obj (A, I)
  /-- The naturality of `app`. -/
  nat {A A' : M} (f : A ⟶ A') :
    T.map (f ×ₘ 𝟙 I) ≫ app A' ≅ app A ≫ f
  /-- The naturality of `invApp`. -/
  invNat {A A' : M} (f : A ⟶ A') :
    f ≫ invApp A' ≅ invApp A ≫ T.map (f ×ₘ 𝟙 I)
  /-- The unit of the equivalence. -/
  unit (A : M) : 𝟙 (T.obj (A, I)) ≅ app A ≫ invApp A
  /-- The counit of the equivalence. -/
  counit (A : M) : invApp A ≫ app A ≅ 𝟙 A

namespace RightData

variable {T} {I : M}

/-- The laws of the components of a right unitor for `T` with the unit object `I`: both families of
2-morphisms are natural and respect identities and composites, the unit and the counit are
modifications, and a triangle identity holds. -/
structure IsLawful (d : RightData T I) : Prop where
  cell {A A' : M} {f f' : A ⟶ A'} (η : f ⟶ f') :
    tensorCell T η (𝟙 (𝟙 I)) ▷ d.app A' ≫ (d.nat f').hom =
      (d.nat f).hom ≫ d.app A ◁ η
  id (A : M) :
    (d.nat (𝟙 A)).hom ≫ d.app A ◁ (𝟙 (𝟙 A)) =
      (tensorCell T (𝟙 (𝟙 A)) (𝟙 (𝟙 I)) ≫ (T.mapId (A, I)).hom) ▷ d.app A ≫ (λ_ (d.app A)).hom ≫
        (ρ_ (d.app A)).inv
  comp {A A' A'' : M} (f : A ⟶ A') (f' : A' ⟶ A'') :
    (d.nat (f ≫ f')).hom ≫ d.app A ◁ (𝟙 (f ≫ f')) =
      (tensorCell T (𝟙 (f ≫ f')) (λ_ (𝟙 I)).inv ≫
        (T.mapComp (f ×ₘ 𝟙 I) (f' ×ₘ 𝟙 I)).hom) ▷ d.app A'' ≫
        (α_ (T.map (f ×ₘ 𝟙 I)) (T.map (f' ×ₘ 𝟙 I)) (d.app A'')).hom ≫
        T.map (f ×ₘ 𝟙 I) ◁ (d.nat f').hom ≫ (α_ (T.map (f ×ₘ 𝟙 I)) (d.app A') f').inv ≫
        (d.nat f).hom ▷ f' ≫ (α_ (d.app A) f f').hom
  inv_cell {A A' : M} {f f' : A ⟶ A'} (η : f ⟶ f') :
    η ▷ d.invApp A' ≫ (d.invNat f').hom =
      (d.invNat f).hom ≫ d.invApp A ◁ (tensorCell T η (𝟙 (𝟙 I)))
  inv_id (A : M) :
    (d.invNat (𝟙 A)).hom ≫ d.invApp A ◁ (tensorCell T (𝟙 (𝟙 A)) (𝟙 (𝟙 I)) ≫ (T.mapId (A, I)).hom) =
      (𝟙 (𝟙 A)) ▷ d.invApp A ≫ (λ_ (d.invApp A)).hom ≫ (ρ_ (d.invApp A)).inv
  inv_comp {A A' A'' : M} (f : A ⟶ A') (f' : A' ⟶ A'') :
    (d.invNat (f ≫ f')).hom ≫
      d.invApp A ◁ (tensorCell T (𝟙 (f ≫ f')) (λ_ (𝟙 I)).inv ≫
      (T.mapComp (f ×ₘ 𝟙 I) (f' ×ₘ 𝟙 I)).hom) =
      (𝟙 (f ≫ f')) ▷ d.invApp A'' ≫ (α_ f f' (d.invApp A'')).hom ≫ f ◁ (d.invNat f').hom ≫
        (α_ f (d.invApp A') (T.map (f' ×ₘ 𝟙 I))).inv ≫ (d.invNat f).hom ▷ (T.map (f' ×ₘ 𝟙 I)) ≫
        (α_ (d.invApp A) (T.map (f ×ₘ 𝟙 I)) (T.map (f' ×ₘ 𝟙 I))).hom
  unit_naturality {A A' : M} (f : A ⟶ A') :
    T.map (f ×ₘ 𝟙 I) ◁ (d.unit A').hom ≫ (pasteNat (d.nat f) (d.invNat f)).hom =
      (idNat (T.map (f ×ₘ 𝟙 I))).hom ≫ (d.unit A).hom ▷ (T.map (f ×ₘ 𝟙 I))
  counit_naturality {A A' : M} (f : A ⟶ A') :
    f ◁ (d.counit A').hom ≫ (idNat f).hom =
      (pasteNat (d.invNat f) (d.nat f)).hom ≫ (d.counit A).hom ▷ f
  left_triangle (A : M) :
    leftZigzag (d.unit A).hom (d.counit A).hom = (λ_ (d.app A)).hom ≫ (ρ_ (d.app A)).inv

variable {d : RightData T I} (hd : d.IsLawful)

/-- The transformation with the given components. -/
def homTrans : (Bicategory.Prod.sectL M I).toPseudofunctor.comp T ⟶ Pseudofunctor.id M where
  app X := d.app X
  naturality f := d.nat f
  naturality_naturality η := hd.cell η
  naturality_id X := hd.id X
  naturality_comp f g := hd.comp f g

/-- The transformation in the other direction. -/
def invTrans : Pseudofunctor.id M ⟶ (Bicategory.Prod.sectL M I).toPseudofunctor.comp T where
  app X := d.invApp X
  naturality f := d.invNat f
  naturality_naturality η := hd.inv_cell η
  naturality_id X := hd.inv_id X
  naturality_comp f g := hd.inv_comp f g

/-- The equivalence with the given components. -/
def toEquivalence :
    Bicategory.Equivalence ((Bicategory.Prod.sectL M I).toPseudofunctor.comp T)
      (Pseudofunctor.id M) where
  hom := homTrans hd
  inv := invTrans hd
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => d.unit X)
    fun f => hd.unit_naturality f
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => d.counit X)
    fun f => hd.counit_naturality f
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
    hd.left_triangle X)

/-- The components of an equivalence. -/
def ofEquivalence
    (e : Bicategory.Equivalence ((Bicategory.Prod.sectL M I).toPseudofunctor.comp T)
      (Pseudofunctor.id M)) :
    RightData T I where
  app A := e.hom.app A
  invApp A := e.inv.app A
  nat f := e.hom.naturality f
  invNat f := e.inv.naturality f
  unit A :=
    { hom := e.unit.hom.as.app A
      inv := e.unit.inv.as.app A
      hom_inv_id := congrArg (fun m => m.as.app A) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app A) e.unit.inv_hom_id }
  counit A :=
    { hom := e.counit.hom.as.app A
      inv := e.counit.inv.as.app A
      hom_inv_id := congrArg (fun m => m.as.app A) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app A) e.counit.inv_hom_id }

/-- The components of an equivalence satisfy the laws. -/
theorem isLawful_ofEquivalence
    (e : Bicategory.Equivalence ((Bicategory.Prod.sectL M I).toPseudofunctor.comp T)
      (Pseudofunctor.id M)) :
    (ofEquivalence e).IsLawful where
  cell η := e.hom.naturality_naturality η
  id A := e.hom.naturality_id A
  comp f f' := e.hom.naturality_comp f f'
  inv_cell η := e.inv.naturality_naturality η
  inv_id A := e.inv.naturality_id A
  inv_comp f f' := e.inv.naturality_comp f f'
  unit_naturality f := e.unit.hom.as.naturality f
  counit_naturality f := e.counit.hom.as.naturality f
  left_triangle A := (e.appAdjunction A).left_triangle

/-! The components, with their boundaries. -/

variable (d : RightData T I)

/-- The component at objects. -/
def totalApp (A : M) : TotalHom M := ⟨d.app A⟩

/-- The component in the other direction. -/
def totalInvApp (A : M) : TotalHom M := ⟨d.invApp A⟩

/-- The naturality 2-morphism. -/
def totalNat (x : TotalHom M) : TotalIso M := ⟨d.nat x.hom⟩

/-- The naturality 2-morphism in the other direction. -/
def totalInvNat (x : TotalHom M) : TotalIso M := ⟨d.invNat x.hom⟩

/-- The unit. -/
def totalUnit (A : M) : TotalIso M := ⟨d.unit A⟩

/-- The counit. -/
def totalCounit (A : M) : TotalIso M := ⟨d.counit A⟩

/-- The components, with their boundaries, are operations on cells with boundaries. -/
theorem mk_rules :
    (∀ A : M, TotalHom.mk (d.app A) = d.totalApp A) ∧
    (∀ A : M, TotalHom.mk (d.invApp A) = d.totalInvApp A) ∧
    (∀ {A A' : M} (f : A ⟶ A'),
      TotalIso.mk (d.nat f) = d.totalNat ⟨f⟩) ∧
    (∀ {A A' : M} (f : A ⟶ A'),
      TotalIso.mk (d.invNat f) = d.totalInvNat ⟨f⟩) ∧
    (∀ A : M, TotalIso.mk (d.unit A) = d.totalUnit A) ∧
    ∀ A : M, TotalIso.mk (d.counit A) = d.totalCounit A :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end RightData

/-- The components of a braiding for `T`. -/
structure BraidData where
  /-- `A ⊗ B ⟶ B ⊗ A`. -/
  app (A B : M) : T.obj (A, B) ⟶ T.obj (B, A)
  /-- `B ⊗ A ⟶ A ⊗ B`. -/
  invApp (A B : M) : T.obj (B, A) ⟶ T.obj (A, B)
  /-- The naturality of `app`. -/
  nat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    T.map (f ×ₘ g) ≫ app A' B' ≅ app A B ≫ T.map (g ×ₘ f)
  /-- The naturality of `invApp`. -/
  invNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    T.map (g ×ₘ f) ≫ invApp A' B' ≅ invApp A B ≫ T.map (f ×ₘ g)
  /-- The unit of the equivalence. -/
  unit (A B : M) : 𝟙 (T.obj (A, B)) ≅ app A B ≫ invApp A B
  /-- The counit of the equivalence. -/
  counit (A B : M) : invApp A B ≫ app A B ≅ 𝟙 (T.obj (B, A))

namespace BraidData

variable {T}

/-- The laws of the components of a braiding for `T`: both families of 2-morphisms are natural and
respect identities and composites, the unit and the counit are modifications, and a triangle
identity holds. -/
structure IsLawful (d : BraidData T) : Prop where
  cell {A B A' B' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorCell T η θ ▷ d.app A' B' ≫ (d.nat f' g').hom =
      (d.nat f g).hom ≫ d.app A B ◁ (tensorCell T θ η)
  id (A B : M) :
    (d.nat (𝟙 A) (𝟙 B)).hom ≫
      d.app A B ◁ (tensorCell T (𝟙 (𝟙 B)) (𝟙 (𝟙 A)) ≫ (T.mapId (B, A)).hom) =
      (T.mapId (A, B)).hom ▷ d.app A B ≫ (λ_ (d.app A B)).hom ≫ (ρ_ (d.app A B)).inv
  comp {A B A' B' A'' B'' : M} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    (d.nat (f ≫ f') (g ≫ g')).hom ≫
      d.app A B ◁ (tensorCell T (𝟙 (g ≫ g')) (𝟙 (f ≫ f')) ≫ (T.mapComp (g ×ₘ f) (g' ×ₘ f')).hom) =
      (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ▷ d.app A'' B'' ≫
        (α_ (T.map (f ×ₘ g)) (T.map (f' ×ₘ g')) (d.app A'' B'')).hom ≫
        T.map (f ×ₘ g) ◁ (d.nat f' g').hom ≫
        (α_ (T.map (f ×ₘ g)) (d.app A' B') (T.map (g' ×ₘ f'))).inv ≫
        (d.nat f g).hom ▷ (T.map (g' ×ₘ f')) ≫
        (α_ (d.app A B) (T.map (g ×ₘ f)) (T.map (g' ×ₘ f'))).hom
  inv_cell {A B A' B' : M} {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorCell T θ η ▷ d.invApp A' B' ≫ (d.invNat f' g').hom =
      (d.invNat f g).hom ≫ d.invApp A B ◁ (tensorCell T η θ)
  inv_id (A B : M) :
    (d.invNat (𝟙 A) (𝟙 B)).hom ≫ d.invApp A B ◁ (T.mapId (A, B)).hom =
      (tensorCell T (𝟙 (𝟙 B)) (𝟙 (𝟙 A)) ≫ (T.mapId (B, A)).hom) ▷ d.invApp A B ≫
        (λ_ (d.invApp A B)).hom ≫ (ρ_ (d.invApp A B)).inv
  inv_comp {A B A' B' A'' B'' : M} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    (d.invNat (f ≫ f') (g ≫ g')).hom ≫ d.invApp A B ◁ (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom =
      (tensorCell T (𝟙 (g ≫ g')) (𝟙 (f ≫ f')) ≫
        (T.mapComp (g ×ₘ f) (g' ×ₘ f')).hom) ▷ d.invApp A'' B'' ≫
        (α_ (T.map (g ×ₘ f)) (T.map (g' ×ₘ f')) (d.invApp A'' B'')).hom ≫
        T.map (g ×ₘ f) ◁ (d.invNat f' g').hom ≫
        (α_ (T.map (g ×ₘ f)) (d.invApp A' B') (T.map (f' ×ₘ g'))).inv ≫
        (d.invNat f g).hom ▷ (T.map (f' ×ₘ g')) ≫
        (α_ (d.invApp A B) (T.map (f ×ₘ g)) (T.map (f' ×ₘ g'))).hom
  unit_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    T.map (f ×ₘ g) ◁ (d.unit A' B').hom ≫ (pasteNat (d.nat f g) (d.invNat f g)).hom =
      (idNat (T.map (f ×ₘ g))).hom ≫ (d.unit A B).hom ▷ (T.map (f ×ₘ g))
  counit_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    T.map (g ×ₘ f) ◁ (d.counit A' B').hom ≫ (idNat (T.map (g ×ₘ f))).hom =
      (pasteNat (d.invNat f g) (d.nat f g)).hom ≫ (d.counit A B).hom ▷ (T.map (g ×ₘ f))
  left_triangle (A B : M) :
    leftZigzag (d.unit A B).hom (d.counit A B).hom = (λ_ (d.app A B)).hom ≫ (ρ_ (d.app A B)).inv

variable {d : BraidData T} (hd : d.IsLawful)

/-- The transformation with the given components. -/
def homTrans : T ⟶ (Bicategory.Prod.swap M M).toPseudofunctor.comp T where
  app X := d.app X.1 X.2
  naturality f := d.nat f.1 f.2
  naturality_naturality η := hd.cell η.1 η.2
  naturality_id X := hd.id X.1 X.2
  naturality_comp f g := hd.comp f.1 f.2 g.1 g.2

/-- The transformation in the other direction. -/
def invTrans : (Bicategory.Prod.swap M M).toPseudofunctor.comp T ⟶ T where
  app X := d.invApp X.1 X.2
  naturality f := d.invNat f.1 f.2
  naturality_naturality η := hd.inv_cell η.1 η.2
  naturality_id X := hd.inv_id X.1 X.2
  naturality_comp f g := hd.inv_comp f.1 f.2 g.1 g.2

/-- The equivalence with the given components. -/
def toEquivalence :
    Bicategory.Equivalence T ((Bicategory.Prod.swap M M).toPseudofunctor.comp T) where
  hom := homTrans hd
  inv := invTrans hd
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => d.unit X.1 X.2)
    fun f => hd.unit_naturality f.1 f.2
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => d.counit X.1 X.2)
    fun f => hd.counit_naturality f.1 f.2
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
    hd.left_triangle X.1 X.2)

/-- The components of an equivalence. -/
def ofEquivalence
    (e : Bicategory.Equivalence T ((Bicategory.Prod.swap M M).toPseudofunctor.comp T)) :
    BraidData T where
  app A B := e.hom.app (A, B)
  invApp A B := e.inv.app (A, B)
  nat f g := e.hom.naturality (homPair f g)
  invNat f g := e.inv.naturality (homPair f g)
  unit A B :=
    { hom := e.unit.hom.as.app (A, B)
      inv := e.unit.inv.as.app (A, B)
      hom_inv_id := congrArg (fun m => m.as.app (A, B)) e.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app (A, B)) e.unit.inv_hom_id }
  counit A B :=
    { hom := e.counit.hom.as.app (A, B)
      inv := e.counit.inv.as.app (A, B)
      hom_inv_id := congrArg (fun m => m.as.app (A, B)) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app (A, B)) e.counit.inv_hom_id }

/-- The components of an equivalence satisfy the laws. -/
theorem isLawful_ofEquivalence
    (e : Bicategory.Equivalence T ((Bicategory.Prod.swap M M).toPseudofunctor.comp T)) :
    (ofEquivalence e).IsLawful where
  cell η θ := e.hom.naturality_naturality (cellPair η θ)
  id A B := e.hom.naturality_id (A, B)
  comp f g f' g' := e.hom.naturality_comp (homPair f g) (homPair f' g')
  inv_cell η θ := e.inv.naturality_naturality (cellPair η θ)
  inv_id A B := e.inv.naturality_id (A, B)
  inv_comp f g f' g' := e.inv.naturality_comp (homPair f g) (homPair f' g')
  unit_naturality f g := e.unit.hom.as.naturality (homPair f g)
  counit_naturality f g := e.counit.hom.as.naturality (homPair f g)
  left_triangle A B := (e.appAdjunction (A, B)).left_triangle

/-! The components, with their boundaries. -/

variable (d : BraidData T)

/-- The component at objects. -/
def totalApp (A B : M) : TotalHom M := ⟨d.app A B⟩

/-- The component in the other direction. -/
def totalInvApp (A B : M) : TotalHom M := ⟨d.invApp A B⟩

/-- The naturality 2-morphism. -/
def totalNat (x y : TotalHom M) : TotalIso M := ⟨d.nat x.hom y.hom⟩

/-- The naturality 2-morphism in the other direction. -/
def totalInvNat (x y : TotalHom M) : TotalIso M := ⟨d.invNat x.hom y.hom⟩

/-- The unit. -/
def totalUnit (A B : M) : TotalIso M := ⟨d.unit A B⟩

/-- The counit. -/
def totalCounit (A B : M) : TotalIso M := ⟨d.counit A B⟩

/-- The components, with their boundaries, are operations on cells with boundaries. -/
theorem mk_rules :
    (∀ A B : M, TotalHom.mk (d.app A B) = d.totalApp A B) ∧
    (∀ A B : M, TotalHom.mk (d.invApp A B) = d.totalInvApp A B) ∧
    (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      TotalIso.mk (d.nat f g) = d.totalNat ⟨f⟩ ⟨g⟩) ∧
    (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      TotalIso.mk (d.invNat f g) = d.totalInvNat ⟨f⟩ ⟨g⟩) ∧
    (∀ A B : M, TotalIso.mk (d.unit A B) = d.totalUnit A B) ∧
    ∀ A B : M, TotalIso.mk (d.counit A B) = d.totalCounit A B :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end BraidData

end CategoryTheory.Bicategory

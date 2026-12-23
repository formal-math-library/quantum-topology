import Canon.Lemmas.StatementNotions.HomotopyBicategory.MapComposition
import Canon.Published2.GammaTensor.Triple
import Mathlib.CategoryTheory.Products.Associator

/-!
# The products of an object of `A⟨3⟩`

Let `A` be a symmetric monoidal n-fold Segal space. An object of `A⟨3⟩` with factors `a`, `b` and
`c` gives objects of `A⟨2⟩`, which exhibit the tensor products `a ⊗ b`, `(a ⊗ b) ⊗ c`, `b ⊗ c` and
`a ⊗ (b ⊗ c)`. The functors that the morphisms of `Γ` give on the 1-morphisms compose, and this
compares the two tensor products of three 1-morphisms.

## Main definitions and results

* `Published2.GammaTensor.TripleWitness.first`, `.left`, `.last`, `.right`: the four products.
* `Published2.GammaTensor.homFunctor_map_comp`: the functors on 1-morphisms compose.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie StatementNotions

namespace Published2.GammaTensor

section Pairs

variable {H K K' C₁ C₂ C₃ D E : Type*} [Category H] [Category K] [Category K'] [Category C₁]
  [Category C₂] [Category C₃] [Category D] [Category E]

/-- An equivalence to the families of objects over three indices is an equivalence to the triples.
-/
theorem isEquivalence_prod'_prod' {D : Fin 3 → Type*} [∀ i, Category (D i)] (F : ∀ i, H ⥤ D i)
    (h : (Functor.pi' F).IsEquivalence) : (((F 0).prod' (F 1)).prod' (F 2)).IsEquivalence where
  faithful := ⟨fun h => (Functor.pi' F).map_injective (funext (Fin.forall_fin_succ.2
    ⟨congrArg (fun f => f.1.1) h, Fin.forall_fin_two.2
      ⟨congrArg (fun f => f.1.2) h, congrArg Prod.snd h⟩⟩))⟩
  full := ⟨fun {x y} φ => by
    obtain ⟨ψ, h⟩ := (Functor.pi' F).map_surjective
      (show (Functor.pi' F).obj x ⟶ (Functor.pi' F).obj y from
        Fin.cons φ.1.1 (Fin.cons φ.1.2 (Fin.cons φ.2 finZeroElim)))
    exact ⟨ψ, Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (congrFun h 2)⟩⟩
  essSurj := ⟨fun y => by
    let e := (Functor.pi' F).objObjPreimageIso
      (Fin.cons y.1.1 (Fin.cons y.1.2 (Fin.cons y.2 finZeroElim)))
    exact ⟨_, ⟨Iso.prod (Iso.prod (Pi.isoApp e 0) (Pi.isoApp e 1)) (Pi.isoApp e 2)⟩⟩⟩

/-- It remains one when the three functors are followed by equivalences. -/
theorem isEquivalence_prod'_prod'_comp {F₁ : H ⥤ C₁} {F₂ : H ⥤ C₂} {F₃ : H ⥤ C₃}
    (h : ((F₁.prod' F₂).prod' F₃).IsEquivalence) {G₁ : C₁ ⥤ K} {G₂ : C₂ ⥤ K'} {G₃ : C₃ ⥤ D}
    (h₁ : G₁.IsEquivalence) (h₂ : G₂.IsEquivalence) (h₃ : G₃.IsEquivalence) :
    (((F₁ ⋙ G₁).prod' (F₂ ⋙ G₂)).prod' (F₃ ⋙ G₃)).IsEquivalence :=
  Functor.isEquivalence_trans ((F₁.prod' F₂).prod' F₃)
    ((G₁.asEquivalence.prod G₂.asEquivalence).prod G₃.asEquivalence).functor

/-- Isomorphic functors to two categories give isomorphic functors to the category of pairs. -/
def prodIso {F G : H ⥤ C₁} {F' G' : H ⥤ C₂} (α : F ≅ G) (α' : F' ≅ G') :
    F.prod' F' ≅ G.prod' G' where
  hom := NatTrans.prod' α.hom α'.hom
  inv := NatTrans.prod' α.inv α'.inv
  hom_inv_id := by ext x <;> simp
  inv_hom_id := by ext x <;> simp

/-- Let a functor `S` of two variables be `L` on the values of the functors `P` and `P'`. If `F` and
`F'` factor through them by `G`, then `S` is `G ⋙ L` on their values. -/
def prodCompIso {F : H ⥤ C₁} {F' : H ⥤ C₂} {G : H ⥤ K} {P : K ⥤ C₁} {P' : K ⥤ C₂} {S : C₁ × C₂ ⥤ D}
    {L : K ⥤ D} (α : F ≅ G ⋙ P) (α' : F' ≅ G ⋙ P') (σ : P.prod' P' ⋙ S ≅ L) :
    F.prod' F' ⋙ S ≅ G ⋙ L :=
  Functor.isoWhiskerRight (prodIso α α') S ≪≫ Functor.isoWhiskerLeft G σ

variable {F₁ : H ⥤ C₁} {F₂ : H ⥤ C₂} {F₃ : H ⥤ C₃} {G : H ⥤ K} {G' : H ⥤ K'} {L : K ⥤ D}
  {M : K' ⥤ E}

/-- The value of `T (S (f₁, f₂), f₃)` on the values of three functors, when `S` and `T` are known on
the values of functors through which they factor. -/
def leftCompIso {P₁ : K ⥤ C₁} {P₂ : K ⥤ C₂} {Q : K' ⥤ D} {Q₃ : K' ⥤ C₃} {S : C₁ × C₂ ⥤ D}
    {T : D × C₃ ⥤ E} (α₁ : F₁ ≅ G ⋙ P₁) (α₂ : F₂ ≅ G ⋙ P₂) (α₃ : F₃ ≅ G' ⋙ Q₃)
    (σ : P₁.prod' P₂ ⋙ S ≅ L) (β : G ⋙ L ≅ G' ⋙ Q) (τ : Q.prod' Q₃ ⋙ T ≅ M) :
    (F₁.prod' F₂).prod' F₃ ⋙ S.prod (𝟭 _) ⋙ T ≅ G' ⋙ M :=
  prodCompIso (F := F₁.prod' F₂ ⋙ S) (prodCompIso α₁ α₂ σ ≪≫ β) α₃ τ

/-- The value of `T (f₁, S (f₂, f₃))` on the values of three functors, when `S` and `T` are known on
the values of functors through which they factor. -/
def rightCompIso {P₂ : K ⥤ C₂} {P₃ : K ⥤ C₃} {Q₁ : K' ⥤ C₁} {Q : K' ⥤ D} {S : C₂ × C₃ ⥤ D}
    {T : C₁ × D ⥤ E} (α₁ : F₁ ≅ G' ⋙ Q₁) (α₂ : F₂ ≅ G ⋙ P₂) (α₃ : F₃ ≅ G ⋙ P₃)
    (σ : P₂.prod' P₃ ⋙ S ≅ L) (β : G ⋙ L ≅ G' ⋙ Q) (τ : Q₁.prod' Q ⋙ T ≅ M) :
    (F₁.prod' F₂).prod' F₃ ⋙ prod.associator _ _ _ ⋙ (𝟭 _).prod S ⋙ T ≅ G' ⋙ M :=
  prodCompIso (F' := F₂.prod' F₃ ⋙ S) α₁ (prodCompIso α₂ α₃ σ ≪≫ β) τ

/-- Functors that are isomorphic after an equivalence are isomorphic. -/
noncomputable def isoOfComp (F : H ⥤ K) (hF : F.IsEquivalence) {S T : K ⥤ D} (e : F ⋙ S ≅ F ⋙ T) :
    S ≅ T :=
  ((Functor.whiskeringLeft H K D).obj F).preimageIso e

/-- The isomorphism has the given values at the objects `F.obj u`. -/
theorem isoOfComp_hom_app (F : H ⥤ K) (hF : F.IsEquivalence) {S T : K ⥤ D} (e : F ⋙ S ≅ F ⋙ T)
    (u : H) : (isoOfComp F hF e).hom.app (F.obj u) = e.hom.app u :=
  NatTrans.congr_app (((Functor.whiskeringLeft H K D).obj F).map_preimage e.hom) u

end Pairs

variable {n : ℕ}

section Objects

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {hA : IsSymmetricMonoidal A}

/-- The image under a composite of morphisms of `Γ` is the image of the image. -/
noncomputable def ImageIso.ofComp {l m : SegalGamma} {f : l ⟶ m} {g : m ⟶ (1 : ℕ)} {h : l ⟶ (1 : ℕ)}
    (e : f ≫ g = h) {p : (A.obj l).Obj} {x : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA h p x) :
    ImageIso hA g (objMap (A.map f) p) x :=
  eqToIso (congrArg FirstHoCat.mk (objMap_map_comp e p).symm) ≪≫ i

namespace TripleWitness

variable {a b c ab bc abc : (A.obj (1 : ℕ)).Obj} (p : TripleWitness hA a b c ab bc abc)

/-- The product `ab` of `a` and `b`: forget the last element. -/
noncomputable def first : TensorWitness hA a b ab where
  pair := objMap (A.map (SegalGamma.ofFun ![1, 2, 0])) p.triple
  fst := p.one.ofComp (SegalGamma.hom_ext (by decide))
  snd := p.two.ofComp (SegalGamma.hom_ext (by decide))
  fold := p.foldFirst.ofComp (SegalGamma.hom_ext (by decide))

/-- The product `abc` of `ab` and `c`: join the first two elements. -/
noncomputable def left : TensorWitness hA ab c abc where
  pair := objMap (A.map (SegalGamma.ofFun ![1, 1, 2])) p.triple
  fst := p.foldFirst.ofComp (SegalGamma.hom_ext (by decide))
  snd := p.three.ofComp (SegalGamma.hom_ext (by decide))
  fold := p.fold.ofComp (SegalGamma.hom_ext (by decide))

/-- The product `bc` of `b` and `c`: forget the first element. -/
noncomputable def last : TensorWitness hA b c bc where
  pair := objMap (A.map (SegalGamma.ofFun ![0, 1, 2])) p.triple
  fst := p.two.ofComp (SegalGamma.hom_ext (by decide))
  snd := p.three.ofComp (SegalGamma.hom_ext (by decide))
  fold := p.foldLast.ofComp (SegalGamma.hom_ext (by decide))

/-- The product `abc` of `a` and `bc`: join the last two elements. -/
noncomputable def right : TensorWitness hA a bc abc where
  pair := objMap (A.map (SegalGamma.ofFun ![1, 2, 2])) p.triple
  fst := p.one.ofComp (SegalGamma.hom_ext (by decide))
  snd := p.foldLast.ofComp (SegalGamma.hom_ext (by decide))
  fold := p.fold.ofComp (SegalGamma.hom_ext (by decide))

end TripleWitness

end Objects

/-- The functors on 1-morphisms of two maps of n-fold Segal spaces compose, also when equivalences
that represent isomorphisms are composed with them. -/
theorem mapFunctor_comp_precomp_postcomp {X Y Z : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) {p p' : X.Obj} {x x' : Z.Obj}
    (i : (⟨objMap h p⟩ : FirstHoCat Z (isSegalSpace_zeroSlice hZ)) ≅ ⟨x⟩)
    (i' : (⟨objMap h p'⟩ : FirstHoCat Z (isSegalSpace_zeroSlice hZ)) ≅ ⟨x'⟩)
    (hp : objMap g (objMap f p) = objMap h p) (hp' : objMap g (objMap f p') = objMap h p') :
    (homotopyBicategoryMap (hX := hX) (hY := hZ) h).mapFunctor ⟨p⟩ ⟨p'⟩ ⋙
        Bicategory.precomp _ (exists_equivalence_hom_eq hZ i).choose.inv ⋙
          Bicategory.postcomp _ (exists_equivalence_hom_eq hZ i').choose.hom =
      (homotopyBicategoryMap (hY := hY) f).mapFunctor ⟨p⟩ ⟨p'⟩ ⋙
        (homotopyBicategoryMap (hY := hZ) g).mapFunctor ⟨objMap f p⟩ ⟨objMap f p'⟩ ⋙
          Bicategory.precomp _ (exists_equivalence_hom_eq hZ
              (eqToIso (congrArg FirstHoCat.mk hp) ≪≫ i)).choose.inv ⋙
            Bicategory.postcomp _ (exists_equivalence_hom_eq hZ
              (eqToIso (congrArg FirstHoCat.mk hp') ≪≫ i')).choose.hom := by
  subst e
  have h : (homotopyBicategoryMap (hX := hX) (hY := hZ) (f ≫ g)).mapFunctor ⟨p⟩ ⟨p'⟩ =
      (homotopyBicategoryMap (hY := hY) f).mapFunctor ⟨p⟩ ⟨p'⟩ ⋙
        (homotopyBicategoryMap (hY := hZ) g).mapFunctor _ _ :=
    simplexDiagramMap_comp f g (DiagramMap.image_pair _ _ _) (DiagramMap.image_pair _ _ _) _
  have hi {q : Z.Obj} {x : Z.Obj}
      (i : (⟨q⟩ : FirstHoCat Z (isSegalSpace_zeroSlice hZ)) ≅ ⟨x⟩) (hq : q = q) :
      eqToIso (congrArg FirstHoCat.mk hq) ≪≫ i = i :=
    Iso.refl_trans i
  refine (congrArg (fun F => F ⋙ _) h).trans ((Functor.assoc _ _ _).trans ?_)
  exact congrArg₂ (fun i i' => (homotopyBicategoryMap (hY := hY) f).mapFunctor ⟨p⟩ ⟨p'⟩ ⋙
    (homotopyBicategoryMap (hY := hZ) g).mapFunctor ⟨objMap f p⟩ ⟨objMap f p'⟩ ⋙
      Bicategory.precomp _ (exists_equivalence_hom_eq hZ i).choose.inv ⋙
        Bicategory.postcomp _ (exists_equivalence_hom_eq hZ i').choose.hom)
    (hi i hp).symm (hi i' hp').symm

/-- The functors on 1-morphisms of two morphisms of `Γ` compose. -/
theorem homFunctor_map_comp {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (hA : IsSymmetricMonoidal A) {l m : SegalGamma} {f : l ⟶ m} {g : m ⟶ (1 : ℕ)}
    {h : l ⟶ (1 : ℕ)} (e : f ≫ g = h) {p p' : (A.obj l).Obj} {x x' : (A.obj (1 : ℕ)).Obj}
    (i : ImageIso hA h p x) (i' : ImageIso hA h p' x') :
    homFunctor hA i i' = mapHom hA f p p' ⋙ homFunctor hA (i.ofComp e) (i'.ofComp e) :=
  mapFunctor_comp_precomp_postcomp (hA.1 l) (hA.1 m) (hA.1 _)
    ((A.map_comp f g).symm.trans (congrArg A.map e)) i i' (objMap_map_comp e p).symm
      (objMap_map_comp e p').symm

end Published2.GammaTensor

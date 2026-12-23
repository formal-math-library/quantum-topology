/-
The action on 1-morphisms of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModuleMerge
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Acting on 1-morphisms of equivariant objects

For a 1-morphism `g` of the monoidal bicategory and a 1-morphism `f` of equivariant objects,
`g ▷ f` has as squares those of the action on `g` and the squares of `f`, pasted with the squares
of the module 2-functors; these respect the merging cells.

* `HigherFusion.Reduction.ModuleMerge.actPointed`: the 1-morphism of pointed objects.
* `HigherFusion.Reduction.ModuleMerge.mem_actPointed`: it respects the merging cells.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

section Cubes

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- The image of a cube. -/
theorem mapSquare_cube (P : B ⥤ᵖ D) {a b c d a' b' c' d' : B} {u : a ⟶ b} {y : b ⟶ d}
    {x : a ⟶ c} {v : c ⟶ d} {u' : a' ⟶ b'} {y' : b' ⟶ d'} {x' : a' ⟶ c'} {v' : c' ⟶ d'}
    {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} {s : d ⟶ d'} {su : p ≫ u' ≅ u ≫ q}
    {sy : q ≫ y' ≅ y ≫ s} {sx : p ≫ x' ≅ x ≫ r} {sv : r ≫ v' ≅ v ≫ s} {n : u ≫ y ≅ x ≫ v}
    {n' : u' ≫ y' ≅ x' ≫ v'} (h : SquareComm (pasteNat su sy) (pasteNat sx sv) n.hom n'.hom) :
    SquareComm (pasteNat (P.mapSquare su) (P.mapSquare sy))
      (pasteNat (P.mapSquare sx) (P.mapSquare sv)) (P.mapSquare n).hom (P.mapSquare n').hom :=
  (SquareComm.inv _ _ (SquareComm.mapComp_hom P su sy)).comp
    ((SquareComm.map P h).comp (SquareComm.mapComp_hom P sx sv))

/-- Cubes on two composable lifts give a cube on the pasted lift. -/
theorem cube_liftPaste (L L' : B ⥤ᵖ D) {X Y Z X' Y' Z' : B} {x : X ⟶ Y} {y : Y ⟶ Z}
    {x₂ : X' ⟶ Y'} {y₂ : Y' ⟶ Z'} {p q r p₂ q₂ r₂ : D} {u : L.obj X ⟶ p} {v : L.obj Y ⟶ q}
    {t : L.obj Z ⟶ r} {x' : p ⟶ q} {y' : q ⟶ r} {u₂ : L'.obj X' ⟶ p₂} {v₂ : L'.obj Y' ⟶ q₂}
    {t₂ : L'.obj Z' ⟶ r₂} {x₂' : p₂ ⟶ q₂} {y₂' : q₂ ⟶ r₂} {n : u ≫ x' ≅ L.map x ≫ v}
    {m : v ≫ y' ≅ L.map y ≫ t} {n₂ : u₂ ≫ x₂' ≅ L'.map x₂ ≫ v₂}
    {m₂ : v₂ ≫ y₂' ≅ L'.map y₂ ≫ t₂} {jX : L.obj X ⟶ L'.obj X'} {jY : L.obj Y ⟶ L'.obj Y'}
    {jZ : L.obj Z ⟶ L'.obj Z'} {ip : p ⟶ p₂} {iq : q ⟶ q₂} {ir : r ⟶ r₂}
    {su : jX ≫ u₂ ≅ u ≫ ip} {sv : jY ≫ v₂ ≅ v ≫ iq} {st : jZ ≫ t₂ ≅ t ≫ ir}
    {sx' : ip ≫ x₂' ≅ x' ≫ iq} {sy' : iq ≫ y₂' ≅ y' ≫ ir} {Sx : jX ≫ L'.map x₂ ≅ L.map x ≫ jY}
    {Sy : jY ≫ L'.map y₂ ≅ L.map y ≫ jZ} {Sxy : jX ≫ L'.map (x₂ ≫ y₂) ≅ L.map (x ≫ y) ≫ jZ}
    (hn : SquareComm (pasteNat su sx') (pasteNat Sx sv) n.hom n₂.hom)
    (hm : SquareComm (pasteNat sv sy') (pasteNat Sy st) m.hom m₂.hom)
    (hS : SquareComm (pasteNat Sx Sy) Sxy (L.mapComp x y).inv (L'.mapComp x₂ y₂).inv) :
    SquareComm (pasteNat su (pasteNat sx' sy')) (pasteNat Sxy st) (liftPaste L n m).hom
      (liftPaste L' n₂ m₂).hom :=
  (hn.pasteNat_cube hm).comp (hS.whiskerRight st)

end Cubes

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M} {c c' : C} (g : c ⟶ c')

/-- Merging commutes with the squares of the action on an identity square. -/
theorem actLeft_mapComp_squareComm {X Y Z X' Y' Z' : M} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X' ⟶ Y'}
    {b' : Y' ⟶ Z'} {j : X ⟶ X'} {k : Y ⟶ Y'} {l : Z ⟶ Z'} (n : j ≫ a' ≅ a ≫ k)
    (n' : k ≫ b' ≅ b ≫ l) :
    SquareComm (pasteNat (A.actNat (idNat g) n) (A.actNat (idNat g) n'))
      (A.actNat (idNat g) (pasteNat n n')) ((actLeft A c).mapComp a b).inv
      ((actLeft A c').mapComp a' b').inv := by
  rw [actLeft_mapComp_inv, actLeft_mapComp_inv]
  exact A.mergeRight_squareComm g n n'

/-- The commutation of a module 2-functor is natural along a square. -/
theorem chiLeft_cube (F : ModuleTwoFunctor A A) {X Y X' Y' : M} {x : X ⟶ Y} {x' : X' ⟶ Y'}
    {p : X ⟶ X'} {q : Y ⟶ Y'} (σ : p ≫ x' ≅ x ≫ q) :
    SquareComm (pasteNat (F.χNat g p) (F.toPseudofunctor.mapSquare (A.actNat (idNat g) σ)))
      (pasteNat (A.actNat (idNat g) (F.toPseudofunctor.mapSquare σ)) (F.χNat g q))
      ((chiLeft c F).naturality x).symm.hom ((chiLeft c' F).naturality x').symm.hom := by
  let Q : ((g ×ₘ p) : (c, X) ⟶ (c', X')) ≫ (𝟙 c' ×ₘ x') ≅ (𝟙 c ×ₘ x) ≫ (g ×ₘ q) :=
    Iso.prod (idNat g) σ
  have h := SquareComm.inv _ _ (F.χ.naturality_squareComm Q)
  have e₁ : ((Pseudofunctor.id C).prod F.toPseudofunctor).mapSquare Q =
      Iso.prod (idNat g) (F.toPseudofunctor.mapSquare σ) := by
    refine Iso.ext (Prod.ext ?_ rfl)
    change 𝟙 (g ≫ 𝟙 c') ≫ (idNat g).hom ≫ 𝟙 (𝟙 c ≫ g) = (idNat g).hom
    simp
  rw [Pseudofunctor.mapSquare_comp, Pseudofunctor.mapSquare_comp, e₁] at h
  exact h

/-- The image of a cube on lifts. -/
theorem cube_liftMap (F : ModuleTwoFunctor A A) {X Y X' Y' : M} {x : X ⟶ Y} {x₂ : X' ⟶ Y'}
    {p q p₂ q₂ : M} {u : (actLeft A c).obj X ⟶ p} {v : (actLeft A c).obj Y ⟶ q}
    {u₂ : (actLeft A c').obj X' ⟶ p₂} {v₂ : (actLeft A c').obj Y' ⟶ q₂} {x' : p ⟶ q}
    {x₂' : p₂ ⟶ q₂} {n : u ≫ x' ≅ (actLeft A c).map x ≫ v}
    {n₂ : u₂ ≫ x₂' ≅ (actLeft A c').map x₂ ≫ v₂} {j : X ⟶ X'} {k : Y ⟶ Y'} {ip : p ⟶ p₂}
    {iq : q ⟶ q₂} {σ : j ≫ x₂ ≅ x ≫ k} {su : A.actHom g j ≫ u₂ ≅ u ≫ ip}
    {sv : A.actHom g k ≫ v₂ ≅ v ≫ iq} {sx' : ip ≫ x₂' ≅ x' ≫ iq}
    (h : SquareComm (pasteNat su sx') (pasteNat (A.actNat (idNat g) σ) sv) n.hom n₂.hom) :
    SquareComm
      (pasteNat (pasteNat (F.χNat g j) (F.toPseudofunctor.mapSquare su))
        (F.toPseudofunctor.mapSquare sx'))
      (pasteNat (A.actNat (idNat g) (F.toPseudofunctor.mapSquare σ))
        (pasteNat (F.χNat g k) (F.toPseudofunctor.mapSquare sv)))
      (liftMap (actLeft A c) (chiLeft c F) n).hom (liftMap (actLeft A c') (chiLeft c' F) n₂).hom :=
  SquareComm.stack (chiLeft_cube g F σ) (mapSquare_cube F.toPseudofunctor h)

/-- The leg out of an identity is natural. -/
theorem unitLeg_squareComm (F : ModuleTwoFunctor A A) {X X' : M} (j : X ⟶ X') :
    SquareComm (F.χNat g j)
      (pasteNat (F.χNat g j) (F.toPseudofunctor.mapSquare (idNat (A.actHom g j))))
      (unitLeg (chiLeft c F) X).hom (unitLeg (chiLeft c' F) X').hom :=
  (SquareComm.inv _ _ (SquareComm.rightUnitor_hom (F.χNat g j))).comp
    ((SquareComm.inv _ _ (SquareComm.mapId_hom F.toPseudofunctor (A.actHom g j))).whiskerLeft _)

/-- The image of a cube on lifts out of identity legs. -/
theorem cube_liftMapUnit (F : ModuleTwoFunctor A A) {X Y X' Y' : M} {x : X ⟶ Y} {x₂ : X' ⟶ Y'}
    {q q₂ : M} {v : (actLeft A c).obj Y ⟶ q} {v₂ : (actLeft A c').obj Y' ⟶ q₂}
    {x' : (actLeft A c).obj X ⟶ q} {x₂' : (actLeft A c').obj X' ⟶ q₂}
    {n : 𝟙 _ ≫ x' ≅ (actLeft A c).map x ≫ v} {n₂ : 𝟙 _ ≫ x₂' ≅ (actLeft A c').map x₂ ≫ v₂}
    {j : X ⟶ X'} {k : Y ⟶ Y'} {iq : q ⟶ q₂} {σ : j ≫ x₂ ≅ x ≫ k}
    {sv : A.actHom g k ≫ v₂ ≅ v ≫ iq} {sx' : A.actHom g j ≫ x₂' ≅ x' ≫ iq}
    (h : SquareComm (pasteNat (idNat (A.actHom g j)) sx')
      (pasteNat (A.actNat (idNat g) σ) sv) n.hom n₂.hom) :
    SquareComm (pasteNat (F.χNat g j) (F.toPseudofunctor.mapSquare sx'))
      (pasteNat (A.actNat (idNat g) (F.toPseudofunctor.mapSquare σ))
        (pasteNat (F.χNat g k) (F.toPseudofunctor.mapSquare sv)))
      (liftMapUnit (chiLeft c F) n).hom (liftMapUnit (chiLeft c' F) n₂).hom :=
  ((unitLeg_squareComm g F j).whiskerRight _).comp (cube_liftMap g F h)

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The square of `g ▷ f`. -/
def actSq {a b : Pointed W.mergeData.T} (f : a ⟶ b) (k : K) :
    A.actHom g f.hom ≫ (A.actHom (𝟙 c') (b.pt k) ≫ (W.F k).χApp c' b.obj) ≅
      (A.actHom (𝟙 c) (a.pt k) ≫ (W.F k).χApp c a.obj) ≫ (W.F k).map (A.actHom g f.hom) :=
  pasteNat (A.actNat (idNat g) (f.sq k)) ((W.F k).χNat g f.hom)

/-- The 1-morphism `g ▷ f` of pointed objects. -/
def actPointed {a b : Pointed W.mergeData.T} (f : a ⟶ b) :
    (W.endo c).pointedObj a ⟶ (W.endo c').pointedObj b :=
  ⟨A.actHom g f.hom, W.actSq g f⟩

/-- The 1-morphism `g ▷ f` respects the merging cells. -/
theorem mem_actPointed {a b : W.mergeData.Equivariant} {f : a.toPointed ⟶ b.toPointed}
    (hf : MergeData.Mem a b f) :
    MergeData.Mem ((W.endo c).obj a) ((W.endo c').obj b) (W.actPointed g f) := by
  intro g₁ h u p
  have hcmp : SquareComm
      (pasteNat (ModuleTwoFunctor.compχNat (W.F g₁) (W.F h) g f.hom)
        ((W.m p).trans.naturality (A.actHom g f.hom)))
      (pasteNat (A.actNat (idNat g) ((W.m p).trans.naturality f.hom)) ((W.F u).χNat g f.hom))
      ((W.m p).comparison c a.obj).hom ((W.m p).comparison c' b.obj).hom :=
    (W.m p).comparison_naturality g f.hom
  have h₀ : SquareComm (pasteNat (idNat (A.actHom g f.hom)) (W.actSq g f h))
      (pasteNat (A.actNat (idNat g) (f.sq h)) ((W.F h).χNat g f.hom))
      ((W.endo c).ptLift a.toPointed h).hom ((W.endo c').ptLift b.toPointed h).hom :=
    SquareComm.leftUnitor_hom (W.actSq g f h)
  have h₁ := cube_liftMapUnit g (W.F h)
    (n := (W.endo c).ptLift a.toPointed g₁) (n₂ := (W.endo c').ptLift b.toPointed g₁)
    (σ := f.sq g₁) (sv := (W.F g₁).χNat g f.hom) (sx' := W.actSq g f g₁)
    (SquareComm.leftUnitor_hom (W.actSq g f g₁))
  have hpath := cube_liftPaste (actLeft A c) (actLeft A c')
    (cube_liftPaste (actLeft A c) (actLeft A c') h₀ h₁
      (actLeft_mapComp_squareComm g (f.sq h) ((W.F h).toPseudofunctor.mapSquare (f.sq g₁))))
    hcmp
    (actLeft_mapComp_squareComm g
      (pasteNat (f.sq h) ((W.F h).toPseudofunctor.mapSquare (f.sq g₁)))
      ((W.m p).trans.naturality f.hom))
  exact (SquareComm.leftUnitor_inv _).comp
    (hpath.comp ((A.actNat_squareComm₂ (idNat g) (hf p)).whiskerRight ((W.F u).χNat g f.hom)))

end ModuleMerge

end HigherFusion.Reduction

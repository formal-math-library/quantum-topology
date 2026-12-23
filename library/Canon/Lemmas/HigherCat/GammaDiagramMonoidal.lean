import Canon.Lemmas.HigherCat.GammaOfFun
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Symmetric monoidal structures from diagrams of categories over Segal's category

A functor `P` from Segal's category `Γ` to categories whose Segal functors are equivalences makes
the category `P⟨1⟩` symmetric monoidal. The tensor product is the inverse of the Segal functor of
`⟨2⟩` followed by the fold, the unit is the image of `P⟨0⟩`, and the coherence isomorphisms are
the comparisons of the ways to fold an object over `⟨2⟩`, `⟨3⟩` or `⟨4⟩`. The comparisons are
indexed by decompositions of maps to `⟨1⟩`; every identity between them follows from the fact
that an object over `⟨m⟩` is determined, up to a unique isomorphism, by its `m` images.

## Main definitions and results

* `HigherCat.GammaSplit a b c`: a decomposition of `c` as `a + b`.
* `HigherCat.SegalDiagram P`: the Segal functors of `P` are equivalences.
* `HigherCat.SegalDiagram.monoidalCategory`, `HigherCat.SegalDiagram.symmetricCategory`
* `HigherCat.SegalDiagram.pairIso`, `HigherCat.SegalDiagram.baseIso`: its comparisons.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod

namespace HigherCat

/-! ### Decompositions of maps to `⟨1⟩` -/

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩`, written by its values. -/
abbrev gammaFold : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1]

/-- The map from `⟨m⟩` to `⟨0⟩`. -/
abbrev gammaToZero (m : ℕ) : @Quiver.Hom SegalGamma _ m (0 : ℕ) :=
  SegalGamma.ofFun fun _ => 0

/-- The map from `⟨0⟩` to `⟨1⟩`. -/
abbrev gammaFromZero : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![]

/-- A decomposition of `c` as the sum of `a` and `b`: a map to `⟨2⟩` whose composites with the
two Segal morphisms are `a` and `b` and whose composite with the fold is `c`. -/
structure GammaSplit {m : ℕ} (a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)) where
  /-- The map to `⟨2⟩`. -/
  map : @Quiver.Hom SegalGamma _ m (2 : ℕ)
  /-- Its first component. -/
  fst_eq : map ≫ SegalGamma.segalMorphism 2 0 = a
  /-- Its second component. -/
  snd_eq : map ≫ SegalGamma.segalMorphism 2 1 = b
  /-- Its fold. -/
  fold_eq : map ≫ gammaFold = c

namespace GammaSplit

variable {m k : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- A map to `⟨2⟩` is determined by its two components. -/
theorem map_eq (s t : GammaSplit a b c) : s.map = t.map := by
  have key : ∀ v w : Fin 3,
      (SegalGamma.segalMorphism 2 0).hom.toFun v = (SegalGamma.segalMorphism 2 0).hom.toFun w →
      (SegalGamma.segalMorphism 2 1).hom.toFun v = (SegalGamma.segalMorphism 2 1).hom.toFun w →
      v = w := by decide
  exact SegalGamma.hom_ext fun j => key _ _
    (congrArg (fun f : @Quiver.Hom SegalGamma _ m (1 : ℕ) => f.hom.toFun j)
      (s.fst_eq.trans t.fst_eq.symm))
    (congrArg (fun f : @Quiver.Hom SegalGamma _ m (1 : ℕ) => f.hom.toFun j)
      (s.snd_eq.trans t.snd_eq.symm))

/-- A decomposition pulled back along a map. -/
def comp (s : GammaSplit a b c) (h : @Quiver.Hom SegalGamma _ k m)
    {a' b' c' : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : h ≫ a = a') (hb : h ≫ b = b')
    (hc : h ≫ c = c') : GammaSplit a' b' c' where
  map := h ≫ s.map
  fst_eq := by rw [Category.assoc, s.fst_eq, ha]
  snd_eq := by rw [Category.assoc, s.snd_eq, hb]
  fold_eq := by rw [Category.assoc, s.fold_eq, hc]

/-- A decomposition with the two parts exchanged. -/
def symm (s : GammaSplit a b c) : GammaSplit b a c where
  map := s.map ≫ SegalGamma.ofFun ![2, 1]
  fst_eq := by
    rw [Category.assoc, show SegalGamma.ofFun (m' := 2) ![2, 1] ≫ SegalGamma.segalMorphism 2 0 =
      SegalGamma.segalMorphism 2 1 from SegalGamma.hom_ext (by decide), s.snd_eq]
  snd_eq := by
    rw [Category.assoc, show SegalGamma.ofFun (m' := 2) ![2, 1] ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.segalMorphism 2 0 from SegalGamma.hom_ext (by decide), s.fst_eq]
  fold_eq := by
    rw [Category.assoc, show SegalGamma.ofFun (m' := 2) ![2, 1] ≫ gammaFold = gammaFold from
      SegalGamma.hom_ext (by decide), s.fold_eq]

/-- Decompositions from values: `c` is `a + b` at every element. -/
def ofValues (h : ∀ j : Fin (m + 1), a.hom.toFun j = 0 ∧ c.hom.toFun j = b.hom.toFun j ∨
    b.hom.toFun j = 0 ∧ c.hom.toFun j = a.hom.toFun j) : GammaSplit a b c where
  map := SegalGamma.ofFun fun i =>
    if a.hom.toFun i.succ = 1 then 1 else if b.hom.toFun i.succ = 1 then 2 else 0
  fst_eq := SegalGamma.hom_ext fun j => by
    refine Fin.cases a.hom.map_point.symm (fun i => ?_) j
    have key : ∀ x y : Fin 2, (x = 0 ∨ y = 0) →
        (SegalGamma.segalMorphism 2 0).hom.toFun
          (if x = 1 then 1 else if y = 1 then 2 else 0) = x := by decide
    exact key _ _ ((h i.succ).imp And.left And.left)
  snd_eq := SegalGamma.hom_ext fun j => by
    refine Fin.cases b.hom.map_point.symm (fun i => ?_) j
    have key : ∀ x y : Fin 2, (x = 0 ∨ y = 0) →
        (SegalGamma.segalMorphism 2 1).hom.toFun
          (if x = 1 then 1 else if y = 1 then 2 else 0) = y := by decide
    exact key _ _ ((h i.succ).imp And.left And.left)
  fold_eq := SegalGamma.hom_ext fun j => by
    refine Fin.cases c.hom.map_point.symm (fun i => ?_) j
    have key : ∀ x y z : Fin 2, (x = 0 ∧ z = y ∨ y = 0 ∧ z = x) →
        gammaFold.hom.toFun (if x = 1 then 1 else if y = 1 then 2 else 0) = z := by decide
    exact key _ _ _ (h i.succ)

/-- The values of a decomposition. -/
theorem values (s : GammaSplit a b c) (j : Fin (m + 1)) :
    a.hom.toFun j = 0 ∧ c.hom.toFun j = b.hom.toFun j ∨
      b.hom.toFun j = 0 ∧ c.hom.toFun j = a.hom.toFun j := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  have key : ∀ v : Fin 3,
      (SegalGamma.segalMorphism 2 0).hom.toFun v = 0 ∧
        gammaFold.hom.toFun v = (SegalGamma.segalMorphism 2 1).hom.toFun v ∨
      (SegalGamma.segalMorphism 2 1).hom.toFun v = 0 ∧
        gammaFold.hom.toFun v = (SegalGamma.segalMorphism 2 0).hom.toFun v := by decide
  exact key (f.hom.toFun j)

/-- The decomposition of `a` with nothing before it. -/
def unitLeft (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    GammaSplit (gammaToZero m ≫ gammaFromZero) a a :=
  ofValues fun j => Or.inl ⟨Fin.cases rfl (fun _ => rfl) j, rfl⟩

/-- The decomposition of `a` with nothing after it. -/
def unitRight (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    GammaSplit a (gammaToZero m ≫ gammaFromZero) a :=
  ofValues fun j => Or.inr ⟨Fin.cases rfl (fun _ => rfl) j, rfl⟩

end GammaSplit

set_option synthInstance.maxSize 1000 in
/-- A map to `⟨3⟩` with three prescribed components, and the images of the four decompositions
under it. -/
theorem exists_gammaTriple {m : ℕ} {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s₁ : GammaSplit a b ab) (s₂ : GammaSplit b c bc) (s₃ : GammaSplit ab c abc)
    (s₄ : GammaSplit a bc abc) :
    ∃ g : @Quiver.Hom SegalGamma _ m (3 : ℕ),
      g ≫ SegalGamma.segalMorphism 3 0 = a ∧ g ≫ SegalGamma.segalMorphism 3 1 = b ∧
      g ≫ SegalGamma.segalMorphism 3 2 = c ∧ g ≫ SegalGamma.ofFun ![1, 1, 0] = ab ∧
      g ≫ SegalGamma.ofFun ![0, 1, 1] = bc ∧ g ≫ SegalGamma.ofFun ![1, 1, 1] = abc := by
  have key : ∀ x y z xy : Fin 2, (x = 0 ∧ xy = y ∨ y = 0 ∧ xy = x) → ∀ yz : Fin 2,
      (y = 0 ∧ yz = z ∨ z = 0 ∧ yz = y) → ∀ xyz : Fin 2,
      (xy = 0 ∧ xyz = z ∨ z = 0 ∧ xyz = xy) → (x = 0 ∧ xyz = yz ∨ yz = 0 ∧ xyz = x) →
      ∀ v : Fin 4, (if x = 1 then 1 else if y = 1 then 2 else if z = 1 then 3 else 0) = v →
      (SegalGamma.segalMorphism 3 0).hom.toFun v = x ∧
      (SegalGamma.segalMorphism 3 1).hom.toFun v = y ∧
      (SegalGamma.segalMorphism 3 2).hom.toFun v = z ∧
      (SegalGamma.ofFun (m' := 1) ![1, 1, 0]).hom.toFun v = xy ∧
      (SegalGamma.ofFun (m' := 1) ![0, 1, 1]).hom.toFun v = yz ∧
      (SegalGamma.ofFun (m' := 1) ![1, 1, 1]).hom.toFun v = xyz := by decide
  let g : @Quiver.Hom SegalGamma _ m (3 : ℕ) := SegalGamma.ofFun fun i =>
    if a.hom.toFun i.succ = 1 then 1 else if b.hom.toFun i.succ = 1 then 2
    else if c.hom.toFun i.succ = 1 then 3 else 0
  have k := fun i : Fin m => key (a.hom.toFun i.succ) _ (c.hom.toFun i.succ) _ (s₁.values i.succ)
    _ (s₂.values i.succ) _ (s₃.values i.succ) (s₄.values i.succ) _ rfl
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine SegalGamma.hom_ext fun j => ?_
  · exact Fin.cases a.hom.map_point.symm (fun i => (k i).1) j
  · exact Fin.cases b.hom.map_point.symm (fun i => (k i).2.1) j
  · exact Fin.cases c.hom.map_point.symm (fun i => (k i).2.2.1) j
  · exact Fin.cases ab.hom.map_point.symm (fun i => (k i).2.2.2.1) j
  · exact Fin.cases bc.hom.map_point.symm (fun i => (k i).2.2.2.2.1) j
  · exact Fin.cases abc.hom.map_point.symm (fun i => (k i).2.2.2.2.2) j

/-! ### Diagrams of categories with invertible Segal functors -/

variable (P : SegalGamma ⥤ Cat.{v, u})

/-- The category at `⟨m⟩` of a diagram of categories over `Γ`. -/
abbrev gammaLevel (m : ℕ) : Type u := ↥(P.obj m)

/-- The functor induced by a morphism of `Γ`. -/
abbrev gammaPr {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) : gammaLevel P m ⥤ gammaLevel P k :=
  (P.map f).toFunctor

/-- The Segal functor to the tuples. -/
abbrev gammaSegal (m : ℕ) : gammaLevel P m ⥤ (Fin m → gammaLevel P 1) :=
  Functor.pi' fun β => gammaPr P (SegalGamma.segalMorphism m β)

/-- A diagram of categories over `Γ` all of whose Segal functors are equivalences. -/
def SegalDiagram : Prop :=
  ∀ m : ℕ, (gammaSegal P m).IsEquivalence

namespace SegalDiagram

variable {P} {m k : ℕ}

/-- A composite of morphisms of `Γ` gives the composite functor. -/
theorem pr_comp {l : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (g : @Quiver.Hom SegalGamma _ k l)
    {c : @Quiver.Hom SegalGamma _ m l} (h : f ≫ g = c) :
    gammaPr P c = gammaPr P f ⋙ gammaPr P g := by
  subst h
  exact congrArg Cat.Hom.toFunctor (P.map_comp f g)

/-- The identification of the functor of a composite with the composite functor. -/
def cmp {l : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (g : @Quiver.Hom SegalGamma _ k l)
    {c : @Quiver.Hom SegalGamma _ m l} (h : f ≫ g = c) :
    gammaPr P c ≅ gammaPr P f ⋙ gammaPr P g :=
  eqToIso (pr_comp f g h)

/-- The functor to pairs given by the two Segal morphisms of `⟨2⟩`. -/
abbrev pair (P : SegalGamma ⥤ Cat.{v, u}) : gammaLevel P 2 ⥤ gammaLevel P 1 × gammaLevel P 1 :=
  (gammaPr P (SegalGamma.segalMorphism 2 0)).prod' (gammaPr P (SegalGamma.segalMorphism 2 1))

variable (hP : SegalDiagram P)
include hP

/-- The pairs functor is an equivalence. -/
theorem isEquivalence_pair : (pair P).IsEquivalence := by
  have := hP 2
  refine { faithful := ⟨fun {S S' f g} h => ?_⟩, full := ⟨fun {S S'} u => ?_⟩, essSurj :=
    ⟨fun X => ?_⟩ }
  · exact (gammaSegal P 2).map_injective
      (funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
  · obtain ⟨f, hf⟩ := (gammaSegal P 2).map_surjective
      (Fin.cons u.1 (Fin.cons u.2 fun i => i.elim0) :
        ∀ β, (gammaSegal P 2).obj S β ⟶ (gammaSegal P 2).obj S' β)
    exact ⟨f, Prod.hom_ext (congrFun hf 0) (congrFun hf 1)⟩
  · obtain ⟨S, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := gammaSegal P 2) ![X.1, X.2]
    exact ⟨S, ⟨Iso.prod (Pi.isoApp e 0) (Pi.isoApp e 1)⟩⟩

/-- Every family of objects is, up to isomorphism, the images of one object over `⟨m⟩`. -/
noncomputable def lift (x : Fin m → gammaLevel P 1) : gammaLevel P m :=
  have := hP m
  (gammaSegal P m).objPreimage x

/-- The images of the chosen object over `⟨m⟩`. -/
noncomputable def liftIso (x : Fin m → gammaLevel P 1) (i : Fin m) :
    x i ≅ (gammaPr P (SegalGamma.segalMorphism m i)).obj (hP.lift x) :=
  have := hP m
  (Pi.isoApp ((gammaSegal P m).objObjPreimageIso x) i).symm

/-- There is one morphism between objects over `⟨m⟩` with given images. -/
theorem existsUnique_map {W W' : gammaLevel P m}
    (u : ∀ i, (gammaPr P (SegalGamma.segalMorphism m i)).obj W ⟶
      (gammaPr P (SegalGamma.segalMorphism m i)).obj W') :
    ∃! φ : W ⟶ W', ∀ i, (gammaPr P (SegalGamma.segalMorphism m i)).map φ = u i := by
  have := hP m
  obtain ⟨φ, hφ⟩ := (gammaSegal P m).map_surjective (X := W) (Y := W') u
  exact ⟨φ, congrFun hφ, fun ψ hψ => (gammaSegal P m).map_injective
    ((funext hψ : (gammaSegal P m).map ψ = u).trans hφ.symm)⟩

/-- The tensor product as a functor: the inverse of the pairs functor followed by the fold. -/
noncomputable def tensorFunctor : gammaLevel P 1 × gammaLevel P 1 ⥤ gammaLevel P 1 :=
  have := hP.isEquivalence_pair
  (pair P).asEquivalence.inverse ⋙ gammaPr P gammaFold

/-- The comparison of the tensor product of the two images with the fold. -/
noncomputable def pairIso : pair P ⋙ hP.tensorFunctor ≅ gammaPr P gammaFold :=
  have := hP.isEquivalence_pair
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pair P).asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

variable {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- The comparison of a decomposition, on the whole category at `⟨m⟩`. -/
noncomputable def splitIso (s : GammaSplit a b c) :
    (gammaPr P a).prod' (gammaPr P b) ⋙ hP.tensorFunctor ≅ gammaPr P c :=
  eqToIso (by rw [pr_comp _ _ s.fst_eq, pr_comp _ _ s.snd_eq]; rfl) ≪≫
    Functor.isoWhiskerLeft (gammaPr P s.map) hP.pairIso ≪≫ (cmp _ _ s.fold_eq).symm

/-- The tensor product of two morphisms into images of one object, folded. -/
noncomputable def fold (s : GammaSplit a b c) {W : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) :
    hP.tensorFunctor.obj (x, y) ⟶ (gammaPr P c).obj W :=
  hP.tensorFunctor.map (ix ×ₘ iy) ≫ (hP.splitIso s).hom.app W

/-- Folding, written at the image over `⟨2⟩`. -/
theorem fold_eq (s : GammaSplit a b c) {W : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) :
    hP.fold s ix iy = hP.tensorFunctor.map (ix ×ₘ iy) ≫
      (hP.tensorFunctor.map (eqToHom (Functor.congr_obj (pr_comp _ _ s.fst_eq) W) ×ₘ
          eqToHom (Functor.congr_obj (pr_comp _ _ s.snd_eq) W)) ≫
        hP.pairIso.hom.app ((gammaPr P s.map).obj W) ≫
          eqToHom (Functor.congr_obj (pr_comp _ _ s.fold_eq) W).symm) := by
  have e : ∀ {X X' Y Y' : gammaLevel P 1} (h₁ : X = X') (h₂ : Y = Y'),
      hP.tensorFunctor.map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun a b => hP.tensorFunctor.obj (a, b)) h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact hP.tensorFunctor.map_id _
  rw [e]
  simp [fold, splitIso, cmp, eqToHom_app]

instance (s : GammaSplit a b c) {W : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) [IsIso ix] [IsIso iy] :
    IsIso (hP.fold s ix iy) := by
  have : IsIso (ix ×ₘ iy) := (asIso ix).prod (asIso iy) |>.isIso_hom
  unfold fold
  infer_instance

/-- The folded morphism as an isomorphism. -/
noncomputable def foldIso (s : GammaSplit a b c) {W : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ≅ (gammaPr P a).obj W) (iy : y ≅ (gammaPr P b).obj W) :
    hP.tensorFunctor.obj (x, y) ≅ (gammaPr P c).obj W :=
  asIso (hP.fold s ix.hom iy.hom)

/-- Folding commutes with morphisms into the two sides. -/
theorem map_comp_fold (s : GammaSplit a b c) {W : gammaLevel P m} {x x' y y' : gammaLevel P 1}
    (f : x ⟶ x') (g : y ⟶ y') (ix : x' ⟶ (gammaPr P a).obj W)
    (iy : y' ⟶ (gammaPr P b).obj W) :
    hP.tensorFunctor.map (f ×ₘ g) ≫ hP.fold s ix iy = hP.fold s (f ≫ ix) (g ≫ iy) := by
  rw [fold, fold, ← Category.assoc, ← Functor.map_comp]
  rfl

/-- Folding is natural in the object over `⟨m⟩`. -/
theorem fold_comp_map (s : GammaSplit a b c) {W W' : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) (φ : W ⟶ W') :
    hP.fold s ix iy ≫ (gammaPr P c).map φ =
      hP.fold s (ix ≫ (gammaPr P a).map φ) (iy ≫ (gammaPr P b).map φ) := by
  rw [fold, fold, Category.assoc, ← (hP.splitIso s).hom.naturality φ, ← Category.assoc]
  congr 1
  exact (Functor.map_comp _ _ _).symm

/-- Folding at an image is folding at the object along the pulled back decomposition. -/
theorem fold_comp (s : GammaSplit a b c) (h : @Quiver.Hom SegalGamma _ k m)
    {a' b' c' : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : h ≫ a = a') (hb : h ≫ b = b')
    (hc : h ≫ c = c') (t : GammaSplit a' b' c') {W : gammaLevel P k} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a').obj W) (iy : y ⟶ (gammaPr P b').obj W) :
    hP.fold t ix iy ≫ ((cmp h c hc).app W).hom =
      hP.fold s (ix ≫ ((cmp h a ha).app W).hom) (iy ≫ ((cmp h b hb).app W).hom) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  obtain ⟨f', hfa, hfb, hfc⟩ := t
  obtain rfl : h ≫ f = f' :=
    GammaSplit.map_eq ⟨h ≫ f, by rw [Category.assoc]; exact ha, by rw [Category.assoc]; exact hb,
      by rw [Category.assoc]; exact hc⟩ ⟨f', hfa, hfb, hfc⟩
  subst ha hb hc
  have hS : (gammaPr P (h ≫ f)).obj W = (gammaPr P f).obj ((gammaPr P h).obj W) :=
    Functor.congr_obj (pr_comp h f rfl) W
  simp only [fold, splitIso, cmp, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Iso.symm_hom, eqToIso.inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.assoc, eqToHom_trans]
  have e : ∀ {X X' Y Y' : gammaLevel P 1} (h₁ : X = X') (h₂ : Y = Y'),
      hP.tensorFunctor.map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun a b => hP.tensorFunctor.obj (a, b)) h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact hP.tensorFunctor.map_id _
  rw [NatTrans.congr hP.pairIso.hom hS]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, Category.assoc]
  have hm : ∀ {X X' X'' Y Y' Y'' : gammaLevel P 1} (p : X ⟶ X') (q : X' ⟶ X'') (r : Y ⟶ Y')
      (t : Y' ⟶ Y''), hP.tensorFunctor.map ((p ≫ q) ×ₘ (r ≫ t)) =
        hP.tensorFunctor.map (p ×ₘ r) ≫ hP.tensorFunctor.map (q ×ₘ t) :=
    fun p q r t => hP.tensorFunctor.map_comp (p ×ₘ r) (q ×ₘ t)
  rw [hm, e, Category.assoc]
  simp only [eqToHom_trans_assoc]

/-! ### The unit -/

/-- The unit object: the image of an object over `⟨0⟩`. -/
noncomputable abbrev unitObj : gammaLevel P 1 :=
  (gammaPr P gammaFromZero).obj (hP.lift Fin.elim0)

/-- There is one morphism between two objects over `⟨0⟩`. -/
noncomputable def zeroIso (W W' : gammaLevel P 0) : W ≅ W' :=
  have := hP 0
  (gammaSegal P 0).preimageIso (Pi.isoMk fun i => i.elim0)

/-- Two morphisms between objects over `⟨0⟩` are equal. -/
theorem zero_hom_ext {W W' : gammaLevel P 0} (f g : W ⟶ W') : f = g :=
  have := hP 0
  (gammaSegal P 0).map_injective (funext fun i => i.elim0)

/-- The unit is the image of every object under the map that forgets all elements. -/
noncomputable def baseIso (W : gammaLevel P m) :
    hP.unitObj ≅ (gammaPr P (gammaToZero m ≫ gammaFromZero)).obj W :=
  (gammaPr P gammaFromZero).mapIso (hP.zeroIso _ ((gammaPr P (gammaToZero m)).obj W)) ≪≫
    ((cmp (gammaToZero m) gammaFromZero rfl).app W).symm

/-- The comparison of the unit, through any object over `⟨0⟩` equal to the image of the object
under the map that forgets all elements. -/
theorem baseIso_hom_of_eq (W : gammaLevel P m) {S : gammaLevel P 0}
    (hS : S = (gammaPr P (gammaToZero m)).obj W) :
    (hP.baseIso W).hom = (gammaPr P gammaFromZero).map (hP.zeroIso (hP.lift Fin.elim0) S).hom ≫
      eqToHom ((congrArg (gammaPr P gammaFromZero).obj hS).trans
        (Functor.congr_obj (pr_comp (gammaToZero m) gammaFromZero rfl) W).symm) := by
  subst hS
  simp [baseIso, cmp, eqToHom_app]

/-- The comparison of the unit is natural. -/
theorem baseIso_naturality {W W' : gammaLevel P m} (φ : W ⟶ W') :
    (hP.baseIso W).hom ≫ (gammaPr P (gammaToZero m ≫ gammaFromZero)).map φ =
      (hP.baseIso W').hom := by
  simp only [baseIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← (cmp (gammaToZero m) gammaFromZero rfl).inv.naturality φ, ← Category.assoc]
  congr 1
  rw [Functor.comp_map, ← Functor.map_comp]
  exact congrArg _ (hP.zero_hom_ext _ _)

/-- The comparison of the unit at an image is that at the object. -/
theorem baseIso_comp (h : @Quiver.Hom SegalGamma _ k m)
    (hz : h ≫ (gammaToZero m ≫ gammaFromZero) = gammaToZero k ≫ gammaFromZero)
    (W : gammaLevel P k) :
    (hP.baseIso W).hom ≫ ((cmp h _ hz).app W).hom =
      (hP.baseIso ((gammaPr P h).obj W)).hom := by
  have hW : (gammaPr P (gammaToZero k)).obj W =
      (gammaPr P (gammaToZero m)).obj ((gammaPr P h).obj W) :=
    Functor.congr_obj (pr_comp h (gammaToZero m) (SegalGamma.hom_ext fun j => by
      refine Fin.cases (h ≫ gammaToZero m).hom.map_point (fun i => ?_) j
      exact Subsingleton.elim (α := Fin 1) _ _)) W
  simp only [baseIso, cmp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, eqToIso.hom, eqToIso.inv, eqToHom_app, Category.assoc, eqToHom_trans]
  rw [show (hP.zeroIso (hP.lift Fin.elim0)
      ((gammaPr P (gammaToZero m)).obj ((gammaPr P h).obj W))).hom =
    (hP.zeroIso (hP.lift Fin.elim0) ((gammaPr P (gammaToZero k)).obj W)).hom ≫ eqToHom hW from
      hP.zero_hom_ext _ _, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]

/-! ### The coherence isomorphisms -/

/-- The decomposition of the first two of three elements. -/
def split₁₂ : GammaSplit (SegalGamma.segalMorphism 3 0) (SegalGamma.segalMorphism 3 1)
    (SegalGamma.ofFun ![1, 1, 0]) :=
  GammaSplit.ofValues (by decide)

/-- The decomposition of the last two of three elements. -/
def split₂₃ : GammaSplit (SegalGamma.segalMorphism 3 1) (SegalGamma.segalMorphism 3 2)
    (SegalGamma.ofFun ![0, 1, 1]) :=
  GammaSplit.ofValues (by decide)

/-- The decomposition of three elements as the first two and the last. -/
def split₁₂₃ : GammaSplit (SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.segalMorphism 3 2)
    (SegalGamma.ofFun ![1, 1, 1]) :=
  GammaSplit.ofValues (by decide)

/-- The decomposition of three elements as the first and the last two. -/
def split₁₂₃' : GammaSplit (SegalGamma.segalMorphism 3 0) (SegalGamma.ofFun ![0, 1, 1])
    (SegalGamma.ofFun ![1, 1, 1]) :=
  GammaSplit.ofValues (by decide)

/-- The decomposition of two elements. -/
def split₂ : GammaSplit (SegalGamma.segalMorphism 2 0) (SegalGamma.segalMorphism 2 1) gammaFold :=
  GammaSplit.ofValues (by decide)

/-- The image of the lift of one object. -/
noncomputable abbrev liftIso₁ (x : gammaLevel P 1) :
    x ≅ (gammaPr P (SegalGamma.segalMorphism 1 0)).obj (hP.lift ![x]) :=
  hP.liftIso ![x] 0

/-- The first image of the lift of a pair. -/
noncomputable abbrev fstIso (x y : gammaLevel P 1) :
    x ≅ (gammaPr P (SegalGamma.segalMorphism 2 0)).obj (hP.lift ![x, y]) :=
  hP.liftIso ![x, y] 0

/-- The second image of the lift of a pair. -/
noncomputable abbrev sndIso (x y : gammaLevel P 1) :
    y ≅ (gammaPr P (SegalGamma.segalMorphism 2 1)).obj (hP.lift ![x, y]) :=
  hP.liftIso ![x, y] 1

/-- The first image of the lift of a triple. -/
noncomputable abbrev tripleIso₁ (x y z : gammaLevel P 1) :
    x ≅ (gammaPr P (SegalGamma.segalMorphism 3 0)).obj (hP.lift ![x, y, z]) :=
  hP.liftIso ![x, y, z] 0

/-- The second image of the lift of a triple. -/
noncomputable abbrev tripleIso₂ (x y z : gammaLevel P 1) :
    y ≅ (gammaPr P (SegalGamma.segalMorphism 3 1)).obj (hP.lift ![x, y, z]) :=
  hP.liftIso ![x, y, z] 1

/-- The third image of the lift of a triple. -/
noncomputable abbrev tripleIso₃ (x y z : gammaLevel P 1) :
    z ≅ (gammaPr P (SegalGamma.segalMorphism 3 2)).obj (hP.lift ![x, y, z]) :=
  hP.liftIso ![x, y, z] 2

variable (x y z : gammaLevel P 1)

/-- The associativity isomorphism: the two ways to fold the lift of a triple to `⟨3⟩`. -/
noncomputable def assocIso :
    hP.tensorFunctor.obj (hP.tensorFunctor.obj (x, y), z) ≅
      hP.tensorFunctor.obj (x, hP.tensorFunctor.obj (y, z)) :=
  hP.foldIso split₁₂₃ (hP.foldIso split₁₂ (hP.tripleIso₁ x y z) (hP.tripleIso₂ x y z))
      (hP.tripleIso₃ x y z) ≪≫
    (hP.foldIso split₁₂₃' (hP.tripleIso₁ x y z)
      (hP.foldIso split₂₃ (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).symm

/-- The symmetry: the two ways to fold the lift of a pair to `⟨2⟩`. -/
noncomputable def braidIso : hP.tensorFunctor.obj (x, y) ≅ hP.tensorFunctor.obj (y, x) :=
  hP.foldIso split₂ (hP.fstIso x y) (hP.sndIso x y) ≪≫
    (hP.foldIso split₂.symm (hP.sndIso x y) (hP.fstIso x y)).symm

/-- The left unit isomorphism. -/
noncomputable def leftIso : hP.tensorFunctor.obj (hP.unitObj, x) ≅ x :=
  hP.foldIso (GammaSplit.unitLeft _) (hP.baseIso _) (hP.liftIso₁ x) ≪≫
    (hP.liftIso₁ x).symm

/-- The right unit isomorphism. -/
noncomputable def rightIso : hP.tensorFunctor.obj (x, hP.unitObj) ≅ x :=
  hP.foldIso (GammaSplit.unitRight _) (hP.liftIso₁ x) (hP.baseIso _) ≪≫
    (hP.liftIso₁ x).symm

variable {x y z}

/-- The associativity isomorphism is the comparison of the two foldings of any three morphisms
into images of one object. -/
theorem assocIso_fold {ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    {c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s₁ : GammaSplit a b ab) (s₂ : GammaSplit b c bc)
    (s₃ : GammaSplit ab c abc) (s₄ : GammaSplit a bc abc) {W : gammaLevel P m}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W)
    (iz : z ⟶ (gammaPr P c).obj W) :
    (hP.assocIso x y z).hom ≫ hP.fold s₄ ix (hP.fold s₂ iy iz) =
      hP.fold s₃ (hP.fold s₁ ix iy) iz := by
  obtain ⟨g, ha, hb, hc, hab, hbc, habc⟩ := exists_gammaTriple s₁ s₂ s₃ s₄
  rw [← cancel_mono ((cmp g _ habc).app W).hom, Category.assoc,
    hP.fold_comp split₁₂₃' g ha hbc habc, hP.fold_comp split₂₃ g hb hc hbc,
    hP.fold_comp split₁₂₃ g hab hc habc, hP.fold_comp split₁₂ g ha hb hab]
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x, y, z])
    (W' := (gammaPr P g).obj W)
    (Fin.cons ((hP.tripleIso₁ x y z).inv ≫ ix ≫ ((cmp g _ ha).app W).hom)
      (Fin.cons ((hP.tripleIso₂ x y z).inv ≫ iy ≫ ((cmp g _ hb).app W).hom)
        (Fin.cons ((hP.tripleIso₃ x y z).inv ≫ iz ≫ ((cmp g _ hc).app W).hom)
          fun i => i.elim0)))
  let jx := hP.tripleIso₁ x y z
  let jy := hP.tripleIso₂ x y z
  let jz := hP.tripleIso₃ x y z
  have h₀ : jx.hom ≫ (gammaPr P (SegalGamma.segalMorphism 3 0)).map φ =
      ix ≫ ((cmp g _ ha).app W).hom :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  have h₁ : jy.hom ≫ (gammaPr P (SegalGamma.segalMorphism 3 1)).map φ =
      iy ≫ ((cmp g _ hb).app W).hom :=
    (congrArg (jy.hom ≫ ·) (hφ 1)).trans (jy.hom_inv_id_assoc _)
  have h₂ : jz.hom ≫ (gammaPr P (SegalGamma.segalMorphism 3 2)).map φ =
      iz ≫ ((cmp g _ hc).app W).hom :=
    (congrArg (jz.hom ≫ ·) (hφ 2)).trans (jz.hom_inv_id_assoc _)
  rw [← h₀, ← h₁, ← h₂, ← hP.fold_comp_map split₂₃ _ _ φ, ← hP.fold_comp_map split₁₂ _ _ φ,
    ← hP.fold_comp_map split₁₂₃' _ _ φ, ← hP.fold_comp_map split₁₂₃ _ _ φ, ← Category.assoc]
  congr 1
  simp [assocIso, foldIso, jx, jy, jz]

/-- The symmetry is the comparison of the two foldings of any two morphisms into images of one
object. -/
theorem braidIso_fold (s : GammaSplit a b c) (t : GammaSplit b a c) {W : gammaLevel P m}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) :
    (hP.braidIso x y).hom ≫ hP.fold t iy ix = hP.fold s ix iy := by
  rw [← cancel_mono ((cmp s.map _ s.fold_eq).app W).hom, Category.assoc,
    hP.fold_comp split₂.symm s.map s.snd_eq s.fst_eq s.fold_eq,
    hP.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq]
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x, y])
    (W' := (gammaPr P s.map).obj W)
    (Fin.cons ((hP.fstIso x y).inv ≫ ix ≫ ((cmp s.map _ s.fst_eq).app W).hom)
      (Fin.cons ((hP.sndIso x y).inv ≫ iy ≫ ((cmp s.map _ s.snd_eq).app W).hom)
        fun i => i.elim0))
  let jx := hP.fstIso x y
  let jy := hP.sndIso x y
  have h₀ : jx.hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 0)).map φ =
      ix ≫ ((cmp s.map _ s.fst_eq).app W).hom :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  have h₁ : jy.hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 1)).map φ =
      iy ≫ ((cmp s.map _ s.snd_eq).app W).hom :=
    (congrArg (jy.hom ≫ ·) (hφ 1)).trans (jy.hom_inv_id_assoc _)
  rw [← h₀, ← h₁, ← hP.fold_comp_map split₂.symm _ _ φ, ← hP.fold_comp_map split₂ _ _ φ,
    ← Category.assoc]
  congr 1
  simp [braidIso, foldIso, jx, jy]

/-- The left unit isomorphism at any morphism into an image. -/
theorem leftIso_fold (s : GammaSplit (gammaToZero m ≫ gammaFromZero) a a) {W : gammaLevel P m}
    (ix : x ⟶ (gammaPr P a).obj W) :
    (hP.leftIso x).hom ≫ ix = hP.fold s (hP.baseIso W).hom ix := by
  have hz : a ≫ (gammaToZero 1 ≫ gammaFromZero) = gammaToZero m ≫ gammaFromZero :=
    SegalGamma.hom_ext fun j => by
      refine Fin.cases (a ≫ (gammaToZero 1 ≫ gammaFromZero)).hom.map_point (fun i => ?_) j
      have key : ∀ v : Fin 2, (gammaToZero 1 ≫ gammaFromZero).hom.toFun v = 0 := by decide
      exact key _
  have hd : a ≫ SegalGamma.segalMorphism 1 0 = a := SegalGamma.hom_ext fun j => by
    have key : ∀ v : Fin 2, (SegalGamma.segalMorphism 1 0).hom.toFun v = v := by decide
    exact key _
  rw [← cancel_mono ((cmp a _ hd).app W).hom, Category.assoc,
    hP.fold_comp (GammaSplit.unitLeft (SegalGamma.segalMorphism 1 0)) a hz hd hd,
    hP.baseIso_comp a hz]
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x]) (W' := (gammaPr P a).obj W)
    (Fin.cons ((hP.liftIso₁ x).inv ≫ ix ≫ ((cmp a _ hd).app W).hom) fun i => i.elim0)
  let jx := hP.liftIso₁ x
  have h₀ : jx.hom ≫ (gammaPr P (SegalGamma.segalMorphism 1 0)).map φ =
      ix ≫ ((cmp a _ hd).app W).hom :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  rw [← h₀, ← hP.baseIso_naturality φ, ← hP.fold_comp_map _ _ _ φ, ← Category.assoc]
  congr 1
  simp [leftIso, foldIso, jx]

/-- The right unit isomorphism at any morphism into an image. -/
theorem rightIso_fold (s : GammaSplit a (gammaToZero m ≫ gammaFromZero) a) {W : gammaLevel P m}
    (ix : x ⟶ (gammaPr P a).obj W) :
    (hP.rightIso x).hom ≫ ix = hP.fold s ix (hP.baseIso W).hom := by
  have hz : a ≫ (gammaToZero 1 ≫ gammaFromZero) = gammaToZero m ≫ gammaFromZero :=
    SegalGamma.hom_ext fun j => by
      refine Fin.cases (a ≫ (gammaToZero 1 ≫ gammaFromZero)).hom.map_point (fun i => ?_) j
      have key : ∀ v : Fin 2, (gammaToZero 1 ≫ gammaFromZero).hom.toFun v = 0 := by decide
      exact key _
  have hd : a ≫ SegalGamma.segalMorphism 1 0 = a := SegalGamma.hom_ext fun j => by
    have key : ∀ v : Fin 2, (SegalGamma.segalMorphism 1 0).hom.toFun v = v := by decide
    exact key _
  rw [← cancel_mono ((cmp a _ hd).app W).hom, Category.assoc,
    hP.fold_comp (GammaSplit.unitRight (SegalGamma.segalMorphism 1 0)) a hd hz hd,
    hP.baseIso_comp a hz]
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x]) (W' := (gammaPr P a).obj W)
    (Fin.cons ((hP.liftIso₁ x).inv ≫ ix ≫ ((cmp a _ hd).app W).hom) fun i => i.elim0)
  let jx := hP.liftIso₁ x
  have h₀ : jx.hom ≫ (gammaPr P (SegalGamma.segalMorphism 1 0)).map φ =
      ix ≫ ((cmp a _ hd).app W).hom :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  rw [← h₀, ← hP.baseIso_naturality φ, ← hP.fold_comp_map _ _ _ φ, ← Category.assoc]
  congr 1
  simp [rightIso, foldIso, jx]

/-! ### The laws -/

variable {x' y' z' : gammaLevel P 1}

/-- The associativity isomorphism is natural. -/
theorem assocIso_naturality (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    hP.tensorFunctor.map (hP.tensorFunctor.map (f ×ₘ g) ×ₘ h) ≫ (hP.assocIso x' y' z').hom =
      (hP.assocIso x y z).hom ≫ hP.tensorFunctor.map (f ×ₘ hP.tensorFunctor.map (g ×ₘ h)) := by
  let ix := hP.tripleIso₁ x' y' z'
  let iy := hP.tripleIso₂ x' y' z'
  let iz := hP.tripleIso₃ x' y' z'
  rw [← cancel_mono (hP.foldIso split₁₂₃' ix (hP.foldIso split₂₃ iy iz)).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃', hP.map_comp_fold, hP.map_comp_fold,
    hP.map_comp_fold, hP.map_comp_fold, hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃']

/-- The symmetry is natural. -/
theorem braidIso_naturality (f : x ⟶ x') (g : y ⟶ y') :
    hP.tensorFunctor.map (f ×ₘ g) ≫ (hP.braidIso x' y').hom =
      (hP.braidIso x y).hom ≫ hP.tensorFunctor.map (g ×ₘ f) := by
  let ix := hP.fstIso x' y'
  let iy := hP.sndIso x' y'
  rw [← cancel_mono (hP.foldIso split₂.symm iy ix).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.braidIso_fold split₂, hP.map_comp_fold, hP.map_comp_fold, hP.braidIso_fold split₂]

/-- The left unit isomorphism is natural. -/
theorem leftIso_naturality (f : x ⟶ x') :
    hP.tensorFunctor.map (𝟙 hP.unitObj ×ₘ f) ≫ (hP.leftIso x').hom =
      (hP.leftIso x).hom ≫ f := by
  rw [← cancel_mono (hP.liftIso₁ x').hom, Category.assoc, Category.assoc,
    hP.leftIso_fold (GammaSplit.unitLeft _), hP.map_comp_fold, Category.id_comp,
    hP.leftIso_fold (GammaSplit.unitLeft _)]

/-- The right unit isomorphism is natural. -/
theorem rightIso_naturality (f : x ⟶ x') :
    hP.tensorFunctor.map (f ×ₘ 𝟙 hP.unitObj) ≫ (hP.rightIso x').hom =
      (hP.rightIso x).hom ≫ f := by
  rw [← cancel_mono (hP.liftIso₁ x').hom, Category.assoc, Category.assoc,
    hP.rightIso_fold (GammaSplit.unitRight _), hP.map_comp_fold, Category.id_comp,
    hP.rightIso_fold (GammaSplit.unitRight _)]

/-- The pentagon identity. -/
theorem pentagon (w x y z : gammaLevel P 1) :
    hP.tensorFunctor.map ((hP.assocIso w x y).hom ×ₘ 𝟙 z) ≫
        (hP.assocIso w (hP.tensorFunctor.obj (x, y)) z).hom ≫
          hP.tensorFunctor.map (𝟙 w ×ₘ (hP.assocIso x y z).hom) =
      (hP.assocIso (hP.tensorFunctor.obj (w, x)) y z).hom ≫
        (hP.assocIso w x (hP.tensorFunctor.obj (y, z))).hom := by
  let a₀ := SegalGamma.segalMorphism 4 0
  let a₁ := SegalGamma.segalMorphism 4 1
  let a₂ := SegalGamma.segalMorphism 4 2
  let a₃ := SegalGamma.segalMorphism 4 3
  let q₀₁ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 0, 0]
  let q₁₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 1, 1, 0]
  let q₂₃ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 0, 1, 1]
  let q₀₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1, 0]
  let q₁₃ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 1, 1, 1]
  let q : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1, 1]
  let e₀₁ : GammaSplit a₀ a₁ q₀₁ := GammaSplit.ofValues (by decide)
  let e₁₂ : GammaSplit a₁ a₂ q₁₂ := GammaSplit.ofValues (by decide)
  let e₂₃ : GammaSplit a₂ a₃ q₂₃ := GammaSplit.ofValues (by decide)
  let d₀₂ : GammaSplit q₀₁ a₂ q₀₂ := GammaSplit.ofValues (by decide)
  let d₀₂' : GammaSplit a₀ q₁₂ q₀₂ := GammaSplit.ofValues (by decide)
  let d₁₃ : GammaSplit q₁₂ a₃ q₁₃ := GammaSplit.ofValues (by decide)
  let d₁₃' : GammaSplit a₁ q₂₃ q₁₃ := GammaSplit.ofValues (by decide)
  let t₁ : GammaSplit q₀₂ a₃ q := GammaSplit.ofValues (by decide)
  let t₂ : GammaSplit a₀ q₁₃ q := GammaSplit.ofValues (by decide)
  let t₃ : GammaSplit q₀₁ q₂₃ q := GammaSplit.ofValues (by decide)
  let iw : w ≅ _ := hP.liftIso ![w, x, y, z] 0
  let ix : x ≅ _ := hP.liftIso ![w, x, y, z] 1
  let iy : y ≅ _ := hP.liftIso ![w, x, y, z] 2
  let iz : z ≅ _ := hP.liftIso ![w, x, y, z] 3
  rw [← cancel_mono (hP.foldIso t₂ iw (hP.foldIso d₁₃' ix (hP.foldIso e₂₃ iy iz))).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.map_comp_fold, Category.id_comp, hP.assocIso_fold e₁₂ e₂₃ d₁₃ d₁₃',
    hP.assocIso_fold d₀₂' d₁₃ t₁ t₂, hP.map_comp_fold, Category.id_comp,
    hP.assocIso_fold e₀₁ e₁₂ d₀₂ d₀₂', hP.assocIso_fold e₀₁ d₁₃' t₃ t₂,
    hP.assocIso_fold d₀₂ e₂₃ t₁ t₃]

/-- The triangle identity. -/
theorem triangle (x y : gammaLevel P 1) :
    (hP.assocIso x hP.unitObj y).hom ≫ hP.tensorFunctor.map (𝟙 x ×ₘ (hP.leftIso y).hom) =
      hP.tensorFunctor.map ((hP.rightIso x).hom ×ₘ 𝟙 y) := by
  rw [← cancel_mono (hP.foldIso split₂ (hP.fstIso x y) (hP.sndIso x y)).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.map_comp_fold, hP.map_comp_fold, Category.id_comp, Category.id_comp,
    hP.leftIso_fold (GammaSplit.unitLeft _), hP.rightIso_fold (GammaSplit.unitRight _),
    hP.assocIso_fold (GammaSplit.unitRight _) (GammaSplit.unitLeft _) split₂ split₂]

/-- Exchanging twice gives the identity. -/
theorem braidIso_symm (x y : gammaLevel P 1) :
    (hP.braidIso x y).hom ≫ (hP.braidIso y x).hom = 𝟙 _ := by
  rw [← cancel_mono (hP.foldIso split₂ (hP.fstIso x y) (hP.sndIso x y)).hom]
  simp only [foldIso, asIso_hom, Category.assoc, Category.id_comp]
  rw [hP.braidIso_fold split₂.symm, hP.braidIso_fold split₂]

/-- The first hexagon identity. -/
theorem hexagon (x y z : gammaLevel P 1) :
    (hP.assocIso x y z).hom ≫ (hP.braidIso x (hP.tensorFunctor.obj (y, z))).hom ≫
        (hP.assocIso y z x).hom =
      hP.tensorFunctor.map ((hP.braidIso x y).hom ×ₘ 𝟙 z) ≫ (hP.assocIso y x z).hom ≫
        hP.tensorFunctor.map (𝟙 y ×ₘ (hP.braidIso x z).hom) := by
  let q : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 0, 1]
  let e : GammaSplit (SegalGamma.segalMorphism 3 2) (SegalGamma.segalMorphism 3 0) q :=
    GammaSplit.ofValues (by decide)
  let t : GammaSplit (SegalGamma.segalMorphism 3 1) q (SegalGamma.ofFun ![1, 1, 1]) :=
    GammaSplit.ofValues (by decide)
  let ix : x ≅ _ := hP.tripleIso₁ x y z
  let iy : y ≅ _ := hP.tripleIso₂ x y z
  let iz : z ≅ _ := hP.tripleIso₃ x y z
  rw [← cancel_mono (hP.foldIso t iy (hP.foldIso e iz ix)).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  rw [hP.map_comp_fold, Category.id_comp, hP.braidIso_fold e.symm,
    hP.assocIso_fold split₂₃ e split₁₂₃'.symm t, hP.braidIso_fold split₁₂₃',
    hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃',
    hP.assocIso_fold split₁₂.symm e.symm split₁₂₃ t, hP.map_comp_fold, Category.id_comp,
    hP.braidIso_fold split₁₂]

/-- The second hexagon identity. -/
theorem hexagon_inv (x y z : gammaLevel P 1) :
    (hP.assocIso x y z).inv ≫ (hP.braidIso (hP.tensorFunctor.obj (x, y)) z).hom ≫
        (hP.assocIso z x y).inv =
      hP.tensorFunctor.map (𝟙 x ×ₘ (hP.braidIso y z).hom) ≫ (hP.assocIso x z y).inv ≫
        hP.tensorFunctor.map ((hP.braidIso x z).hom ×ₘ 𝟙 y) := by
  let q : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 0, 1]
  let e : GammaSplit (SegalGamma.segalMorphism 3 2) (SegalGamma.segalMorphism 3 0) q :=
    GammaSplit.ofValues (by decide)
  let t : GammaSplit q (SegalGamma.segalMorphism 3 1) (SegalGamma.ofFun ![1, 1, 1]) :=
    GammaSplit.ofValues (by decide)
  let ix : x ≅ _ := hP.tripleIso₁ x y z
  let iy : y ≅ _ := hP.tripleIso₂ x y z
  let iz : z ≅ _ := hP.tripleIso₃ x y z
  rw [← cancel_mono (hP.foldIso t (hP.foldIso e iz ix) iy).hom]
  simp only [foldIso, asIso_hom, Category.assoc]
  have h₁ := hP.assocIso_fold e split₁₂ t split₁₂₃.symm iz.hom ix.hom iy.hom
  have h₂ := hP.assocIso_fold e.symm split₂₃.symm t split₁₂₃' ix.hom iz.hom iy.hom
  have h₃ := hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃' ix.hom iy.hom iz.hom
  rw [← Iso.eq_inv_comp] at h₁ h₂ h₃
  rw [hP.map_comp_fold, Category.id_comp, hP.braidIso_fold e.symm, ← h₁,
    hP.braidIso_fold split₁₂₃, ← h₃, ← h₂, hP.map_comp_fold, Category.id_comp,
    hP.braidIso_fold split₂₃]

/-! ### The structure -/

/-- The monoidal structure data. -/
noncomputable abbrev monoidalStruct : MonoidalCategoryStruct (gammaLevel P 1) where
  tensorObj x y := hP.tensorFunctor.obj (x, y)
  tensorHom f g := hP.tensorFunctor.map (f ×ₘ g)
  whiskerLeft x _ _ g := hP.tensorFunctor.map (𝟙 x ×ₘ g)
  whiskerRight f y := hP.tensorFunctor.map (f ×ₘ 𝟙 y)
  tensorUnit := hP.unitObj
  associator := hP.assocIso
  leftUnitor := hP.leftIso
  rightUnitor := hP.rightIso

/-- The monoidal structure of the category at `⟨1⟩`. -/
noncomputable abbrev monoidalCategory : MonoidalCategory (gammaLevel P 1) :=
  letI := hP.monoidalStruct
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => hP.tensorFunctor.map_id _)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => (hP.tensorFunctor.map_comp _ _).symm)
    (associator_naturality := hP.assocIso_naturality)
    (leftUnitor_naturality := hP.leftIso_naturality)
    (rightUnitor_naturality := hP.rightIso_naturality)
    (pentagon := hP.pentagon)
    (triangle := hP.triangle)

/-- The symmetry of the category at `⟨1⟩`. -/
noncomputable abbrev symmetricCategory :
    @SymmetricCategory (gammaLevel P 1) _ hP.monoidalCategory :=
  letI := hP.monoidalCategory
  { braiding := hP.braidIso
    braiding_naturality_right := fun x _ _ f => hP.braidIso_naturality (𝟙 x) f
    braiding_naturality_left := fun f z => hP.braidIso_naturality f (𝟙 z)
    hexagon_forward := hP.hexagon
    hexagon_reverse := hP.hexagon_inv
    symmetry := hP.braidIso_symm }

end SegalDiagram

end HigherCat

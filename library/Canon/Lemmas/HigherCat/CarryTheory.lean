import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.CobordismSingularities.GroupNerveTarget
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Mathlib.Tactic.LinearCombination

/-!
# A symmetric monoidal functor that is equivalent to no strict one

The group of integers modulo 2 is the set of objects of a symmetric monoidal category with only
identity morphisms, and it is the group of automorphisms of the one object of another.  A symmetric
monoidal functor from the first to the second is a symmetric 2-cocycle, up to equivalence an
extension of the group by itself; the carries of sums of representatives give the integers modulo
4.  This extension does not split, so the functor is equivalent to no natural transformation of
`Γ`-objects.

## Main results

* `HigherCat.CarryTheory.exists_ne_ofNatTrans`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace CarryTheory

open CobordismSingularities.GroupNerveTarget

/-- The group of integers modulo 2. -/
abbrev parity : AddCommMonCat.{0} := AddCommMonCat.of (ZMod 2)

/-- The group of integers modulo 2, regarded as a groupoid with one object. -/
def parityLoops : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  gammaMon.obj parity ⋙ MonCat.toCat ⋙ nerveFunctor ⋙ Functor.const _

/-- The sets of tuples of integers modulo 2, over the pointed sets. -/
abbrev tuples : SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ ⥤ Type :=
  CategoryTheory.Prod.fst _ _ ⋙ gammaSet.obj parity

/-- The groups of tuples of integers modulo 2, over the pointed sets. -/
abbrev groups : SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ ⥤ MonCat.{0} :=
  CategoryTheory.Prod.fst _ _ ⋙ gammaMon.obj parity

/-- The sums of the representatives `0` and `1` of integers modulo 2 over the fibres of a pointed
map. -/
def sums {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ZMod 2) : Fin k → ℕ :=
  gammaPush f fun i => (x i).val

/-- The carries of the sums over the fibres of a pointed map, as integers modulo 2. -/
def carry {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ZMod 2) : Fin k → ZMod 2 :=
  fun j => ((sums f x j / 2 : ℕ) : ZMod 2)

/-- The representative of a sum of integers modulo 2 is the remainder of the sum of their
representatives. -/
theorem val_gammaPush {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (x : Fin m → ZMod 2) (j : Fin k) :
    (gammaPush f x j).val = sums f x j % 2 := by
  rw [← ZMod.val_natCast]
  refine congrArg ZMod.val ?_
  have h := congrFun (gammaPush_map (Nat.castAddMonoidHom (ZMod 2)) f fun i => (x i).val) j
  refine Eq.trans ?_ h.symm
  refine congrFun (congrArg (gammaPush f) (funext fun i => ?_)) j
  exact (ZMod.natCast_zmod_val (x i)).symm

/-- The carry along a composite is the carry of the second map plus the image of the carry of the
first. -/
theorem carry_comp {m k l : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (hg : g 0 = 0) (x : Fin m → ZMod 2) :
    carry (g ∘ f) x = carry g (gammaPush f x) + gammaPush g (carry f x) := by
  funext t
  have hs : sums (g ∘ f) x = gammaPush g (sums f x) := (gammaPush_comp f g hg _).symm
  have hd : gammaPush g (sums f x) t =
      sums g (gammaPush f x) t + 2 * gammaPush g (fun j => sums f x j / 2) t := by
    change (∑ j : Fin k, if g j.succ = t.succ then sums f x j else 0) =
      (∑ j : Fin k, if g j.succ = t.succ then (gammaPush f x j).val else 0) +
        2 * ∑ j : Fin k, if g j.succ = t.succ then sums f x j / 2 else 0
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [val_gammaPush, Nat.mod_add_div]
    · rfl
  have hq := congrFun (gammaPush_map (Nat.castAddMonoidHom (ZMod 2)) g
    fun j => sums f x j / 2) t
  change ((sums (g ∘ f) x t / 2 : ℕ) : ZMod 2) =
    ((sums g (gammaPush f x) t / 2 : ℕ) : ZMod 2) + gammaPush g (carry f x) t
  rw [hs, hd, Nat.add_mul_div_left _ _ Nat.two_pos, Nat.cast_add]
  exact congrArg (_ + ·) hq

/-- The carry of the identity is zero. -/
theorem carry_id {m : ℕ} (x : Fin m → ZMod 2) : carry id x = 0 := by
  funext j
  change ((gammaPush id (fun i => (x i).val) j / 2 : ℕ) : ZMod 2) = 0
  rw [gammaPush_id, Nat.div_eq_of_lt (ZMod.val_lt _), Nat.cast_zero]

/-- The carries form a cocycle. -/
def carryCocycle : Cocycle tuples groups where
  elt a x := Multiplicative.ofAdd (carry a.1.hom.toFun x)
  id _ x := congrArg Multiplicative.ofAdd (carry_id x)
  comp _ b x := congrArg Multiplicative.ofAdd (carry_comp _ _ b.1.hom.map_point x)

/-- The pointed set `⟨k⟩`, as an object of the index category. -/
abbrev level (k : ℕ) : SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ := (k, op (zeroIndex 0))

/-- A pointed map, as an arrow of the index category. -/
abbrev arrow {k l : ℕ} (f : @Quiver.Hom SegalGamma _ k l) : level k ⟶ level l :=
  Prod.mkHom f (𝟙 _)

/-- The integer modulo 2 that a coherent map has on the edge over a pointed map to `⟨1⟩`, at a
tuple. -/
noncomputable def edgeParity {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (1 : ℕ)) (x : Fin k → ZMod 2)
    (v : (coherentNat (source tuples) (target groups)) _⦋0⦌) : ZMod 2 :=
  Multiplicative.toAdd (α := Fin 1 → ZMod 2)
    (edgeElt (F := source tuples) (P := groups) (arrow f) x v) (0 : Fin 1)

/-- The class of a coherent map: the sum of its values at the pair `(1, 1)` over the fold map and
over the two projections, and of its value over the map from `⟨0⟩`. -/
noncomputable def carryClass (v : (coherentNat (source tuples) (target groups)) _⦋0⦌) : ZMod 2 :=
  edgeParity SegalGamma.fold (fun _ => 1) v +
    edgeParity (SegalGamma.segalMorphism 2 0) (fun _ => 1) v +
      edgeParity (SegalGamma.segalMorphism 2 1) (fun _ => 1) v +
        edgeParity SegalGamma.fromZero Fin.elim0 v

/-- The tuple of integers modulo 2 that an edge between two coherent maps has at a tuple. -/
noncomputable def vertexTuple {k : ℕ} (x : Fin k → ZMod 2)
    (e : (coherentNat (source tuples) (target groups)) _⦋1⦌) : Fin k → ZMod 2 :=
  Multiplicative.toAdd (α := Fin k → ZMod 2) (GroupNerve.elt (G := groups.obj (level k))
    ((coherentNat.evalAt (F := source tuples) (G := target groups) (level k) x).app _ e))

/-- Along an edge between two coherent maps the values over a pointed map change by the elements
that the edge has at the two ends of the map. -/
theorem vertexTuple_add_edgeParity {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (1 : ℕ))
    (x : Fin k → ZMod 2) (e : (coherentNat (source tuples) (target groups)) _⦋1⦌) :
    vertexTuple (gammaPush f.hom.toFun x) e (0 : Fin 1) +
        edgeParity f x ((coherentNat (source tuples) (target groups)).δ 1 e) =
      edgeParity f x ((coherentNat (source tuples) (target groups)).δ 0 e) +
        gammaPush f.hom.toFun (vertexTuple x e) (0 : Fin 1) :=
  congrFun (congrArg (Multiplicative.toAdd (α := Fin 1 → ZMod 2))
    (edgeElt_mul (F := source tuples) (P := groups) (arrow f) x e)) (0 : Fin 1)

/-- The class is constant along edges. -/
theorem carryClass_δ (e : (coherentNat (source tuples) (target groups)) _⦋1⦌) :
    carryClass ((coherentNat (source tuples) (target groups)).δ 1 e) =
      carryClass ((coherentNat (source tuples) (target groups)).δ 0 e) := by
  have h₁ := vertexTuple_add_edgeParity SegalGamma.fold (fun _ => 1) e
  have h₂ := vertexTuple_add_edgeParity (SegalGamma.segalMorphism 2 0) (fun _ => 1) e
  have h₃ := vertexTuple_add_edgeParity (SegalGamma.segalMorphism 2 1) (fun _ => 1) e
  have h₄ := vertexTuple_add_edgeParity SegalGamma.fromZero Fin.elim0 e
  have g₁ : ∀ y : Fin 2 → ZMod 2, gammaPush SegalGamma.fold.hom.toFun y =
      fun _ : Fin 1 => y 0 + y 1 := by decide
  have g₂ : ∀ y : Fin 2 → ZMod 2, gammaPush (SegalGamma.segalMorphism 2 0).hom.toFun y =
      fun _ : Fin 1 => y 0 := by decide
  have g₃ : ∀ y : Fin 2 → ZMod 2, gammaPush (SegalGamma.segalMorphism 2 1).hom.toFun y =
      fun _ : Fin 1 => y 1 := by decide
  have g₄ : ∀ y : Fin 0 → ZMod 2, gammaPush SegalGamma.fromZero.hom.toFun y =
      fun _ : Fin 1 => 0 := by decide
  have two : (2 : ZMod 2) = 0 := rfl
  rw [g₁, g₁, one_add_one_eq_two, two] at h₁
  rw [g₂, g₂] at h₂
  rw [g₃, g₃] at h₃
  rw [g₄, g₄] at h₄
  unfold carryClass
  linear_combination h₁ + h₂ + h₃ + h₄ + (vertexTuple (fun _ : Fin 2 => 1) e 0 +
    vertexTuple (fun _ : Fin 2 => 1) e 1 - vertexTuple (fun _ : Fin 1 => 0) e 0 -
      vertexTuple (fun _ : Fin 1 => 1) e 0) * two

/-- The class is constant on path components. -/
theorem carryClass_eq_of_π₀ {v w : (coherentNat (source tuples) (target groups)) _⦋0⦌}
    (h : SSet.π₀.mk v = SSet.π₀.mk w) : carryClass v = carryClass w :=
  congrArg (SSet.π₀.lift carryClass fun _ _ e =>
    (congrArg carryClass e.src_eq.symm).trans
      ((carryClass_δ e.edge).trans (congrArg carryClass e.tgt_eq))) h

/-- A natural transformation has the class `0`. -/
theorem carryClass_ofNatTrans (η : source tuples ⟶ target groups) :
    carryClass (coherentNat.ofNatTrans η) = 0 := by
  have h : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (1 : ℕ)) (x : Fin k → ZMod 2),
      edgeParity f x (coherentNat.ofNatTrans η) = 0 := fun f x =>
    congrFun (congrArg (Multiplicative.toAdd (α := Fin 1 → ZMod 2))
      (edgeElt_ofNatTrans (F := source tuples) (P := groups) η (arrow f) x)) (0 : Fin 1)
  simp [carryClass, h]

/-- Some coherent map has the class `1`. -/
theorem exists_carryClass_eq_one :
    ∃ v : (coherentNat (source tuples) (target groups)) _⦋0⦌, carryClass v = 1 := by
  obtain ⟨v, hv⟩ := exists_edgeElt_eq carryCocycle
  have h : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (1 : ℕ)) (x : Fin k → ZMod 2),
      edgeParity f x v = carry f.hom.toFun x (0 : Fin 1) := fun f x =>
    congrFun (congrArg (Multiplicative.toAdd (α := Fin 1 → ZMod 2)) (hv (arrow f) x)) (0 : Fin 1)
  refine ⟨v, ?_⟩
  rw [carryClass, h, h, h, h]
  decide

/-- The category with the integers modulo 2 as objects and only identity morphisms. -/
abbrev parityObjects : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  (gammaConst 0).obj parity

/-- The diagram of the objects is that of the tuples. -/
def toTuples : Functor.uncurry.obj parityObjects ⟶ source tuples where
  app d := 𝟙 _
  naturality _ _ _ := by
    ext
    rfl

/-- The diagram of the tuples is that of the objects. -/
def ofTuples : source tuples ⟶ Functor.uncurry.obj parityObjects where
  app d := 𝟙 _
  naturality _ _ _ := by
    ext
    rfl

/-- The diagram of the automorphisms is that of the nerves of the groups. -/
def toGroups : Functor.uncurry.obj parityLoops ⟶ target groups where
  app d := 𝟙 _
  naturality _ _ _ := by
    ext
    rfl

/-- The diagram of the nerves of the groups is that of the automorphisms. -/
def ofGroups : target groups ⟶ Functor.uncurry.obj parityLoops where
  app d := 𝟙 _
  naturality _ _ _ := by
    ext
    rfl

/-- With no direction the walking cell is a point. -/
def toCell : source tuples ⟶ CategoryTheory.Prod.snd SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{0} 0).obj (zeroIndex 0) where
  app d := { app := fun _ => ↾fun _ => ULift.up (Quot.mk _ (toZero d.2.unop)) }
  naturality _ d' _ := by
    ext
    exact ULift.ext _ _
      ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex 0 d'.2).elim _ _)

/-- There is a symmetric monoidal functor, from the integers modulo 2 as objects to the integers
modulo 2 as automorphisms of one object, that lies in the path component of no natural
transformation. -/
theorem exists_ne_ofNatTrans :
    ∃ Z : (symmMonoidalFun parityObjects parityLoops).Obj, ∀ F : parityObjects ⟶ parityLoops,
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans F) ≠ SSet.π₀.mk Z := by
  obtain ⟨v, hv⟩ := exists_carryClass_eq_one
  let σ : source tuples ⟶ Functor.uncurry.obj parityObjects ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} 0).obj (zeroIndex 0)) := lift ofTuples toCell
  refine ⟨(coherentNat.postcomp _ ofGroups).app _
    ((coherentNat.precomp (fst _ _ ≫ toTuples) _).app _ v), fun F h => ?_⟩
  have h' := congrArg (SSet.mapπ₀ (coherentNat.precomp σ _ ≫ coherentNat.postcomp _ toGroups)) h
  change SSet.π₀.mk _ = SSet.π₀.mk _ at h'
  have h₀ := carryClass_eq_of_π₀ h'
  have hF : (coherentNat.precomp σ _ ≫ coherentNat.postcomp _ toGroups).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans F) = coherentNat.ofNatTrans
        ((σ ≫ fst _ _ ≫ Functor.uncurry.map F) ≫ toGroups) :=
    (congrArg ((coherentNat.postcomp _ toGroups).app _)
      (coherentNat.precomp_ofNatTrans σ (fst _ _ ≫ Functor.uncurry.map F))).trans
        (coherentNat.postcomp_ofNatTrans _ _)
  have hZ : (coherentNat.precomp σ _ ≫ coherentNat.postcomp _ toGroups).app (op ⦋0⦌)
      ((coherentNat.postcomp _ ofGroups).app _
        ((coherentNat.precomp (fst _ _ ≫ toTuples) _).app _ v)) = v := by
    have e₁ : σ ≫ fst _ _ ≫ toTuples = 𝟙 _ := by
      ext
      rfl
    have e₂ : ofGroups ≫ toGroups = 𝟙 _ := by
      ext
      rfl
    have e : (coherentNat.precomp (fst _ _ ≫ toTuples) _ ≫ coherentNat.postcomp _ ofGroups) ≫
        coherentNat.precomp σ _ ≫ coherentNat.postcomp _ toGroups = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (coherentNat.postcomp _ ofGroups),
        coherentNat.precomp_postcomp, Category.assoc, ← coherentNat.postcomp_comp, e₂,
        coherentNat.postcomp_id, Category.comp_id, ← coherentNat.precomp_comp, e₁,
        coherentNat.precomp_id]
    exact congrArg (fun f => f.app (op ⦋0⦌) v) e
  rw [hF, hZ, carryClass_ofNatTrans, hv] at h₀
  exact absurd h₀ (by decide)

end CarryTheory

end HigherCat

import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsSpectral.RK1.ProductFrames

/-!
# Cocycles of units on the atlas `Y ⟶ Y × B`

Let `G₀` be a point of a prestack `B` over ordinary algebras.  A cocycle of units on the points of
`Y × B` that receive the atlas `Y ⟶ Y × B` takes natural values at the automorphisms of the point.
If it is a coboundary over `Y` and takes the value one there, then it is a coboundary.

## Main definitions

* `LanglandsSpectral.RankOne.prodAtlasEnd`: the automorphisms of the point in the atlas.

## Main results

* `LanglandsSpectral.RankOne.unitCocycle_prodAtlasEnd`: the values are natural.
* `LanglandsSpectral.RankOne.exists_coboundary_of_prodAtlas`: the values detect coboundaries.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral.RK1 (prodAtlas prod_map_snd)

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [CommRing k] {Y B : ClassicalPrestack k}
  (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- An automorphism of the point over an algebra as an automorphism in the atlas `Y ⟶ Y × B`. -/
def prodAtlasEnd (y : Y.obj)
    (g : {g : G₀.obj (Y.p.obj y) ⟶ G₀.obj (Y.p.obj y) // B.p.map g = 𝟙 _}) :
    (prodAtlas Y G₀).obj y ⟶ (prodAtlas Y G₀).obj y :=
  show FiberProductPoint.Hom _ _ from
  { fst := 𝟙 y
    snd := g.1
    w := ((congrArg (· ≫ _) (Y.toFinal.map_id y)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (show B.toFinal.map g.1 = 𝟙 _ from g.2)).trans (Category.comp_id _)).symm }

/-- Every morphism from the atlas factors through the point of the atlas below its target. -/
theorem exists_prodAtlas_factor {y : Y.obj} {x : (Y.prod B).obj} (m : (prodAtlas Y G₀).obj y ⟶ x) :
    ∃ χ : (prodAtlas Y G₀).obj (FiberProductPoint.fst x) ⟶ x,
      FiberProductPoint.Hom.fst χ = 𝟙 _ ∧
        (prodAtlas Y G₀).map (FiberProductPoint.Hom.fst m) ≫ χ = m := by
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := (Y.prod B).existsUnique_factor
    ((prodAtlas Y G₀).map (FiberProductPoint.Hom.fst m)) m (𝟙 _) (Category.comp_id _)
  refine ⟨χ, ?_, h₂⟩
  exact (Y.existsUnique_factor (FiberProductPoint.Hom.fst m) (FiberProductPoint.Hom.fst m) (𝟙 _)
    (Category.comp_id _)).unique ⟨h₁, congrArg FiberProductPoint.Hom.fst h₂⟩
      ⟨Y.p.map_id _, Category.comp_id _⟩

/-- Two morphisms from the atlas over one point differ by an automorphism of the point of `B`. -/
theorem exists_prodAtlasEnd_comp {x : (Y.prod B).obj}
    (χ χ' : (prodAtlas Y G₀).obj (FiberProductPoint.fst x) ⟶ x)
    (h : FiberProductPoint.Hom.fst χ = 𝟙 _) (h' : FiberProductPoint.Hom.fst χ' = 𝟙 _) :
    ∃ g, prodAtlasEnd G₀ (FiberProductPoint.fst x) g ≫ χ = χ' := by
  have hχ : (Y.prod B).p.map χ = 𝟙 _ := (congrArg Y.p.map h).trans (Y.p.map_id _)
  have : IsIso ((Y.prod B).p.map χ) := (congrArg (fun f => IsIso f) hχ).mpr
    (inferInstanceAs (IsIso (𝟙 (Y.p.obj (FiberProductPoint.fst x)))))
  have := (Y.prod B).isStronglyCocartesian χ
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso (Y.prod B).p
    ((Y.prod B).p.map χ) χ
  let a := χ' ≫ inv χ
  have e : a ≫ χ = χ' := (Category.assoc _ _ _).trans
    ((congrArg (χ' ≫ ·) (IsIso.inv_hom_id χ)).trans (Category.comp_id _))
  have ha : FiberProductPoint.Hom.fst a = 𝟙 _ :=
    (Category.comp_id _).symm.trans ((congrArg (FiberProductPoint.Hom.fst a ≫ ·) h.symm).trans
      ((congrArg FiberProductPoint.Hom.fst e).trans h'))
  have ha' : B.p.map (FiberProductPoint.Hom.snd a) = 𝟙 _ := by
    refine (prod_map_snd a).trans ?_
    rw [ha]
    simp
  refine ⟨⟨FiberProductPoint.Hom.snd a, ha'⟩, ?_⟩
  have : prodAtlasEnd G₀ (FiberProductPoint.fst x) ⟨FiberProductPoint.Hom.snd a, ha'⟩ = a :=
    FiberProductPoint.Hom.ext ha.symm rfl
  rw [this, e]

/-- A cocycle of units acts on the units of the algebras. -/
theorem unitCocycle_mul {V : ClassicalPrestack k} {u : ∀ {a b : V.obj}, (a ⟶ b) → (V.p.obj b)ˣ}
    (hu : ∀ {a b d : V.obj} (φ : a ⟶ b) (ψ : b ⟶ d),
      u (φ ≫ ψ) = u ψ * Units.map (V.p.map ψ).hom.toRingHom.toMonoidHom (u φ))
    {a b d : V.obj} (φ : a ⟶ b) (ψ : b ⟶ d) (x : (V.p.obj a)ˣ) :
    u (φ ≫ ψ) * Units.map (V.p.map (φ ≫ ψ)).hom.toRingHom.toMonoidHom x =
      u ψ * Units.map (V.p.map ψ).hom.toRingHom.toMonoidHom
        (u φ * Units.map (V.p.map φ).hom.toRingHom.toMonoidHom x) := by
  rw [hu, map_mul, mul_assoc, V.p.map_comp]
  rfl

/-- The identity of an algebra acts trivially on units. -/
theorem unitsMap_eq_self {R : CommAlgCat.{u} k} {f : R ⟶ R} (h : f = 𝟙 R) (x : Rˣ) :
    Units.map f.hom.toRingHom.toMonoidHom x = x := by
  subst h
  exact Units.ext rfl

variable {G₀} {P : ObjectProperty (Y.prod B).obj}
  {hP : ∀ {a b : (Y.prod B).obj}, (a ⟶ b) → P a → P b}
  (hs : ∀ y, P ((prodAtlas Y G₀).obj y))
  {u : ∀ {a b : (restrictPoints (Y.prod B) P hP).obj}, (a ⟶ b) →
    ((restrictPoints (Y.prod B) P hP).p.obj b)ˣ}
  (hu : ∀ {a b d : (restrictPoints (Y.prod B) P hP).obj} (φ : a ⟶ b) (ψ : b ⟶ d),
    u (φ ≫ ψ) = u ψ * Units.map
      ((restrictPoints (Y.prod B) P hP).p.map ψ).hom.toRingHom.toMonoidHom (u φ))

/-- The points of the atlas. -/
abbrev prodAtlasPoint (y : Y.obj) : (restrictPoints (Y.prod B) P hP).obj :=
  ⟨(prodAtlas Y G₀).obj y, hs y⟩

/-- The morphisms between the points of the atlas. -/
abbrev prodAtlasMap {y z : Y.obj} (φ : y ⟶ z) :
    prodAtlasPoint (hP := hP) hs y ⟶ prodAtlasPoint hs z :=
  P.homMk ((prodAtlas Y G₀).map φ)

include hu in
/-- The units of a cocycle at the automorphisms of the atlas are natural. -/
theorem unitCocycle_prodAtlasEnd {y z : Y.obj} (φ : y ⟶ z)
    (g : {g : G₀.obj (Y.p.obj y) ⟶ G₀.obj (Y.p.obj y) // B.p.map g = 𝟙 _})
    (g' : {g : G₀.obj (Y.p.obj z) ⟶ G₀.obj (Y.p.obj z) // B.p.map g = 𝟙 _})
    (h : G₀.map (Y.p.map φ) ≫ g'.1 = g.1 ≫ G₀.map (Y.p.map φ)) :
    u (P.homMk (prodAtlasEnd G₀ z g') : prodAtlasPoint hs z ⟶ prodAtlasPoint (hP := hP) hs z) =
      Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom
        (u (P.homMk (prodAtlasEnd G₀ y g) :
          prodAtlasPoint hs y ⟶ prodAtlasPoint (hP := hP) hs y)) := by
  let α : prodAtlasPoint (hP := hP) hs y ⟶ prodAtlasPoint hs y := P.homMk (prodAtlasEnd G₀ y g)
  let β : prodAtlasPoint (hP := hP) hs z ⟶ prodAtlasPoint hs z := P.homMk (prodAtlasEnd G₀ z g')
  let Φ : prodAtlasPoint (hP := hP) hs y ⟶ prodAtlasPoint hs z := prodAtlasMap hs φ
  have e : Φ ≫ β = α ≫ Φ := P.hom_ext (FiberProductPoint.Hom.ext
    ((Category.comp_id φ).trans (Category.id_comp φ).symm) h)
  have h₁ := hu Φ β
  have h₂ := hu α Φ
  rw [e, h₂] at h₁
  have h₃ : Units.map ((restrictPoints (Y.prod B) P hP).p.map β).hom.toRingHom.toMonoidHom (u Φ) =
      u Φ := unitsMap_eq_self (R := Y.p.obj z) (Y.p.map_id z) (u Φ)
  rw [h₃, mul_comm (u β)] at h₁
  exact (mul_left_cancel h₁).symm

include hu in
/-- A cocycle that is one at the automorphisms of the atlas has one value at the morphisms from the
atlas to a point. -/
theorem unitCocycle_mul_eq (h₁ : ∀ y g,
      u (P.homMk (prodAtlasEnd G₀ y g) : prodAtlasPoint hs y ⟶ prodAtlasPoint (hP := hP) hs y) = 1)
    {w : ∀ y : Y.obj, ((restrictPoints (Y.prod B) P hP).p.obj (prodAtlasPoint hs y))ˣ}
    (hw : ∀ {y z : Y.obj} (φ : y ⟶ z), w z = u (prodAtlasMap hs φ) * Units.map
      ((restrictPoints (Y.prod B) P hP).p.map (prodAtlasMap hs φ)).hom.toRingHom.toMonoidHom (w y))
    {v : (restrictPoints (Y.prod B) P hP).obj} {y z : Y.obj} (m : prodAtlasPoint hs y ⟶ v)
    (n : prodAtlasPoint hs z ⟶ v) :
    u m * Units.map ((restrictPoints (Y.prod B) P hP).p.map m).hom.toRingHom.toMonoidHom (w y) =
      u n * Units.map
        ((restrictPoints (Y.prod B) P hP).p.map n).hom.toRingHom.toMonoidHom (w z) := by
  -- a morphism from the atlas has the value of its vertical part
  have key : ∀ {y : Y.obj} (m : prodAtlasPoint hs y ⟶ v),
      ∃ χ : (prodAtlas Y G₀).obj (FiberProductPoint.fst v.obj) ⟶ v.obj,
        FiberProductPoint.Hom.fst χ = 𝟙 _ ∧
        u m * Units.map
            ((restrictPoints (Y.prod B) P hP).p.map m).hom.toRingHom.toMonoidHom (w y) =
          u (P.homMk χ : prodAtlasPoint hs _ ⟶ v) * Units.map
            ((restrictPoints (Y.prod B) P hP).p.map
              (P.homMk χ : prodAtlasPoint hs _ ⟶ v)).hom.toRingHom.toMonoidHom
                (w (FiberProductPoint.fst v.obj)) := by
    intro y m
    obtain ⟨χ, hχ, e⟩ := exists_prodAtlas_factor G₀ m.hom
    refine ⟨χ, hχ, ?_⟩
    have e' : prodAtlasMap (hP := hP) hs (FiberProductPoint.Hom.fst m.hom) ≫
      (P.homMk χ : prodAtlasPoint hs _ ⟶ v) = m := P.hom_ext e
    exact (congrArg (fun m => u m * Units.map
      ((restrictPoints (Y.prod B) P hP).p.map m).hom.toRingHom.toMonoidHom (w y)) e').symm.trans
      ((unitCocycle_mul hu _ _ _).trans (congrArg (fun x => u _ * Units.map _ x) (hw _).symm))
  obtain ⟨χ, hχ, e⟩ := key m
  obtain ⟨χ', hχ', e'⟩ := key n
  rw [e, e']
  obtain ⟨g, hg⟩ := exists_prodAtlasEnd_comp G₀ χ χ' hχ hχ'
  let α : prodAtlasPoint (hP := hP) hs (FiberProductPoint.fst v.obj) ⟶ prodAtlasPoint hs _ :=
    P.homMk (prodAtlasEnd G₀ _ g)
  have hα : α ≫ (P.homMk χ : prodAtlasPoint hs _ ⟶ v) = P.homMk χ' := P.hom_ext hg
  refine Eq.trans ?_ (congrArg (fun m => u m * Units.map
    ((restrictPoints (Y.prod B) P hP).p.map m).hom.toRingHom.toMonoidHom (w _)) hα)
  refine Eq.trans ?_ (unitCocycle_mul hu α _ _).symm
  refine congrArg (fun x => u _ * Units.map _ x) ?_
  refine Eq.trans ?_ (congrArg (· * _) (h₁ _ g)).symm
  exact (unitsMap_eq_self (R := Y.p.obj (FiberProductPoint.fst v.obj)) (Y.p.map_id _) _).symm.trans
    (one_mul _).symm

include hu in
/-- **A cocycle that is one at the automorphisms of the atlas is a coboundary** if it is one over
the atlas. -/
theorem exists_coboundary_of_prodAtlas (hr : ∀ v : (restrictPoints (Y.prod B) P hP).obj,
      ∃ y, Nonempty (prodAtlasPoint hs y ⟶ v))
    (h₁ : ∀ y g,
      u (P.homMk (prodAtlasEnd G₀ y g) : prodAtlasPoint hs y ⟶ prodAtlasPoint (hP := hP) hs y) = 1)
    {w : ∀ y : Y.obj, ((restrictPoints (Y.prod B) P hP).p.obj (prodAtlasPoint hs y))ˣ}
    (hw : ∀ {y z : Y.obj} (φ : y ⟶ z), w z = u (prodAtlasMap hs φ) * Units.map
      ((restrictPoints (Y.prod B) P hP).p.map
        (prodAtlasMap hs φ)).hom.toRingHom.toMonoidHom (w y)) :
    ∃ t : ∀ v, ((restrictPoints (Y.prod B) P hP).p.obj v)ˣ,
      ∀ {v v' : (restrictPoints (Y.prod B) P hP).obj} (φ : v ⟶ v'), t v' = u φ * Units.map
        ((restrictPoints (Y.prod B) P hP).p.map φ).hom.toRingHom.toMonoidHom (t v) := by
  choose y m using hr
  refine ⟨fun v => u (m v).some * Units.map
    ((restrictPoints (Y.prod B) P hP).p.map (m v).some).hom.toRingHom.toMonoidHom (w (y v)),
    fun {v v'} φ => ?_⟩
  rw [← unitCocycle_mul hu]
  exact unitCocycle_mul_eq hs hu h₁ hw _ _

end LanglandsSpectral.RankOne

end

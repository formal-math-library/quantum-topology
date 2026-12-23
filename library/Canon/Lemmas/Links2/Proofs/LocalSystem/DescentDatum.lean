import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DeformationTransport
import Canon.Lemmas.Links2.LocalSystem.DescentData

/-!
# Gluing data for local systems

The proofs compare local systems on the members of a family of subspaces at every common point of
two members, in a way that is natural along the paths which lie in both.  These data are the descent
data of Mathlib for the pseudofunctor of local systems and the inclusions of the members.

## Main results

* `Published2.Links.LocalSystem.equivDescentData`: the two notions agree, for every family of
  subspaces and every category of values.
-/

open CategoryTheory FactorizationHomology.Bridge Published2.LocalSystem

universe u v w t

noncomputable section

namespace Published2.Links.LocalSystem

variable {X : Type u} [TopologicalSpace X] {ι : Type t} {U : ι → Set X}
  {C : Type (max u v w)} [Category.{max u v} C]

/-- The isomorphism between the fibres of two members over a point. -/
def comparison (L : LocalSystems C U) {i j : ι} {x : U i} {y : U j} (h : (x : X) = y) :
    (L.sys i).obj ⟨x⟩ ⟶ (L.sys j).obj ⟨y⟩ :=
  L.compare i j x x.2 (h ▸ y.2) ≫ eqToHom (congrArg (fun z => (L.sys j).obj ⟨z⟩)
    (Subtype.ext h : (⟨x, h ▸ y.2⟩ : U j) = y))

/-- Over a point of the intersection it is the comparison at this point. -/
theorem comparison_rfl (L : LocalSystems C U) {i j : ι} (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    comparison L (x := ⟨x, hi⟩) (y := ⟨x, hj⟩) rfl = L.compare i j x hi hj :=
  Category.comp_id _

/-- The isomorphism of a fibre with itself is the identity. -/
theorem comparison_self (L : LocalSystems C U) {i : ι} (x : U i) :
    comparison L (rfl : (x : X) = x) = 𝟙 _ :=
  (comparison_rfl L _ _ _).trans (L.compare_self i _ _)

/-- The cocycle condition for the isomorphisms of the fibres. -/
theorem comparison_comp (L : LocalSystems C U) {i j k : ι} {x : U i} {y : U j} {z : U k}
    (h : (x : X) = y) (h' : (y : X) = z) :
    comparison L h ≫ comparison L h' = comparison L (h.trans h') := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  obtain rfl : x = y := h
  obtain rfl : x = z := h'
  rw [comparison_rfl, comparison_rfl, comparison_rfl]
  exact L.compare_comp i j k x hx hy hz

/-- The isomorphisms of the fibres commute with the transport along paths. -/
theorem comparison_naturality (L : LocalSystems C U) {Y : Type*} [TopologicalSpace Y] {i j : ι}
    (f : C(Y, U i)) (g : C(Y, U j)) (h : ∀ y, (f y : X) = g y) {y y' : FundamentalGroupoid Y}
    (p : y ⟶ y') :
    (FundamentalGroupoid.map f ⋙ L.sys i).map p ≫ comparison L (h y'.as) =
      comparison L (h y.as) ≫ (FundamentalGroupoid.map g ⋙ L.sys j).map p := by
  obtain ⟨q, rfl, rfl⟩ := exists_lift f g h
  obtain ⟨p⟩ := p
  refine (congrArg (_ ≫ ·) (comparison_rfl L _ _ _)).trans (.trans ?_
    (congrArg (· ≫ _) (comparison_rfl L _ _ _)).symm)
  exact L.compare_natural i j ((p.map q.continuous).map continuous_subtype_val)
    (q y.as).2.1 (q y'.as).2.1 (fun t => (q (p t)).2.1)
    (q y.as).2.2 (q y'.as).2.2 (fun t => (q (p t)).2.2)

/-- Local systems with comparisons at the common points as a descent datum. -/
def toDescentData (L : LocalSystems C U) : (systems.{u, v, w} C).DescentData (incl U) where
  obj i := L.sys i
  hom Y q i j f g hf hg :=
    { app := fun y => comparison L (ConcreteCategory.congr_hom (hf.trans hg.symm) y.as)
      naturality := fun y y' p => comparison_naturality L f.hom g.hom
        (ConcreteCategory.congr_hom (hf.trans hg.symm)) p }
  pullHom_hom := by
    rintro Y' Y g q _ rfl i j f₁ f₂ hf₁ hf₂ _ _ rfl rfl
    exact NatTrans.ext (funext fun y => pullHom_app _ g y)
  hom_self Y q i g hg := NatTrans.ext (funext fun y => comparison_self L _)
  hom_comp Y q i j k f₁ f₂ f₃ hf₁ hf₂ hf₃ := NatTrans.ext (funext fun y =>
    comparison_comp L (ConcreteCategory.congr_hom (hf₁.trans hf₂.symm) y.as)
      (ConcreteCategory.congr_hom (hf₂.trans hf₃.symm) y.as))

/-- A descent datum as local systems with comparisons at the common points. -/
def ofDescentData (D : (systems.{u, v, w} C).DescentData (incl U)) : LocalSystems C U where
  sys := D.obj
  compare i j x hi hj := NatTrans.app
    (D.hom (inclLeft U i j ≫ incl U i) (inclLeft U i j) (inclRight U i j) rfl rfl) ⟨⟨x, hi, hj⟩⟩
  compare_self i x hx := congrArg (NatTrans.app · ⟨⟨x, hx, hx⟩⟩)
    (D.hom_self (inclLeft U i i ≫ incl U i) (inclLeft U i i) rfl)
  compare_comp i j k x hi hj hk := by
    let p (i : ι) (hi : x ∈ U i) : TopCat.of PUnit.{u + 1} ⟶ TopCat.of (U i) :=
      TopCat.ofHom (.const _ ⟨x, hi⟩)
    have h {i j : ι} (hi : x ∈ U i) (hj : x ∈ U j) := hom_app D (p i hi ≫ incl U i)
      (TopCat.ofHom (.const PUnit.{u + 1} (⟨x, hi, hj⟩ : ↥(U i ∩ U j)))) rfl ⟨⟨⟩⟩
    exact (congrArg₂ (· ≫ ·) (h hi hj).symm (h hj hk).symm).trans ((congrArg (NatTrans.app · ⟨⟨⟩⟩)
      (D.hom_comp _ (p i hi) (p j hj) (p k hk) rfl rfl rfl)).trans (h hi hk))
  compare_natural i j x y p hxi hyi hpi hxj hyj hpj := NatTrans.naturality
    (D.hom (inclLeft U i j ≫ incl U i) (inclLeft U i j) (inclRight U i j) rfl rfl)
    (X := ⟨⟨x, hxi, hxj⟩⟩) (Y := ⟨⟨y, hyi, hyj⟩⟩) (Path.Homotopic.Quotient.mk
      (pathInside (s := U i ∩ U j) p ⟨hxi, hxj⟩ ⟨hyi, hyj⟩ fun t => ⟨hpi t, hpj t⟩))

/-- Every descent datum comes from its comparisons at the common points. -/
theorem toDescentData_ofDescentData (D : (systems.{u, v, w} C).DescentData (incl U)) :
    toDescentData (ofDescentData D) = D := by
  have key : (toDescentData (ofDescentData D)).hom = D.hom := by
    funext Y q i j f g hf hg
    obtain ⟨p, hp, hp'⟩ := exists_lift f.hom g.hom (ConcreteCategory.congr_hom (hf.trans hg.symm))
    obtain rfl : TopCat.ofHom p ≫ inclLeft U i j = f := TopCat.hom_ext hp
    obtain rfl : TopCat.ofHom p ≫ inclRight U i j = g := TopCat.hom_ext hp'
    exact NatTrans.ext (funext fun y => (comparison_rfl _ _ _ _).trans
      (hom_app D q (TopCat.ofHom p) hf y).symm)
  have ext {E E' : (systems.{u, v, w} C).DescentData (incl U)} (h : E.obj = E'.obj)
      (h' : E.hom ≍ E'.hom) : E = E' := by
    cases E
    cases h
    cases h'
    rfl
  exact ext rfl (heq_of_eq key)

/-- Local systems with comparisons come from their descent datum. -/
theorem ofDescentData_toDescentData (L : LocalSystems C U) :
    ofDescentData (toDescentData L) = L := by
  have key : (ofDescentData (toDescentData L)).compare = L.compare := by
    funext i j x hi hj
    exact comparison_rfl L x hi hj
  have ext {E E' : LocalSystems C U} (h : E.sys = E'.sys) (h' : E.compare ≍ E'.compare) :
      E = E' := by
    cases E
    cases h
    cases h'
    rfl
  exact ext rfl (heq_of_eq key)

/-- **Gluing data.**  Local systems on the members of a family of subspaces with comparisons at the
common points are the same as descent data for the pseudofunctor of local systems. -/
def equivDescentData : LocalSystems C U ≃ (systems.{u, v, w} C).DescentData (incl U) where
  toFun := toDescentData
  invFun := ofDescentData
  left_inv := ofDescentData_toDescentData
  right_inv := toDescentData_ofDescentData

/-- The local systems on the members are the same. -/
theorem equivDescentData_obj (L : LocalSystems C U) (i : ι) :
    (equivDescentData.{u, v, w, t} L).obj i = L.sys i := rfl

end Published2.Links.LocalSystem

import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Canon.Published3.InfinityCat.RelativeNerve
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian

/-!
# The two relative nerves of a diagram

A simplex of the relative nerve of the proofs has a component for each initial segment of its chain,
while an official one has a component for each simplex of the chain. The components of initial
segments determine the others, so the two relative nerves are isomorphic over the nerve of the
category. The isomorphism carries the maps of relative nerves, the coCartesian edges and the fibres
of the proofs to the official ones.

## Main definitions

* `Published3.Links.RelativeNerves.simplexEquiv`: the simplices correspond.
* `Published3.Links.RelativeNerves.relativeNerveIso`: the two relative nerves are isomorphic.

## Main results

* `Published3.Links.RelativeNerves.mapNat_comp`: the maps of relative nerves agree.
* `Published3.Links.RelativeNerves.isCocartesianEdge_iff`: the coCartesian edges agree for diagrams
  of quasicategories.
* `Published3.Links.RelativeNerves.fibreIncl_eq_iff`, `toFibre_heq`, `fibreMap_heq`: the fibres and
  their maps are given by last values.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published3.Links.RelativeNerves

open Export (RelativeNerveSimplex)
open Canon.RelativeNerve (Simplex initialIncl initialRestrict initialSegment)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- The official simplex: its component at a simplex of the chain is a face of the component at the
initial segment that ends at the same object. -/
def ofSimplex {n : SimplexCategory} (s : Simplex F n.len) : RelativeNerveSimplex F n where
  chain := s.base
  family k θ := (F.obj (s.base.obj (θ.toOrderHom (Fin.last k.len)))).map
    (initialRestrict θ (Fin.last k.len)).op (s.fibre (θ.toOrderHom (Fin.last k.len)))
  compat k l ψ θ := by
    have h : θ.toOrderHom (ψ.toOrderHom (Fin.last l.len)) ≤ θ.toOrderHom (Fin.last k.len) :=
      θ.toOrderHom.monotone (Fin.le_last _)
    refine (NatTrans.naturality_apply (F.map (s.base.map (homOfLE h)))
      (initialRestrict (ψ ≫ θ) (Fin.last l.len)).op _).trans
      ((congrArg _ (s.compat _ _ h)).trans ?_)
    exact ((F.obj (s.base.obj _)).map_comp_apply (initialIncl h).op
      (initialRestrict (ψ ≫ θ) (Fin.last l.len)).op _).symm.trans
        ((F.obj (s.base.obj _)).map_comp_apply (initialRestrict θ (Fin.last k.len)).op ψ.op _)

/-- The simplex of the proofs: the components at the initial segments of the chain. -/
def toSimplex {n : SimplexCategory} (s : RelativeNerveSimplex F n) : Simplex F n.len where
  base := s.chain
  fibre j := s.family ⦋(j : ℕ)⦌ (initialSegment j)
  compat i j h := s.compat ⦋(j : ℕ)⦌ ⦋(i : ℕ)⦌ (initialIncl h) (initialSegment j)

/-- **Simplices of a relative nerve.** The simplices of the proofs are the official ones. -/
def simplexEquiv (F : I ⥤ SSet.{u}) (n : SimplexCategory) :
    Simplex F n.len ≃ RelativeNerveSimplex F n where
  toFun := ofSimplex
  invFun := toSimplex
  left_inv s := Simplex.ext rfl (heq_of_eq (funext fun j =>
    (F.obj (s.base.obj j)).map_id_apply _ (s.fibre j)))
  right_inv s := RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => by
    have h₁ : initialRestrict θ (Fin.last k.len) ≫
        initialSegment (θ.toOrderHom (Fin.last k.len)) = θ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    have h₂ : s.chain.map (homOfLE (le_refl (θ.toOrderHom (Fin.last k.len)))) = 𝟙 _ :=
      s.chain.map_id _
    refine (s.compat _ k (initialRestrict θ (Fin.last k.len)) (initialSegment _)).symm.trans
      ((congrArg (fun f => (F.map f).app (op k) _) h₂).trans ?_)
    rw [F.map_id]
    exact eq_of_heq (congr_arg_heq (s.family k) h₁)))

/-- The two relative nerves of a diagram are isomorphic. -/
noncomputable def relativeNerveIso (F : I ⥤ SSet.{u}) :
    Canon.relativeNerve F ≅ Export.relativeNerve F :=
  NatIso.ofComponents (fun n => (simplexEquiv F n.unop).toIso) fun {m n} f => by
    ext s
    refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
    exact ((F.obj (s.base.obj (f.unop.toOrderHom (θ.toOrderHom (Fin.last k.len))))).map_comp_apply
      (initialRestrict f.unop (θ.toOrderHom (Fin.last k.len))).op
      (initialRestrict θ (Fin.last k.len)).op _).symm

/-- The isomorphism lies over the nerve of the category. -/
theorem relativeNerveIso_hom_proj {n : SimplexCategoryᵒᵖ} (s : (Canon.relativeNerve F).obj n) :
    (Export.relativeNerve.proj F).app n ((relativeNerveIso F).hom.app n s) = s.base :=
  rfl

/-- **Maps of relative nerves.** The map of a natural transformation is the value of the official
relative nerve functor at it. -/
theorem mapNat_comp (α : F ⟶ G) :
    Canon.RelativeNerve.mapNat α ≫ (relativeNerveIso G).hom =
      (relativeNerveIso F).hom ≫ ((relativeNerveFunctor I).map α).left := by
  ext n s
  refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  exact (NatTrans.naturality_apply (α.app _) (initialRestrict θ (Fin.last k.len)).op _).symm

/-- The last value of a simplex is its component at the whole chain. -/
theorem lastValue_hom {n : SimplexCategory} (s : (Canon.relativeNerve F).obj (op n)) :
    relativeNerve.lastValue (F := F) (n := n) ((relativeNerveIso F).hom.app (op n) s) =
      s.fibre (Fin.last n.len) :=
  (F.obj _).map_id_apply _ _

/-- **coCartesian edges.** For a diagram of quasicategories an edge is coCartesian in the proofs
exactly when it is a coCartesian edge of the official relative nerve. -/
theorem isCocartesianEdge_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (e : (Canon.relativeNerve F) _⦋1⦌) :
    Canon.RelativeNerve.IsCocartesianEdge e ↔
      InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj F)
        ((relativeNerveIso F).hom.app _ e) := by
  have h : InfinityCat.Monadicity.lastValue
      (show RelativeNerveSimplex F ⦋1⦌ from (relativeNerveIso F).hom.app _ e) rfl = e.fibre 1 :=
    (InfinityCat.Monadicity.lastValue_rfl _).trans (lastValue_hom e)
  have h' : (F.obj (e.base.obj 1)).IsInvertibleEdge (InfinityCat.Monadicity.lastValue
      (show RelativeNerveSimplex F ⦋1⦌ from (relativeNerveIso F).hom.app _ e) rfl) ↔
      Canon.RelativeNerve.IsCocartesianEdge e := iff_of_eq (congrArg _ h)
  exact h'.symm.trans ⟨InfinityCat.Monadicity.isCoCartesianEdge_proj hF _,
    fun he => InfinityCat.Monadicity.isInvertibleEdge_lastValue hF he rfl⟩

/-- A simplex over an object is the value of the inclusion of the fibre at its last component. -/
theorem eq_fibreIncl {c : I} {n : SimplexCategory} (s : (Canon.relativeNerve F).obj (op n))
    (x : (F.obj c).obj (op n)) (h : s.base = (Functor.const _).obj c)
    (hx : s.fibre (Fin.last n.len) ≍ x) : s = (Canon.RelativeNerve.fibreIncl F c).app (op n) x := by
  obtain ⟨base, fibre, compat⟩ := s
  dsimp at h
  subst h
  obtain rfl : fibre (Fin.last n.len) = x := eq_of_heq hx
  refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  exact (congrArg (fun t => t.app (op ⦋(j : ℕ)⦌) (fibre j)) (F.map_id c)).symm.trans
    (compat j (Fin.last n.len) (Fin.le_last j))

/-- **The fibre over an object.** The inclusion of the value at `c` takes `x` to the only simplex
over `c` with last value `x`. -/
theorem fibreIncl_eq_iff {c : I} {n : SimplexCategory} (x : (F.obj c).obj (op n))
    (s : (Canon.relativeNerve F).obj (op n)) :
    (Canon.RelativeNerve.fibreIncl F c).app (op n) x = s ↔ s.base = (Functor.const _).obj c ∧
      relativeNerve.lastValue (F := F) (n := n) ((relativeNerveIso F).hom.app (op n) s) ≍ x := by
  constructor
  · rintro rfl
    exact ⟨rfl, heq_of_eq ((lastValue_hom _).trans ((F.obj c).map_id_apply _ x))⟩
  · rintro ⟨h, hx⟩
    exact (eq_fibreIncl s x h ((heq_of_eq (lastValue_hom s)).symm.trans hx)).symm

/-- **Simplices over an object.** The value of a simplex over `c` is its official last value. -/
theorem toFibre_heq {c : I} {n : SimplexCategory} (s : (Canon.relativeNerve F).obj (op n))
    (h : s.base = (Functor.const _).obj c) :
    Canon.RelativeNerve.toFibre s h ≍
      relativeNerve.lastValue (F := F) (n := n) ((relativeNerveIso F).hom.app (op n) s) := by
  refine HEq.trans ?_ (heq_of_eq (lastValue_hom s)).symm
  obtain ⟨base, fibre, compat⟩ := s
  dsimp at h
  subst h
  exact heq_of_eq (congrArg (fun t => t.app _ (fibre (Fin.last n.len))) (F.map_id c))

/-- **Maps of fibres.** The map of fibres of a functor `Φ` takes `x` to the last value of the image
under `Φ` of the simplex `x` of the fibre. -/
theorem fibreMap_heq (Φ : (Canon.RelativeNerve.functorSpace F G) _⦋0⦌) (c : I) {n : SimplexCategory}
    (x : (F.obj c).obj (op n)) :
    (Canon.RelativeNerve.fibreMap Φ c).app (op n) x ≍
      relativeNerve.lastValue (F := G) (n := n) ((relativeNerveIso G).hom.app (op n)
        (Φ.hom.app (op n) ((Canon.RelativeNerve.fibreIncl F c).app (op n) x,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))) :=
  toFibre_heq _ (Φ.base_eq _ _)

end Published3.Links.RelativeNerves

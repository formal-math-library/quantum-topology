import Canon.Lemmas.HigherFusion.Ribbon.Bun.Nerve

/-!
# Copies of constructible bundles

A chain of isomorphisms of constructible bundles over the simplices moves along isomorphisms of the
bundles with other ones.

## Main definitions

* `HigherFusion.SmoothSpace.Copy`: a constructible bundle isomorphic to a given one.
* `HigherFusion.SmoothSpace.copies`: the isomorphisms between copies of a bundle.
* `HigherFusion.SmoothSpace.Chain.copy`: the isomorphisms between copies of the bundles of a chain.
-/

noncomputable section

namespace HigherFusion

variable {P : ParameterSpace} {n q : ℕ}

namespace SmoothSpace

variable {X Y Z : SmoothSpace P n} {f g : P.Places n → Place}

open Classical in
/-- The composite of a map from the space `X` and a map over the same base. -/
def compMap (X : SmoothSpace P n) (f g : P.Places n → Place) (x : P.Places n) : Place :=
  if x ∈ X.space then g (x.1, f x) else default

/-- The value of a composite at a point of the space. -/
theorem compMap_of_mem {x : P.Places n} (h : x ∈ X.space) : X.compMap f g x = g (x.1, f x) :=
  if_pos h

/-- Composites of smooth maps are smooth. -/
theorem IsSmoothMap.comp (hf : X.IsSmoothMap Y f) (hg : Y.IsSmoothMap Z g) :
    X.IsSmoothMap Z (X.compMap f g) where
  eq_default _ h := if_neg h
  mapsTo x h := by
    rw [compMap_of_mem h]
    exact hg.mapsTo _ (hf.mapsTo x h)
  mapsTo_wall x h := by
    rw [compMap_of_mem (X.wall_subset h)]
    exact hg.mapsTo_wall _ (hf.mapsTo_wall x h)
  map_mem j k c hc := Z.mem_smooth j k _ fun v _ =>
    ⟨_, hg.map_mem j k _ (hf.map_mem j k c hc), eventually_mem_nhdsWithin.mono fun w hw =>
      ⟨hw, rfl, (compMap_of_mem (X.mem_space j k c hc w hw)).symm⟩⟩

/-- Composites of maps with left inverses have a left inverse. -/
theorem compMap_compMap {f' g' : P.Places n → Place} (hf : X.IsSmoothMap Y f)
    (hg : Y.IsSmoothMap Z g) (hf' : ∀ x ∈ X.space, f' (x.1, f x) = x.2)
    (hg' : ∀ x ∈ Y.space, g' (x.1, g x) = x.2) {x : P.Places n} (hx : x ∈ X.space) :
    Z.compMap g' f' (x.1, X.compMap f g x) = x.2 := by
  rw [compMap_of_mem hx, compMap_of_mem (hg.mapsTo _ (hf.mapsTo x hx))]
  exact (congrArg (fun y => f' (x.1, y)) (hg' _ (hf.mapsTo x hx))).trans (hf' x hx)

/-- A constructible bundle with an isomorphism from the space `X`. -/
structure Copy (X : SmoothSpace P n) where
  /-- The bundle. -/
  bundle : SmoothSpace P n
  /-- The isomorphism. -/
  hom : P.Places n → Place
  /-- The inverse of the isomorphism. -/
  inv : P.Places n → Place
  isConstructibleBundle : bundle.IsConstructibleBundle
  isSmoothMap_hom : X.IsSmoothMap bundle hom
  isSmoothMap_inv : bundle.IsSmoothMap X inv
  inv_hom : ∀ x ∈ X.space, inv (x.1, hom x) = x.2
  hom_inv : ∀ x ∈ bundle.space, hom (x.1, inv x) = x.2

/-- The chain of the isomorphisms between copies of a bundle. -/
def copies (r : Fin (q + 1) → Copy X) : Chain P q n where
  bundle a := (r a).bundle
  iso a b := (r a).bundle.compMap (r a).inv (r b).hom
  isConstructibleBundle a := (r a).isConstructibleBundle
  isSmoothMap a b := (r a).isSmoothMap_inv.comp (r b).isSmoothMap_hom
  refl a x h := (compMap_of_mem h).trans ((r a).hom_inv x h)
  trans a b d x h := by
    have h' := (r a).isSmoothMap_inv.mapsTo x h
    rw [compMap_of_mem h, compMap_of_mem h, compMap_of_mem ((r b).isSmoothMap_hom.mapsTo _ h')]
    exact congrArg (fun y => (r d).hom (x.1, y)) ((r b).inv_hom _ h')

namespace Chain

/-- The isomorphisms between copies of the bundles of a chain. -/
def copyIso (c : Chain P q n) (r : ∀ a, Copy (c.bundle a)) (a b : Fin (q + 1)) :
    P.Places n → Place :=
  (r a).bundle.compMap (r a).inv ((c.bundle a).compMap (c.iso a b) (r b).hom)

/-- The value of an isomorphism between copies at a point. -/
theorem copyIso_of_mem (c : Chain P q n) (r : ∀ a, Copy (c.bundle a)) {a b : Fin (q + 1)}
    {x : P.Places n} (h : x ∈ (r a).bundle.space) :
    c.copyIso r a b x = (r b).hom (x.1, c.iso a b (x.1, (r a).inv x)) :=
  (compMap_of_mem h).trans (compMap_of_mem ((r a).isSmoothMap_inv.mapsTo x h))

/-- The chain of the isomorphisms between copies of the bundles of a chain. -/
def copy (c : Chain P q n) (r : ∀ a, Copy (c.bundle a)) : Chain P q n where
  bundle a := (r a).bundle
  iso := c.copyIso r
  isConstructibleBundle a := (r a).isConstructibleBundle
  isSmoothMap a b := (r a).isSmoothMap_inv.comp ((c.isSmoothMap a b).comp (r b).isSmoothMap_hom)
  refl a x h := by
    rw [c.copyIso_of_mem r h, c.refl a _ ((r a).isSmoothMap_inv.mapsTo x h)]
    exact (r a).hom_inv x h
  trans a b d x h := by
    have h₁ := (r a).isSmoothMap_inv.mapsTo x h
    have h₂ := (c.isSmoothMap a b).mapsTo _ h₁
    rw [c.copyIso_of_mem r h, c.copyIso_of_mem r h,
      c.copyIso_of_mem r ((r b).isSmoothMap_hom.mapsTo _ h₂)]
    refine congrArg (fun y => (r d).hom (x.1, y)) ?_
    exact (congrArg (fun y => c.iso b d (x.1, y)) ((r b).inv_hom _ h₂)).trans (c.trans a b d _ h₁)

/-- A bundle of a chain as a copy of itself. -/
def selfCopy (c : Chain P q n) (a : Fin (q + 1)) : Copy (c.bundle a) where
  bundle := c.bundle a
  hom := c.iso a a
  inv := c.iso a a
  isConstructibleBundle := c.isConstructibleBundle a
  isSmoothMap_hom := c.isSmoothMap a a
  isSmoothMap_inv := c.isSmoothMap a a
  inv_hom x h := (c.trans a a a x h).trans (c.refl a x h)
  hom_inv x h := (c.trans a a a x h).trans (c.refl a x h)

/-- The copies of the bundles of a chain by themselves change nothing. -/
theorem copy_selfCopy (c : Chain P q n) : c.copy c.selfCopy = c := by
  refine Chain.ext rfl (funext₃ fun a b x => ?_)
  by_cases h : x ∈ (c.bundle a).space
  · exact (c.copyIso_of_mem _ h).trans
      ((c.trans a b b _ ((c.isSmoothMap a a).mapsTo x h)).trans (c.trans a a b x h))
  · exact (if_neg h).trans ((c.isSmoothMap a b).eq_default x h).symm

end Chain

end SmoothSpace

end HigherFusion

end

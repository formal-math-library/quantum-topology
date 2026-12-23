import Canon.InfinityCat.FinStar
import Canon.Lemmas.InfinityCat.GammaFinPointed

/-!
# The category `Fin∗` and the other descriptions of pointed finite sets

The category `InfinityCat.FinStar` of the pointed sets `⟨n⟩ = {∗, 1, …, n}` and all pointed maps
is isomorphic, as a category, to the skeletal category `InfinityCat.FinPtd`, whose nerve is the
base `InfinityCat.NFin` of symmetric monoidal ∞-categories, and so to Segal's category `Γ` of the
sets `{0, …, m}` pointed at `0`. The isomorphisms send the maps `ρ^i` to the maps `ρ^i` and to
the Segal morphisms.

## Main definitions and results

* `InfinityCat.FinStar.homEquiv`: a morphism from `⟨m⟩` to `⟨n⟩` is a function from `{1, …, m}`
  to `⟨n⟩`.
* `InfinityCat.FinStar.toFinPtd`, `InfinityCat.FinStar.ofFinPtd`: the two mutually inverse
  functors between `Fin∗` and the skeletal category of pointed finite sets.
* `InfinityCat.FinStar.isIso_nerveMap_toFinPtd`: the nerve of `Fin∗` is isomorphic to
  `N(Fin_*)`.
* `InfinityCat.FinStar.toFinPtd_map_rho`: the functor sends `ρ^i` to `ρ^i`.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

namespace FinStar

/-- A morphism of `Fin∗` from `⟨m⟩` to `⟨n⟩` is a function from `{1, …, m}` to `⟨n⟩`: the base
point has to go to the base point, and the other elements may go anywhere. -/
def homEquiv (m n : ℕ) : @Quiver.Hom FinStar _ m n ≃ (Fin m → Option (Fin n)) where
  toFun f := fun i => f.hom.toFun (some i)
  invFun α := InducedCategory.homMk { toFun := fun x => x.bind α, map_point := rfl }
  left_inv f := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact f.hom.map_point.symm
    | some i => rfl
  right_inv _ := rfl

/-- Two morphisms of `Fin∗` are equal when they agree on the elements other than the base
point. -/
theorem hom_ext {m n : ℕ} {f g : @Quiver.Hom FinStar _ m n}
    (h : ∀ i : Fin m, f.hom.toFun (some i) = g.hom.toFun (some i)) : f = g :=
  (homEquiv m n).injective (funext h)

/-- The functor from `Fin∗` to the skeletal category of pointed finite sets: it sends `⟨n⟩` to
`{*, 1, …, n}` and a pointed map to its restriction to the elements other than the base
point. -/
def toFinPtd : FinStar ⥤ FinPtd.{u} where
  obj n := FinPtd.of (show ℕ from n)
  map {m n} f := fun i => f.hom.toFun (some i)
  map_id _ := rfl
  map_comp {m n l} f g := by
    funext i
    change g.hom.toFun (f.hom.toFun (some i)) =
      (f.hom.toFun (some i)).bind fun j => g.hom.toFun (some j)
    cases f.hom.toFun (some i) with
    | none => exact g.hom.map_point
    | some j => rfl

/-- The functor from the skeletal category of pointed finite sets to `Fin∗` that is inverse to
`FinStar.toFinPtd`: it sends `{*, 1, …, n}` to `⟨n⟩`. -/
def ofFinPtd : FinPtd.{u} ⥤ FinStar where
  obj a := a.card
  map {a b} α := InducedCategory.homMk { toFun := fun x => x.bind α, map_point := rfl }
  map_id a := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    cases x <;> rfl
  map_comp {a b c} α β := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some i => rfl

/-- The functor `FinStar.toFinPtd` followed by `FinStar.ofFinPtd` is the identity of `Fin∗`. -/
theorem toFinPtd_comp_ofFinPtd : toFinPtd.{u} ⋙ ofFinPtd.{u} = 𝟭 FinStar := by
  refine CategoryTheory.Functor.hext (fun n => rfl) fun m n f => heq_of_eq ?_
  exact (homEquiv m n).left_inv f

/-- The functor `FinStar.ofFinPtd` followed by `FinStar.toFinPtd` is the identity of the
skeletal category of pointed finite sets. -/
theorem ofFinPtd_comp_toFinPtd : ofFinPtd.{u} ⋙ toFinPtd.{u} = 𝟭 FinPtd.{u} := by
  refine CategoryTheory.Functor.hext (fun a => rfl) ?_
  rintro ⟨m⟩ ⟨n⟩ α
  exact heq_of_eq rfl

/-- The nerve of `Fin∗` is isomorphic to the nerve `N(Fin_*)` of the skeletal category of
pointed finite sets, through the nerve of the functor `FinStar.toFinPtd`. -/
theorem isIso_nerveMap_toFinPtd : IsIso (nerveMap toFinPtd.{0}) :=
  ⟨nerveMap ofFinPtd.{0}, congrArg nerveMap toFinPtd_comp_ofFinPtd.{0},
    congrArg nerveMap ofFinPtd_comp_toFinPtd.{0}⟩

/-- The value of `ρ^i` at an element other than the base point: the element `i` goes to `1`
and every other one to the base point. -/
theorem rho_hom_toFun_some (n : ℕ) (i j : Fin n) :
    (rho n i).hom.toFun (some j) = if j = i then some 0 else none := by
  change (if j.val = i.val then some (0 : Fin 1) else none) = _
  by_cases h : j = i
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg fun hv => h (Fin.ext hv)]

/-- The functor `FinStar.toFinPtd` sends the morphism `ρ^i` of `Fin∗` to the pointed map
`ρ^i` of the skeletal category of pointed finite sets. -/
theorem toFinPtd_map_rho (n : ℕ) (i : Fin n) :
    toFinPtd.{u}.map (rho n i) = FinPtd.rho.{u} n i :=
  funext fun j : Fin n => rho_hom_toFun_some n i j

/-- The functor from `Fin∗` to Segal's category `Γ` through the skeletal category of pointed
finite sets sends the morphism `ρ^i` to the Segal morphism `γ_i`. -/
theorem toGamma_map_toFinPtd_map_rho (n : ℕ) (i : Fin n) :
    FinPtd.toGamma.{u}.map (toFinPtd.{u}.map (rho n i)) =
      HigherCat.SegalGamma.segalMorphism n i := by
  have h : FinPtd.toGamma.{u}.map
      (FinPtd.ofGamma.{u}.map (HigherCat.SegalGamma.segalMorphism n i)) =
        𝟙 _ ≫ HigherCat.SegalGamma.segalMorphism n i ≫ 𝟙 _ :=
    Functor.congr_hom FinPtd.ofGamma_comp_toGamma.{u} (HigherCat.SegalGamma.segalMorphism n i)
  have e : toFinPtd.{u}.map (rho n i) =
      FinPtd.ofGamma.{u}.map (HigherCat.SegalGamma.segalMorphism n i) :=
    (toFinPtd_map_rho.{u} n i).trans (FinPtd.ofGamma_map_segalMorphism.{u} n i).symm
  refine (congrArg (fun α : FinPtd.of.{u} n ⟶ FinPtd.of 1 => FinPtd.toGamma.{u}.map α) e).trans
    (h.trans ?_)
  rw [Category.id_comp, Category.comp_id]

end FinStar

end InfinityCat

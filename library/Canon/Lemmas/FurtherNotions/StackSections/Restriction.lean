import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.ClassicalLanglands.StackLineBundle

/-!
# The restriction of sections of modules on a stack

The comparison maps of a module on a stack restrict the sections over the base of the target of a
map to the base of its source, and these restrictions respect identities and composites.

## Main results

* `FurtherNotions.StackSections.map_comp_pullbackSec`: restriction along a composite.
* `FurtherNotions.StackSections.map_id_pullbackSec`: restriction along an identity.
* `FurtherNotions.StackSections.bijective_pullbackSec_id`: inverse images along an identity.
-/

universe u v w

open CategoryTheory AlgebraicGeometry

namespace FurtherNotions.StackSections

open Scheme.Modules hiding pullback

/-- A composite of comparison maps, on sections. -/
theorem comp_pullbackSec {S T U : Scheme.{u}} {p : S ⟶ T} {q : T ⟶ U} {r : S ⟶ U} (e : p ≫ q = r)
    {N : U.Modules} {N' : T.Modules} {N'' : S.Modules} {φ : (Scheme.Modules.pullback q).obj N ⟶ N'}
    {ψ : (Scheme.Modules.pullback p).obj N' ⟶ N''} {χ : (Scheme.Modules.pullback r).obj N ⟶ N''}
    (h : (Scheme.Modules.pullback p).map φ ≫ ψ =
      (pullbackComp p q).hom.app N ≫ (pullbackCongr e).hom.app N ≫ χ) (x : Γ(N, ⊤)) :
    χ.app ⊤ (pullbackSec r N ⊤ x) =
      ψ.app ⊤ (pullbackSec p N' ⊤ (φ.app ⊤ (pullbackSec q N ⊤ x))) := by
  subst e
  have h' : (Scheme.Modules.pullback p).map φ ≫ ψ = (pullbackComp p q).hom.app N ≫ χ := by
    rw [h]
    simp -implicitDefEqProofs [pullbackCongr]
  refine Eq.trans ?_ (pullback_map_comp_pullbackSec p φ ψ (pullbackSec q N ⊤ x))
  rw [h']
  exact congrArg (χ.app ⊤) (pullbackComp_pullbackSec p q N x).symm

/-- The comparison of inverse images along a composite, on sections. -/
theorem comparison_pullbackSec {S T U : Scheme.{u}} {p : S ⟶ T} {q : T ⟶ U} {r : S ⟶ U}
    (e : p ≫ q = r) (N : U.Modules) (x : Γ(N, ⊤)) :
    ((pullbackComp p q).hom.app N ≫ (pullbackCongr e).hom.app N :
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N) ⟶
        (Scheme.Modules.pullback r).obj N).app ⊤ (pullbackSec p _ ⊤ (pullbackSec q N ⊤ x)) =
      pullbackSec r N ⊤ x := by
  subst e
  have h : ((pullbackComp p q).hom.app N ≫ (pullbackCongr (rfl : p ≫ q = p ≫ q)).hom.app N :
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N) ⟶
        (Scheme.Modules.pullback (p ≫ q)).obj N) = (pullbackComp p q).hom.app N := by
    simp -implicitDefEqProofs [pullbackCongr]
  rw [h]
  exact pullbackComp_pullbackSec p q N x

/-- The inverse image along the identity, on sections. -/
theorem id_pullbackSec {S : Scheme.{u}} {p : S ⟶ S} (e : p = 𝟙 S) (N : S.Modules) (x : Γ(N, ⊤)) :
    ((pullbackCongr e).hom.app N ≫ (pullbackId S).hom.app N).app ⊤ (pullbackSec p N ⊤ x) = x := by
  subst e
  have h : (pullbackCongr (rfl : 𝟙 S = 𝟙 S)).hom.app N ≫ (pullbackId S).hom.app N =
      (pullbackId S).hom.app N := by
    simp -implicitDefEqProofs [pullbackCongr]
  rw [h]
  refine (congrArg (((pullbackId S).hom.app N).app ⊤)
    (unit_app_eq_pullbackSection (𝟙 S) N ⊤ x)).trans ?_
  refine (pullbackId_hom_pullbackSection N le_rfl x).trans ?_
  exact ConcreteCategory.congr_hom (N.presheaf.map_id _) x

/-- Every section of the inverse image along an identity is that of exactly one section. -/
theorem bijective_pullbackSec_id {S : Scheme.{u}} {p : S ⟶ S} (e : p = 𝟙 S) (N : S.Modules) :
    Function.Bijective (pullbackSec p N ⊤) := by
  let φ := ((pullbackCongr e).app N ≪≫ (pullbackId S).app N)
  have h : Function.LeftInverse (φ.hom.app ⊤) (pullbackSec p N ⊤) := id_pullbackSec e N
  have hb : Function.Bijective (φ.hom.app ⊤) := ConcreteCategory.bijective_of_isIso (φ.hom.app ⊤)
  exact ⟨h.injective, fun σ => ⟨φ.hom.app ⊤ σ, hb.1 (h _)⟩⟩

variable {B : Scheme.{u}}

/-- The comparison of inverse images along a composite of maps over `B`, on sections. -/
theorem over_comp_pullbackSec {S T U : Over B} {p : S ⟶ T} {q : T ⟶ U} {r : S ⟶ U}
    (h : p ≫ q = r) (e : CommaMorphism.left (p ≫ q) = CommaMorphism.left r) (N : U.left.Modules)
    (x : Γ(N, ⊤)) :
    ((pullbackComp p.left q.left).hom.app N ≫ (pullbackCongr e).hom.app N :
      (Scheme.Modules.pullback p.left).obj ((Scheme.Modules.pullback q.left).obj N) ⟶
        (Scheme.Modules.pullback r.left).obj N).app ⊤
      (pullbackSec p.left _ ⊤ (pullbackSec q.left N ⊤ x)) = pullbackSec r.left N ⊤ x := by
  subst h
  have h : ((pullbackComp p.left q.left).hom.app N ≫ (pullbackCongr e).hom.app N :
      (Scheme.Modules.pullback p.left).obj ((Scheme.Modules.pullback q.left).obj N) ⟶
        (Scheme.Modules.pullback (p ≫ q).left).obj N) = (pullbackComp p.left q.left).hom.app N := by
    simp -implicitDefEqProofs [pullbackCongr]
  rw [h]
  exact pullbackComp_pullbackSec p.left q.left N x

variable {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} (L : StackModule π)

/-- The comparison map of a composite, on sections. -/
theorem map_comp_pullbackSec {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (x : Γ(L.obj c, ⊤)) :
    (L.map (f ≫ g)).app ⊤ (pullbackSec (π.map (f ≫ g)).left _ ⊤ x) =
      (L.map f).app ⊤ (pullbackSec (π.map f).left _ ⊤
        ((L.map g).app ⊤ (pullbackSec (π.map g).left _ ⊤ x))) :=
  comp_pullbackSec _ (L.map_comp f g) x

/-- The comparison map of an identity, on sections. -/
theorem map_id_pullbackSec (a : Y) (x : Γ(L.obj a, ⊤)) :
    (L.map (𝟙 a)).app ⊤ (pullbackSec (π.map (𝟙 a)).left _ ⊤ x) = x := by
  rw [L.map_id]
  exact id_pullbackSec _ _ x

end FurtherNotions.StackSections

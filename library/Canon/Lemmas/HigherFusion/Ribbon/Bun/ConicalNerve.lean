import Canon.Lemmas.Bordism.Higher.BoundaryFamilies
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicalBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicalRestrictions
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Transport
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Unbending
import Canon.Lemmas.SSet.TrivialFibration

/-!
# Isomorphisms that are bent along the walls

The constructible bundles over the `0`-simplex are smooth across their walls.  If their isomorphisms
and families are only asked to be conically smooth, bent along the walls, then the homotopy type
does not change.

## Main definitions

* `HigherFusion.conicallySmooth`: the nerves of the groupoids of conically smooth families.
* `HigherFusion.toConicallySmooth`: the constructible bundles over the `0`-simplex as such families.

## Main results

* `HigherFusion.isWeakEquivalence_toConicallySmooth`: smooth structures across the walls extend from
  the boundary of a simplex of parameters, so that both nerves have the same homotopy type.
-/

open CategoryTheory Simplicial Opposite Set
open CobordismProgram.Bisimplicial SSet HigherBord

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)

variable {P Q : ParameterSpace} {l q : ℕ}

namespace SmoothSpace

/-- Along an isomorphism of conically smooth families structures that are smooth across the walls go
over from one to the other. -/
theorem bend_transport {X Y : SmoothSpace P 0} {f g : P.Places 0 → Place}
    (hf : X.bend.IsSmoothMap Y f) (hg : Y.IsSmoothMap X.bend g)
    (hgf : ∀ x ∈ X.space, g (x.1, f x) = x.2) (hfg : ∀ y ∈ Y.space, f (y.1, g y) = y.2) :
    (X.transport Y g).bend = Y := by
  obtain ⟨h₁, h₂⟩ := isSmoothMap_transport (X := X) hf.eq_default hg.eq_default hf.mapsTo hg.mapsTo
    hf.mapsTo_wall hg.mapsTo_wall hgf
  refine ext_of_mem rfl rfl (fun j k c hc => ?_) fun j k c hc => ?_
  · exact (map_map_mem_smooth_iff fun v hv => hfg _ (hc.1.1 v hv)).1
      (hf.map_mem j k _ ((h₂.bend h₁ hfg).map_mem j k c hc))
  · exact (map_map_mem_smooth_iff fun v hv => hfg _ (Y.mem_space j k c hc v hv)).1
      ((h₁.bend h₂ hgf).map_mem j k _ (hg.map_mem j k c hc))

/-- A chain of `q` isomorphisms of conically smooth families over `P`: the isomorphisms between any
two families of the chain. -/
@[ext]
structure ConicalChain (P : ParameterSpace) (q : ℕ) where
  /-- The families. -/
  family : Fin (q + 1) → SmoothSpace P 0
  /-- The isomorphisms. -/
  iso : Fin (q + 1) → Fin (q + 1) → P.Places 0 → Place
  isConicallySmooth : ∀ a, (family a).IsConicallySmooth
  isSmoothMap : ∀ a b, (family a).IsSmoothMap (family b) (iso a b)
  refl : ∀ a, ∀ x ∈ (family a).space, iso a a x = x.2
  trans : ∀ a b c, ∀ x ∈ (family a).space, iso b c (x.1, iso a b x) = iso a c x

namespace ConicalChain

/-- The restriction of a chain along a smooth map of the parameters. -/
def pull (c : ConicalChain Q q) (g : P.Point → Q.Point) (hg : IsSmooth g) : ConicalChain P q where
  family a := (c.family a).pull g hg
  iso a b x := c.iso a b ((g x.1.1, x.1.2), x.2)
  isConicallySmooth a := (c.isConicallySmooth a).pull hg
  isSmoothMap a b := (c.isSmoothMap a b).pull hg
  refl a _ h := c.refl a _ h
  trans a b d _ h := c.trans a b d _ h

/-- Some of the families of a chain with their isomorphisms. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) (c : ConicalChain P q) : ConicalChain P p where
  family a := c.family (β a)
  iso a b := c.iso (β a) (β b)
  isConicallySmooth a := c.isConicallySmooth (β a)
  isSmoothMap a b := c.isSmoothMap (β a) (β b)
  refl a := c.refl (β a)
  trans a b d := c.trans (β a) (β b) (β d)

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : ConicalChain Q q) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

end ConicalChain

/-- The chain of conically smooth families of a chain of constructible bundles. -/
def Chain.bend (c : Chain (simplex l) q 0) : ConicalChain (simplex l) q where
  family a := (c.bundle a).bend
  iso := c.iso
  isConicallySmooth a := (c.isConstructibleBundle a).bend
  isSmoothMap a b := (c.isSmoothMap a b).bend (c.isSmoothMap b a) fun x hx =>
    (c.trans a b a x hx).trans (c.refl a x hx)
  refl := c.refl
  trans := c.trans

end SmoothSpace

open SmoothSpace

/-- The nerves of the groupoids of conically smooth families over simplices. -/
def conicallySmooth : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj A :=
    { obj := fun L => ConicalChain (simplex L.unop.len) A.unop.len
      map := fun α => TypeCat.ofHom fun c =>
        c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
      map_id := fun L => by
        ext c : 3
        exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
      map_comp := fun α β => by
        ext c : 3
        exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
          ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _)) }
  map β :=
    { app := fun _ => TypeCat.ofHom (ConicalChain.select β.unop.toOrderHom)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constructible bundles over the `0`-simplex as conically smooth families. -/
def toConicallySmooth : bun.obj (op ⦋0⦌) ⟶ conicallySmooth where
  app A :=
    { app := fun L => TypeCat.ofHom Chain.bend
      naturality := fun L L' α => by
        ext c : 3
        exact ConicalChain.ext (funext fun a => bend_pull _ (isSmooth_simplexMap _)) rfl }
  naturality _ _ _ := rfl

/-- **Chains of isomorphisms of conically smooth families are those of constructible bundles**: with
a smooth structure across the walls for the first family of a chain the others have one. -/
theorem SmoothSpace.ConicalChain.exists_bend_eq (y : ConicalChain (simplex l) q)
    (x : FaceRetraction l → Chain (simplex l) q 0)
    (hy : ∀ α, (x α).bend = y.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _))
    (hx : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (x α).pull (simplexMap γ.1.toOrderHom) (isSmooth_simplexMap _) = x γ) :
    ∃ z : Chain (simplex l) q 0, z.bend = y ∧
      ∀ α : FaceRetraction l, z.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _) = x α := by
  have hs (α : FaceRetraction l) := congrFun (congrArg ConicalChain.family (hy α))
  have hi (α : FaceRetraction l) := congrArg ConicalChain.iso (hy α)
  obtain ⟨Z, hZ, hZy, hZx⟩ := (y.isConicallySmooth 0).exists_bend_eq (X := fun α => (x α).bundle 0)
    (fun α => (x α).isConstructibleBundle 0) (fun α => hs α 0)
    fun α γ h => congrArg (fun c : Chain (simplex l) q 0 => c.bundle 0) (hx α γ h)
  have hf (a : Fin (q + 1)) : Z.bend.IsSmoothMap (y.family a) (y.iso 0 a) := hZy ▸ y.isSmoothMap 0 a
  have hg (a : Fin (q + 1)) : (y.family a).IsSmoothMap Z.bend (y.iso a 0) := hZy ▸ y.isSmoothMap a 0
  have hgf (a : Fin (q + 1)) : ∀ x ∈ Z.space, y.iso a 0 (x.1, y.iso 0 a x) = x.2 := fun x hx => by
    have hx : x ∈ (y.family 0).space := hZy ▸ hx
    exact (y.trans 0 a 0 x hx).trans (y.refl 0 x hx)
  have hfg (a : Fin (q + 1)) : ∀ x ∈ (y.family a).space, y.iso 0 a (x.1, y.iso a 0 x) = x.2 :=
    fun x hx => (y.trans a 0 a x hx).trans (y.refl a x hx)
  have ht (a : Fin (q + 1)) := isSmoothMap_transport (X := Z) (hf a).eq_default (hg a).eq_default
    (hf a).mapsTo (hg a).mapsTo (hf a).mapsTo_wall (hg a).mapsTo_wall (hgf a)
  refine ⟨{
    bundle := fun a => Z.transport (y.family a) (y.iso a 0)
    iso := y.iso
    isConstructibleBundle := fun a => hZ.of_isIsomorphic ⟨_, _, (ht a).1, (ht a).2, hgf a, hfg a⟩
    isSmoothMap := fun a b => ⟨(y.isSmoothMap a b).eq_default, (y.isSmoothMap a b).mapsTo,
      (y.isSmoothMap a b).mapsTo_wall, fun j k c hc =>
        ⟨fun v hv => (y.isSmoothMap a b).mapsTo _ (hc.1 v hv), Z.mem_smooth j k _ fun _ _ =>
          ⟨_, hc.2, eventually_mem_nhdsWithin.mono fun v hv =>
            ⟨hv, rfl, (y.trans a b 0 _ (hc.1 v hv)).symm⟩⟩⟩⟩
    refl := y.refl
    trans := y.trans }, ?_, fun α => ?_⟩
  · exact ConicalChain.ext (funext fun a => bend_transport (hf a) (hg a) (hgf a) (hfg a)) rfl
  · refine Chain.ext (funext fun a => ?_) (hi α).symm
    have hw := congrArg SmoothSpace.space (hs α a)
    have hm (j : Fin 1) (k : ℕ) (c : Plot (simplex l) j k) :
        c.map ((x α).iso a 0) ∈ ((x α).bundle 0).smooth j k ↔ c.map (fun z => y.iso a 0
          ((simplexMap α.1.toOrderHom z.1.1, z.1.2), z.2)) ∈ (Z.pull (simplexMap α.1.toOrderHom)
            (isSmooth_simplexMap _)).smooth j k := by
      rw [hZx α]
      exact iff_of_eq (congrArg (fun f => c.map f ∈ _) (congrFun (congrFun (hi α) a) 0))
    refine ext_of_mem hw.symm (congrArg SmoothSpace.wall (hs α a)).symm (fun j k c hc => ?_)
      fun j k c hc => ?_
    · refine (((x α).isSmoothMap a 0).map_mem_smooth_iff ((x α).isSmoothMap 0 a) (fun z hz => ?_)
        fun v hv => hw.ge (hc.1 v hv)).1 ((hm j k c).2 hc.2)
      exact ((x α).trans a 0 a z hz).trans ((x α).refl a z hz)
    · exact ⟨fun v hv => hw.le (((x α).bundle a).mem_space j k c hc v hv),
        (hm j k c).1 (((x α).isSmoothMap a 0).map_mem j k c hc)⟩

/-- **Bending along the walls does not change the homotopy type.** -/
theorem isWeakEquivalence_toConicallySmooth : IsWeakEquivalence (diag.map toConicallySmooth) := by
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2 <| isWeakEquivalence_diag_map _ fun A =>
    (Ulift.isWeakEquivalence_iff_higherCat _).1
      ((trivialFibrations_iff_fibration_and_isWeakEquivalence _).1
        (FaceRetraction.rlp_monomorphisms_of_extension fun l y x => ?_)).2
  exact ConicalChain.exists_bend_eq (q := A.unop.len) y x

end HigherFusion

end

import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Links3.Proofs.LinkHomology.CubeFunctors
import Canon.Published3.Burnside.NaturalIso

/-!
# Natural isomorphisms of functors on the cube

Some proofs record a functor on the cube with values in the Burnside category as span data on the
strict inequalities of the cube, and its isomorphisms as bijections of these data
(`Canon.LinkHomology.BurnsideCubeFunctor.Iso`). Officially a natural isomorphism of lax functors
(`Published3.BurnsideFunctor.NaturalIso`) has a bijection for every morphism of the cube. Those of
the identities are determined by the others, so the two notions agree.

## Main results

* `Published3.Links.NaturalIsos.bijective_toCubeIso`: the natural isomorphisms of two lax functors
  on the cube correspond one to one to the isomorphisms of their span data.
* `Published3.Links.NaturalIsos.nonempty_iso_iff`: span data are isomorphic exactly when the lax
  functors that they define are naturally isomorphic.
-/

open CategoryTheory Burnside
open Canon.LinkHomology (CubeVertex BurnsideCubeFunctor)
open Published3.BurnsideFunctor (NaturalIso)
open Published3.Links.CubeFunctors (laxOfCube toCubeFunctorIso)

namespace Published3.Links.NaturalIsos

variable {n : ℕ} {F G : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}

/-- The bijections of a natural isomorphism on the strict inequalities of the cube. -/
def toCubeIso (T : NaturalIso F G) :
    BurnsideCubeFunctor.Iso (toCubeFunctor F) (toCubeFunctor G) where
  obj v := T.obj ⟨v⟩
  hom h := T.map (cubeArrow h.le)
  src_hom h := T.source_map (cubeArrow h.le)
  tgt_hom h := T.target_map (cubeArrow h.le)
  comp_hom huv hvw a b hab := T.map_comp (cubeArrow huv.le) (cubeArrow hvw.le) b a hab.symm

/-- A morphism between different vertices of the cube leads to a smaller vertex. -/
theorem vertex_lt {x y : Cube n} (f : x ⟶ y) (h : x ≠ y) : y.vertex < x.vertex :=
  lt_of_le_of_ne f.down.down fun e => h (congrArg Cube.mk e.symm)

open scoped Classical in
/-- The bijections of an isomorphism of span data, extended to all morphisms of the cube. -/
noncomputable def isoOver (T : BurnsideCubeFunctor.Iso (toCubeFunctor F) (toCubeFunctor G))
    ⦃x y : Cube n⦄ (f : x ⟶ y) : IsoOver F G (fun v => T.obj v.vertex) f :=
  if h : x = y then Cube.isoOverOfEq _ h f
  else ⟨T.hom (vertex_lt f h), T.src_hom (vertex_lt f h), T.tgt_hom (vertex_lt f h)⟩

/-- On a morphism between different vertices they are the given ones. -/
theorem isoOver_of_ne (T : BurnsideCubeFunctor.Iso (toCubeFunctor F) (toCubeFunctor G))
    {x y : Cube n} (f : x ⟶ y) (h : x ≠ y) : (isoOver T f).toEquiv = T.hom (vertex_lt f h) :=
  congrArg IsoOver.toEquiv (dif_neg h)

/-- The extended bijections respect the composition. -/
theorem isoOver_comp (T : BurnsideCubeFunctor.Iso (toCubeFunctor F) (toCubeFunctor G))
    {x y z : Cube n} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg) :
    isoOver T fg = (isoOver T f).comp (isoOver T g) h := by
  have hid (v : Cube n) : isoOver T (𝟙 v) = IsoOver.id _ v := dif_pos rfl
  by_cases hxy : x = y
  · subst hxy
    obtain rfl : f = 𝟙 x := Subsingleton.elim _ _
    obtain rfl : fg = g := Subsingleton.elim _ _
    rw [hid]
    exact (IsoOver.id_comp _).symm
  by_cases hyz : y = z
  · subst hyz
    obtain rfl : g = 𝟙 y := Subsingleton.elim _ _
    obtain rfl : fg = f := Subsingleton.elim _ _
    rw [hid]
    exact (IsoOver.comp_id _).symm
  have hxz : x ≠ z := by
    rintro rfl
    exact lt_asymm (vertex_lt f hxy) (vertex_lt g hyz)
  refine IsoOver.ext fun t => ?_
  obtain ⟨p, rfl⟩ := (compHom F f g fg h).toEquiv.surjective t
  refine Eq.trans ?_ (IsoOver.comp_apply _ _ h p).symm
  rw [isoOver_of_ne T fg hxz]
  refine (T.comp_hom (vertex_lt f hxy) (vertex_lt g hyz) p.1.2 p.1.1 p.2.symm).trans ?_
  refine congrArg (compHom G f g fg h).toEquiv (Subtype.ext (Prod.ext ?_ ?_))
  · exact (congrArg (fun e => e p.1.1) (isoOver_of_ne T g hyz)).symm
  · exact (congrArg (fun e => e p.1.2) (isoOver_of_ne T f hxy)).symm

/-- The natural isomorphism of an isomorphism of span data. -/
noncomputable def ofCubeIso (T : BurnsideCubeFunctor.Iso (toCubeFunctor F) (toCubeFunctor G)) :
    NaturalIso F G where
  obj v := T.obj v.vertex
  map f := (isoOver T f).toEquiv
  source_map f := (isoOver T f).source_comm
  target_map f := (isoOver T f).target_comm
  map_comp f g b a h := by
    rw [isoOver_comp T f g (f ≫ g) rfl]
    exact IsoOver.comp_apply (isoOver T f) (isoOver T g) rfl (Correspondence.compMk b a h)

/-- The bijections of a natural isomorphism on the sets and on the strict inequalities determine
it. -/
theorem injective_toCubeIso : Function.Injective (toCubeIso (F := F) (G := G)) := fun T T' h => by
  have hobj : T.obj = T'.obj :=
    funext fun v => congrArg (fun e => BurnsideCubeFunctor.Iso.obj e v.vertex) h
  have hmap : @T.map = @T'.map := by
    funext x y f
    by_cases hxy : x = y
    · subst hxy
      obtain rfl : f = 𝟙 x := Subsingleton.elim _ _
      refine Equiv.ext fun a => ?_
      rw [← mapId_source G x (T.map _ a), ← mapId_source G x (T'.map _ a), T.source_map,
        T'.source_map, hobj]
    · exact congrArg (fun e => BurnsideCubeFunctor.Iso.hom e (vertex_lt f hxy)) h
  obtain ⟨o, m, _, _, _⟩ := T
  obtain ⟨o', m', _, _, _⟩ := T'
  subst hobj hmap
  rfl

/-- Isomorphisms of span data with the same bijections are equal. -/
theorem iso_ext {F G : BurnsideCubeFunctor n} {T T' : BurnsideCubeFunctor.Iso F G}
    (hobj : T.obj = T'.obj) (hhom : @T.hom = @T'.hom) : T = T' := by
  obtain ⟨o, m, _, _, _⟩ := T
  obtain ⟨o', m', _, _, _⟩ := T'
  subst hobj hhom
  rfl

/-- **Natural isomorphisms.** The natural isomorphisms of two lax functors on the cube correspond
one to one to the isomorphisms of their span data, which are their restrictions to the strict
inequalities. -/
theorem bijective_toCubeIso : Function.Bijective
    (toCubeIso : NaturalIso F G → BurnsideCubeFunctor.Iso (toCubeFunctor F) (toCubeFunctor G)) :=
  ⟨injective_toCubeIso, fun T => ⟨ofCubeIso T, iso_ext rfl <| by
    funext u v h
    exact isoOver_of_ne T (cubeArrow h.le) fun e => h.ne' (congrArg Cube.vertex e)⟩⟩

/-- **Isomorphic span data.** Span data on the cube are isomorphic exactly when the lax functors
that they define are naturally isomorphic. -/
theorem nonempty_iso_iff (F G : BurnsideCubeFunctor n) :
    Nonempty (BurnsideCubeFunctor.Iso F G) ↔
      Nonempty (NaturalIso (laxOfCube F) (laxOfCube G)) :=
  ⟨fun ⟨T⟩ => ⟨ofCubeIso (((toCubeFunctorIso F).trans T).trans (toCubeFunctorIso G).symm)⟩,
    fun ⟨T⟩ => ⟨((toCubeFunctorIso F).symm.trans (toCubeIso T)).trans (toCubeFunctorIso G)⟩⟩

end Published3.Links.NaturalIsos

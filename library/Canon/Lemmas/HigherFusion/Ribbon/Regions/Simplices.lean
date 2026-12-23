import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Composition
import Canon.Lemmas.HigherFusion.Ribbon.SectionFamilies

/-!
# Spaces of framed maps of regions

The framed maps from a family of regions over a simplex to a region, with further parameters in a
space `E`, form a simplicial set over the simplex.  Framed maps of the regions act on it, homotopic
ones by homotopic maps.

## Main definitions

* `HigherFusion.Region.mapSSet R K E`, `HigherFusion.Region.mapProj R K E`: the simplicial set and
  its map to the simplex.
* `HigherFusion.Region.precomp`, `HigherFusion.Region.postcomp`: the actions.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex line)

variable {l p q r : ℕ}

/-- The parameters of a family over a simplex, for a map of simplices. -/
def overSimplex (E : ParameterSpace) (θ : Fin (p + 1) →o Fin (l + 1))
    (s : ((simplex p).prod E).Point) : (simplex l).Point :=
  ExtSimplex.map θ s.1

/-- The map of parameters of an operator. -/
def mapParam (E : ParameterSpace) (α : Fin (q + 1) →o Fin (p + 1)) :
    ((simplex q).prod E).Point → ((simplex p).prod E).Point :=
  Prod.map (ExtSimplex.map α) id

/-- The map of parameters of an operator is smooth. -/
theorem isSmooth_mapParam (E : ParameterSpace) (α : Fin (q + 1) →o Fin (p + 1)) :
    ParameterSpace.IsSmooth (mapParam E α) :=
  (((ExtSimplex.pushforward α).contDiff.comp (contDiff_retractToSimplex q)).comp
    contDiff_fst).prodMk (E.contDiff_vec_retract.comp contDiff_snd)

/-- The parameters along a composite. -/
theorem overSimplex_comp (E : ParameterSpace) (θ : Fin (p + 1) →o Fin (l + 1))
    (α : Fin (q + 1) →o Fin (p + 1)) :
    overSimplex E (θ.comp α) = overSimplex E θ ∘ mapParam E α :=
  funext fun s => ExtSimplex.map_comp α θ s.1

/-- A framed map from a family of regions over the simplex to a region, over a simplex of the
parameters and a space `E` of further parameters. -/
@[ext]
structure MapSimplex (R : Region (simplex l)) (K : Region (simplex 0)) (E : ParameterSpace)
    (p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (l + 1)
  /-- The open part. -/
  U : Set ((simplex p).prod E).Space
  /-- The map. -/
  ψ : ((simplex p).prod E).Space → Fin 3 → ℝ
  /-- The homotopy of frames. -/
  frame : ((simplex p).prod E).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap : IsFramedMap (R.pull (overSimplex E param))
    (K.pull (overSimplex E (OrderHom.const _ 0))) U ψ frame

variable (R R' : Region (simplex l)) (K K' : Region (simplex 0)) (E : ParameterSpace)

namespace MapSimplex

variable {R K E}

/-- The framed map of a simplex. -/
abbrev toMap (a : MapSimplex R K E p) : Map (R.pull (overSimplex E a.param))
    (K.pull (overSimplex E (OrderHom.const _ 0))) :=
  ⟨a.U, a.ψ, a.frame, a.isFramedMap⟩

/-- The restriction along an operator. -/
def restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : MapSimplex R K E p) : MapSimplex R K E q where
  param := a.param.comp α
  U := {x | (x.1, mapParam E α x.2) ∈ a.U}
  ψ x := a.ψ (x.1, mapParam E α x.2)
  frame x := a.frame (x.1, mapParam E α x.2)
  isFramedMap := by
    rw [overSimplex_comp, show OrderHom.const (Fin (q + 1)) (0 : Fin 1) =
      (OrderHom.const (Fin (p + 1)) 0).comp α from rfl, overSimplex_comp]
    exact Map.isFramedMap_pull a.toMap (isSmooth_mapParam E α)

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (a : MapSimplex R K E p) : a.restrict OrderHom.id = a := by
  have h : ∀ x : ((simplex p).prod E).Space, (x.1, mapParam E OrderHom.id x.2) = x := fun x =>
    Prod.ext rfl (Prod.ext (ExtSimplex.map_id x.2.1) rfl)
  refine MapSimplex.ext rfl (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
  · exact iff_of_eq (congrArg (· ∈ a.U) (h x))
  · exact congrArg a.ψ (h x)
  · exact congrArg a.frame (h x)

/-- Restriction in two steps is restriction along the composite. -/
theorem restrict_comp (α : Fin (q + 1) →o Fin (p + 1)) (β : Fin (r + 1) →o Fin (q + 1))
    (a : MapSimplex R K E p) : a.restrict (α.comp β) = (a.restrict α).restrict β := by
  have h : ∀ x : ((simplex r).prod E).Space, (x.1, mapParam E (α.comp β) x.2) =
      (x.1, mapParam E α (mapParam E β x.2)) := fun x =>
    Prod.ext rfl (Prod.ext (ExtSimplex.map_comp β α x.2.1) rfl)
  refine MapSimplex.ext rfl (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
  · exact iff_of_eq (congrArg (· ∈ a.U) (h x))
  · exact congrArg a.ψ (h x)
  · exact congrArg a.frame (h x)

end MapSimplex

/-- The space of framed maps. -/
def mapSSet : SSet.{0} where
  obj L := MapSimplex R K E L.unop.len
  map f := TypeCat.ofHom (MapSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The parameters of a framed map. -/
def mapProj : mapSSet R K E ⟶ Δ[l] where
  app _ := TypeCat.ofHom fun a => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom a.param)
  naturality _ _ _ := rfl

/-- The parameters of a family over a simplex depend smoothly on those of a map. -/
theorem isSmooth_overSimplex (θ : Fin (p + 1) →o Fin (l + 1)) :
    ParameterSpace.IsSmooth (overSimplex E θ) :=
  ((ExtSimplex.pushforward θ).contDiff.comp (contDiff_retractToSimplex p)).comp contDiff_fst

variable {R R' K K' E}

/-- A framed map of families followed by a simplex. -/
def MapSimplex.compLeft (a : MapSimplex R K E p)
    (A : Map (R'.pull (overSimplex E a.param)) (R.pull (overSimplex E a.param))) :
    MapSimplex R' K E p where
  param := a.param
  U := (A.comp a.toMap).U
  ψ := (A.comp a.toMap).ψ
  frame := (A.comp a.toMap).frame
  isFramedMap := (A.comp a.toMap).isFramedMap

/-- A simplex followed by a framed map of targets. -/
def MapSimplex.compRight (a : MapSimplex R K E p)
    (C : Map (K.pull (overSimplex E (p := p) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0)))) :
    MapSimplex R K' E p where
  param := a.param
  U := (a.toMap.comp C).U
  ψ := (a.toMap.comp C).ψ
  frame := (a.toMap.comp C).frame
  isFramedMap := (a.toMap.comp C).isFramedMap

/-- Restriction of a composite, on the left. -/
theorem MapSimplex.compLeft_restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : MapSimplex R K E p)
    (A : Map (R'.pull (overSimplex E a.param)) (R.pull (overSimplex E a.param)))
    (A' : Map (R'.pull (overSimplex E (a.param.comp α))) (R.pull (overSimplex E (a.param.comp α))))
    (hU : A'.U = {x | (x.1, mapParam E α x.2) ∈ A.U})
    (hψ : ∀ x, A'.ψ x = A.ψ (x.1, mapParam E α x.2))
    (hF : ∀ x, A'.frame x = A.frame (x.1, mapParam E α x.2)) :
    (a.compLeft A).restrict α = (a.restrict α).compLeft A' := by
  obtain ⟨U, ψ, F, hA⟩ := A'
  obtain rfl : U = _ := hU
  obtain rfl : ψ = _ := funext hψ
  obtain rfl : F = _ := funext hF
  rfl

/-- Restriction of a composite, on the right. -/
theorem MapSimplex.compRight_restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : MapSimplex R K E p)
    (C : Map (K.pull (overSimplex E (p := p) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))))
    (C' : Map (K.pull (overSimplex E (p := q) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))))
    (hU : C'.U = {x | (x.1, mapParam E α x.2) ∈ C.U})
    (hψ : ∀ x, C'.ψ x = C.ψ (x.1, mapParam E α x.2))
    (hF : ∀ x, C'.frame x = C.frame (x.1, mapParam E α x.2)) :
    (a.compRight C).restrict α = (a.restrict α).compRight C' := by
  obtain ⟨U, ψ, F, hA⟩ := C'
  obtain rfl : U = _ := hU
  obtain rfl : ψ = _ := funext hψ
  obtain rfl : F = _ := funext hF
  rfl

/-- Framed maps of the families act by composition. -/
def precomp (A : Map R' R) : mapSSet R K E ⟶ mapSSet R' K E where
  app L := TypeCat.ofHom fun a => MapSimplex.compLeft a (A.pull _ (isSmooth_overSimplex E a.param))
  naturality L L' f := by
    ext a : 3
    have h := congrFun (overSimplex_comp E a.param f.unop.toOrderHom)
    refine (MapSimplex.compLeft_restrict f.unop.toOrderHom a _ _ ?_ ?_ ?_).symm
    · exact Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ A.U) (h x.2))
    · exact fun x => congrArg (fun s => A.ψ (x.1, s)) (h x.2)
    · exact fun x => congrArg (fun s => A.frame (x.1, s)) (h x.2)

/-- Framed maps of the targets act by composition. -/
def postcomp (C : Map K K') : mapSSet R K E ⟶ mapSSet R K' E where
  app L := TypeCat.ofHom fun a => MapSimplex.compRight a (C.pull _ (isSmooth_overSimplex E _))
  naturality L L' f := by
    ext a : 3
    have h := congrFun (overSimplex_comp E (OrderHom.const (Fin (L.unop.len + 1)) (0 : Fin 1))
      f.unop.toOrderHom)
    refine (MapSimplex.compRight_restrict f.unop.toOrderHom a _ _ ?_ ?_ ?_).symm
    · exact Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ C.U) (h x.2))
    · exact fun x => congrArg (fun s => C.ψ (x.1, s)) (h x.2)
    · exact fun x => congrArg (fun s => C.frame (x.1, s)) (h x.2)

/-- Simplices with the same parameters and the same framed map are equal. -/
theorem MapSimplex.ext_toMap {a : MapSimplex R K E p} {f : Map (R.pull (overSimplex E a.param))
    (K.pull (overSimplex E (OrderHom.const _ 0)))} (h : f = a.toMap) :
    MapSimplex.mk a.param f.U f.ψ f.frame f.isFramedMap = a := by
  subst h
  rfl

/-- Simplices with the same operator, the same set and the same values on it are equal. -/
theorem MapSimplex.ext_of_mem {a b : MapSimplex R K E p} (h₀ : a.param = b.param) (hU : a.U = b.U)
    (hψ : ∀ x ∈ a.U, a.ψ x = b.ψ x) (hF : ∀ x ∈ a.U, ∀ t, a.frame x t = b.frame x t) : a = b := by
  obtain ⟨θ, U, ψ, F, h⟩ := a
  obtain ⟨θ', U', ψ', F', h'⟩ := b
  obtain rfl : θ = θ' := h₀
  exact congrArg (fun f => MapSimplex.mk θ f.U f.ψ f.frame f.isFramedMap)
    (Map.ext_of_mem (f := ⟨U, ψ, F, h⟩) (g := ⟨U', ψ', F', h'⟩) hU hψ hF)

/-- The identity acts trivially on the left. -/
theorem precomp_id : precomp (Map.id R) = 𝟙 (mapSSet R K E) := by
  ext L a : 5
  exact MapSimplex.ext_toMap (Map.id_comp a.toMap)

/-- The identity acts trivially on the right. -/
theorem postcomp_id : postcomp (Map.id K) = 𝟙 (mapSSet R K E) := by
  ext L a : 5
  exact MapSimplex.ext_toMap (Map.comp_id a.toMap)

/-- Composites act on the left by composites. -/
theorem precomp_comp {R'' : Region (simplex l)} (A : Map R' R) (B : Map R'' R') :
    precomp (B.comp A) = (precomp A ≫ precomp B : mapSSet R K E ⟶ _) := by
  ext L a : 5
  have h := isSmooth_overSimplex E (MapSimplex.param a)
  exact MapSimplex.ext_toMap (a := (MapSimplex.compLeft a (A.pull _ h)).compLeft (B.pull _ h))
    (Map.comp_assoc (B.pull _ h) (A.pull _ h) (MapSimplex.toMap a))

/-- Composites act on the right by composites. -/
theorem postcomp_comp {K'' : Region (simplex 0)} (A : Map K K') (B : Map K' K'') :
    postcomp (A.comp B) = (postcomp A ≫ postcomp B : mapSSet R K E ⟶ _) := by
  ext L a : 5
  have h := isSmooth_overSimplex E (OrderHom.const (Fin (L.unop.len + 1)) (0 : Fin 1))
  exact MapSimplex.ext_toMap (a := (MapSimplex.compRight a (A.pull _ h)).compRight (B.pull _ h))
    (Map.comp_assoc (MapSimplex.toMap a) (A.pull _ h) (B.pull _ h)).symm

/-- Framed maps of the families and of the targets act independently. -/
theorem precomp_postcomp (A : Map R' R) (C : Map K K') :
    (precomp A ≫ postcomp C : mapSSet R K E ⟶ _) = postcomp C ≫ precomp A := by
  ext L a : 5
  have h := isSmooth_overSimplex E (MapSimplex.param a)
  have h' := isSmooth_overSimplex E (OrderHom.const (Fin (L.unop.len + 1)) (0 : Fin 1))
  exact MapSimplex.ext_toMap (a := (MapSimplex.compRight a (C.pull _ h')).compLeft (A.pull _ h))
    (Map.comp_assoc (A.pull _ h) (MapSimplex.toMap a) (C.pull _ h'))

end HigherFusion.Region

end

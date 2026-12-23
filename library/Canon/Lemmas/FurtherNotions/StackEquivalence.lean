import Canon.Lemmas.FurtherNotions.StackDescent
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule

/-!
# Modules on equivalent stacks

The inverse image along an equivalence of stacks is an equivalence between the categories of
modules.

## Main results

* `FurtherNotions.StackEquivalence.isEquivalence_pullbackFunctor`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry StackModule StatementNotions FurtherNotions.StackDescent

namespace FurtherNotions.StackEquivalence

open Scheme.Modules hiding pullback

section Comparison

variable {S T U V : Scheme.{u}}

/-- A comparison map along an equal map. -/
abbrev along {φ χ : S ⟶ T} (h : χ = φ) {N : T.Modules} {N' : S.Modules}
    (l : (Scheme.Modules.pullback φ).obj N ⟶ N') : (Scheme.Modules.pullback χ).obj N ⟶ N' :=
  (pullbackCongr h).hom.app N ≫ l

/-- A comparison map along one and the same map. -/
theorem along_rfl {φ : S ⟶ T} {N : T.Modules} {N' : S.Modules}
    (l : (Scheme.Modules.pullback φ).obj N ⟶ N') : along rfl l = l := by
  simp [along, pullbackCongr]

/-- The composite of two comparison maps, without the identification of equal maps. -/
theorem compositeMap_rfl {φ : S ⟶ T} {ψ : T ⟶ U} {N : U.Modules} {N' : T.Modules}
    {N'' : S.Modules} (l : (Scheme.Modules.pullback ψ).obj N ⟶ N')
    (l' : (Scheme.Modules.pullback φ).obj N' ⟶ N'') :
    compositeMap rfl l l' =
      (pullbackComp φ ψ).inv.app N ≫ (Scheme.Modules.pullback φ).map l ≫ l' :=
  along_rfl _

/-- A composite of comparison maps, before the identification of the inverse images. -/
theorem hom_comp_compositeMap {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ) {N : U.Modules}
    {N' : T.Modules} {N'' : S.Modules} (l : (Scheme.Modules.pullback ψ).obj N ⟶ N')
    (l' : (Scheme.Modules.pullback φ).obj N' ⟶ N'') :
    (pullbackCompCongrIso hχ.symm N).hom ≫ compositeMap hχ l l' =
      (Scheme.Modules.pullback φ).map l ≫ l' := by
  subst hχ
  refine (congrArg₂ (· ≫ ·) (pullbackCompCongrIso_rfl φ ψ N) (compositeMap_rfl l l')).trans ?_
  exact ((pullbackComp φ ψ).app N).hom_inv_id_assoc _

/-- The identification of inverse images along a composite is natural. -/
theorem map_map_comp_hom {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : φ ≫ ψ = χ) {N N' : U.Modules}
    (l : N ⟶ N') :
    (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullback ψ).map l) ≫
        (pullbackCompCongrIso hχ N').hom =
      (pullbackCompCongrIso hχ N).hom ≫ (Scheme.Modules.pullback χ).map l := by
  subst hχ
  rw [pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl]
  exact (pullbackComp φ ψ).hom.naturality l

/-- Composition of comparison maps is associative. -/
theorem compositeMap_assoc {φ : S ⟶ T} {ψ : T ⟶ U} {θ : U ⟶ V} {χ : S ⟶ U} {χ' : T ⟶ V}
    {ρ : S ⟶ V} (hχ : χ = φ ≫ ψ) (hχ' : χ' = ψ ≫ θ) (h : ρ = χ ≫ θ) (h' : ρ = φ ≫ χ')
    {N : V.Modules} {N₁ : U.Modules} {N₂ : T.Modules} {N₃ : S.Modules}
    (l : (Scheme.Modules.pullback θ).obj N ⟶ N₁) (l' : (Scheme.Modules.pullback ψ).obj N₁ ⟶ N₂)
    (l'' : (Scheme.Modules.pullback φ).obj N₂ ⟶ N₃) :
    compositeMap h' (compositeMap hχ' l l') l'' = compositeMap h l (compositeMap hχ l' l'') := by
  rw [← cancel_epi (pullbackCompCongrIso h'.symm N).hom,
    ← cancel_epi ((Scheme.Modules.pullback φ).map (pullbackCompCongrIso hχ'.symm N).hom),
    hom_comp_compositeMap, ← Functor.map_comp_assoc, hom_comp_compositeMap,
    ← Category.assoc ((Scheme.Modules.pullback φ).map (pullbackCompCongrIso hχ'.symm N).hom),
    pullbackCompCongrIso_assoc φ ψ θ hχ.symm hχ'.symm h'.symm h.symm, Category.assoc,
    hom_comp_compositeMap, ← Category.assoc, ← map_map_comp_hom, Category.assoc,
    hom_comp_compositeMap, Functor.map_comp_assoc]

/-- A composite of comparison maps along an equal map. -/
theorem along_compositeMap {φ : S ⟶ T} {ψ : T ⟶ U} {χ χ' : S ⟶ U} (h : χ' = χ) (hχ : χ = φ ≫ ψ)
    {N : U.Modules} {N' : T.Modules} {N'' : S.Modules}
    (l : (Scheme.Modules.pullback ψ).obj N ⟶ N') (l' : (Scheme.Modules.pullback φ).obj N' ⟶ N'') :
    along h (compositeMap hχ l l') = compositeMap (h.trans hχ) l l' := by
  subst h
  exact along_rfl _

/-- The map of inverse images given by a commutative square of schemes and a map of modules. -/
def exchange {φ : S ⟶ T} {ψ : T ⟶ V} {φ' : S ⟶ U} {ψ' : U ⟶ V} (h : φ' ≫ ψ' = φ ≫ ψ)
    {N : V.Modules} {N' : U.Modules} (l : (Scheme.Modules.pullback ψ').obj N ⟶ N') :
    (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback ψ).obj N) ⟶
      (Scheme.Modules.pullback φ').obj N' :=
  (pullbackCompCongrIso h.symm N).hom ≫ compositeMap rfl l (𝟙 _)

/-- The map given by a square, in terms of composition. -/
theorem compositeMap_exchange {φ : S ⟶ T} {ψ : T ⟶ V} {φ' : S ⟶ U} {ψ' : U ⟶ V}
    (h : φ' ≫ ψ' = φ ≫ ψ) {N : V.Modules} {N' : U.Modules}
    (l : (Scheme.Modules.pullback ψ').obj N ⟶ N') :
    compositeMap h (𝟙 _) (exchange h l) = compositeMap rfl l (𝟙 _) := by
  rw [← cancel_epi (pullbackCompCongrIso h.symm N).hom, hom_comp_compositeMap,
    CategoryTheory.Functor.map_id, Category.id_comp, exchange]

/-- Composition after a comparison map along an equal map. -/
theorem compositeMap_along_left {φ : S ⟶ T} {ψ ψ' : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ)
    (h : ψ = ψ') {N : U.Modules} {N' : T.Modules} {N'' : S.Modules}
    (l : (Scheme.Modules.pullback ψ').obj N ⟶ N') (l' : (Scheme.Modules.pullback φ).obj N' ⟶ N'') :
    compositeMap hχ (along h l) l' = compositeMap (hχ.trans (congrArg (φ ≫ ·) h)) l l' := by
  subst h
  exact congrArg (compositeMap hχ · l') (along_rfl l)

/-- Composition before a comparison map along an equal map. -/
theorem compositeMap_along_right {φ φ' : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ)
    (h : φ = φ') {N : U.Modules} {N' : T.Modules} {N'' : S.Modules}
    (l : (Scheme.Modules.pullback ψ).obj N ⟶ N') (l' : (Scheme.Modules.pullback φ').obj N' ⟶ N'') :
    compositeMap hχ l (along h l') = compositeMap (hχ.trans (congrArg (· ≫ ψ) h)) l l' := by
  subst h
  exact congrArg (compositeMap hχ l) (along_rfl l')

/-- Composition with the identity of an inverse image loses nothing. -/
theorem compositeMap_id_injective {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ)
    {N : U.Modules} {N' : S.Modules}
    {l l' : (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback ψ).obj N) ⟶ N'}
    (h : compositeMap hχ (𝟙 _) l = compositeMap hχ (𝟙 _) l') : l = l' := by
  have e := congrArg ((pullbackCompCongrIso hχ.symm N).hom ≫ ·) h
  simpa only [hom_comp_compositeMap, CategoryTheory.Functor.map_id, Category.id_comp] using e

/-- A composite of comparison maps followed by a map of modules. -/
theorem compositeMap_comp {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ) {N : U.Modules}
    {N₁ : T.Modules} {N' : S.Modules} (l : (Scheme.Modules.pullback ψ).obj N ⟶ N₁)
    (m : (Scheme.Modules.pullback φ).obj N₁ ⟶ N') :
    compositeMap hχ l (𝟙 _) ≫ m = compositeMap hχ l m := by
  simp [compositeMap]

/-- A square of comparison maps, in terms of composition. -/
theorem map_comp_eq_exchange_comp {φ : S ⟶ T} {ψ : T ⟶ V} {φ' : S ⟶ U} {ψ' : U ⟶ V}
    (h : φ' ≫ ψ' = φ ≫ ψ) {N : V.Modules} {N₁ : U.Modules} {N₂ : T.Modules} {N₃ : S.Modules}
    {l : (Scheme.Modules.pullback ψ').obj N ⟶ N₁} {m : (Scheme.Modules.pullback φ').obj N₁ ⟶ N₃}
    {l' : (Scheme.Modules.pullback ψ).obj N ⟶ N₂} {m' : (Scheme.Modules.pullback φ).obj N₂ ⟶ N₃}
    (e : compositeMap h l' m' = compositeMap rfl l m) :
    (Scheme.Modules.pullback φ).map l' ≫ m' = exchange h l ≫ m := by
  rw [← hom_comp_compositeMap h, e, exchange, Category.assoc, compositeMap_comp]

end Comparison

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {Z : Type w'} [Category.{v'} Z]
  {π : Z ⥤ Over B} {π' : Y ⥤ Over B}

/-- The composite of the comparison maps of two arrows. -/
theorem compositeMap_map (N : StackModule π') {a b d : Y} {f : a ⟶ b}
    {g : b ⟶ d} {s : a ⟶ d} (hs : f ≫ g = s) {χ : (π'.obj a).left ⟶ (π'.obj d).left}
    (hχ : χ = (π'.map f).left ≫ (π'.map g).left) (h : χ = (π'.map s).left) :
    compositeMap hχ (N.map g) (N.map f) = along h (N.map s) := by
  subst hs
  exact (along_compositeMap h (h.symm.trans hχ) _ _).symm.trans
    (congrArg (along h) (N.map_comp_eq f g).symm)

section Transport

variable (G : Z ⥤ Y) (c : π ⟶ G ⋙ π') (N : StackModule π')

/-- The squares of schemes given by a map of stacks that commutes with the structure maps up to
`c`. -/
theorem left_comp_left {a b : Z} (f : a ⟶ b) :
    (c.app a).left ≫ (π'.map (G.map f)).left = (π.map f).left ≫ (c.app b).left :=
  congrArg CommaMorphism.left (c.naturality f).symm

/-- The module at a point of the inverse image along a map of stacks `G` that commutes with the
structure maps up to `c`. -/
abbrev transportObj (z : Z) : (π.obj z).left.Modules :=
  (Scheme.Modules.pullback (c.app z).left).obj (N.obj (G.obj z))

/-- The comparison maps of the inverse image. -/
def transportMap {a b : Z} (f : a ⟶ b) :
    (Scheme.Modules.pullback (π.map f).left).obj (transportObj G c N b) ⟶ transportObj G c N a :=
  exchange (left_comp_left G c f) (N.map (G.map f))

/-- The comparison maps of the inverse image, in terms of composition. -/
theorem compositeMap_transportMap {a b : Z} (f : a ⟶ b) :
    compositeMap (left_comp_left G c f) (𝟙 _) (transportMap G c N f) =
      compositeMap rfl (N.map (G.map f)) (𝟙 _) :=
  compositeMap_exchange _ _

/-- The comparison maps of the inverse image are isomorphisms. -/
theorem isIso_transportMap {a b : Z} (f : a ⟶ b) : IsIso (transportMap G c N f) := by
  unfold transportMap exchange compositeMap
  infer_instance

/-- The comparison maps of the inverse image respect composition. -/
theorem transportMap_comp {a b d : Z} (f : a ⟶ b) (g : b ⟶ d) :
    transportMap G c N (f ≫ g) = compositeMap
      (show (π.map (f ≫ g)).left = (π.map f).left ≫ (π.map g).left by simp)
      (transportMap G c N g) (transportMap G c N f) := by
  have h : (c.app a).left ≫ (π'.map (G.map (f ≫ g))).left =
      ((c.app a).left ≫ (π'.map (G.map f)).left) ≫ (π'.map (G.map g)).left := by
    simp
  have h' : (c.app a).left ≫ (π'.map (G.map (f ≫ g))).left =
      (π.map f).left ≫ (c.app b).left ≫ (π'.map (G.map g)).left := by
    rw [h, left_comp_left, Category.assoc]
  have e : (π'.map (G.map (f ≫ g))).left = (π'.map (G.map f)).left ≫ (π'.map (G.map g)).left := by
    simp
  refine compositeMap_id_injective (left_comp_left G c (f ≫ g)) ?_
  refine (compositeMap_transportMap G c N (f ≫ g)).trans (Eq.trans ?_
    (compositeMap_assoc _ (left_comp_left G c g) _ h' _ _ _))
  refine Eq.trans ?_ (congrArg (compositeMap h' · _) (compositeMap_transportMap G c N g).symm)
  refine Eq.trans ?_ (compositeMap_assoc (left_comp_left G c f) rfl h h' _ _ _).symm
  refine Eq.trans ?_ (congrArg (compositeMap h _) (compositeMap_transportMap G c N f).symm)
  refine Eq.trans ?_ (compositeMap_assoc rfl e h rfl _ _ _)
  exact congrArg (compositeMap rfl · _)
    ((compositeMap_map N (G.map_comp f g).symm e rfl).trans (along_rfl _)).symm

/-- The inverse image of a module along a map of stacks `G` that commutes with the structure maps up
to `c`. -/
def transport : StackModule π where
  obj := transportObj G c N
  map := transportMap G c N
  isIso_map := isIso_transportMap G c N
  map_comp f g := FurtherNotions.PullbackCoherence.map_comp_of_eq _ (transportMap_comp G c N f g)

end Transport

section Unit

variable {F : Y ⥤ Z} {G : Z ⥤ Y} (η : 𝟭 Y ⟶ F ⋙ G) {c : π ⟶ G ⋙ F ⋙ π}
  (hc : ∀ y, (c.app (F.obj y)).left = ((F ⋙ π).map (η.app y)).left) (N : StackModule (F ⋙ π))

/-- The comparison of a module with its inverse image there and back, at a point. -/
abbrev unitMap (y : Y) : transportObj G c N (F.obj y) ⟶ N.obj y :=
  along (hc y) (N.map (η.app y))

/-- The comparison with the inverse image there and back is a map of modules on the stack. -/
theorem naturality {a b : Y} (f : a ⟶ b) :
    (Scheme.Modules.pullback ((F ⋙ π).map f).left).map (unitMap η hc N b) ≫ N.map f =
      transportMap G c N (F.map f) ≫ unitMap η hc N a := by
  have e : f ≫ η.app b = η.app a ≫ G.map (F.map f) := η.naturality f
  have h : (c.app (F.obj a)).left ≫ ((F ⋙ π).map (G.map (F.map f))).left =
      ((F ⋙ π).map (f ≫ η.app b)).left := by
    rw [e, hc, (F ⋙ π).map_comp]
    rfl
  refine map_comp_eq_exchange_comp (left_comp_left G c (F.map f)) ?_
  refine (compositeMap_along_left _ (hc b) _ _).trans (Eq.trans ?_
    (compositeMap_along_right rfl (hc a) _ _).symm)
  exact (compositeMap_map N rfl _ h).trans (compositeMap_map N e.symm _ h).symm

/-- The comparison with the inverse image there and back is an isomorphism. -/
theorem isIso_unitMap (y : Y) : IsIso (unitMap η hc N y) := by
  unfold unitMap
  infer_instance

/-- A module is its inverse image there and back. -/
def transportPullbackIso : (transport G c N).pullback F ≅ N :=
  StackModule.isoMk (fun y => @asIso _ _ _ _ (unitMap η hc N y) (isIso_unitMap η hc N y))
    (naturality η hc N)

end Unit

section Equivalence

variable (e : Y ≌ Z)

/-- The arrow from a point to its image there and back. -/
abbrev backArrow (z : Z) : z ⟶ e.functor.obj (e.inverse.obj z) :=
  e.counitInv.app z

/-- A map between the inverse images of two modules along an equivalence of stacks comes from a map
of the modules. -/
def pullbackPreimage {L L' : StackModule π} (α : L.pullback e.functor ⟶ L'.pullback e.functor) :
    L ⟶ L' where
  app z := restrict L L' (backArrow e z) (α.app (e.inverse.obj z))
  naturality {a _} f := (map_comp_restrict f _).trans (congrArg (L.map f ≫ ·)
    ((restrict_restrict rfl _).trans
      ((restrict_restrict (e.counitInv.naturality f).symm _).symm.trans
        (congrArg (restrict L L' (backArrow e a)) (restrict_app α (e.inverse.map f))))))

variable (π) in
/-- The inverse image along an equivalence of stacks is an equivalence between the categories of
modules. -/
theorem isEquivalence_pullbackFunctor :
    (pullbackFunctor (π := π) e.functor).IsEquivalence where
  faithful := ⟨fun {L L' α β} h => StackModule.hom_ext fun z =>
    (restrict_app α (backArrow e z)).symm.trans ((congrArg (restrict L L' (backArrow e z))
      congr(Hom.app $h (e.inverse.obj z))).trans (restrict_app β (backArrow e z)))⟩
  full := ⟨fun {L L'} α => ⟨pullbackPreimage e α, StackModule.hom_ext fun y =>
    (congrArg (restrict L L' · (α.app _)) (e.counitInv_app_functor y)).trans
      (restrict_app α (e.unit.app y))⟩⟩
  essSurj := ⟨fun N => ⟨transport (π := π) (π' := e.functor ⋙ π) e.inverse
    (Functor.whiskerRight e.counitInv π) N,
    ⟨transportPullbackIso e.unit
      (fun y => congrArg (fun f => (π.map f).left) (e.counitInv_app_functor y)) N⟩⟩⟩

end Equivalence

end FurtherNotions.StackEquivalence

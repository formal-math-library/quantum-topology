import Canon.HigherCat.AlgGamma
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.DeltaPowerNatural
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LastVertex
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.InfinityCat.TruthValuesPullback
import Mathlib.Order.ULift

/-!
# The powers of the truth values as a symmetric monoidal infinity-category

The nerve of the category of finite families of propositions, with its map to the nerve of
pointed finite sets, is the symmetric monoidal infinity-category of truth values, with
disjunction as tensor product.  Its total space is not discrete: an edge is coCartesian only
when its target is the family of the disjunctions of its source.  With no tensor products used
to form algebras (`n = 0`), the `m`-th power of the truth values is the nerve of a partial
order: a section over the pointed finite sets under `⟨m⟩` that sends every edge to a
coCartesian edge is the coCartesian section of its family at the identity of `⟨m⟩`, whose
member at `⟨m⟩ ⟶ ⟨k⟩` is the pushforward of that family.  So the objects of the `m`-th power
are the families of `m` truth values, and the map between the powers induced by a map `f` of
`Γ` takes the disjunctions over the fibres of `f`.

The statements are proved for a pullback `p'` of the truth values along the nerve of an
endofunctor `Φ` of the pointed finite sets, and then used for the truth values themselves.

## Main results

* `InfinityCat.PropFam.deltaPowerIso`: the `m`-th power is the nerve of the category of
  families at the identity of `⟨m⟩`.
* `InfinityCat.PropFam.exists_partialOrder_iso_deltaPower_proj`: every power of the truth
  values is the nerve of a partial order.
* `InfinityCat.PropFam.exists_vertexEquiv_deltaPower_proj`: the vertices of the `m`-th power
  are the families of `m` truth values, and the maps between the powers are the disjunctions
  over the fibres.
* `InfinityCat.PropFam.hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric`: the monoidal
  infinity-categories underlying the truth values have good relative tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Maps

variable {A T Z : SSet.{u}}

/-- The vertex of the simplicial set of maps from `A` to `T` that a map `g` to it takes at a
vertex `z` stands for the restriction of the map of two variables of `g` to the copy of `A`
over `z`. -/
theorem homVertexEquiv_symm_app_eq_lift_comp_uncurry (g : Z ⟶ (ihom A).obj T) (z : Z _⦋0⦌) :
    (homVertexEquiv A T).symm (g.app _ z) =
      lift (𝟙 A) (SSet.const z) ≫ MonoidalClosed.uncurry g := by
  rw [Equiv.symm_apply_eq]
  have h0 : ∀ F : A ⟶ T, homVertexEquiv A T F =
      yonedaEquiv (MonoidalClosed.curry (fst A Δ[0] ≫ F)) := fun F => by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have h1 : fst A Δ[0] ≫ lift (𝟙 A) (SSet.const z) = A ◁ yonedaEquiv.symm z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, comp_const, whiskerLeft_snd]
      have : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) = yonedaEquiv.symm z := by
        rw [Equiv.eq_symm_apply, yonedaEquiv_const]
      rw [← this, comp_const]
  rw [h0, ← Category.assoc, h1, MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry,
    yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The restrictions of a map of two variables to the copy of `Z` over a vertex `a` and to
the copy of `A` over a vertex `z` take the same value, at `z` and at `a`. -/
theorem lift_const_id_comp_app_eq (P : A ⊗ Z ⟶ T) (a : A _⦋0⦌) (z : Z _⦋0⦌) :
    (lift (SSet.const a) (𝟙 Z) ≫ P).app _ z =
      (lift (𝟙 A) (SSet.const z) ≫ P).app _ a := by
  change P.app _ ((lift (SSet.const a) (𝟙 Z)).app _ z) =
    P.app _ ((lift (𝟙 A) (SSet.const z)).app _ a)
  exact congrArg (P.app _) (Prod.ext (const_app_vertex a z) (const_app_vertex z a).symm)

/-- The value of a map of two variables at a pair of vertices `(a, z)` is the value at `a` of
its restriction to the copy of `A` over `z`. -/
theorem app_mk_eq_lift_id_const_comp_app (P : A ⊗ Z ⟶ T) (a : A _⦋0⦌) (z : Z _⦋0⦌) :
    P.app (op ⦋0⦌) ((a, z) : (A ⊗ Z) _⦋0⦌) =
      (lift (𝟙 A) (SSet.const z) ≫ P).app _ a :=
  congrArg (P.app _) (Prod.ext rfl (const_app_vertex z a).symm)

end Maps

variable (m : HigherCat.SegalGamma)

/-- The base functor of the `m`-th power with no tensor products used: it sends a map
`⟨m⟩ ⟶ ⟨k⟩` to the smash product of `⟨k⟩` with the pointed set of cells of the object of
`Δ⁰`, which has one cell. -/
def gammaBaseFunctor : Under (FinPtd.ofGamma.{u}.obj m) ⥤ FinPtd.{u} :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj DeltaN.zeroPt.{u}) ⋙
    (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} 0) ⋙ FinPtd.smash

/-- The map of nerves of the base functor of the power, from the nerve of the pointed finite
sets under `⟨m⟩` to the nerve of pointed finite sets. -/
def gammaBaseMap : gammaUnder.{u}.obj (op m) ⟶ NFin.{u} := nerveMap (gammaBaseFunctor m)

/-- With no tensor products used, the base map of the powers does not depend on the second
variable: it is the map of nerves of the base functor of the power. -/
theorem whiskerLeft_comp_gammaBase_zero {Z : SSet.{u}} (s : Z ⟶ NDelta.{u} 0) :
    (gammaUnder.{u}.obj (op m) ◁ s) ≫ gammaBase.{u} 0 m =
      fst (gammaUnder.{u}.obj (op m)) Z ≫ gammaBaseMap m := by
  have h : gammaUnder.{u}.obj (op m) ◁ s = fst (gammaUnder.{u}.obj (op m)) Z ≫
      lift (𝟙 _) (SSet.const (NDelta.pt.{u} (fun k : Fin 0 => k.elim0))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact NDelta.hom_zero_ext _ _ _
  have h'' : lift (𝟙 (nerve (Under (FinPtd.ofGamma.{u}.obj m))))
      (SSet.const (nerveEquiv.symm DeltaN.zeroPt.{u})) ≫
      nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (DeltaN.{u} 0)ᵒᵖ =
      nerveMap (Functor.prod' (𝟭 _) ((Functor.const _).obj DeltaN.zeroPt.{u})) := by
    ext d σ
    rfl
  have h' : lift (𝟙 (gammaUnder.{u}.obj (op m)))
      (SSet.const (NDelta.pt.{u} (fun k : Fin 0 => k.elim0))) ≫
      gammaBase.{u} 0 m = gammaBaseMap m :=
    (congrArg (· ≫ nerveMap ((Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} 0) ⋙
      FinPtd.smash)) h'').trans (nerveMap_comp' _ _).symm
  exact (congrArg (· ≫ gammaBase.{u} 0 m) h).trans ((Category.assoc _ _ _).trans
    (congrArg (fst (gammaUnder.{u}.obj (op m)) Z ≫ ·) h'))

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- With no tensor products used, a map `g` to the simplicial set of maps from the nerve of the
pointed finite sets under `⟨m⟩` to `V` lands in the `m`-th power as soon as its map of two
variables lies over the base functor of the power and its vertices send every edge to a
coCartesian edge. -/
theorem range_lift_le_deltaPower_zero {Z : SSet.{u}}
    (g : Z ⟶ (ihom (gammaUnder.{u}.obj (op m))).obj V) (s : Z ⟶ NDelta.{u} 0)
    (h₁ : MonoidalClosed.uncurry g ≫ q =
      fst (gammaUnder.{u}.obj (op m)) Z ≫ gammaBaseMap m)
    (h₂ : ∀ (z : Z _⦋0⦌) (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const z) ≫ MonoidalClosed.uncurry g).app _ e)) :
    Subcomplex.range (lift g s) ≤ deltaPower q 0 m := by
  have e1 : g ≫ (ihom (gammaUnder.{u}.obj (op m))).map q =
      s ≫ MonoidalClosed.curry (gammaBase.{u} 0 m) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, h₁, whiskerLeft_comp_gammaBase_zero]
  rintro Δ _ ⟨z, rfl⟩
  refine ⟨?_, ?_⟩
  · exact congrArg (fun φ : Z ⟶ _ => φ.app Δ z) e1
  · have hg : Subcomplex.range g ≤ fullSubcomplex ((ihom (gammaUnder.{u}.obj (op m))).obj V)
        {x | ∀ e : (gammaUnder.{u}.obj (op m)) _⦋1⦌,
          IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)} :=
      range_le_fullSubcomplex g fun y e => by
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
        exact h₂ y e
    exact hg Δ ⟨z, rfl⟩

/-- The map of two variables of the first component of a map to the power lies over the base
functor of the power. -/
theorem uncurry_comp_deltaPower_zero {Z : SSet.{u}} (k : Z ⟶ (deltaPower q 0 m : SSet.{u})) :
    MonoidalClosed.uncurry (k ≫ (deltaPower q 0 m).ι ≫ fst _ _) ≫ q =
      fst (gammaUnder.{u}.obj (op m)) Z ≫ gammaBaseMap m := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    deltaPower_ι_fst_comp, ← Category.assoc, ← Category.assoc,
    MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, whiskerLeft_comp_gammaBase_zero]

/-- The vertices of a map to the power are sections that send every edge to a coCartesian
edge. -/
theorem isCoCartesianEdge_deltaPower_zero {Z : SSet.{u}} (k : Z ⟶ (deltaPower q 0 m : SSet.{u}))
    (z : Z _⦋0⦌) (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌) :
    IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const z) ≫
      MonoidalClosed.uncurry (k ≫ (deltaPower q 0 m).ι ≫ fst _ _)).app _ e) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (k.app _ z).2.2 e

/-- With no tensor products used, a map to the power is determined by its first component,
the family of objects. -/
theorem deltaPower_zero_hom_ext {Z : SSet.{u}} {k k' : Z ⟶ (deltaPower q 0 m : SSet.{u})}
    (h : k ≫ (deltaPower q 0 m).ι ≫ fst _ _ = k' ≫ (deltaPower q 0 m).ι ≫ fst _ _) :
    k = k' := by
  rw [← cancel_mono (deltaPower q 0 m).ι]
  apply CartesianMonoidalCategory.hom_ext
  · simpa using h
  · exact NDelta.hom_zero_ext _ _ _


namespace PropFam

/-- Pushforward along the identity of a pointed finite set is the identity. -/
theorem push_id (a : FinPtd.{u}) (p : Fin a.card → Prop) : push (𝟙 a) p = p := by
  funext b
  exact propext
    ⟨fun ⟨a', h, ha⟩ => Option.some_injective _ h ▸ ha, fun hb => ⟨b, rfl, hb⟩⟩

/-- Pushforward along a composite of maps of pointed finite sets is the composite of the
pushforwards. -/
theorem push_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c) (p : Fin a.card → Prop) :
    push (f ≫ g) p = push g (push f p) := by
  funext z
  refine propext ⟨fun ⟨x, h, hx⟩ => ?_, fun ⟨y, hy, x, hx, hp⟩ => ⟨x, ?_, hp⟩⟩
  · obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨y, hz, x, hy, hx⟩
  · show (f x).bind g = some z
    rw [hx]
    exact hy

variable (m : HigherCat.SegalGamma)

/-- The identity of `⟨m⟩`, the initial object of the pointed finite sets under `⟨m⟩`. -/
def underInit : Under (FinPtd.ofGamma.{u}.obj m) := Under.mk (𝟙 _)

/-- The morphism from the identity of `⟨m⟩` to an object of the pointed finite sets under
`⟨m⟩`. -/
def underInitHom (a : Under (FinPtd.ofGamma.{u}.obj m)) : underInit m ⟶ a :=
  Under.homMk a.hom (Category.id_comp _)

/-- The morphisms from the identity of `⟨m⟩` are compatible with every morphism: the identity
of `⟨m⟩` is an initial object of the pointed finite sets under `⟨m⟩`. -/
theorem underInitHom_comp {a a' : Under (FinPtd.ofGamma.{u}.obj m)} (f : a ⟶ a') :
    underInitHom m a ≫ f = underInitHom m a' := by
  apply Under.UnderMorphism.ext
  exact Under.w f

/-- The morphism from the identity of `⟨m⟩` to itself is the identity. -/
theorem underInitHom_underInit : underInitHom m (underInit.{u} m) = 𝟙 _ := rfl

variable (Φ : FinPtd.{u} ⥤ FinPtd.{u})

/-- The number of truth values of an object of the `m`-th power. -/
abbrev gammaCard : ℕ := (Φ.obj ((gammaBaseFunctor m).obj (underInit m))).card

/-- The family at `a` of the coCartesian section with the family `q` at the identity of
`⟨m⟩`. -/
def gammaFam (q : Fin (gammaCard m Φ) → Prop) (a : Under (FinPtd.ofGamma.{u}.obj m)) :
    Fin (Φ.obj ((gammaBaseFunctor m).obj a)).card → Prop :=
  push (Φ.map ((gammaBaseFunctor m).map (underInitHom m a))) q

variable {Φ}

/-- The family at the identity of `⟨m⟩` of the coCartesian section of `q` is `q`. -/
theorem gammaFam_underInit (q : Fin (gammaCard m Φ) → Prop) :
    gammaFam m Φ q (underInit m) = q := by
  unfold gammaFam
  rw [underInitHom_underInit, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact push_id _ q

/-- The families of the coCartesian section of `q` are the pushforwards of one another along
the morphisms of the pointed finite sets under `⟨m⟩`. -/
theorem gammaFam_map (q : Fin (gammaCard m Φ) → Prop)
    {a a' : Under (FinPtd.ofGamma.{u}.obj m)} (f : a ⟶ a') :
    gammaFam m Φ q a' = push (Φ.map ((gammaBaseFunctor m).map f)) (gammaFam m Φ q a) := by
  unfold gammaFam
  rw [← underInitHom_comp m f, Functor.map_comp, Functor.map_comp]
  exact push_comp _ _ q

/-- An implication between two families at the identity of `⟨m⟩` gives implications between
the families of their coCartesian sections, over every morphism. -/
theorem gammaFam_hom {q q' : Fin (gammaCard m Φ) → Prop}
    (hq : ∀ c, q c → q' c) {a a' : Under (FinPtd.ofGamma.{u}.obj m)} (f : a ⟶ a')
    (c : Fin (Φ.obj ((gammaBaseFunctor m).obj a)).card)
    (c' : Fin (Φ.obj ((gammaBaseFunctor m).obj a')).card)
    (h : Φ.map ((gammaBaseFunctor m).map f) c = some c') (hc : gammaFam m Φ q a c) :
    gammaFam m Φ q' a' c' := by
  rw [gammaFam_map m q' f]
  obtain ⟨c₀, h₀, hc₀⟩ := hc
  exact ⟨c, h, c₀, h₀, hq c₀ hc₀⟩

variable {C' : SSet.{u}} {t : C' ⟶ nerve PropFam.{u}} {p' : C' ⟶ NFin.{u}}
  (sq : IsPullback t p' proj.{u} (baseMap Φ))

/-- A section over the base functor of the power that sends every edge to a coCartesian edge
is determined by its family at the identity of `⟨m⟩`: it is the coCartesian section of this
family. -/
theorem exists_eq_pullMap_gammaFam (M : gammaUnder.{u}.obj (op m) ⟶ C')
    (hM : M ≫ p' = gammaBaseMap m)
    (hco : ∀ e : (gammaUnder.{u}.obj (op m)) _⦋1⦌, IsCoCartesianEdge p' (M.app _ e)) :
    ∃ q, M = pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q) (gammaFam_hom m fun _ h => h) := by
  obtain ⟨fam, hfam, rfl⟩ := exists_eq_pullMap sq (gammaBaseFunctor m) M hM
  refine ⟨fam (underInit m), ?_⟩
  have key : fam = gammaFam m Φ (fam (underInit m)) := by
    funext a c'
    have h := hco (ComposableArrows.mk₁ (underInitHom m a))
    have h1 := pullMap_app_mk₁ sq (gammaBaseFunctor m) fam hfam (underInitHom m a)
    have h2 : IsCoCartesianEdge p' (pullEdge sq ((gammaBaseFunctor m).map (underInitHom m a))
        (fam (underInit m)) (fam a) (hfam _)) := h1 ▸ h
    exact propext ((isCoCartesianEdge_pullEdge_iff sq _ _ _ _).1 h2 c')
  congr 1

/-- The families of the coCartesian sections form a family over the product of the pointed
finite sets under `⟨m⟩` with the category of families at the identity of `⟨m⟩`. -/
theorem gammaFam_prod_hom
    {x x' : Under (FinPtd.ofGamma.{u}.obj m) × Fibre.{u} (gammaCard m Φ)} (f : x ⟶ x')
    (c : Fin (Φ.obj ((gammaBaseFunctor m).obj x.1)).card)
    (c' : Fin (Φ.obj ((gammaBaseFunctor m).obj x'.1)).card)
    (h : Φ.map ((gammaBaseFunctor m).map f.1) c = some c') (hc : gammaFam m Φ x.2.mem x.1 c) :
    gammaFam m Φ x'.2.mem x'.1 c' :=
  gammaFam_hom m f.2.down f.1 c c' h hc

/-- The pairing of the maps `⟨m⟩ ⟶ ⟨k⟩` with the families at the identity of `⟨m⟩`: the
family at `⟨m⟩ ⟶ ⟨k⟩` of the coCartesian section of the family. -/
noncomputable def gammaPairing :
    gammaUnder.{u}.obj (op m) ⊗ nerve (Fibre.{u} (gammaCard m Φ)) ⟶ C' :=
  nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (Fibre.{u} (gammaCard m Φ)) ≫
    pullMap sq (CategoryTheory.Prod.fst _ _ ⋙ gammaBaseFunctor m)
      (fun x => gammaFam m Φ x.2.mem x.1) (gammaFam_prod_hom m)

/-- The pairing lies over the base functor of the power. -/
theorem gammaPairing_comp :
    gammaPairing m sq ≫ p' = fst _ _ ≫ gammaBaseMap m := by
  have h1 : pullMap sq (CategoryTheory.Prod.fst _ _ ⋙ gammaBaseFunctor m)
      (fun x => gammaFam m Φ x.2.mem x.1) (gammaFam_prod_hom m) ≫ p' =
      nerveMap (CategoryTheory.Prod.fst (Under (FinPtd.ofGamma.{u}.obj m))
        (Fibre.{u} (gammaCard m Φ)) ⋙
        gammaBaseFunctor m) := pullMap_comp_snd sq _ _ _
  have h2 : nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (Fibre.{u} (gammaCard m Φ)) ≫
      nerveMap (CategoryTheory.Prod.fst (Under (FinPtd.ofGamma.{u}.obj m))
        (Fibre.{u} (gammaCard m Φ)) ⋙
        gammaBaseFunctor m) = fst _ _ ≫ gammaBaseMap m := by
    have h3 : nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (Fibre.{u} (gammaCard m Φ)) ≫
        nerveMap (CategoryTheory.Prod.fst _ _) = fst _ _ := by
      ext d σ
      rfl
    rw [nerveMap_comp', ← Category.assoc, h3]
    rfl
  exact (Category.assoc _ _ _).trans ((congrArg (nerveProd _ _ ≫ ·) h1).trans h2)

/-- The restriction of the pairing to a family is the coCartesian section of the family. -/
theorem lift_const_comp_gammaPairing (q : Fibre.{u} (gammaCard m Φ)) :
    CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (nerveEquiv.symm q) : _ ⟶ nerve (Fibre.{u} (gammaCard m Φ))) ≫
        gammaPairing m sq =
      pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q.mem) (gammaFam_hom m fun _ h => h) := by
  refine pull_hom_ext sq ?_ fun a => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (CartesianMonoidalCategory.lift _ _ ≫ ·)
      (gammaPairing_comp m sq)).trans ((lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans
        (pullMap_comp_snd sq _ _ _).symm)))
  · obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
    have h1 : (CartesianMonoidalCategory.lift (𝟙 (gammaUnder.{u}.obj (op m)))
        (SSet.const (nerveEquiv.symm q) : _ ⟶ nerve (Fibre.{u} (gammaCard m Φ)))).app
        (op ⦋0⦌) (ComposableArrows.mk₀ a) =
        (ComposableArrows.mk₀ a, ComposableArrows.mk₀ q) :=
      Prod.ext rfl (const_app_vertex (K := nerve (Fibre.{u} (gammaCard m Φ)))
        (X := gammaUnder.{u}.obj (op m)) (nerveEquiv.symm q) (nerveEquiv.symm a))
    refine Eq.trans ?_ (pullMap_app_mk₀ sq _ _ _ a).symm
    refine (congrArg (fun x => (pullMap sq _ _ _).app _ ((nerveProd _ _).app _ x)) h1).trans ?_
    have h2 : (nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (Fibre.{u} (gammaCard m Φ))).app
        (op ⦋0⦌) ((ComposableArrows.mk₀ a, ComposableArrows.mk₀ q) :
          (nerve (Under (FinPtd.ofGamma.{u}.obj m)) ⊗ nerve (Fibre.{u} (gammaCard m Φ))) _⦋0⦌) =
        ComposableArrows.mk₀ (a, q) :=
      ComposableArrows.ext₀ rfl
    refine (congrArg ((pullMap sq _ _ _).app _) h2).trans ?_
    exact pullMap_app_mk₀ sq _ _ _ (a, q)

/-- The section with a given family at the identity of `⟨m⟩` sends every edge to a
coCartesian edge. -/
theorem isCoCartesianEdge_pullMap_gammaFam
    (q : Fin (gammaCard m Φ) → Prop) (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌) :
    IsCoCartesianEdge p' ((pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q)
      (gammaFam_hom m fun _ h => h)).app _ e) := by
  obtain ⟨a, a', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := (isCoCartesianEdge_pullEdge_iff sq ((gammaBaseFunctor m).map f) (gammaFam m Φ q a)
    (gammaFam m Φ q a') (gammaFam_hom m (fun _ h => h) f)).2 fun c' => by
      rw [gammaFam_map m q f]
      rfl
  exact (pullMap_app_mk₁ sq (gammaBaseFunctor m) (gammaFam m Φ q)
    (gammaFam_hom m fun _ h => h) f) ▸ h

/-- The map from the nerve of the category of families at the identity of `⟨m⟩` to the `m`-th
power of the truth values: a family goes to its coCartesian section. -/
noncomputable def toDeltaPower :
    nerve (Fibre.{u} (gammaCard m Φ)) ⟶ (deltaPower p' 0 m : SSet.{u}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (MonoidalClosed.curry (gammaPairing m sq))
      (SSet.const (NDelta.pt.{u} fun k : Fin 0 => k.elim0)))
    (range_lift_le_deltaPower_zero m p' _ _
      (by rw [MonoidalClosed.uncurry_curry]; exact gammaPairing_comp m sq)
      (fun z e => by
        obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective z
        rw [MonoidalClosed.uncurry_curry, lift_const_comp_gammaPairing]
        exact isCoCartesianEdge_pullMap_gammaFam m sq q.mem e))

/-- The first component of the map to the power is the pairing, in curried form. -/
theorem toDeltaPower_ι_fst :
    toDeltaPower m sq ≫ (deltaPower p' 0 m).ι ≫ fst _ _ =
      MonoidalClosed.curry (gammaPairing m sq) := by
  rw [toDeltaPower, Subcomplex.lift_ι_assoc, lift_fst]

end PropFam


namespace PropFam

variable (m : HigherCat.SegalGamma) {Φ : FinPtd.{u} ⥤ FinPtd.{u}}
  {C' : SSet.{u}} {t : C' ⟶ nerve PropFam.{u}} {p' : C' ⟶ NFin.{u}}
  (sq : IsPullback t p' proj.{u} (baseMap Φ))

/-- The vertex of the identity of `⟨m⟩` in the nerve of the pointed finite sets under
`⟨m⟩`. -/
def underInitVertex : (gammaUnder.{u}.obj (op m)) _⦋0⦌ := nerveEquiv.symm (underInit.{u} m)

/-- Evaluation at the identity of `⟨m⟩`, from the `m`-th power to the total space. -/
noncomputable def deltaPowerEval : (deltaPower p' 0 m : SSet.{u}) ⟶ C' :=
  (deltaPower p' 0 m).ι ≫ fst _ _ ≫ evAt (SSet.const (underInitVertex.{u} m)) C'

variable (p') in
/-- Evaluation at the identity of `⟨m⟩` is the restriction to this vertex of the map of two
variables of the inclusion of the power. -/
theorem deltaPowerEval_eq : deltaPowerEval m (p' := p') =
    CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{u} m)) (𝟙 _) ≫
      MonoidalClosed.uncurry ((deltaPower p' 0 m).ι ≫ fst _ _) := by
  rw [HigherCat.lift_const_comp_uncurry]
  rfl

variable (p') in
/-- Evaluation at the identity of `⟨m⟩` lies over the image of the identity under the base
functor of the power. -/
theorem deltaPowerEval_comp : deltaPowerEval m (p' := p') ≫ p' =
    SSet.const (nerveVertex ((gammaBaseFunctor m).obj (underInit.{u} m))) := by
  have h := uncurry_comp_deltaPower_zero m p' (𝟙 _)
  rw [Category.id_comp] at h
  rw [deltaPowerEval_eq, Category.assoc, h, lift_fst_assoc, const_comp]
  exact congrArg SSet.const (nerveMap_app_mk₀ (gammaBaseFunctor m) (underInit m))

/-- The map from the `m`-th power of the truth values to the nerve of the category of
families at the identity of `⟨m⟩`: a section goes to its family at the identity of `⟨m⟩`. -/
noncomputable def ofDeltaPower :
    (deltaPower p' 0 m : SSet.{u}) ⟶ nerve (Fibre.{u} (gammaCard m Φ)) :=
  Subcomplex.lift (deltaPowerEval m) (range_le_fibre p' _ _ (deltaPowerEval_comp m p')) ≫
    (pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).inv

/-- The value at the identity of `⟨m⟩` of the section of a family is the restriction of the
pairing to this vertex. -/
theorem toDeltaPower_comp_deltaPowerEval : toDeltaPower m sq ≫ deltaPowerEval m =
    CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{u} m)) (𝟙 _) ≫
      gammaPairing m sq := by
  rw [deltaPowerEval, ← Category.assoc, ← Category.assoc, Category.assoc (toDeltaPower m sq),
    toDeltaPower_ι_fst,
    ← HigherCat.lift_const_comp_uncurry, MonoidalClosed.uncurry_curry]

/-- The value at the identity of `⟨m⟩` of the section of a family is the family. -/
theorem deltaPowerEval_app_toDeltaPower (q : Fibre.{u} (gammaCard m Φ)) :
    (deltaPowerEval m).app (op ⦋0⦌) ((toDeltaPower m sq).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      pullVertex sq ((gammaBaseFunctor m).obj (underInit m)) q.mem := by
  have h1 : (deltaPowerEval m).app (op ⦋0⦌)
      ((toDeltaPower m sq).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      (CartesianMonoidalCategory.lift (SSet.const (underInitVertex.{u} m)) (𝟙 _) ≫
        gammaPairing m sq).app (op ⦋0⦌) (nerveEquiv.symm q) :=
    congrArg
      (fun φ : nerve (Fibre.{u} (gammaCard m Φ)) ⟶ C' =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm q))
      (toDeltaPower_comp_deltaPowerEval m sq)
  exact h1.trans ((lift_const_id_comp_app_eq (gammaPairing m sq) (underInitVertex m)
    (nerveEquiv.symm q)).trans ((congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ C' =>
      φ.app (op ⦋0⦌) (underInitVertex m)) (lift_const_comp_gammaPairing m sq q)).trans
        ((pullMap_app_mk₀ sq _ _ _ (underInit m)).trans
          (congrArg (pullVertex sq _) (gammaFam_underInit m q.mem)))))

/-- The family at the identity of `⟨m⟩` of the coCartesian section of a family is the
family. -/
theorem toDeltaPower_comp_ofDeltaPower : toDeltaPower m sq ≫ ofDeltaPower m sq = 𝟙 _ := by
  have : Quiver.IsThin (Fibre.{u} (gammaCard m Φ)) := fun _ _ => inferInstance
  refine nerve_hom_ext_of_isThin fun x => ?_
  obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective x
  have h1 : (Subcomplex.lift (deltaPowerEval m)
      (range_le_fibre p' _ _ (deltaPowerEval_comp m p'))).app (op ⦋0⦌)
      ((toDeltaPower m sq).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      (pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).hom.app (op ⦋0⦌)
        (ComposableArrows.mk₀ q) :=
    (Subtype.ext (deltaPowerEval_app_toDeltaPower m sq q)).trans
      (pullFibreIso_hom_app sq _ q.mem).symm
  exact (congrArg ((pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).inv.app (op ⦋0⦌))
    h1).trans
    (congrArg (fun φ : nerve (Fibre.{u} (gammaCard m Φ)) ⟶ _ =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ q))
      (pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).hom_inv_id)

/-- The section of a vertex of the power is the section of a family. -/
theorem exists_gammaFam_of_vertex (x : (deltaPower p' 0 m : SSet.{u}) _⦋0⦌) :
    ∃ q, CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
        MonoidalClosed.uncurry ((deltaPower p' 0 m).ι ≫ fst _ _) =
      pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q) (gammaFam_hom m fun _ h => h) := by
  refine exists_eq_pullMap_gammaFam m sq _ ?_ (fun e => ?_)
  · have h := uncurry_comp_deltaPower_zero m p' (𝟙 _)
    rw [Category.id_comp] at h
    rw [Category.assoc, h, lift_fst_assoc, Category.id_comp]
  · have h := isCoCartesianEdge_deltaPower_zero m p' (𝟙 _) x e
    rwa [Category.id_comp] at h

/-- A vertex of the power whose value at the identity of `⟨m⟩` is the object of a family has
that family. -/
theorem ofDeltaPower_app_of_deltaPowerEval (x : (deltaPower p' 0 m : SSet.{u}) _⦋0⦌)
    (q : Fin (gammaCard m Φ) → Prop)
    (h0 : (deltaPowerEval m).app (op ⦋0⦌) x =
      pullVertex sq ((gammaBaseFunctor m).obj (underInit m)) q) :
    (ofDeltaPower m sq).app (op ⦋0⦌) x = ComposableArrows.mk₀ ⟨q⟩ := by
  have h1 : (Subcomplex.lift (deltaPowerEval m)
      (range_le_fibre p' _ _ (deltaPowerEval_comp m p'))).app (op ⦋0⦌) x =
      (pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).hom.app (op ⦋0⦌)
        (ComposableArrows.mk₀ ⟨q⟩) :=
    (Subtype.ext h0).trans (pullFibreIso_hom_app sq _ q).symm
  exact (congrArg ((pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).inv.app (op ⦋0⦌))
    h1).trans
    (congrArg (fun φ : nerve (Fibre.{u} (gammaCard m Φ)) ⟶ _ =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q⟩))
      (pullFibreIso sq ((gammaBaseFunctor m).obj (underInit m))).hom_inv_id)

/-- The value at the identity of `⟨m⟩` of a vertex of the power is the value of its
section. -/
theorem deltaPowerEval_app (x : (deltaPower p' 0 m : SSet.{u}) _⦋0⦌) :
    (deltaPowerEval m).app (op ⦋0⦌) x = (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
      MonoidalClosed.uncurry ((deltaPower p' 0 m).ι ≫ fst _ _)).app (op ⦋0⦌)
        (underInitVertex m) :=
  (congrArg (fun φ : (deltaPower p' 0 m : SSet.{u}) ⟶ C' => φ.app (op ⦋0⦌) x)
    (deltaPowerEval_eq m p')).trans (lift_const_id_comp_app_eq _ (underInitVertex m) x)

/-- The family of a vertex of the power is the family of its section at the identity of
`⟨m⟩`. -/
theorem ofDeltaPower_app_vertex (x : (deltaPower p' 0 m : SSet.{u}) _⦋0⦌)
    (q : Fin (gammaCard m Φ) → Prop)
    (hq : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
        MonoidalClosed.uncurry ((deltaPower p' 0 m).ι ≫ fst _ _) =
      pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q) (gammaFam_hom m fun _ h => h)) :
    (ofDeltaPower m sq).app (op ⦋0⦌) x = ComposableArrows.mk₀ ⟨q⟩ :=
  ofDeltaPower_app_of_deltaPowerEval m sq x q ((deltaPowerEval_app m x).trans
    ((congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ C' => φ.app (op ⦋0⦌) (underInitVertex m))
      hq).trans
      ((pullMap_app_mk₀ sq _ _ _ (underInit m)).trans
        (congrArg (pullVertex sq _) (gammaFam_underInit m q)))))

/-- A vertex of the power is the coCartesian section of its family at the identity of `⟨m⟩`,
and likewise for all simplices. -/
theorem ofDeltaPower_comp_toDeltaPower : ofDeltaPower m sq ≫ toDeltaPower m sq = 𝟙 _ := by
  apply deltaPower_zero_hom_ext m p'
  rw [Category.assoc, toDeltaPower_ι_fst, Category.id_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hV := uncurry_comp_deltaPower_zero m p' (𝟙 _)
  rw [Category.id_comp] at hV
  refine pull_hom_ext sq ?_ (fun w => ?_)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (gammaUnder.{u}.obj (op m) ◁ ofDeltaPower m sq ≫ ·)
        (gammaPairing_comp m sq)).trans ((whiskerLeft_fst_assoc _ _ _).trans hV.symm))
  · obtain ⟨a, x⟩ := w
    obtain ⟨q, hq⟩ := exists_gammaFam_of_vertex m sq x
    have hx := ofDeltaPower_app_vertex m sq x q hq
    have hL : ((gammaUnder.{u}.obj (op m) ◁ ofDeltaPower m sq) ≫ gammaPairing m sq).app
        (op ⦋0⦌) (a, x) =
        (pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q) (gammaFam_hom m fun _ h => h)).app
          _ a :=
      (congrArg (fun z => (gammaPairing m sq).app (op ⦋0⦌)
        ((a, z) : (gammaUnder.{u}.obj (op m) ⊗ nerve (Fibre.{u} (gammaCard m Φ))) _⦋0⦌))
        hx).trans
        ((app_mk_eq_lift_id_const_comp_app (gammaPairing m sq) a
          (ComposableArrows.mk₀ ⟨q⟩)).trans
          (congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ C' => φ.app (op ⦋0⦌) a)
            (lift_const_comp_gammaPairing m sq ⟨q⟩)))
    exact hL.trans ((app_mk_eq_lift_id_const_comp_app _ a x).trans
      (congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ C' => φ.app (op ⦋0⦌) a) hq)).symm

/-- The `m`-th power of the truth values, with no tensor products used, is the nerve of the
category of families of truth values at the identity of `⟨m⟩`: a section that sends every
edge to a coCartesian edge is determined by its family at the identity of `⟨m⟩`. -/
noncomputable def deltaPowerIso :
    nerve (Fibre.{u} (gammaCard m Φ)) ≅ (deltaPower p' 0 m : SSet.{u}) where
  hom := toDeltaPower m sq
  inv := ofDeltaPower m sq
  hom_inv_id := toDeltaPower_comp_ofDeltaPower m sq
  inv_hom_id := ofDeltaPower_comp_toDeltaPower m sq

end PropFam


namespace PropFam

section Maps

variable {m m' : HigherCat.SegalGamma} {Φ : FinPtd.{u} ⥤ FinPtd.{u}}
  {C' : SSet.{u}} {t : C' ⟶ nerve PropFam.{u}} {p' : C' ⟶ NFin.{u}}
  (sq : IsPullback t p' proj.{u} (baseMap Φ))

/-- The section of the image of a vertex under the map between the powers induced by `f` is
the restriction of its section along composition with `f`. -/
theorem lift_const_comp_uncurry_deltaPowerMap (f : m ⟶ m')
    (x : (deltaPower p' 0 m : SSet.{u}) _⦋0⦌) :
    CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const ((deltaPowerMap p' 0 f).app (op ⦋0⦌) x)) ≫
        MonoidalClosed.uncurry ((deltaPower p' 0 m').ι ≫ fst _ _) =
      gammaUnder.{u}.map f.op ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
        MonoidalClosed.uncurry ((deltaPower p' 0 m).ι ≫ fst _ _) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    ← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    ← HigherCat.homVertexEquiv_symm_pre_app]
  refine congrArg (homVertexEquiv _ _).symm ?_
  have h : deltaPowerMap p' 0 f ≫ (deltaPower p' 0 m').ι ≫ fst _ _ =
      ((deltaPower p' 0 m).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app C' := by
    rw [deltaPowerMap_ι_assoc, whiskerRight_fst, Category.assoc]
  exact congrArg (fun φ : (deltaPower p' 0 m : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) x) h

/-- Composition with `f : ⟨m⟩ ⟶ ⟨m'⟩` sends the identity of `⟨m'⟩` to the object `f` of the
pointed finite sets under `⟨m⟩`. -/
theorem gammaUnder_map_app_underInitVertex (f : m ⟶ m') :
    (gammaUnder.{u}.map f.op).app (op ⦋0⦌) (underInitVertex m') =
      ComposableArrows.mk₀ (Under.mk (FinPtd.ofGamma.{u}.map f)) :=
  ComposableArrows.ext₀ (congrArg Under.mk (Category.comp_id _))

/-- The maps between the powers of the truth values: the family of the image under the map
induced by `f : ⟨m⟩ ⟶ ⟨m'⟩` of a vertex of the `m`-th power with the family `q` is the member
at `f` of the coCartesian section of `q`, the pushforward of `q` along the pointed map of
`f`. -/
theorem ofDeltaPower_app_deltaPowerMap (f : m ⟶ m')
    (x : (deltaPower p' 0 m : SSet.{u}) _⦋0⦌) (q : Fin (gammaCard m Φ) → Prop)
    (hq : (ofDeltaPower m sq).app (op ⦋0⦌) x = ComposableArrows.mk₀ ⟨q⟩) :
    (ofDeltaPower m' sq).app (op ⦋0⦌) ((deltaPowerMap p' 0 f).app (op ⦋0⦌) x) =
      ComposableArrows.mk₀ ⟨gammaFam m Φ q (Under.mk (FinPtd.ofGamma.{u}.map f))⟩ := by
  obtain ⟨q'', hq''⟩ := exists_gammaFam_of_vertex m sq x
  have hx := ofDeltaPower_app_vertex m sq x q'' hq''
  obtain rfl : q'' = q := by
    have := hx.symm.trans hq
    exact congrArg Fibre.mem (congrArg nerveEquiv this)
  refine ofDeltaPower_app_of_deltaPowerEval m' sq _ _ ?_
  refine (deltaPowerEval_app m' _).trans ?_
  refine (congrArg (fun φ : gammaUnder.{u}.obj (op m') ⟶ C' =>
    φ.app (op ⦋0⦌) (underInitVertex m'))
    ((lift_const_comp_uncurry_deltaPowerMap f x).trans
      (congrArg (gammaUnder.{u}.map f.op ≫ ·) hq''))).trans ?_
  exact (congrArg ((pullMap sq (gammaBaseFunctor m) (gammaFam m Φ q'')
    (gammaFam_hom m fun _ h => h)).app (op ⦋0⦌)) (gammaUnder_map_app_underInitVertex f)).trans
      (pullMap_app_mk₀ sq _ _ _ (Under.mk (FinPtd.ofGamma.{u}.map f)))

end Maps

variable (m : HigherCat.SegalGamma) {Φ : FinPtd.{u} ⥤ FinPtd.{u}}
  {C' : SSet.{u}} {t : C' ⟶ nerve PropFam.{u}} {p' : C' ⟶ NFin.{u}}
  (sq : IsPullback t p' proj.{u} (baseMap Φ))

/-- The functor from the category of families of `n` propositions to the partial order of
families, ordered member by member by implication. -/
def fibreToFamilies (n : ℕ) : Fibre.{u} n ⥤ ULift.{u} (Fin n → Prop) where
  obj p := ⟨p.mem⟩
  map f := homOfLE fun a h => f.down a h

/-- The functor from the partial order of families of `n` propositions to the category of
families. -/
def fibreOfFamilies (n : ℕ) : ULift.{u} (Fin n → Prop) ⥤ Fibre.{u} n where
  obj q := ⟨q.down⟩
  map f := ⟨fun a h => leOfHom f a h⟩

/-- The nerve of the category of families of `n` propositions is the nerve of a partial
order: the families ordered member by member by implication. -/
def fibreFamiliesIso (n : ℕ) : nerve (Fibre.{u} n) ≅ nerve (ULift.{u} (Fin n → Prop)) where
  hom := { app := fun Δ => ↾fun σ => σ ⋙ fibreToFamilies n }
  inv := { app := fun Δ => ↾fun σ => σ ⋙ fibreOfFamilies n }
  hom_inv_id := by
    ext Δ σ : 4
    exact (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) :
      (σ ⋙ fibreToFamilies n) ⋙ fibreOfFamilies n = σ)
  inv_hom_id := by
    ext Δ σ : 4
    exact (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) :
      (σ ⋙ fibreOfFamilies n) ⋙ fibreToFamilies n = σ)

/-- The isomorphism from the nerve of the partial order of the families of truth values at
the identity of `⟨m⟩`, ordered member by member by implication, to the `m`-th power of the
truth values. -/
noncomputable def orderDeltaPowerIso :
    nerve (ULift.{u} (Fin (gammaCard m Φ) → Prop)) ≅ (deltaPower p' 0 m : SSet.{u}) :=
  (fibreFamiliesIso _).symm ≪≫ deltaPowerIso m sq

include sq in
/-- Every power of a pullback of the truth values along the nerve of an endofunctor of the
pointed finite sets, with no tensor products used, is isomorphic to the nerve of a partial
order: the families of truth values at the identity of `⟨m⟩`, ordered member by member by
implication. -/
theorem exists_partialOrder_iso_deltaPower :
    ∃ (P : Type u) (_ : PartialOrder P), Nonempty (nerve P ≅ (deltaPower p' 0 m : SSet.{u})) :=
  ⟨ULift.{u} (Fin (gammaCard m Φ) → Prop), inferInstance, ⟨orderDeltaPowerIso m sq⟩⟩

end PropFam


namespace PropFam

/-! ### The truth values themselves -/

/-- The symmetric monoidal infinity-category of truth values is its own pullback along the
nerve of the identity functor of the pointed finite sets. -/
theorem isPullback_id_proj :
    IsPullback (𝟙 (nerve PropFam.{u})) proj.{u} proj.{u} (baseMap (𝟭 FinPtd.{u})) := by
  have h : baseMap (𝟭 FinPtd.{u}) = 𝟙 NFin.{u} := rfl
  rw [h]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

/-- Every pullback of the truth values along the nerve of the cut functor of `Δ¹`, a monoidal
infinity-category underlying the truth values, has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric {D : SSet.{u}}
    {r : D ⟶ NDelta.{u} 1} (hr : IsDeltaOfSymmetric proj.{u} r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := hr
  exact hasGoodRelativeTensorProducts_of_isPullback (Φ := DeltaN.cut 1) sq
    (isDeltaMonoidal_of_isPullback (Φ := DeltaN.cut 1) sq (DeltaN.numCells_corolla.{u} 1)
      fun I => ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩)
    (DeltaN.numCells_corolla.{u} 1)
    ⟨DeltaN.cellEquiv DeltaN.two, fun c a => DeltaN.cut_map_cellHom_isSome_iff DeltaN.two c a⟩
    (fun a => by
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective a
      have key : ∀ i : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).castSucc ≤
          i.castSucc ∧ i.succ ≤ (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).succ := by
        decide
      exact Option.isSome_iff_exists.2 ⟨DeltaN.cellEquiv _
        (fun _ => (0 : Fin 1) : DeltaN.Cell (DeltaN.corolla.{u} 1).shape),
        (DeltaN.cut_map_eq_some_iff _ c _).2 fun k => key (c k)⟩)

/-- Pushforward along an isomorphism of pointed finite sets is a bijection between the
families of truth values. -/
def pushEquiv {a b : FinPtd.{u}} (e : a ≅ b) : (Fin a.card → Prop) ≃ (Fin b.card → Prop) where
  toFun := push e.hom
  invFun := push e.inv
  left_inv p := (push_comp e.hom e.inv p).symm.trans
    ((congrArg (fun g => push g p) e.hom_inv_id).trans (push_id a p))
  right_inv p := (push_comp e.inv e.hom p).symm.trans
    ((congrArg (fun g => push g p) e.inv_hom_id).trans (push_id b p))

/-- A family of `n` truth values is the same as its members. -/
def Fibre.memEquiv (n : ℕ) : Fibre.{u} n ≃ (Fin n → Prop) where
  toFun := Fibre.mem
  invFun := Fibre.mk
  left_inv _ := rfl
  right_inv _ := rfl

variable (m : HigherCat.SegalGamma)

/-- With no tensor products used, the vertices of the `m`-th power of the truth values are
the families of `m` truth values: a vertex goes to its family at the identity of `⟨m⟩`,
indexed by the points of `⟨m⟩` through the identification of the smash product of `⟨m⟩` and
the one cell of the object of `Δ⁰` with `⟨m⟩`. -/
noncomputable def deltaPowerVertexEquiv :
    ((deltaPower proj.{u} 0 m : SSet.{u}) _⦋0⦌) ≃
      (Fin (FinPtd.ofGamma.{u}.obj m).card → Prop) :=
  (((deltaPowerIso m isPullback_id_proj.{u}).app (op ⦋0⦌)).toEquiv.symm.trans
    (nerveEquiv.trans (Fibre.memEquiv _))).trans
    (pushEquiv ((FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}).app (FinPtd.ofGamma.{u}.obj m)))

/-- The family of `m` truth values of a vertex is the pushforward of its family at the
identity of `⟨m⟩`. -/
theorem deltaPowerVertexEquiv_apply (x : (deltaPower proj.{u} 0 m : SSet.{u}) _⦋0⦌) :
    deltaPowerVertexEquiv m x =
      push ((FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}).hom.app (FinPtd.ofGamma.{u}.obj m))
        (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem :=
  rfl

variable {m} in
/-- The maps between the powers of the truth values, on the families: the family of the image
of a vertex under the map induced by `f : ⟨m⟩ ⟶ ⟨m'⟩` is the pushforward of its family along
the pointed map of `f`, whose members are the disjunctions over the fibres of `f`. -/
theorem deltaPowerVertexEquiv_deltaPowerMap {m' : HigherCat.SegalGamma} (f : m ⟶ m')
    (x : (deltaPower proj.{u} 0 m : SSet.{u}) _⦋0⦌) :
    deltaPowerVertexEquiv m' ((deltaPowerMap proj.{u} 0 f).app (op ⦋0⦌) x) =
      push (FinPtd.ofGamma.{u}.map f) (deltaPowerVertexEquiv m x) := by
  have h := ofDeltaPower_app_deltaPowerMap isPullback_id_proj f x
    (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem
    (nerveEquiv.symm_apply_apply _).symm
  have hb : (gammaBaseFunctor m).map (underInitHom m (Under.mk (FinPtd.ofGamma.{u}.map f))) =
      (Prod.sectL FinPtd.{u} ((DeltaN.cut.{u} 0).obj DeltaN.zeroPt) ⋙ FinPtd.smash).map
        (FinPtd.ofGamma.{u}.map f) :=
    congrArg (fun g => FinPtd.smash.map
      ((FinPtd.ofGamma.{u}.map f, g) : (FinPtd.ofGamma.{u}.obj m,
        (DeltaN.cut.{u} 0).obj DeltaN.zeroPt) ⟶ (FinPtd.ofGamma.{u}.obj m',
        (DeltaN.cut.{u} 0).obj DeltaN.zeroPt)))
      ((DeltaN.cut.{u} 0).map_id DeltaN.zeroPt)
  have h1 : deltaPowerVertexEquiv m' ((deltaPowerMap proj.{u} 0 f).app (op ⦋0⦌) x) =
      push ((FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}).hom.app (FinPtd.ofGamma.{u}.obj m'))
        (gammaFam m (𝟭 FinPtd.{u})
          (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem
          (Under.mk (FinPtd.ofGamma.{u}.map f))) :=
    (deltaPowerVertexEquiv_apply m' _).trans
      (congrArg (fun y : (nerve (Fibre.{u} (gammaCard m' (𝟭 FinPtd.{u})))) _⦋0⦌ =>
        push ((FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}).hom.app
          (FinPtd.ofGamma.{u}.obj m')) (nerveEquiv y).mem) h)
  have h2 : gammaFam m (𝟭 FinPtd.{u})
      (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem
      (Under.mk (FinPtd.ofGamma.{u}.map f)) =
      push ((Prod.sectL FinPtd.{u} ((DeltaN.cut.{u} 0).obj DeltaN.zeroPt) ⋙ FinPtd.smash).map
        (FinPtd.ofGamma.{u}.map f))
        (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem :=
    congrArg (fun k => push k
      (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem) hb
  exact h1.trans ((congrArg (push ((FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}).hom.app
    (FinPtd.ofGamma.{u}.obj m'))) h2).trans ((push_comp _ _ _).symm.trans
      ((congrArg (fun k => push k
        (nerveEquiv ((ofDeltaPower m isPullback_id_proj).app (op ⦋0⦌) x)).mem)
        ((FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}).hom.naturality
          (FinPtd.ofGamma.{u}.map f))).trans (push_comp _ _ _))))

/-- With no tensor products used, the vertices of the `m`-th power of the truth values are
the families of `m` truth values, and the map between the powers induced by a map `f` of `Γ`
sends a family to the family of its disjunctions over the fibres of `f`. -/
theorem exists_vertexEquiv_deltaPower_proj :
    ∃ e : ∀ m : ℕ, ((deltaPower proj.{u} 0 (m : HigherCat.SegalGamma) : SSet.{u}) _⦋0⦌) ≃
        (Fin m → Prop),
      ∀ (m m' : ℕ) (f : @Quiver.Hom HigherCat.SegalGamma _ m m')
        (z : (deltaPower proj.{u} 0 (m : HigherCat.SegalGamma) : SSet.{u}) _⦋0⦌) (j : Fin m'),
        e m' ((deltaPowerMap proj.{u} 0 f).app _ z) j ↔
          ∃ i, FinPtd.ofGamma.{u}.map f i = some j ∧ e m z i :=
  ⟨fun m => deltaPowerVertexEquiv m, fun _ _ f z j =>
    iff_of_eq (congrFun (deltaPowerVertexEquiv_deltaPowerMap f z) j)⟩

/-- Every power of the truth values, with no tensor products used, is isomorphic to the nerve
of a partial order: the families of truth values, ordered member by member by implication. -/
theorem exists_partialOrder_iso_deltaPower_proj (m : HigherCat.SegalGamma) :
    ∃ (P : Type u) (_ : PartialOrder P),
      Nonempty (nerve P ≅ (deltaPower proj.{u} 0 m : SSet.{u})) :=
  exists_partialOrder_iso_deltaPower m isPullback_id_proj

end PropFam

end InfinityCat

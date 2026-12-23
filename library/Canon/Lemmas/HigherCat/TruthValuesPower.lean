import Canon.HigherCat.MoritaDelta
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.MoritaDeltaTrivial
import Canon.Lemmas.HigherCat.SlicePowerMap
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LastVertex
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesPullback
import Mathlib.Order.ULift

/-!
# The powers of the truth values

For a pullback `p'` of the symmetric monoidal infinity-category of truth values along the
nerve of a functor `Φ` from the opposite of `Δᵐ` to pointed finite sets, and with no tensor
products among the first ones (`n = 0`), the `J`-th power of `p'` is the nerve of a partial
order: a section over the maps `J' ⟶ J` that sends every edge to a coCartesian edge is the
coCartesian section of its family at the identity of `J`, whose member at `J' ⟶ J` is the
pushforward of that family along the pointed map of `J' ⟶ J`.  The map between the powers
induced by `g : J ⟶ J'` sends a family at the identity of `J'` to its pushforward along the
pointed map of `g`.

## Main results

* `InfinityCat.PropFam.powerIso`: the `J`-th power is the nerve of the category of families.
* `InfinityCat.PropFam.exists_partialOrder_iso_slicePower`: it is the nerve of a partial
  order.
* `InfinityCat.PropFam.ofPower_app_slicePowerMap`,
  `InfinityCat.PropFam.slicePowerMap_app_orderPowerIso`: the maps between the powers are the
  pushforwards.
* `InfinityCat.PropFam.powerFam_cut_cellEquiv_iff`: for the cut functor, the pushforward takes
  the disjunction over the cells that a cell covers.
* `InfinityCat.PropFam.powerFam_cut_cofaceHom_one_iff`: for one tensor product, the map
  `[1] ⟶ [2]` omitting `1` gives the disjunction of the two members of a family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {m : ℕ} (J : Fin m → SimplexCategory)

/-- The functor of the base map of the powers: it sends a map `J' ⟶ J` and an object `I` to
the family with the coordinates of `I` followed by the coordinates of `J'`. -/
def sliceFunctor (n : ℕ) {m : ℕ} (J : Fin m → SimplexCategory) :
    (Over (DeltaN.of.{u} J))ᵒᵖ × (DeltaN.{u} n)ᵒᵖ ⥤ (DeltaN.{u} (n + m))ᵒᵖ :=
  ((Over.forget (DeltaN.of.{u} J)).op.prod (𝟭 (DeltaN.{u} n)ᵒᵖ)) ⋙
      CategoryTheory.Prod.swap _ _ ⋙ (prodOpEquiv (DeltaN.{u} n)).inverse ⋙
      (DeltaN.append.{u} n m).op

/-- The base map of the powers is the map of nerves of its functor, after the map from the
product of the nerves to the nerve of the product. -/
theorem sliceBase_eq (n : ℕ) : sliceBase.{u} n J =
    nerveProd (Over (DeltaN.of.{u} J))ᵒᵖ (DeltaN.{u} n)ᵒᵖ ≫ nerveMap (sliceFunctor n J) :=
  rfl

/-- The base functor of the power, with no tensor products among the first ones: it sends a
map `J' ⟶ J` to the family `J'`. -/
def powerBase : (Over (DeltaN.of.{u} J))ᵒᵖ ⥤ (DeltaN.{u} (0 + m))ᵒᵖ :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (op (DeltaN.of.{u} (fun k : Fin 0 => k.elim0)))) ⋙
    sliceFunctor 0 J

/-- The map of nerves of the base functor of the power, from the nerve of the opposite of
`Δᵐ_{/J}` to the nerve of the opposite of `Δᵐ`. -/
def powerBaseMap : NDelta.over.{u} J ⟶ NDelta.{u} (0 + m) := nerveMap (powerBase J)

/-- The inclusion of the nerve of `A` in the product with the nerve of `B`, at an object `b`,
is the map of nerves of the inclusion of `A` in the product of the categories. -/
theorem lift_id_const_comp_nerveProd (A B : Type u) [Category.{0} A] [Category.{0} B] (b : B) :
    lift (𝟙 (nerve A)) (SSet.const (nerveEquiv.symm b)) ≫ nerveProd A B =
      nerveMap (Functor.prod' (𝟭 A) ((Functor.const A).obj b)) := by
  ext d σ
  rfl

/-- With no tensor products among the first ones, the base map of the powers does not depend
on the second variable: it is the map of nerves of the base functor of the power. -/
theorem whiskerLeft_comp_sliceBase_zero {Z : SSet.{u}} (s : Z ⟶ NDelta.{u} 0) :
    (NDelta.over.{u} J ◁ s) ≫ sliceBase.{u} 0 J =
      fst (NDelta.over.{u} J) Z ≫ powerBaseMap J := by
  have h : NDelta.over.{u} J ◁ s = fst (NDelta.over.{u} J) Z ≫
      lift (𝟙 _) (SSet.const (NDelta.pt.{u} (fun k : Fin 0 => k.elim0))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact NDelta.hom_zero_ext _ _ _
  have h' : lift (𝟙 (NDelta.over.{u} J))
      (SSet.const (NDelta.pt.{u} (fun k : Fin 0 => k.elim0))) ≫
      sliceBase.{u} 0 J = powerBaseMap J :=
    (congrArg (· ≫ nerveMap (sliceFunctor 0 J)) (lift_id_const_comp_nerveProd _ _ _)).trans
      (nerveMap_comp' _ _).symm
  rw [h, Category.assoc, h']

section Maps

variable {A T Z : SSet.{u}}

/-- The vertex of the simplicial set of maps from `A` to `T` that a map `g` to it takes at a
vertex `z` stands for the restriction to `A × {z}` of the map of two variables of `g`. -/
theorem homVertexEquiv_symm_app (g : Z ⟶ (ihom A).obj T) (z : Z _⦋0⦌) :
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

/-- The two restrictions of a map of two variables take the same value at a pair of vertices. -/
theorem lift_const_comp_app_comm (P : A ⊗ Z ⟶ T) (a : A _⦋0⦌) (z : Z _⦋0⦌) :
    (lift (SSet.const a) (𝟙 Z) ≫ P).app _ z =
      (lift (𝟙 A) (SSet.const z) ≫ P).app _ a := by
  change P.app _ ((lift (SSet.const a) (𝟙 Z)).app _ z) =
    P.app _ ((lift (𝟙 A) (SSet.const z)).app _ a)
  exact congrArg (P.app _) (Prod.ext (const_app_vertex a z) (const_app_vertex z a).symm)

/-- The value of a map of two variables at a pair of vertices is the value at the first vertex
of its restriction to the second. -/
theorem app_pair_eq_lift_const_comp_app (P : A ⊗ Z ⟶ T) (a : A _⦋0⦌) (z : Z _⦋0⦌) :
    P.app (op ⦋0⦌) ((a, z) : (A ⊗ Z) _⦋0⦌) =
      (lift (𝟙 A) (SSet.const z) ≫ P).app _ a :=
  congrArg (P.app _) (Prod.ext rfl (const_app_vertex z a).symm)

end Maps

variable {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (0 + m))

/-- With no tensor products among the first ones, a map `g` to the simplicial set of maps from
the nerve of the opposite of `Δᵐ_{/J}` to `C'` lands in the `J`-th power as soon as its map of
two variables lies over the base functor of the power and its vertices send every edge to a
coCartesian edge. -/
theorem range_lift_le_slicePower_zero {Z : SSet.{u}}
    (g : Z ⟶ (ihom (NDelta.over.{u} J)).obj C') (s : Z ⟶ NDelta.{u} 0)
    (h₁ : MonoidalClosed.uncurry g ≫ p' = fst (NDelta.over.{u} J) Z ≫ powerBaseMap J)
    (h₂ : ∀ (z : Z _⦋0⦌) (e : (NDelta.over.{u} J) _⦋1⦌),
      IsCoCartesianEdge p' ((lift (𝟙 _) (SSet.const z) ≫ MonoidalClosed.uncurry g).app _ e)) :
    Subcomplex.range (lift g s) ≤ slicePower 0 p' J := by
  have e1 : g ≫ (ihom (NDelta.over.{u} J)).map p' =
      s ≫ MonoidalClosed.curry (sliceBase.{u} 0 J) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, h₁, whiskerLeft_comp_sliceBase_zero]
  rintro Δ _ ⟨z, rfl⟩
  refine ⟨?_, ?_⟩
  · exact congrArg (fun φ : Z ⟶ _ => φ.app Δ z) e1
  · have hg : Subcomplex.range g ≤ fullSubcomplex ((ihom (NDelta.over.{u} J)).obj C')
        {x | ∀ e : (NDelta.over.{u} J) _⦋1⦌,
          IsCoCartesianEdge p' (((homVertexEquiv _ C').symm x).app _ e)} :=
      range_le_fullSubcomplex g fun y e => by
        rw [homVertexEquiv_symm_app]
        exact h₂ y e
    exact hg Δ ⟨z, rfl⟩

/-- The map of two variables of the first component of a map to the power lies over the base
functor of the power. -/
theorem uncurry_comp_slicePower_zero {Z : SSet.{u}} (k : Z ⟶ (slicePower 0 p' J : SSet.{u})) :
    MonoidalClosed.uncurry (k ≫ (slicePower 0 p' J).ι ≫ fst _ _) ≫ p' =
      fst (NDelta.over.{u} J) Z ≫ powerBaseMap J := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    slicePower_ι_fst_comp, ← Category.assoc, ← Category.assoc,
    MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, whiskerLeft_comp_sliceBase_zero]

/-- The vertices of a map to the power are sections that send every edge to a coCartesian
edge. -/
theorem isCoCartesianEdge_slicePower_zero {Z : SSet.{u}} (k : Z ⟶ (slicePower 0 p' J : SSet.{u}))
    (z : Z _⦋0⦌) (e : (NDelta.over.{u} J) _⦋1⦌) :
    IsCoCartesianEdge p' ((lift (𝟙 _) (SSet.const z) ≫
      MonoidalClosed.uncurry (k ≫ (slicePower 0 p' J).ι ≫ fst _ _)).app _ e) := by
  rw [← homVertexEquiv_symm_app]
  exact (vertex_mem_fullSubcomplex_iff _).1 (k.app _ z).2.2 e

/-- With no tensor products among the first ones, a map to the power is determined by its
first component, the family of objects. -/
theorem slicePower_zero_hom_ext {Z : SSet.{u}} {k k' : Z ⟶ (slicePower 0 p' J : SSet.{u})}
    (h : k ≫ (slicePower 0 p' J).ι ≫ fst _ _ = k' ≫ (slicePower 0 p' J).ι ≫ fst _ _) :
    k = k' := by
  rw [← cancel_mono (slicePower 0 p' J).ι]
  apply CartesianMonoidalCategory.hom_ext
  · simpa using h
  · exact NDelta.hom_zero_ext _ _ _

namespace PropFam

/-- Pushforward along the identity map is the identity. -/
theorem push_some {k : ℕ} (p : Fin k → Prop) :
    push (some : Fin k → Option (Fin k)) p = p := by
  funext b
  exact propext
    ⟨fun ⟨a, h, ha⟩ => Option.some_injective _ h ▸ ha, fun hb => ⟨b, rfl, hb⟩⟩

/-- Pushforward along a composite of pointed maps is the composite of the pushforwards. -/
theorem push_bind {k l r : ℕ} (α : Fin k → Option (Fin l)) (β : Fin l → Option (Fin r))
    (p : Fin k → Prop) : push (fun a => (α a).bind β) p = push β (push α p) := by
  funext c
  refine propext ⟨fun ⟨a, h, ha⟩ => ?_, fun ⟨b, hb, a, ha, hp⟩ => ⟨a, ?_, hp⟩⟩
  · obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨b, hc, a, hb, ha⟩
  · show (α a).bind β = some c
    rw [ha]
    exact hb

variable {m : ℕ} (J : Fin m → SimplexCategory)

/-- The identity of `J`, the initial object of the opposite of `Δᵐ_{/J}`. -/
def overInit : (Over (DeltaN.of.{u} J))ᵒᵖ := op (Over.mk (𝟙 (DeltaN.of.{u} J)))

/-- The morphism from the identity of `J` to an object of the opposite of `Δᵐ_{/J}`. -/
def overInitHom (a : (Over (DeltaN.of.{u} J))ᵒᵖ) : overInit J ⟶ a :=
  (Over.homMk a.unop.hom (Category.comp_id _) : a.unop ⟶ Over.mk (𝟙 (DeltaN.of.{u} J))).op

/-- The morphisms from the identity of `J` are compatible with every morphism: the identity
of `J` is an initial object of the opposite of `Δᵐ_{/J}`. -/
theorem overInitHom_comp {a a' : (Over (DeltaN.of.{u} J))ᵒᵖ} (f : a ⟶ a') :
    overInitHom J a ≫ f = overInitHom J a' := by
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  exact Over.w f.unop

/-- The morphism from the identity of `J` to itself is the identity. -/
theorem overInitHom_overInit : overInitHom J (overInit.{u} J) = 𝟙 _ := rfl

variable {Φ : (DeltaN.{u} (0 + m))ᵒᵖ ⥤ FinPtd.{u}}

variable (Φ) in
/-- The family at `a` of the coCartesian section with the family `q` at the identity of `J`. -/
def powerFam (q : Fin (Φ.obj ((powerBase J).obj (overInit J))).card → Prop)
    (a : (Over (DeltaN.of.{u} J))ᵒᵖ) : Fin (Φ.obj ((powerBase J).obj a)).card → Prop :=
  push (Φ.map ((powerBase J).map (overInitHom J a))) q

/-- The family at the identity of `J` of the coCartesian section of `q` is `q`. -/
theorem powerFam_overInit (q : Fin (Φ.obj ((powerBase J).obj (overInit J))).card → Prop) :
    powerFam J Φ q (overInit J) = q := by
  unfold powerFam
  rw [overInitHom_overInit, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact push_some q

/-- The families of the coCartesian section of `q` are the pushforwards of one another along
the morphisms of the opposite of `Δᵐ_{/J}`. -/
theorem powerFam_map (q : Fin (Φ.obj ((powerBase J).obj (overInit J))).card → Prop)
    {a a' : (Over (DeltaN.of.{u} J))ᵒᵖ} (f : a ⟶ a') :
    powerFam J Φ q a' = push (Φ.map ((powerBase J).map f)) (powerFam J Φ q a) := by
  unfold powerFam
  rw [← push_bind, ← overInitHom_comp J f, Functor.map_comp, Functor.map_comp]
  rfl

/-- An implication between two families at the identity of `J` gives implications between
the families of their coCartesian sections, over every morphism. -/
theorem powerFam_hom {q q' : Fin (Φ.obj ((powerBase J).obj (overInit J))).card → Prop}
    (hq : ∀ c, q c → q' c) {a a' : (Over (DeltaN.of.{u} J))ᵒᵖ} (f : a ⟶ a')
    (c : Fin (Φ.obj ((powerBase J).obj a)).card) (c' : Fin (Φ.obj ((powerBase J).obj a')).card)
    (h : Φ.map ((powerBase J).map f) c = some c') (hc : powerFam J Φ q a c) :
    powerFam J Φ q' a' c' := by
  rw [powerFam_map J q' f]
  obtain ⟨c₀, h₀, hc₀⟩ := hc
  exact ⟨c, h, c₀, h₀, hq c₀ hc₀⟩

variable {C' : SSet.{u}} {t : C' ⟶ nerve PropFam.{u}} {p' : C' ⟶ NDelta.{u} (0 + m)}
  (sq : IsPullback t p' proj.{u} (baseMap Φ))

/-- A section over the base functor of the power that sends every edge to a coCartesian edge
is determined by its family at the identity of `J`: it is the coCartesian section of this
family. -/
theorem exists_eq_pullMap_powerFam (M : NDelta.over.{u} J ⟶ C')
    (hM : M ≫ p' = powerBaseMap J)
    (hco : ∀ e : (NDelta.over.{u} J) _⦋1⦌, IsCoCartesianEdge p' (M.app _ e)) :
    ∃ q, M = pullMap sq (powerBase J) (powerFam J Φ q) (powerFam_hom J fun _ h => h) := by
  obtain ⟨fam, hfam, rfl⟩ := exists_eq_pullMap sq (powerBase J) M hM
  refine ⟨fam (overInit J), ?_⟩
  have key : fam = powerFam J Φ (fam (overInit J)) := by
    funext a c'
    have h := hco (ComposableArrows.mk₁ (overInitHom J a))
    have h1 := pullMap_app_mk₁ sq (powerBase J) fam hfam (overInitHom J a)
    have h2 : IsCoCartesianEdge p' (pullEdge sq ((powerBase J).map (overInitHom J a))
        (fam (overInit J)) (fam a) (hfam _)) := h1 ▸ h
    exact propext ((isCoCartesianEdge_pullEdge_iff sq _ _ _ _).1 h2 c')
  congr 1

/-- The number of truth values of an object of the `J`-th power: the number of cells of
`J`. -/
abbrev powerCard (Φ : (DeltaN.{u} (0 + m))ᵒᵖ ⥤ FinPtd.{u}) : ℕ :=
  (Φ.obj ((powerBase J).obj (overInit J))).card

/-- The map from the product of two nerves to the nerve of the product, followed by the map of
nerves of the first projection, is the first projection. -/
theorem nerveProd_comp_nerveMap_fst (A B : Type u) [Category.{0} A] [Category.{0} B] :
    nerveProd A B ≫ nerveMap (CategoryTheory.Prod.fst A B) = fst _ _ := by
  ext d σ
  rfl

/-- The map from the product of two nerves to the nerve of the product sends a pair of
objects to the pair. -/
theorem nerveProd_app_mk₀ (A B : Type u) [Category.{0} A] [Category.{0} B] (a : A) (b : B) :
    (nerveProd A B).app (op ⦋0⦌) ((ComposableArrows.mk₀ a, ComposableArrows.mk₀ b) :
      (nerve A ⊗ nerve B) _⦋0⦌) = ComposableArrows.mk₀ (a, b) :=
  ComposableArrows.ext₀ rfl

/-- The families of the coCartesian sections form a family over the product of the opposite
of `Δᵐ_{/J}` with the category of families at the identity of `J`. -/
theorem powerFam_prod_hom
    {x x' : (Over (DeltaN.of.{u} J))ᵒᵖ × Fibre.{u} (powerCard J Φ)} (f : x ⟶ x')
    (c : Fin (Φ.obj ((powerBase J).obj x.1)).card)
    (c' : Fin (Φ.obj ((powerBase J).obj x'.1)).card)
    (h : Φ.map ((powerBase J).map f.1) c = some c') (hc : powerFam J Φ x.2.mem x.1 c) :
    powerFam J Φ x'.2.mem x'.1 c' :=
  powerFam_hom J f.2.down f.1 c c' h hc

/-- The pairing of the maps `J' ⟶ J` with the families at the identity of `J`: the family at
`J' ⟶ J` of the coCartesian section of the family. -/
noncomputable def powerPairing :
    NDelta.over.{u} J ⊗ nerve (Fibre.{u} (powerCard J Φ)) ⟶ C' :=
  nerveProd (Over (DeltaN.of.{u} J))ᵒᵖ (Fibre.{u} (powerCard J Φ)) ≫
    pullMap sq (CategoryTheory.Prod.fst _ _ ⋙ powerBase J)
      (fun x => powerFam J Φ x.2.mem x.1) (powerFam_prod_hom J)

/-- The pairing lies over the base functor of the power. -/
theorem powerPairing_comp : powerPairing J sq ≫ p' = fst _ _ ≫ powerBaseMap J := by
  have h1 : pullMap sq (CategoryTheory.Prod.fst _ _ ⋙ powerBase J)
      (fun x => powerFam J Φ x.2.mem x.1) (powerFam_prod_hom J) ≫ p' =
      nerveMap (CategoryTheory.Prod.fst (Over (DeltaN.of.{u} J))ᵒᵖ
        (Fibre.{u} (powerCard J Φ)) ⋙
        powerBase J) := pullMap_comp_snd sq _ _ _
  have h2 : nerveProd (Over (DeltaN.of.{u} J))ᵒᵖ (Fibre.{u} (powerCard J Φ)) ≫
      nerveMap (CategoryTheory.Prod.fst (Over (DeltaN.of.{u} J))ᵒᵖ
        (Fibre.{u} (powerCard J Φ)) ⋙
        powerBase J) = fst _ _ ≫ powerBaseMap J := by
    rw [nerveMap_comp', ← Category.assoc, nerveProd_comp_nerveMap_fst]
    rfl
  exact (Category.assoc _ _ _).trans ((congrArg (nerveProd _ _ ≫ ·) h1).trans h2)

/-- The restriction of the pairing to a family is the coCartesian section of the family. -/
theorem lift_const_comp_powerPairing (q : Fibre.{u} (powerCard J Φ)) :
    CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (nerveEquiv.symm q) : _ ⟶ nerve (Fibre.{u} (powerCard J Φ))) ≫
        powerPairing J sq =
      pullMap sq (powerBase J) (powerFam J Φ q.mem) (powerFam_hom J fun _ h => h) := by
  refine pull_hom_ext sq ?_ fun a => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (CartesianMonoidalCategory.lift _ _ ≫ ·)
      (powerPairing_comp J sq)).trans ((lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans
        (pullMap_comp_snd sq _ _ _).symm)))
  · obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
    have h1 : (CartesianMonoidalCategory.lift (𝟙 (NDelta.over.{u} J))
        (SSet.const (nerveEquiv.symm q) : _ ⟶ nerve (Fibre.{u} (powerCard J Φ)))).app
        (op ⦋0⦌) (ComposableArrows.mk₀ a) =
        (ComposableArrows.mk₀ a, ComposableArrows.mk₀ q) :=
      Prod.ext rfl (const_app_vertex (K := nerve (Fibre.{u} (powerCard J Φ)))
        (X := NDelta.over.{u} J) (nerveEquiv.symm q) (nerveEquiv.symm a))
    refine Eq.trans ?_ (pullMap_app_mk₀ sq _ _ _ a).symm
    refine (congrArg (fun x => (pullMap sq _ _ _).app _ ((nerveProd _ _).app _ x)) h1).trans ?_
    refine (congrArg ((pullMap sq _ _ _).app _) (nerveProd_app_mk₀ _ _ a q)).trans ?_
    exact pullMap_app_mk₀ sq _ _ _ (a, q)

/-- The section with a given family at the identity of `J` sends every edge to a coCartesian
edge. -/
theorem isCoCartesianEdge_pullMap_powerFam
    (q : Fin (powerCard J Φ) → Prop) (e : (NDelta.over.{u} J) _⦋1⦌) :
    IsCoCartesianEdge p' ((pullMap sq (powerBase J) (powerFam J Φ q)
      (powerFam_hom J fun _ h => h)).app _ e) := by
  obtain ⟨a, a', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := (isCoCartesianEdge_pullEdge_iff sq ((powerBase J).map f) (powerFam J Φ q a)
    (powerFam J Φ q a') (powerFam_hom J (fun _ h => h) f)).2 fun c' => by
      rw [powerFam_map J q f]
      rfl
  exact (pullMap_app_mk₁ sq (powerBase J) (powerFam J Φ q) (powerFam_hom J fun _ h => h) f) ▸ h

/-- The map from the nerve of the category of families at the identity of `J` to the `J`-th
power of the truth values: a family goes to its coCartesian section. -/
noncomputable def toPower :
    nerve (Fibre.{u} (powerCard J Φ)) ⟶ (slicePower 0 p' J : SSet.{u}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (MonoidalClosed.curry (powerPairing J sq))
      (SSet.const (NDelta.pt.{u} fun k : Fin 0 => k.elim0)))
    (range_lift_le_slicePower_zero J p' _ _
      (by rw [MonoidalClosed.uncurry_curry]; exact powerPairing_comp J sq)
      (fun z e => by
        obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective z
        rw [MonoidalClosed.uncurry_curry, lift_const_comp_powerPairing]
        exact isCoCartesianEdge_pullMap_powerFam J sq q.mem e))

/-- The first component of the map to the power is the pairing, in curried form. -/
theorem toPower_ι_fst :
    toPower J sq ≫ (slicePower 0 p' J).ι ≫ fst _ _ =
      MonoidalClosed.curry (powerPairing J sq) := by
  rw [toPower, Subcomplex.lift_ι_assoc, lift_fst]

/-- The vertex of the identity of `J` in the nerve of the opposite of `Δᵐ_{/J}`. -/
def overInitVertex : (NDelta.over.{u} J) _⦋0⦌ := nerveEquiv.symm (overInit.{u} J)

/-- Evaluation at the identity of `J`, from the `J`-th power to the total space. -/
noncomputable def powerEval : (slicePower 0 p' J : SSet.{u}) ⟶ C' :=
  (slicePower 0 p' J).ι ≫ fst _ _ ≫ evAt (SSet.const (overInitVertex.{u} J)) C'

variable (p') in
/-- Evaluation at the identity of `J` is the restriction to this vertex of the map of two
variables of the inclusion of the power. -/
theorem powerEval_eq : powerEval J (p' := p') =
    CartesianMonoidalCategory.lift (SSet.const (overInitVertex.{u} J)) (𝟙 _) ≫
      MonoidalClosed.uncurry ((slicePower 0 p' J).ι ≫ fst _ _) := by
  rw [HigherCat.lift_const_comp_uncurry]
  rfl

variable (p') in
/-- Evaluation at the identity of `J` lies over the image of the identity under the base
functor of the power. -/
theorem powerEval_comp : powerEval J (p' := p') ≫ p' =
    SSet.const (nerveVertex ((powerBase J).obj (overInit.{u} J))) := by
  have h := uncurry_comp_slicePower_zero J p' (𝟙 _)
  rw [Category.id_comp] at h
  rw [powerEval_eq, Category.assoc, h, lift_fst_assoc, const_comp]
  exact congrArg SSet.const (nerveMap_app_mk₀ (powerBase J) (overInit J))

/-- The map from the `J`-th power of the truth values to the nerve of the category of
families at the identity of `J`: a section goes to its family at the identity of `J`. -/
noncomputable def ofPower :
    (slicePower 0 p' J : SSet.{u}) ⟶ nerve (Fibre.{u} (powerCard J Φ)) :=
  Subcomplex.lift (powerEval J) (range_le_fibre p' _ _ (powerEval_comp J p')) ≫
    (pullFibreIso sq ((powerBase J).obj (overInit J))).inv

/-- There is at most one morphism between two families at the identity of `J`. -/
instance : Quiver.IsThin (Fibre.{u} (powerCard J Φ)) := fun _ _ => inferInstance

/-- The value at the identity of `J` of the section of a family is the restriction of the
pairing to this vertex. -/
theorem toPower_comp_powerEval : toPower J sq ≫ powerEval J =
    CartesianMonoidalCategory.lift (SSet.const (overInitVertex.{u} J)) (𝟙 _) ≫
      powerPairing J sq := by
  rw [powerEval, ← Category.assoc, ← Category.assoc, Category.assoc (toPower J sq),
    toPower_ι_fst,
    ← HigherCat.lift_const_comp_uncurry, MonoidalClosed.uncurry_curry]

/-- The value at the identity of `J` of the section of a family is the family. -/
theorem powerEval_app_toPower (q : Fibre.{u} (powerCard J Φ)) :
    (powerEval J).app (op ⦋0⦌) ((toPower J sq).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      pullVertex sq ((powerBase J).obj (overInit J)) q.mem := by
  have h1 : (powerEval J).app (op ⦋0⦌) ((toPower J sq).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      (CartesianMonoidalCategory.lift (SSet.const (overInitVertex.{u} J)) (𝟙 _) ≫
        powerPairing J sq).app (op ⦋0⦌) (nerveEquiv.symm q) :=
    congrArg
      (fun φ : nerve (Fibre.{u} (powerCard J Φ)) ⟶ C' =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm q))
      (toPower_comp_powerEval J sq)
  exact h1.trans ((lift_const_comp_app_comm (powerPairing J sq) (overInitVertex J)
    (nerveEquiv.symm q)).trans ((congrArg (fun φ : NDelta.over.{u} J ⟶ C' =>
      φ.app (op ⦋0⦌) (overInitVertex J)) (lift_const_comp_powerPairing J sq q)).trans
        ((pullMap_app_mk₀ sq _ _ _ (overInit J)).trans
          (congrArg (pullVertex sq _) (powerFam_overInit J q.mem)))))

/-- The family at the identity of `J` of the coCartesian section of a family is the family. -/
theorem toPower_comp_ofPower : toPower J sq ≫ ofPower J sq = 𝟙 _ := by
  refine nerve_hom_ext_of_isThin fun x => ?_
  obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective x
  have h1 : (Subcomplex.lift (powerEval J)
      (range_le_fibre p' _ _ (powerEval_comp J p'))).app (op ⦋0⦌)
      ((toPower J sq).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      (pullFibreIso sq ((powerBase J).obj (overInit J))).hom.app (op ⦋0⦌)
        (ComposableArrows.mk₀ q) :=
    (Subtype.ext (powerEval_app_toPower J sq q)).trans (pullFibreIso_hom_app sq _ q.mem).symm
  exact (congrArg ((pullFibreIso sq ((powerBase J).obj (overInit J))).inv.app (op ⦋0⦌))
    h1).trans
    (congrArg (fun φ : nerve (Fibre.{u} (powerCard J Φ)) ⟶ _ =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ q))
      (pullFibreIso sq ((powerBase J).obj (overInit J))).hom_inv_id)

/-- The section of a vertex of the power is the section of a family. -/
theorem exists_powerFam_of_vertex (x : (slicePower 0 p' J : SSet.{u}) _⦋0⦌) :
    ∃ q, CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
        MonoidalClosed.uncurry ((slicePower 0 p' J).ι ≫ fst _ _) =
      pullMap sq (powerBase J) (powerFam J Φ q) (powerFam_hom J fun _ h => h) := by
  refine exists_eq_pullMap_powerFam J sq _ ?_ (fun e => ?_)
  · have h := uncurry_comp_slicePower_zero J p' (𝟙 _)
    rw [Category.id_comp] at h
    rw [Category.assoc, h, lift_fst_assoc, Category.id_comp]
  · have h := isCoCartesianEdge_slicePower_zero J p' (𝟙 _) x e
    rwa [Category.id_comp] at h

/-- A vertex of the power whose value at the identity of `J` is the object of a family has
that family. -/
theorem ofPower_app_of_powerEval (x : (slicePower 0 p' J : SSet.{u}) _⦋0⦌)
    (q : Fin (powerCard J Φ) → Prop)
    (h0 : (powerEval J).app (op ⦋0⦌) x = pullVertex sq ((powerBase J).obj (overInit J)) q) :
    (ofPower J sq).app (op ⦋0⦌) x = ComposableArrows.mk₀ ⟨q⟩ := by
  have h1 : (Subcomplex.lift (powerEval J) (range_le_fibre p' _ _ (powerEval_comp J p'))).app
      (op ⦋0⦌) x =
      (pullFibreIso sq ((powerBase J).obj (overInit J))).hom.app (op ⦋0⦌)
        (ComposableArrows.mk₀ ⟨q⟩) :=
    (Subtype.ext h0).trans (pullFibreIso_hom_app sq _ q).symm
  exact (congrArg ((pullFibreIso sq ((powerBase J).obj (overInit J))).inv.app (op ⦋0⦌))
    h1).trans
    (congrArg (fun φ : nerve (Fibre.{u} (powerCard J Φ)) ⟶ _ =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q⟩))
      (pullFibreIso sq ((powerBase J).obj (overInit J))).hom_inv_id)

/-- The value at the identity of `J` of a vertex of the power is the value of its section. -/
theorem powerEval_app (x : (slicePower 0 p' J : SSet.{u}) _⦋0⦌) :
    (powerEval J).app (op ⦋0⦌) x = (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
      MonoidalClosed.uncurry ((slicePower 0 p' J).ι ≫ fst _ _)).app (op ⦋0⦌)
        (overInitVertex J) :=
  (congrArg (fun φ : (slicePower 0 p' J : SSet.{u}) ⟶ C' => φ.app (op ⦋0⦌) x)
    (powerEval_eq J p')).trans (lift_const_comp_app_comm _ (overInitVertex J) x)

/-- The family of a vertex of the power is the family of its section at the identity of `J`. -/
theorem ofPower_app_vertex (x : (slicePower 0 p' J : SSet.{u}) _⦋0⦌)
    (q : Fin (powerCard J Φ) → Prop)
    (hq : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫
        MonoidalClosed.uncurry ((slicePower 0 p' J).ι ≫ fst _ _) =
      pullMap sq (powerBase J) (powerFam J Φ q) (powerFam_hom J fun _ h => h)) :
    (ofPower J sq).app (op ⦋0⦌) x = ComposableArrows.mk₀ ⟨q⟩ :=
  ofPower_app_of_powerEval J sq x q ((powerEval_app J x).trans
    ((congrArg (fun φ : NDelta.over.{u} J ⟶ C' => φ.app (op ⦋0⦌) (overInitVertex J))
      hq).trans
      ((pullMap_app_mk₀ sq _ _ _ (overInit J)).trans
        (congrArg (pullVertex sq _) (powerFam_overInit J q)))))

/-- A vertex of the power is the coCartesian section of its family at the identity of `J`,
and likewise for all simplices. -/
theorem ofPower_comp_toPower : ofPower J sq ≫ toPower J sq = 𝟙 _ := by
  apply slicePower_zero_hom_ext J p'
  rw [Category.assoc, toPower_ι_fst, Category.id_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hV := uncurry_comp_slicePower_zero J p' (𝟙 _)
  rw [Category.id_comp] at hV
  refine pull_hom_ext sq ?_ (fun w => ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (NDelta.over.{u} J ◁ ofPower J sq ≫ ·)
      (powerPairing_comp J sq)).trans ((whiskerLeft_fst_assoc _ _ _).trans hV.symm))
  · obtain ⟨a, x⟩ := w
    obtain ⟨q, hq⟩ := exists_powerFam_of_vertex J sq x
    have hx := ofPower_app_vertex J sq x q hq
    have hL : ((NDelta.over.{u} J ◁ ofPower J sq) ≫ powerPairing J sq).app (op ⦋0⦌) (a, x) =
        (pullMap sq (powerBase J) (powerFam J Φ q) (powerFam_hom J fun _ h => h)).app _ a :=
      (congrArg (fun z => (powerPairing J sq).app (op ⦋0⦌)
        ((a, z) : (NDelta.over.{u} J ⊗ nerve (Fibre.{u} (powerCard J Φ))) _⦋0⦌)) hx).trans
        ((app_pair_eq_lift_const_comp_app (powerPairing J sq) a
          (ComposableArrows.mk₀ ⟨q⟩)).trans
          (congrArg (fun φ : NDelta.over.{u} J ⟶ C' => φ.app (op ⦋0⦌) a)
            (lift_const_comp_powerPairing J sq ⟨q⟩)))
    exact hL.trans ((app_pair_eq_lift_const_comp_app _ a x).trans
      (congrArg (fun φ : NDelta.over.{u} J ⟶ C' => φ.app (op ⦋0⦌) a) hq)).symm

/-- The `J`-th power of the truth values, with no tensor products among the first ones, is
the nerve of the category of families of truth values indexed by the cells of `J`: a section
that sends every edge to a coCartesian edge is determined by its family at the identity of
`J`. -/
noncomputable def powerIso :
    nerve (Fibre.{u} (powerCard J Φ)) ≅ (slicePower 0 p' J : SSet.{u}) where
  hom := toPower J sq
  inv := ofPower J sq
  hom_inv_id := toPower_comp_ofPower J sq
  inv_hom_id := ofPower_comp_toPower J sq

/-- The section of the restriction of a vertex along `g` is the restriction of its section. -/
theorem lift_const_comp_uncurry_slicePowerMap {J J' : Fin m → SimplexCategory} (g : J ⟶ J')
    (x' : (slicePower 0 p' J' : SSet.{u}) _⦋0⦌) :
    CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const ((slicePowerMap p' g).app (op ⦋0⦌) x')) ≫
        MonoidalClosed.uncurry ((slicePower 0 p' J).ι ≫ fst _ _) =
      NDelta.overMap.{u} g ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x') ≫
        MonoidalClosed.uncurry ((slicePower 0 p' J').ι ≫ fst _ _) := by
  rw [← homVertexEquiv_symm_app, ← homVertexEquiv_symm_app,
    ← HigherCat.homVertexEquiv_symm_pre_app]
  refine congrArg (homVertexEquiv _ _).symm ?_
  have h : slicePowerMap p' g ≫ (slicePower 0 p' J).ι ≫ fst _ _ =
      ((slicePower 0 p' J').ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (NDelta.overMap.{u} g)).app C' := by
    rw [slicePowerMap_ι_assoc, whiskerRight_fst, Category.assoc]
  exact congrArg (fun φ : (slicePower 0 p' J' : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) x') h

/-- Composition with `g : J ⟶ J'` sends the identity of `J` to the object `g` of the slice
over `J'`. -/
theorem overMap_app_overInitVertex {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    (NDelta.overMap.{u} g).app (op ⦋0⦌) (overInitVertex J) =
      ComposableArrows.mk₀ (op (Over.mk ((DeltaN.lift.{u} m).map g))) :=
  ComposableArrows.ext₀ (congrArg (fun f => op (Over.mk f)) (Category.id_comp _))

/-- The maps between the powers of the truth values: the family of the restriction along
`g : J ⟶ J'` of a vertex of the `J'`-th power with the family `q'` is the member at `g` of the
coCartesian section of `q'`, the pushforward of `q'` along the pointed map of `g`. -/
theorem ofPower_app_slicePowerMap {J J' : Fin m → SimplexCategory} (g : J ⟶ J')
    (x' : (slicePower 0 p' J' : SSet.{u}) _⦋0⦌) (q' : Fin (powerCard J' Φ) → Prop)
    (hq' : (ofPower J' sq).app (op ⦋0⦌) x' = ComposableArrows.mk₀ ⟨q'⟩) :
    (ofPower J sq).app (op ⦋0⦌) ((slicePowerMap p' g).app (op ⦋0⦌) x') =
      ComposableArrows.mk₀
        ⟨powerFam J' Φ q' (op (Over.mk ((DeltaN.lift.{u} m).map g)))⟩ := by
  obtain ⟨q'', hq''⟩ := exists_powerFam_of_vertex J' sq x'
  have hx' := ofPower_app_vertex J' sq x' q'' hq''
  obtain rfl : q'' = q' := by
    have := hx'.symm.trans hq'
    exact congrArg Fibre.mem (congrArg nerveEquiv this)
  refine ofPower_app_of_powerEval J sq _ _ ?_
  refine (powerEval_app J _).trans ?_
  refine (congrArg (fun φ : NDelta.over.{u} J ⟶ C' => φ.app (op ⦋0⦌) (overInitVertex J))
    ((lift_const_comp_uncurry_slicePowerMap g x').trans
      (congrArg (NDelta.overMap.{u} g ≫ ·) hq''))).trans ?_
  exact (congrArg ((pullMap sq (powerBase J') (powerFam J' Φ q'')
    (powerFam_hom J' fun _ h => h)).app (op ⦋0⦌)) (overMap_app_overInitVertex g)).trans
      (pullMap_app_mk₀ sq _ _ _ (op (Over.mk ((DeltaN.lift.{u} m).map g))))


/-- The functor from the category of families of `n` propositions to the partial order of
families, ordered member by member by implication. -/
def fibreToOrder (n : ℕ) : Fibre.{u} n ⥤ ULift.{u} (Fin n → Prop) where
  obj p := ⟨p.mem⟩
  map f := homOfLE fun a h => f.down a h

/-- The functor from the partial order of families of `n` propositions to the category of
families. -/
def fibreOfOrder (n : ℕ) : ULift.{u} (Fin n → Prop) ⥤ Fibre.{u} n where
  obj q := ⟨q.down⟩
  map f := ⟨fun a h => leOfHom f a h⟩

/-- The nerve of the category of families of `n` propositions is the nerve of a partial
order: the families ordered member by member by implication. -/
def fibreOrderIso (n : ℕ) : nerve (Fibre.{u} n) ≅ nerve (ULift.{u} (Fin n → Prop)) where
  hom := { app := fun Δ => ↾fun σ => σ ⋙ fibreToOrder n }
  inv := { app := fun Δ => ↾fun σ => σ ⋙ fibreOfOrder n }
  hom_inv_id := by
    ext Δ σ : 4
    exact (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) :
      (σ ⋙ fibreToOrder n) ⋙ fibreOfOrder n = σ)
  inv_hom_id := by
    ext Δ σ : 4
    exact (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) :
      (σ ⋙ fibreOfOrder n) ⋙ fibreToOrder n = σ)

/-- The isomorphism from the nerve of the partial order of the families of truth values
indexed by the cells of `J`, ordered member by member by implication, to the `J`-th power of
the truth values. -/
noncomputable def orderPowerIso :
    nerve (ULift.{u} (Fin (powerCard J Φ) → Prop)) ≅ (slicePower 0 p' J : SSet.{u}) :=
  (fibreOrderIso _).symm ≪≫ powerIso J sq

/-- The maps between the powers of the truth values, on the families: the restriction along
`g : J ⟶ J'` of the vertex of a family `q'` at the identity of `J'` is the vertex of the
member at `g` of the coCartesian section of `q'`. -/
theorem slicePowerMap_app_orderPowerIso {J J' : Fin m → SimplexCategory} (g : J ⟶ J')
    (q' : ULift.{u} (Fin (powerCard J' Φ) → Prop)) :
    (slicePowerMap p' g).app (op ⦋0⦌)
        ((orderPowerIso J' sq).hom.app (op ⦋0⦌) (nerveEquiv.symm q')) =
      (orderPowerIso J sq).hom.app (op ⦋0⦌) (nerveEquiv.symm
        ⟨powerFam J' Φ q'.down (op (Over.mk ((DeltaN.lift.{u} m).map g)))⟩) := by
  have h1 : (ofPower J' sq).app (op ⦋0⦌)
      ((toPower J' sq).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q'.down⟩)) =
      ComposableArrows.mk₀ ⟨q'.down⟩ :=
    congrArg (fun φ : nerve (Fibre.{u} (powerCard J' Φ)) ⟶ _ =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q'.down⟩)) (toPower_comp_ofPower J' sq)
  have h2 := ofPower_app_slicePowerMap sq g _ q'.down h1
  have h3 := congrArg ((toPower J sq).app (op ⦋0⦌)) h2
  have h4 : (toPower J sq).app (op ⦋0⦌) ((ofPower J sq).app (op ⦋0⦌)
      ((slicePowerMap p' g).app (op ⦋0⦌)
        ((toPower J' sq).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q'.down⟩)))) =
      (slicePowerMap p' g).app (op ⦋0⦌)
        ((toPower J' sq).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q'.down⟩)) :=
    congrArg (fun φ : (slicePower 0 p' J : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌)
      ((slicePowerMap p' g).app (op ⦋0⦌)
        ((toPower J' sq).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨q'.down⟩))))
      (ofPower_comp_toPower J sq)
  exact h4.symm.trans h3

include sq in
/-- Every power of the truth values, with no tensor products among the first ones, is
isomorphic to the nerve of a partial order: the families of truth values indexed by the cells
of `J`, ordered member by member by implication. -/
theorem exists_partialOrder_iso_slicePower (J : Fin m → SimplexCategory) :
    ∃ (P : Type u) (_ : PartialOrder P), Nonempty (nerve P ≅ (slicePower 0 p' J : SSet.{u})) :=
  ⟨ULift.{u} (Fin (powerCard J Φ) → Prop), inferInstance, ⟨orderPowerIso J sq⟩⟩

/-! ### The cut functor -/

/-- The members of the coCartesian section of a family of truth values indexed by the cells
of `J`, for the cut functor: the member at `a`, at a cell `d`, is the disjunction of the
members of the family at the cells `c` of `J` that the cell `d` covers. -/
theorem powerFam_cut_cellEquiv_iff (J : Fin m → SimplexCategory)
    (q : Fin (powerCard J (DeltaN.cut.{u} (0 + m))) → Prop) (a : (Over (DeltaN.of.{u} J))ᵒᵖ)
    (d : DeltaN.Cell ((powerBase J).obj a).unop.shape) :
    powerFam J (DeltaN.cut.{u} (0 + m)) q a (DeltaN.cellEquiv _ d) ↔
      ∃ c : DeltaN.Cell ((powerBase J).obj (overInit J)).unop.shape,
        (∀ k, (((powerBase J).map (overInitHom J a)).unop k).toOrderHom (d k).castSucc ≤
            (c k).castSucc ∧
          (c k).succ ≤ (((powerBase J).map (overInitHom J a)).unop k).toOrderHom (d k).succ) ∧
        q (DeltaN.cellEquiv _ c) := by
  constructor
  · rintro ⟨l, hl, hq⟩
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective l
    exact ⟨c, (DeltaN.cut_map_eq_some_iff ((powerBase J).map (overInitHom J a)).unop c d).1 hl,
      hq⟩
  · rintro ⟨c, hc, hq⟩
    exact ⟨_, (DeltaN.cut_map_eq_some_iff ((powerBase J).map (overInitHom J a)).unop c d).2 hc,
      hq⟩

/-- The three injective monotone maps from `[1]` to `[2]` cover the two cells of `[2]` as
follows: the map omitting `1` covers both cells, the map omitting `2` covers the first one and
the map omitting `0` covers the second one. -/
theorem δ_cover_iff (c : Fin 2) :
    (((SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 0 ≤ c.castSucc ∧
        c.succ ≤ (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 1) ↔ True) ∧
      (((SimplexCategory.δ (2 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 0 ≤ c.castSucc ∧
        c.succ ≤ (SimplexCategory.δ (2 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 1) ↔ c = 0) ∧
      (((SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 0 ≤ c.castSucc ∧
        c.succ ≤ (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 1) ↔ c = 1) := by
  fin_cases c <;> decide

/-- The morphism of `Δ¹` given by the `i`-th injective monotone map from `[1]` to `[2]`, the
one that omits `i`. -/
abbrev cofaceHom (i : Fin 3) : (fun _ : Fin 1 => ⦋1⦌) ⟶ (fun _ : Fin 1 => ⦋2⦌) :=
  fun _ => SimplexCategory.δ i

/-- One further tensor product: the member at the `i`-th map `[1] ⟶ [2]` of the coCartesian
section of a family `q` of truth values indexed by the two cells of `[2]` is the disjunction
of the members of `q` at the cells that the map covers. -/
theorem powerFam_cut_cofaceHom_iff (i : Fin 3)
    (q : Fin (powerCard.{u} (fun _ : Fin 1 => ⦋2⦌) (DeltaN.cut (0 + 1))) → Prop)
    (k : Fin (powerCard.{u} (fun _ : Fin 1 => ⦋1⦌) (DeltaN.cut (0 + 1)))) :
    powerFam (fun _ : Fin 1 => ⦋2⦌) (DeltaN.cut.{u} (0 + 1)) q
        (op (Over.mk ((DeltaN.lift.{u} 1).map (cofaceHom i)))) k ↔
      ∃ c : DeltaN.Cell ((powerBase.{u} (fun _ : Fin 1 => ⦋2⦌)).obj (overInit _)).unop.shape,
        ((SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 0 ≤ (c 0 : Fin 2).castSucc ∧
          (c 0 : Fin 2).succ ≤ (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom 1) ∧
        q (DeltaN.cellEquiv _ c) := by
  have hk := (DeltaN.cellEquiv ((powerBase.{u} (fun _ : Fin 1 => ⦋2⦌)).obj
    (op (Over.mk ((DeltaN.lift.{u} 1).map (cofaceHom i))))).unop.shape).apply_symm_apply k
  rw [← hk, powerFam_cut_cellEquiv_iff]
  refine exists_congr fun c => and_congr_left' ⟨fun h => ?_, fun h k' => ?_⟩
  · have h0 := h 0
    have hd : @Eq (Fin 1) ((DeltaN.cellEquiv _).symm k 0) 0 := Subsingleton.elim (α := Fin 1) _ _
    change (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom
      (Fin.castSucc ((DeltaN.cellEquiv _).symm k 0 : Fin 1)) ≤ (c 0 : Fin 2).castSucc ∧
      (c 0 : Fin 2).succ ≤ (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom
        (Fin.succ ((DeltaN.cellEquiv _).symm k 0 : Fin 1)) at h0
    rw [hd] at h0
    exact h0
  · obtain rfl : k' = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hd : @Eq (Fin 1) ((DeltaN.cellEquiv _).symm k 0) 0 := Subsingleton.elim (α := Fin 1) _ _
    change (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom
      (Fin.castSucc ((DeltaN.cellEquiv _).symm k 0 : Fin 1)) ≤ (c 0 : Fin 2).castSucc ∧
      (c 0 : Fin 2).succ ≤ (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom
        (Fin.succ ((DeltaN.cellEquiv _).symm k 0 : Fin 1))
    rw [hd]
    exact h

/-- One further tensor product, disjunction: the member at the map `[1] ⟶ [2]` omitting `1`
of the coCartesian section of a family of truth values indexed by the two cells of `[2]` is
the disjunction of its members at the maps omitting `2` and omitting `0`, the two members of
the family. -/
theorem powerFam_cut_cofaceHom_one_iff
    (q : Fin (powerCard.{u} (fun _ : Fin 1 => ⦋2⦌) (DeltaN.cut (0 + 1))) → Prop)
    (k : Fin (powerCard.{u} (fun _ : Fin 1 => ⦋1⦌) (DeltaN.cut (0 + 1)))) :
    powerFam (fun _ : Fin 1 => ⦋2⦌) (DeltaN.cut.{u} (0 + 1)) q
        (op (Over.mk ((DeltaN.lift.{u} 1).map (cofaceHom 1)))) k ↔
      powerFam (fun _ : Fin 1 => ⦋2⦌) (DeltaN.cut.{u} (0 + 1)) q
          (op (Over.mk ((DeltaN.lift.{u} 1).map (cofaceHom 2)))) k ∨
        powerFam (fun _ : Fin 1 => ⦋2⦌) (DeltaN.cut.{u} (0 + 1)) q
          (op (Over.mk ((DeltaN.lift.{u} 1).map (cofaceHom 0)))) k := by
  rw [powerFam_cut_cofaceHom_iff, powerFam_cut_cofaceHom_iff, powerFam_cut_cofaceHom_iff]
  constructor
  · rintro ⟨c, -, hq⟩
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (c 0) with h | h
    · exact Or.inl ⟨c, (δ_cover_iff (c 0)).2.1.2 h, hq⟩
    · exact Or.inr ⟨c, (δ_cover_iff (c 0)).2.2.2 h, hq⟩
  · rintro (⟨c, -, hq⟩ | ⟨c, -, hq⟩) <;> exact ⟨c, (δ_cover_iff (c 0)).1.2 trivial, hq⟩

end PropFam

end InfinityCat

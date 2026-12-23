import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# The collage of a monotone map, over the arrow

A monotone map `φ : A → B` of preorders, given as a functor `φ : A ⥤ B` of their categories,
has a collage: the preorder on the disjoint union of `A` and `B` in which an element `a` of
`A` lies below an element `b` of `B` exactly when `φ a ≤ b`, and no element of `B` lies below
an element of `A`.  It maps to the arrow
`0 ≤ 1`, with fibres `A` and `B`.  On nerves this is a coCartesian fibration over the
`1`-simplex; with the constant map at `{*, 1}` from the `1`-simplex to the nerve of pointed
finite sets, the `1`-simplex is a base with two objects and three operations, all of them in
one variable: the two identities and the arrow.

## Main definitions and results

* `InfinityCat.OrderCollage φ`: the collage of `φ`, with its preorder, and
  `InfinityCat.OrderCollage.proj φ`, its functor to the arrow.
* `InfinityCat.OrderCollage.fibreIsoZero`, `InfinityCat.OrderCollage.fibreIsoOne`: the fibres
  of the nerve of the collage over `0` and `1` are the nerves of `A` and `B`.
* `InfinityCat.OrderCollage.isAssociatedFunctor_arrow`: the nerve of `φ` is a functor
  associated to the edge of the arrow.
* `InfinityCat.OrderCollage.isCoCartesianEdge_const_pt_one_mk₁_iff`: for the constant map at
  `{*, 1}`, only identity edges of the nerve of a partially ordered set are coCartesian.
* `InfinityCat.OrderCollage.preservesColimitsOfShape_comp_of_isAssociatedFunctor`: if `φ`
  preserves the colimits of a shape, so do the functors of the three operations.
* `InfinityCat.OrderCollage.exists_not_preservesColimitsOfShape_squash`: for a map from three
  elements to two, a section of it, taken along the arrow, does not preserve the least
  element.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The collage of a monotone map `φ : A → B` of preorders, given as a functor: the disjoint
union of `A` and `B`. -/
structure OrderCollage {A B : Type} [Preorder A] [Preorder B] (φ : A ⥤ B) : Type where
  /-- The underlying element of the disjoint union. -/
  val : A ⊕ B

namespace OrderCollage

variable {A B : Type} [Preorder A] [Preorder B] (φ : A ⥤ B)

/-- The order relation of the collage on the disjoint union: the orders of `A` and of `B`,
and `a ≤ b` for `a` in `A` and `b` in `B` when `φ a ≤ b`. -/
def Le : A ⊕ B → A ⊕ B → Prop
  | Sum.inl a, Sum.inl a' => a ≤ a'
  | Sum.inl a, Sum.inr b => φ.obj a ≤ b
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr b, Sum.inr b' => b ≤ b'

instance instPreorder : Preorder (OrderCollage φ) where
  le x y := Le φ x.val y.val
  le_refl x := by
    rcases x with ⟨a | b⟩
    · exact le_refl a
    · exact le_refl b
  le_trans x y z hxy hyz := by
    rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩ <;> rcases z with ⟨a'' | b''⟩
    · exact le_trans (α := A) hxy hyz
    · exact le_trans (α := B) (leOfHom (φ.map (homOfLE hxy))) hyz
    · exact hyz.elim
    · exact le_trans (α := B) hxy hyz
    · exact hxy.elim
    · exact hxy.elim
    · exact hyz.elim
    · exact le_trans (α := B) hxy hyz

/-- The element of the arrow under an element of the collage: `0` on `A` and `1` on `B`. -/
def side : OrderCollage φ → Fin 2
  | ⟨Sum.inl _⟩ => 0
  | ⟨Sum.inr _⟩ => 1

/-- The side of an element of the collage is monotone. -/
theorem side_monotone : Monotone (side φ) := by
  intro x y h
  rcases x with ⟨a | b⟩ <;> rcases y with ⟨a' | b'⟩
  · exact le_rfl
  · exact Fin.zero_le _
  · exact (h : False).elim
  · exact le_rfl

/-- The functor from the collage to the arrow. -/
def proj : OrderCollage φ ⥤ Fin 2 :=
  (side_monotone φ).functor

/-- The inclusion of `A` in the collage. -/
def inl : A ⥤ OrderCollage φ :=
  Monotone.functor (f := fun a => (⟨Sum.inl a⟩ : OrderCollage φ)) fun _ _ h => h

/-- The inclusion of `B` in the collage. -/
def inr : B ⥤ OrderCollage φ :=
  Monotone.functor (f := fun b => (⟨Sum.inr b⟩ : OrderCollage φ)) fun _ _ h => h

/-- The morphisms of the collage from the elements `a` of `A` to the elements `φ a` of `B`. -/
def toInr : inl φ ⟶ φ ⋙ inr φ where
  app a := homOfLE
    (show (⟨Sum.inl a⟩ : OrderCollage φ) ≤ ⟨Sum.inr (φ.obj a)⟩ from le_refl (φ.obj a))
  naturality _ _ _ := Subsingleton.elim _ _

/-- The side of an element of the collage is `0` exactly for the elements of `A`. -/
theorem exists_eq_inl_of_side_eq_zero (x : OrderCollage φ) (h : side φ x = 0) :
    ∃ a : A, x = ⟨Sum.inl a⟩ := by
  rcases x with ⟨a | b⟩
  · exact ⟨a, rfl⟩
  · exact absurd h (show (1 : Fin 2) ≠ 0 by decide)

/-- The side of an element of the collage is `1` exactly for the elements of `B`. -/
theorem exists_eq_inr_of_side_eq_one (x : OrderCollage φ) (h : side φ x = 1) :
    ∃ b : B, x = ⟨Sum.inr b⟩ := by
  rcases x with ⟨a | b⟩
  · exact absurd h (show (0 : Fin 2) ≠ 1 by decide)
  · exact ⟨b, rfl⟩

instance faithful_inl : (inl φ).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance faithful_inr : (inr φ).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The inclusion of `A` in the collage is injective. -/
theorem inl_obj_injective : Function.Injective (inl φ).obj := fun _ _ h =>
  Sum.inl_injective (congrArg OrderCollage.val h)

/-- The inclusion of `B` in the collage is injective. -/
theorem inr_obj_injective : Function.Injective (inr φ).obj := fun _ _ h =>
  Sum.inr_injective (congrArg OrderCollage.val h)

/-- The nerve of the inclusion of `A` lies over the vertex `0` of the arrow. -/
theorem nerveMap_inl_comp_proj :
    nerveMap (inl φ) ≫ nerveMap (proj φ) = const (nerveEquiv.symm (0 : Fin 2)) :=
  (congrArg nerveMap (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim _ _) :
      inl φ ⋙ proj φ = (Functor.const A).obj (0 : Fin 2))).trans (nerveMap_const _)

/-- The nerve of the inclusion of `B` lies over the vertex `1` of the arrow. -/
theorem nerveMap_inr_comp_proj :
    nerveMap (inr φ) ≫ nerveMap (proj φ) = const (nerveEquiv.symm (1 : Fin 2)) :=
  (congrArg nerveMap (CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim _ _) :
      inr φ ⋙ proj φ = (Functor.const B).obj (1 : Fin 2))).trans (nerveMap_const _)

/-- An edge of the nerve of the collage in the fibre over a vertex `i` of the arrow joins two
elements of side `i`. -/
theorem side_eq_of_mem_fibre_one (i : Fin 2) {x y : OrderCollage φ} (g : x ⟶ y)
    (hg : ComposableArrows.mk₁ g ∈
      (fibre (nerveMap (proj φ)) (nerveEquiv.symm i)).obj (op ⦋1⦌)) :
    side φ x = i ∧ side φ y = i := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hg
  have h1 : (nerve (Fin 2)).map ψ.op (nerveEquiv.symm i) = ComposableArrows.mk₁ (𝟙 i) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 i) = ComposableArrows.mk₁ ((proj φ).map g) :=
    h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (proj φ) g))
  obtain ⟨h₁, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  exact ⟨h₁.symm, h₂.symm⟩

/-- The fibre over the vertex `0` of the arrow of the nerve of the collage is the nerve of
`A`. -/
noncomputable def fibreIsoZero :
    nerve A ≅ (fibre (nerveMap (proj φ)) (nerveEquiv.symm (0 : Fin 2)) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (inl φ))
      (range_le_fibre _ _ _ (nerveMap_inl_comp_proj φ))) :=
    isIso_lift_nerveMap (inl φ) (inl_obj_injective φ) _ _
      (fun y hy => by
        obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective y
        have h0 : side φ x = 0 := nerveEquiv.symm.injective
          ((vertex_mem_fibre_iff _ _ _).1 hy)
        obtain ⟨a, rfl⟩ := exists_eq_inl_of_side_eq_zero φ x h0
        exact ⟨ComposableArrows.mk₀ a, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨x, x', g, rfl⟩ := ComposableArrows.mk₁_surjective y
        obtain ⟨h0, h0'⟩ := side_eq_of_mem_fibre_one φ 0 g hy
        obtain ⟨a, rfl⟩ := exists_eq_inl_of_side_eq_zero φ x h0
        obtain ⟨a', rfl⟩ := exists_eq_inl_of_side_eq_zero φ x' h0'
        exact ⟨ComposableArrows.mk₁ (homOfLE (leOfHom g : a ≤ a')),
          (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _))⟩)
  asIso (Subcomplex.lift (nerveMap (inl φ)) (range_le_fibre _ _ _ (nerveMap_inl_comp_proj φ)))

/-- The isomorphism onto the fibre over `0`, followed by the inclusion of the fibre, is the
nerve of the inclusion of `A`. -/
theorem fibreIsoZero_hom_ι :
    (fibreIsoZero φ).hom ≫ (fibre (nerveMap (proj φ)) (nerveEquiv.symm (0 : Fin 2))).ι =
      nerveMap (inl φ) :=
  rfl

/-- The fibre over the vertex `1` of the arrow of the nerve of the collage is the nerve of
`B`. -/
noncomputable def fibreIsoOne :
    nerve B ≅ (fibre (nerveMap (proj φ)) (nerveEquiv.symm (1 : Fin 2)) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (inr φ))
      (range_le_fibre _ _ _ (nerveMap_inr_comp_proj φ))) :=
    isIso_lift_nerveMap (inr φ) (inr_obj_injective φ) _ _
      (fun y hy => by
        obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective y
        have h0 : side φ x = 1 := nerveEquiv.symm.injective
          ((vertex_mem_fibre_iff _ _ _).1 hy)
        obtain ⟨b, rfl⟩ := exists_eq_inr_of_side_eq_one φ x h0
        exact ⟨ComposableArrows.mk₀ b, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨x, x', g, rfl⟩ := ComposableArrows.mk₁_surjective y
        obtain ⟨h0, h0'⟩ := side_eq_of_mem_fibre_one φ 1 g hy
        obtain ⟨b, rfl⟩ := exists_eq_inr_of_side_eq_one φ x h0
        obtain ⟨b', rfl⟩ := exists_eq_inr_of_side_eq_one φ x' h0'
        exact ⟨ComposableArrows.mk₁ (homOfLE (leOfHom g : b ≤ b')),
          (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _))⟩)
  asIso (Subcomplex.lift (nerveMap (inr φ)) (range_le_fibre _ _ _ (nerveMap_inr_comp_proj φ)))

/-- The isomorphism onto the fibre over `1`, followed by the inclusion of the fibre, is the
nerve of the inclusion of `B`. -/
theorem fibreIsoOne_hom_ι :
    (fibreIsoOne φ).hom ≫ (fibre (nerveMap (proj φ)) (nerveEquiv.symm (1 : Fin 2))).ι =
      nerveMap (inr φ) :=
  rfl

/-! ### Transformations over the arrow and coCartesian edges -/

/-- The edge of an isomorphism is coCartesian for the nerve of every functor. -/
theorem isCoCartesianEdge_mk₁_of_isIso {E D : Type} [Category.{0} E] [Category.{0} D]
    (P : E ⥤ D) {x y : E} (f : x ⟶ y) [IsIso f] :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  refine ⟨inv f ≫ g, ⟨?_, IsIso.hom_inv_id_assoc f g⟩, fun h hh => by
    rw [← hh.2, IsIso.inv_hom_id_assoc]⟩
  rw [P.map_comp, ← hw, ← P.map_comp_assoc, IsIso.inv_hom_id, P.map_id, Category.id_comp]

/-- The edge of the collage from an element `a` of `A` to the element `φ a` of `B` is
coCartesian over the arrow. -/
theorem isCoCartesianEdge_toInr (a : A) :
    IsCoCartesianEdge (nerveMap (proj φ)) (ComposableArrows.mk₁ ((toInr φ).app a)) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w _
  have hz : side φ z = 1 := le_antisymm (Fin.le_last _) (leOfHom w)
  obtain ⟨b, rfl⟩ := exists_eq_inr_of_side_eq_one φ z hz
  exact ⟨homOfLE (leOfHom g : φ.obj a ≤ b), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- A natural transformation of functors to the collage, from a functor with values of side
`b` to a functor with values of side `b'`, lies over the morphism from `b` to `b'` of the
arrow. -/
theorem transformationFunctor_comp_proj {D D' : Type} [Category.{0} D] [Category.{0} D']
    {b b' : Fin 2} (g : b ⟶ b') {G : D ⥤ OrderCollage φ} {G' : D' ⥤ OrderCollage φ}
    (Φ : D ⥤ D') (θ : G ⟶ Φ ⋙ G') (hG : ∀ d, side φ (G.obj d) = b)
    (hG' : ∀ d, side φ (G'.obj d) = b') :
    transformationFunctor θ ⋙ proj φ =
      CategoryTheory.Prod.fst (Fin 2) D ⋙ ComposableArrows.mk₁ g :=
  CategoryTheory.Functor.ext
    (fun kd => by
      obtain ⟨k, d⟩ := kd
      fin_cases k
      · exact hG d
      · exact hG' (Φ.obj d))
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The identity of the fibre over `0` is a functor associated to the identity edge of `0`. -/
theorem isAssociatedFunctor_id_zero :
    IsAssociatedFunctor (nerveMap (proj φ)) (nerve.edgeMk (𝟙 (0 : Fin 2))) (𝟙 _) := by
  have h := isAssociatedFunctor_of_transformation (proj φ) (𝟙 (0 : Fin 2)) (𝟭 A)
    (Functor.leftUnitor (inl φ)).inv (fibreIsoZero φ) (fibreIsoZero_hom_ι φ) (fibreIsoZero φ)
    (fibreIsoZero_hom_ι φ)
    (transformationFunctor_comp_proj φ (𝟙 (0 : Fin 2)) (𝟭 A) _ (fun _ => rfl) (fun _ => rfl))
    (fun d => isCoCartesianEdge_mk₁_of_isIso _ _)
  have h1 : nerveMap (𝟭 A) = 𝟙 (nerve A) := by
    ext Δ x
    rfl
  rwa [h1, Category.id_comp, Iso.inv_hom_id] at h

/-- The nerve of `φ`, between the fibres over `0` and `1`, is a functor associated to the
edge of the arrow. -/
theorem isAssociatedFunctor_arrow (g : (0 : Fin 2) ⟶ 1) :
    IsAssociatedFunctor (nerveMap (proj φ)) (nerve.edgeMk g)
      ((fibreIsoZero φ).inv ≫ nerveMap φ ≫ (fibreIsoOne φ).hom) :=
  isAssociatedFunctor_of_transformation (proj φ) g φ (toInr φ)
    (fibreIsoZero φ) (fibreIsoZero_hom_ι φ) (fibreIsoOne φ) (fibreIsoOne_hom_ι φ)
    (transformationFunctor_comp_proj φ g φ _ (fun _ => rfl) (fun _ => rfl))
    (isCoCartesianEdge_toInr φ)

/-- Let the fibres over `b` and `b'` of the nerve of the collage be the nerves of categories
`D` and `D'`, and let `Φ : D ⥤ D'` be a functor with a transformation over the morphism
`g : b ⟶ b'` whose components are coCartesian.  If `Φ` preserves colimits indexed by `J`, so
does `L ≫ T` for every functor `T` associated to the edge of `g` and every map `L` of the
fibre over `b` to itself that is, followed by a functor associated to the identity edge of
`b`, naturally equivalent to the identity. -/
theorem preservesColimitsOfShape_comp_of_fibre {J D D' : Type} [Category.{0} J]
    [Category.{0} D] [Category.{0} D'] {b b' : Fin 2} (g : b ⟶ b')
    {G : D ⥤ OrderCollage φ} {G' : D' ⥤ OrderCollage φ}
    (e : nerve D ≅ (fibre (nerveMap (proj φ)) (nerveEquiv.symm b) : SSet.{0}))
    (he : e.hom ≫ (fibre (nerveMap (proj φ)) (nerveEquiv.symm b)).ι = nerveMap G)
    (e' : nerve D' ≅ (fibre (nerveMap (proj φ)) (nerveEquiv.symm b') : SSet.{0}))
    (he' : e'.hom ≫ (fibre (nerveMap (proj φ)) (nerveEquiv.symm b')).ι = nerveMap G')
    (hG : ∀ d, side φ (G.obj d) = b) (hG' : ∀ d, side φ (G'.obj d) = b')
    (Φ : D ⥤ D') (θ : G ⟶ Φ ⋙ G')
    (hco : ∀ d, IsCoCartesianEdge (nerveMap (proj φ)) (ComposableArrows.mk₁ (θ.app d)))
    (hΦ : Limits.PreservesColimitsOfShape J Φ)
    {F L : (fibre (nerveMap (proj φ)) (nerveEquiv.symm b) : SSet.{0}) ⟶
      fibre (nerveMap (proj φ)) (nerveEquiv.symm b)}
    {T : (fibre (nerveMap (proj φ)) (nerveEquiv.symm b) : SSet.{0}) ⟶
      fibre (nerveMap (proj φ)) (nerveEquiv.symm b')}
    (hF : IsAssociatedFunctor (nerveMap (proj φ)) (nerve.edgeMk (𝟙 b)) F)
    (hT : IsAssociatedFunctor (nerveMap (proj φ)) (nerve.edgeMk g) T)
    (hL : AreNaturallyEquivalent (L ≫ F) (𝟙 _)) :
    PreservesColimitsOfShape (nerve J) (L ≫ T) := by
  obtain ⟨ΦT, ⟨αT⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (proj φ) g Φ θ e he e' he'
    (transformationFunctor_comp_proj φ g Φ θ hG hG') hco hT
  obtain ⟨ΦF, ⟨αF⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (proj φ) (𝟙 b) (𝟭 D)
    (Functor.leftUnitor G).inv e he e he
    (transformationFunctor_comp_proj φ (𝟙 b) (𝟭 D) _ hG hG)
    (fun d => isCoCartesianEdge_mk₁_of_isIso _ _) hF
  have hΦL := nerveMap_functorOfNerveMap (e.hom ≫ L ≫ e.inv)
  generalize functorOfNerveMap (e.hom ≫ L ≫ e.inv) = ΦL at hΦL
  have hLF : AreNaturallyEquivalent (nerveMap (ΦL ⋙ ΦF)) (nerveMap (𝟭 D)) := by
    have key := AreNaturallyEquivalent.comp_right (AreNaturallyEquivalent.comp_left hL e.hom) e.inv
    have e1 : (e.hom ≫ L ≫ e.inv ≫ nerveMap ΦF ≫ e.hom) ≫ e.inv = nerveMap (ΦL ⋙ ΦF) := by
      rw [nerveMap_comp', hΦL]
      simp
    have e2 : (e.hom ≫ 𝟙 _) ≫ e.inv = nerveMap (𝟭 D) := by
      rw [Category.comp_id, Iso.hom_inv_id]
      ext Δ x
      rfl
    rwa [e1, e2] at key
  obtain ⟨β⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap hLF
  have : Limits.PreservesColimitsOfShape J (ΦL ⋙ ΦT) :=
    preservesColimitsOfShape_of_natIso (Functor.isoWhiskerRight ((Functor.rightUnitor ΦL).symm ≪≫
      Functor.isoWhiskerLeft ΦL αF.symm ≪≫ β) ΦT ≪≫ Functor.leftUnitor ΦT ≪≫ αT).symm
  have h3 : L ≫ e.inv ≫ nerveMap ΦT ≫ e'.hom = e.inv ≫ nerveMap (ΦL ⋙ ΦT) ≫ e'.hom := by
    rw [nerveMap_comp', hΦL]
    simp
  rw [h3]
  exact PreservesColimitsOfShape.iso_comp_iso e.symm e'
    ((preservesColimitsOfShape_nerve_nerveMap_iff _).2 this)

/-! ### The constant map at `{*, 1}` -/

/-- The constant map at `{*, 1}` to the nerve of pointed finite sets sends every edge to the
edge `ρ^j` from `{*, 1}` to `{*, 1}`, the identity. -/
theorem const_pt_one_app_eq_rho {X : SSet.{0}} (x : X _⦋1⦌) (j : Fin 1) :
    (const (NFin.pt 1) : X ⟶ NFin.{0}).app _ x = (NFin.rho 1 j).edge := by
  refine (const_app_one_eq_mk₁_id (FinPtd.of.{0} 1) x).trans (congrArg ComposableArrows.mk₁ ?_)
  funext a
  change some a = if a = j then some (0 : Fin 1) else none
  rw [if_pos (Subsingleton.elim a j)]
  exact congrArg some (Subsingleton.elim _ _)

/-- The constant map at `{*, 1}` to the nerve of pointed finite sets sends every edge to the
edge from `{*, 1}` to `{*, 1}` sending `1` to `1`, the identity. -/
theorem const_pt_one_app_eq_fold {X : SSet.{0}} (x : X _⦋1⦌) :
    (const (NFin.pt 1) : X ⟶ NFin.{0}).app _ x = (NFin.fold 1).edge := by
  refine (const_app_one_eq_mk₁_id (FinPtd.of.{0} 1) x).trans (congrArg ComposableArrows.mk₁ ?_)
  funext a
  exact congrArg some (Subsingleton.elim _ _)

/-- If the constant map at `{*, 1}` sends an edge to the edge from `{*, 1, …, n}` to `{*, 1}`
sending every point other than the base point to `1`, then `n = 1`. -/
theorem eq_one_of_const_pt_one_app_eq_fold {X : SSet.{0}} (x : X _⦋1⦌) {n : ℕ}
    (h : (const (NFin.pt 1) : X ⟶ NFin.{0}).app _ x = (NFin.fold n).edge) : n = 1 := by
  have h2 : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} 1)) =
      ComposableArrows.mk₁ (FinPtd.fold.{0} n) :=
    (const_app_one_eq_mk₁_id (FinPtd.of.{0} 1) x).symm.trans h
  obtain ⟨h3, -, -⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
  exact (congrArg ULift.down h3).symm

/-- For the constant map at `{*, 1}` from the nerve of a partially ordered set to the nerve
of pointed finite sets, the coCartesian edges are the identities: the edge of `a ≤ c` is
coCartesian exactly when `a = c`. -/
theorem isCoCartesianEdge_const_pt_one_mk₁_iff {D : Type} [PartialOrder D] {a c : D}
    (g : a ⟶ c) :
    IsCoCartesianEdge (const (NFin.pt 1) : nerve D ⟶ NFin.{0}) (ComposableArrows.mk₁ g) ↔
      a = c := by
  have h : (const (NFin.pt 1) : nerve D ⟶ NFin.{0}) =
      nerveMap ((Functor.const D).obj (FinPtd.of.{0} 1)) :=
    (nerveMap_const _).symm
  rw [h]
  refine (isCoCartesianEdge_nerveMap_mk₁_iff ((Functor.const D).obj (FinPtd.of.{0} 1)) g).trans
    ⟨fun H => ?_, ?_⟩
  · obtain ⟨k, -, -⟩ := H (𝟙 a) (𝟙 _) rfl
    exact le_antisymm (leOfHom g) (leOfHom k)
  · rintro rfl z g' w hw
    exact ⟨g', ⟨((Category.id_comp w).symm.trans hw).symm, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-! ### The functors of the operations -/

/-- If `φ` preserves colimits indexed by `J`, then for all `a ≤ b` in the arrow, every functor
`T` associated to the edge of `a ≤ b` and every map `L` of the fibre over `a` to itself that
is, followed by a functor associated to the identity edge of `a`, naturally equivalent to the
identity, the map `L ≫ T` preserves colimits indexed by the nerve of `J`. -/
theorem preservesColimitsOfShape_comp_of_isAssociatedFunctor_edgeMk {J : Type} [Category.{0} J]
    (hφ : Limits.PreservesColimitsOfShape J φ) :
    ∀ (a b : Fin 2) (g : a ⟶ b)
      (F L : (fibre (nerveMap (proj φ)) (nerveEquiv.symm a) : SSet.{0}) ⟶
        fibre (nerveMap (proj φ)) (nerveEquiv.symm a))
      (T : (fibre (nerveMap (proj φ)) (nerveEquiv.symm a) : SSet.{0}) ⟶
        fibre (nerveMap (proj φ)) (nerveEquiv.symm b)),
      IsAssociatedFunctor (nerveMap (proj φ)) (nerve.edgeMk (𝟙 a)) F →
      IsAssociatedFunctor (nerveMap (proj φ)) (nerve.edgeMk g) T →
      AreNaturallyEquivalent (L ≫ F) (𝟙 _) → PreservesColimitsOfShape (nerve J) (L ≫ T) := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro g F L T hF hT hL
    exact preservesColimitsOfShape_comp_of_fibre φ g (fibreIsoZero φ) (fibreIsoZero_hom_ι φ)
      (fibreIsoZero φ) (fibreIsoZero_hom_ι φ) (fun _ => rfl) (fun _ => rfl) (𝟭 A)
      (Functor.leftUnitor (inl φ)).inv (fun d => isCoCartesianEdge_mk₁_of_isIso _ _)
      inferInstance hF hT hL
  · intro g F L T hF hT hL
    exact preservesColimitsOfShape_comp_of_fibre φ g (fibreIsoZero φ) (fibreIsoZero_hom_ι φ)
      (fibreIsoOne φ) (fibreIsoOne_hom_ι φ) (fun _ => rfl) (fun _ => rfl) φ
      (toInr φ) (isCoCartesianEdge_toInr φ) hφ hF hT hL
  · intro g
    exact absurd (leOfHom g) (by decide)
  · intro g F L T hF hT hL
    exact preservesColimitsOfShape_comp_of_fibre φ g (fibreIsoOne φ) (fibreIsoOne_hom_ι φ)
      (fibreIsoOne φ) (fibreIsoOne_hom_ι φ) (fun _ => rfl) (fun _ => rfl) (𝟭 B)
      (Functor.leftUnitor (inr φ)).inv (fun d => isCoCartesianEdge_mk₁_of_isIso _ _)
      inferInstance hF hT hL

/-- Let `e` be an edge of the arrow from `s` to `x` that is coCartesian for the constant map
at `{*, 1}`, and `f` an edge from `s` to `t`.  If `φ` preserves colimits indexed by `J`, then
for every functor `T` associated to `f` and every map `L` from the fibre over `x` to the
fibre over `s` that is, followed by a functor `F` associated to `e`, naturally equivalent to
the identity, the map `L ≫ T` preserves colimits indexed by the nerve of `J`. -/
theorem preservesColimitsOfShape_comp_of_isAssociatedFunctor {J : Type} [Category.{0} J]
    (hφ : Limits.PreservesColimitsOfShape J φ)
    {s t x : (nerve (Fin 2)) _⦋0⦌} (e : Edge s x) (f : Edge s t)
    (he : IsCoCartesianEdge (const (NFin.pt 1) : nerve (Fin 2) ⟶ NFin.{0}) e.edge)
    {F : (fibre (nerveMap (proj φ)) s : SSet.{0}) ⟶ fibre (nerveMap (proj φ)) x}
    {T : (fibre (nerveMap (proj φ)) s : SSet.{0}) ⟶ fibre (nerveMap (proj φ)) t}
    {L : (fibre (nerveMap (proj φ)) x : SSet.{0}) ⟶ fibre (nerveMap (proj φ)) s}
    (hF : IsAssociatedFunctor (nerveMap (proj φ)) e F)
    (hT : IsAssociatedFunctor (nerveMap (proj φ)) f T)
    (hL : AreNaturallyEquivalent (L ≫ F) (𝟙 _)) :
    PreservesColimitsOfShape (nerve J) (L ≫ T) := by
  obtain ⟨a, rfl⟩ : ∃ a, s = nerveEquiv.symm a :=
    ⟨nerveEquiv s, (Equiv.symm_apply_apply _ _).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = nerveEquiv.symm b :=
    ⟨nerveEquiv t, (Equiv.symm_apply_apply _ _).symm⟩
  obtain ⟨c, rfl⟩ : ∃ c, x = nerveEquiv.symm c :=
    ⟨nerveEquiv x, (Equiv.symm_apply_apply _ _).symm⟩
  obtain ⟨ge, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
  obtain rfl : a = c := (isCoCartesianEdge_const_pt_one_mk₁_iff ge).1 he
  obtain rfl : ge = 𝟙 a := Subsingleton.elim _ _
  exact preservesColimitsOfShape_comp_of_isAssociatedFunctor_edgeMk φ hφ a b g F L T hF hT hL

/-! ### An example: three elements over two -/

/-- The monotone map from `{0 < 1 < 2}` to `{0 < 1}` that sends `0` and `1` to `0` and `2`
to `1`. -/
def squash : Fin 3 ⥤ Fin 2 :=
  Monotone.functor (f := ![0, 0, 1]) (by decide)

/-- The monotone map from `{0 < 1}` to `{0 < 1 < 2}` that sends `0` to `1` and `1` to `2`, a
section of `squash`. -/
def shift : Fin 2 ⥤ Fin 3 :=
  Monotone.functor (f := ![1, 2]) (by decide)

/-- The map `shift` is a section of `squash`. -/
theorem shift_comp_squash : shift ⋙ squash = 𝟭 (Fin 2) :=
  CategoryTheory.Functor.ext (by decide) (fun _ _ _ => Subsingleton.elim _ _)

/-- The map `shift` does not preserve the initial object. -/
theorem not_preservesColimitsOfShape_shift :
    ¬ Limits.PreservesColimitsOfShape (Discrete PEmpty.{1}) shift := by
  intro h
  have h0 : IsInitial (shift.obj (⊥ : Fin 2)) :=
    IsInitial.isInitialObj _ _ isInitialBot
  exact absurd (leOfHom (h0.to (0 : Fin 3))) (by decide)

/-- The map `squash` preserves the initial object. -/
theorem preservesColimitsOfShape_squash :
    Limits.PreservesColimitsOfShape (Discrete PEmpty.{1}) squash := by
  have : HasInitial (Fin 3) := isInitialBot.hasInitial
  have : HasInitial (Fin 2) := isInitialBot.hasInitial
  have h0 : (⊥_ (Fin 3)) = 0 := le_antisymm (leOfHom (initial.to 0)) (Fin.zero_le _)
  have h1 : IsInitial (squash.obj (⊥_ (Fin 3))) := by
    rw [h0]
    exact (isInitialBot : IsInitial (⊥ : Fin 2))
  have := preservesInitial_of_iso squash (initialIsInitial.uniqueUpToIso h1)
  exact preservesColimitsOfShape_pempty_of_preservesInitial _

/-- Over the arrow, for the collage of `squash`: there are a functor `F` associated to the
edge of the arrow, a functor `T` associated to the identity edge of `0`, and a map `L` from
the fibre over `1` to the fibre over `0` with `L ≫ F` naturally equivalent to the identity,
such that `L ≫ T` does not preserve the initial object.  Here `L` is the nerve of `shift`. -/
theorem exists_not_preservesColimitsOfShape_squash (g : (0 : Fin 2) ⟶ 1) :
    ∃ (F : (fibre (nerveMap (proj squash)) (nerveEquiv.symm (0 : Fin 2)) : SSet.{0}) ⟶
        fibre (nerveMap (proj squash)) (nerveEquiv.symm (1 : Fin 2)))
      (T : (fibre (nerveMap (proj squash)) (nerveEquiv.symm (0 : Fin 2)) : SSet.{0}) ⟶
        fibre (nerveMap (proj squash)) (nerveEquiv.symm (0 : Fin 2)))
      (L : (fibre (nerveMap (proj squash)) (nerveEquiv.symm (1 : Fin 2)) : SSet.{0}) ⟶
        fibre (nerveMap (proj squash)) (nerveEquiv.symm (0 : Fin 2))),
      IsAssociatedFunctor (nerveMap (proj squash)) (nerve.edgeMk g) F ∧
        IsAssociatedFunctor (nerveMap (proj squash)) (nerve.edgeMk (𝟙 (0 : Fin 2))) T ∧
          AreNaturallyEquivalent (L ≫ F) (𝟙 _) ∧
            ¬ PreservesColimitsOfShape (nerve (Discrete PEmpty.{1})) (L ≫ T) := by
  refine ⟨_, _, (fibreIsoOne squash).inv ≫ nerveMap shift ≫
    (fibreIsoZero squash).hom, isAssociatedFunctor_arrow squash g,
    isAssociatedFunctor_id_zero squash, ?_, fun h => ?_⟩
  · have h1 : ((fibreIsoOne squash).inv ≫ nerveMap shift ≫
        (fibreIsoZero squash).hom) ≫ (fibreIsoZero squash).inv ≫
          nerveMap squash ≫ (fibreIsoOne squash).hom = 𝟙 _ := by
      have h2 : nerveMap shift ≫ nerveMap squash =
          𝟙 (nerve (Fin 2)) := by
        rw [← nerveMap_comp', shift_comp_squash]
        ext Δ x
        rfl
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% h2, Iso.inv_hom_id]
    rw [h1]
    exact areNaturallyEquivalent_refl _
  · have h1 := PreservesColimitsOfShape.iso_comp_iso (fibreIsoOne squash)
      (fibreIsoZero squash).symm h
    have h2 : (fibreIsoOne squash).hom ≫ (((fibreIsoOne squash).inv ≫
        nerveMap shift ≫ (fibreIsoZero squash).hom) ≫ 𝟙 _) ≫
          (fibreIsoZero squash).symm.hom = nerveMap shift := by
      simp
    rw [h2] at h1
    exact not_preservesColimitsOfShape_shift ((preservesColimitsOfShape_nerve_nerveMap_iff _).1 h1)

end OrderCollage

end InfinityCat

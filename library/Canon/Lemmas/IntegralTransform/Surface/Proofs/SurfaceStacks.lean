import Canon.Bordism.Higher.ClosedTopMorphism
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.IntegralTransform.Surface.Proofs.DiagramProperties
import Canon.Lemmas.IntegralTransform.Surface.Proofs.MappingStacks
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The mapping stacks of a cut family of bordisms

For a map of prestacks `f : X ⟶ S`, a simplex of the bordism category gives the mapping stacks
over `S` out of its pieces: a functor on intervals of cuts and simplices to prestacks over `S`.
The maps in the directions of the simplex are equivalences over the animated algebras, and
adjacent intervals of cuts give fibre products by paths.  So a simplex of bordisms is a family of
composable correspondences of prestacks.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `IntegralTransform.Surface.surfaceStacks f p E`: the diagram of mapping stacks.

## Main results

* `IntegralTransform.Surface.isEquivalenceOver_surfaceStacks_map`
* `IntegralTransform.Surface.isEquivalenceOver_surfaceStacks_lift`
* `IntegralTransform.Surface.surfaceStacks_spatial`, `IntegralTransform.Surface.surfaceStacks_reindex`,
  `IntegralTransform.Surface.surfaceStacks_gamma`: strict naturality.
* `IntegralTransform.Surface.exists_isEquivalenceOver_mappingStack_morphismSpace`: the value at
  a morphism is the mapping stack out of its manifold.
* `IntegralTransform.Surface.isEquivalenceOver_surfaceStacks_disjoint`: disjoint sets of entries
  give products over the base.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack

noncomputable section

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- The singular simplicial set in the universe of the points of prestacks. -/
abbrev singular : TopCat.{0} ⥤ SSet.{u + 1} :=
  TopCat.toSSet ⋙ SSet.uliftFunctor.{u + 1, 0}

/-- Weak homotopy equivalences stay such in the larger universe. -/
theorem isWeakEquivalence_singular_map {A B : TopCat.{0}} {g : A ⟶ B}
    (hg : HigherCat.IsWeakEquivalence (TopCat.toSSet.map g)) :
    HigherCat.IsWeakEquivalence (singular.{u}.map g) :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 1} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hg))

/-- A map of mapping stacks over the base from a weak homotopy equivalence is an equivalence. -/
theorem isEquivalenceOver_mappingMap {K K' : SSet.{u + 1}} {g : K ⟶ K'}
    (hg : HigherCat.IsWeakEquivalence g) :
    IsEquivalenceOver (mappingStackOver K' f).obj.hom (mappingStackOver K f).obj.hom
      (mappingMap f g).hom.left := by
  have := animatedAlgebras.quasicategory k
  exact isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver K' f).property
    (mappingStackOver K f).property _ fun s => isWeakEquivalence_mappingMap_fibre f s hg

/-- A homotopy pushout of spaces goes to a fibre product by paths of mapping stacks. -/
theorem isEquivalenceOver_lift_mappingMap {A₀ A₁ A₂ D : SSet.{u + 1}} {i : A₀ ⟶ A₁}
    {j : A₀ ⟶ A₂} {a : A₁ ⟶ D} {b : A₂ ⟶ D} {P : SSet.{u + 1}} {p : A₁ ⟶ P} {q : A₂ ⟶ P}
    [Mono i] (sq : IsPushout i j p q) (r : P ⟶ D) (hr : HigherCat.IsWeakEquivalence r)
    (ha : p ≫ r = a) (hb : q ≫ r = b)
    (h : mappingMap f a ≫ mappingMap f i = mappingMap f b ≫ mappingMap f j) :
    IsEquivalenceOver (mappingStackOver D f).obj.hom
      (fibreProduct (mappingMap f i) (mappingMap f j)).obj.hom
      (fibreProduct.lift (mappingMap f a) (mappingMap f b) h).hom.left := by
  have := animatedAlgebras.quasicategory k
  exact isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver D f).property
    (fibreProduct (mappingMap f i) (mappingMap f j)).property _ fun s =>
      (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (mappingStackOver A₁ f).property
        (mappingStackOver A₂ f).property (mappingStackOver A₀ f).property _ _
        (congrArg InducedCategory.Hom.hom h) s).2
        (isHomotopyPullback_mappingMap_fibre f s sq r hr ha hb)

variable {n m l : ℕ} {K : Fin 1 → ℕ}

/-- **The mapping stacks over the base out of the pieces** of a simplex of the bordism
category. -/
def surfaceStacks (p : StablePBordTuple n 1 m K l) (E : Set (Fin m)) :
    (CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory))ᵒᵖ ⥤ Over S :=
  (piecesFunctor p E ⋙ singular.{u}).op ⋙ mappingFunctor f

/-- The map of mapping stacks of an inclusion of intervals of cuts. -/
abbrev cutMap (p : StablePBordTuple n 1 m K l) (E : Set (Fin m))
    (b : Over (⦋l⦌ : SimplexCategory)) {r r' : CutInterval (K 0)} (h : r ≤ r') :
    ((surfaceStacks f p E).obj (op (r', b))).left ⟶ ((surfaceStacks f p E).obj (op (r, b))).left :=
  ((surfaceStacks f p E).map (Quiver.Hom.op (X := (r, b)) (Y := (r', b)) (homOfLE h, 𝟙 b))).left

/-- The map of mapping stacks of a map of simplices. -/
abbrev simplexMap (p : StablePBordTuple n 1 m K l) (E : Set (Fin m)) (q : CutInterval (K 0))
    {a b : Over (⦋l⦌ : SimplexCategory)} (g : a ⟶ b) :
    ((surfaceStacks f p E).obj (op (q, b))).left ⟶ ((surfaceStacks f p E).obj (op (q, a))).left :=
  ((surfaceStacks f p E).map (Quiver.Hom.op (X := (q, a)) (Y := (q, b)) (𝟙 q, g))).left

/-- **The directions of the simplex act by equivalences.** -/
theorem isEquivalenceOver_surfaceStacks_map (p : StablePBordTuple n 1 m K l) (E : Set (Fin m))
    (q : CutInterval (K 0)) {a b : Over (⦋l⦌ : SimplexCategory)} (g : a ⟶ b) :
    IsEquivalenceOver ((surfaceStacks f p E).obj (op (q, b))).left.obj.hom
      ((surfaceStacks f p E).obj (op (q, a))).left.obj.hom
      (simplexMap f p E q g).hom.left :=
  isEquivalenceOver_mappingMap f
    (isWeakEquivalence_singular_map (isWeakEquivalence_piecesFunctor_map p E q g))

/-- **Cutting.** For cuts `i ≤ j ≤ j'` the mapping stack out of the piece from `i` to `j'` is the
fibre product by paths of those out of its two parts over that out of the common interval. -/
theorem isEquivalenceOver_surfaceStacks_lift (p : StablePBordTuple n 1 m K l) (E : Set (Fin m))
    (b : Over (⦋l⦌ : SimplexCategory)) {q q₁ q₂ q₀ : CutInterval (K 0)}
    (hq : q.first = q₁.first ∧ q.last = q₂.last)
    (hq₀ : q₁.last = q₀.first ∧ q₂.first = q₀.last ∧ q₀.first = q₀.last)
    (h₁ : q₁ ≤ q) (h₂ : q₂ ≤ q) (h₀₁ : q₀ ≤ q₁) (h₀₂ : q₀ ≤ q₂)
    (w : cutMap f p E b h₁ ≫ cutMap f p E b h₀₁ = cutMap f p E b h₂ ≫ cutMap f p E b h₀₂) :
    IsEquivalenceOver ((surfaceStacks f p E).obj (op (q, b))).left.obj.hom
      (fibreProduct (cutMap f p E b h₀₁) (cutMap f p E b h₀₂)).obj.hom
      (fibreProduct.lift _ _ w).hom.left := by
  let x := p.spatial b.hom.toOrderHom
  let i := q.first
  let j := q₀.first
  let j' := q.last
  have hij : i ≤ j := by
    simp only [i, j]
    rw [hq.1, ← hq₀.1]
    exact q₁.2
  have hjj' : j ≤ j' := by
    simp only [j, j']
    rw [hq₀.2.2, ← hq₀.2.1, hq.2]
    exact q₂.2
  have e : ∀ r : CutInterval (K 0), pieceAt p E (r, b) = piece x E r.first r.last := fun r =>
    (piece_spatial _ _ _ _ _).symm
  have general : ∀ {D A B C : Set (TotalInf 1 b.left.len)} (_ : D = piece x E i j')
      (_ : A = piece x E i j) (_ : B = piece x E j j') (_ : C = piece x E j j)
      (a : C(↥A, ↥D)) (c : C(↥B, ↥D)) (a₀ : C(↥C, ↥A)) (c₀ : C(↥C, ↥B))
      (_ : ∀ y, (a y).1 = y.1) (_ : ∀ y, (c y).1 = y.1) (_ : ∀ y, (a₀ y).1 = y.1)
      (_ : ∀ y, (c₀ y).1 = y.1)
      (v : mappingMap f (singular.{u}.map (TopCat.ofHom a)) ≫
          mappingMap f (singular.{u}.map (TopCat.ofHom a₀)) =
        mappingMap f (singular.{u}.map (TopCat.ofHom c)) ≫
          mappingMap f (singular.{u}.map (TopCat.ofHom c₀))),
      IsEquivalenceOver (mappingStackOver (singular.{u}.obj (TopCat.of D)) f).obj.hom
        (fibreProduct (mappingMap f (singular.{u}.map (TopCat.ofHom a₀)))
          (mappingMap f (singular.{u}.map (TopCat.ofHom c₀)))).obj.hom
        (fibreProduct.lift _ _ v).hom.left := by
    rintro D A B C rfl rfl rfl rfl a c a₀ c₀ ha hc ha₀ hc₀ v
    obtain rfl : a = ⟨Set.inclusion (piece_mono x E (le_refl i) hjj'), continuous_inclusion _⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (ha y)
    obtain rfl : c = ⟨Set.inclusion (piece_mono x E hij (le_refl j')), continuous_inclusion _⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (hc y)
    obtain rfl : a₀ = ⟨Set.inclusion (piece_mono x E hij (le_refl j)), continuous_inclusion _⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (ha₀ y)
    obtain rfl : c₀ = ⟨Set.inclusion (piece_mono x E (le_refl j) hjj'), continuous_inclusion _⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (hc₀ y)
    have sq := IsPushout.of_hasPushout (singIncl (piece_mono x E hij (le_refl j)))
      (singIncl (piece_mono x E (le_refl j) hjj'))
    let r := sq.desc (singIncl (piece_mono x E (le_refl i) hjj'))
      (singIncl (piece_mono x E hij (le_refl j')))
      ((singIncl_comp _ _).trans (singIncl_comp _ _).symm)
    have hr := isWeakEquivalence_desc_piece x E hij hjj' sq r (sq.inl_desc _ _ _)
      (sq.inr_desc _ _ _)
    have := mono_singIncl (piece_mono x E hij (le_refl j))
    have : Mono (SSet.uliftFunctor.{u + 1, 0}.map (singIncl (piece_mono x E hij (le_refl j)))) :=
      (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ he =>
        ULift.down_injective.eq_iff.1 ((mono_iff_injective _).1 inferInstance (congrArg ULift.down he))
    exact isEquivalenceOver_lift_mappingMap f (sq.map SSet.uliftFunctor.{u + 1, 0}) _
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
        ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 1} r).2
          ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hr)))
      ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
        (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inl_desc _ _ _)))
      ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
        (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inr_desc _ _ _))) v
  have hid : ∀ y : TotalInf 1 b.left.len,
      TotalInf.map (𝟙 b : b ⟶ b).left.toOrderHom y = y := fun y =>
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id y.2.2))
  exact general (e q) ((e q₁).trans (by simp only [i, j]; rw [hq.1, hq₀.1]))
    ((e q₂).trans (by simp only [j, j']; rw [hq.2, hq₀.2.1, hq₀.2.2]))
    ((e q₀).trans (by simp only [j]; rw [← hq₀.2.2]))
    ((piecesFunctor p E).map (X := (q₁, b)) (Y := (q, b)) (homOfLE h₁, 𝟙 b)).hom
    ((piecesFunctor p E).map (X := (q₂, b)) (Y := (q, b)) (homOfLE h₂, 𝟙 b)).hom
    ((piecesFunctor p E).map (X := (q₀, b)) (Y := (q₁, b)) (homOfLE h₀₁, 𝟙 b)).hom
    ((piecesFunctor p E).map (X := (q₀, b)) (Y := (q₂, b)) (homOfLE h₀₂, 𝟙 b)).hom
    (fun _ => hid _) (fun _ => hid _) (fun _ => hid _) (fun _ => hid _) w

/-- The mapping stacks of a pulled back simplex are those of the simplex. -/
theorem surfaceStacks_spatial {l' : ℕ} (g : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌)
    (p : StablePBordTuple n 1 m K l) (E : Set (Fin m)) :
    surfaceStacks f (p.spatial g.toOrderHom) E =
      (Functor.prod (𝟭 (CutInterval (K 0))) (Over.map g)).op ⋙ surfaceStacks f p E := by
  rw [surfaceStacks, piecesFunctor_spatial]
  rfl

/-- The mapping stacks of a simplex with selected cuts are those of the selected cuts. -/
theorem surfaceStacks_reindex {K' : Fin 1 → ℕ}
    (g : ∀ i : Fin 1, Fin (K' i + 1) →o Fin (K i + 1)) (p : StablePBordTuple n 1 m K l)
    (E : Set (Fin m)) :
    surfaceStacks f (p.reindex g) E =
      (Functor.prod (CutInterval.reindex (g 0)).monotone.functor
        (𝟭 (Over (⦋l⦌ : SimplexCategory)))).op ⋙ surfaceStacks f p E := by
  rw [surfaceStacks, piecesFunctor_reindex]
  rfl

/-- Unions of entries do not change the mapping stacks of the entries joined. -/
theorem surfaceStacks_gamma {m' : ℕ} (g : Fin (m + 1) → Fin (m' + 1))
    (p : StablePBordTuple n 1 m K l) (E : Set (Fin m')) :
    surfaceStacks f (p.gamma g) E = surfaceStacks f p {β | ∃ γ ∈ E, g β.succ = γ.succ} := by
  rw [surfaceStacks, piecesFunctor_gamma]
  rfl

/-- The inclusion of the pieces of some of the entries. -/
def pieceIncl (p : StablePBordTuple n 1 m K l) {E E' : Set (Fin m)} (h : E ⊆ E')
    (a : CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory)) :
    TopCat.of (pieceAt p E a) ⟶ TopCat.of (pieceAt p E' a) :=
  TopCat.ofHom ⟨Set.inclusion (Set.preimage_mono (Set.inter_subset_inter_left _
    (Set.biUnion_subset_biUnion_left h))), continuous_inclusion _⟩

/-- **Disjoint unions.** For disjoint sets of entries the mapping stack out of the piece of their
union is the product over the base of those out of their pieces. -/
theorem isEquivalenceOver_surfaceStacks_disjoint (p : StablePBordTuple n 1 m K l)
    {E E' : Set (Fin m)} (hE : Disjoint E E')
    (a : CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory)) :
    IsEquivalenceOver (mappingStackOver (singular.{u}.obj (TopCat.of (pieceAt p (E ∪ E') a))) f).obj.hom
      (fibreProduct (mappingStackOver.proj (singular.{u}.obj (TopCat.of (pieceAt p E a))) f)
        (mappingStackOver.proj (singular.{u}.obj (TopCat.of (pieceAt p E' a))) f)).obj.hom
      (fibreProduct.lift
        (mappingMap f (singular.{u}.map (pieceIncl p (Set.subset_union_left (t := E')) a)))
        (mappingMap f (singular.{u}.map (pieceIncl p (Set.subset_union_right (s := E)) a)))
        ((mappingMap_proj f _).trans (mappingMap_proj f _).symm)).hom.left := by
  have := animatedAlgebras.quasicategory k
  let x := p.spatial a.2.hom.toOrderHom
  let i := a.1.first
  let j := a.1.last
  have e : ∀ T : Set (Fin m), pieceAt p T a = piece x T i j := fun T =>
    (piece_spatial _ _ _ _ _).symm
  have general : ∀ {D A B : Set (TotalInf 1 a.2.left.len)}
      (_ : D = piece x E i j ∪ piece x E' i j) (_ : A = piece x E i j) (_ : B = piece x E' i j)
      (c : C(↥A, ↥D)) (c' : C(↥B, ↥D)) (_ : ∀ y, (c y).1 = y.1) (_ : ∀ y, (c' y).1 = y.1),
      IsEquivalenceOver (mappingStackOver (singular.{u}.obj (TopCat.of D)) f).obj.hom
        (fibreProduct (mappingStackOver.proj (singular.{u}.obj (TopCat.of A)) f)
          (mappingStackOver.proj (singular.{u}.obj (TopCat.of B)) f)).obj.hom
        (fibreProduct.lift (mappingMap f (singular.{u}.map (TopCat.ofHom c)))
          (mappingMap f (singular.{u}.map (TopCat.ofHom c')))
          ((mappingMap_proj f _).trans (mappingMap_proj f _).symm)).hom.left := by
    rintro D A B rfl rfl rfl c c' hc hc'
    obtain rfl : c = ⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (hc y)
    obtain rfl : c' = ⟨Set.inclusion Set.subset_union_right, continuous_inclusion _⟩ :=
      ContinuousMap.ext fun y => Subtype.ext (hc' y)
    have sq := IsPushout.of_hasPushout
      (singIncl (Set.inter_subset_left : piece x E i j ∩ piece x E' i j ⊆ piece x E i j))
      (singIncl (Set.inter_subset_right : piece x E i j ∩ piece x E' i j ⊆ piece x E' i j))
    let r := sq.desc (singIncl Set.subset_union_left) (singIncl Set.subset_union_right)
      ((singIncl_comp _ _).trans (singIncl_comp _ _).symm)
    have hr := isWeakEquivalence_desc_disjoint x hE a.1.2 sq r (sq.inl_desc _ _ _)
      (sq.inr_desc _ _ _)
    have := mono_singIncl
      (Set.inter_subset_left : piece x E i j ∩ piece x E' i j ⊆ piece x E i j)
    have : Mono (SSet.uliftFunctor.{u + 1, 0}.map (singIncl
        (Set.inter_subset_left : piece x E i j ∩ piece x E' i j ⊆ piece x E i j))) :=
      (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ he =>
        ULift.down_injective.eq_iff.1
          ((mono_iff_injective _).1 inferInstance (congrArg ULift.down he))
    have h₀ : ∀ c, IsEmpty ((SSet.uliftFunctor.{u + 1, 0}.obj (TopCat.toSSet.obj
        (TopCat.of ↥(piece x E i j ∩ piece x E' i j)))).obj c) := fun c => ⟨fun σ => by
      obtain ⟨y, hy⟩ := (TopCat.of ↥(piece x E i j ∩ piece x E' i j)).toSSetObjEquiv c σ.down
        (Classical.arbitrary _)
      exact (disjoint_piece x hE i j i j).ne_of_mem hy.1 hy.2 rfl⟩
    exact isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property
      (fibreProduct (mappingStackOver.proj _ f) (mappingStackOver.proj _ f)).property _ fun s =>
      (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (mappingStackOver _ f).property
        (mappingStackOver _ f).property S.property _ _
        (congrArg InducedCategory.Hom.hom ((mappingMap_proj f _).trans (mappingMap_proj f _).symm))
        s).2
        (isHomotopyPullback_proj_fibre_of_isEmpty f s h₀
          (sq.map SSet.uliftFunctor.{u + 1, 0}) _
          ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
            ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 1} r).2
              ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hr)))
          ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
            (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inl_desc _ _ _)))
          ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
            (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inr_desc _ _ _))))
  exact general ((e _).trans (piece_union_entries x E E' i j)) (e E) (e E') _ _
    (fun _ => rfl) (fun _ => rfl)

/-- The piece between the first and the last cut of all entries is the whole manifold. -/
theorem piece_univ_full (p : StablePBordTuple n 1 m K l) :
    piece p Set.univ 0 (Fin.last (K 0)) = ⋃ β, p.1.2 β := by
  rw [piece, Set.biUnion_univ]
  refine Set.inter_eq_left.2 (Set.iUnion_subset fun β x hx => ?_)
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr β
  rw [← hM] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have h := σ.subset_box y hy 0
  rw [hI] at h
  exact h

/-- The mapping stack out of the manifold of a morphism of structured bordisms is the value of the
diagram at all its cuts. -/
theorem exists_isEquivalenceOver_mappingStack_morphismSpace {T : Type} [TopologicalSpace T]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {E : T → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (Bundle.TotalSpace G E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle G E] [VectorBundle ℝ G E] (p : PBordStrGamma.Morphism n G E)
    (q : CutInterval 1) (hq : q.first = 0 ∧ q.last = Fin.last 1) :
    ∃ φ : ((surfaceStacks f (StableStrTuple.forget p) Set.univ).obj
          (op (q, Over.mk (𝟙 (⦋0⦌ : SimplexCategory))))).left.obj ⟶
        (mappingStackOver (singular.{u}.obj (PBordStrGamma.morphismSpace p)) f).obj,
      IsEquivalenceOver ((surfaceStacks f (StableStrTuple.forget p) Set.univ).obj
          (op (q, Over.mk (𝟙 (⦋0⦌ : SimplexCategory))))).left.obj.hom
        (mappingStackOver (singular.{u}.obj (PBordStrGamma.morphismSpace p)) f).obj.hom φ.left := by
  have h : (GraphInf.support G E (p.1.2 0) : Set (TotalInf 1 0)) =
      pieceAt (StableStrTuple.forget p) Set.univ (q, Over.mk (𝟙 (⦋0⦌ : SimplexCategory))) := by
    show _ = _ ⁻¹' piece (StableStrTuple.forget p) Set.univ q.first q.last
    rw [hq.1, hq.2]
    refine Eq.trans ?_ (congrArg (_ ⁻¹' ·) (piece_univ_full (StableStrTuple.forget p))).symm
    ext x
    have hx : TotalInf.map (Over.mk (𝟙 (⦋0⦌ : SimplexCategory))).hom.toOrderHom x = x :=
      Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id x.2.2))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Set.mem_preimage, hx]
      exact Set.mem_iUnion_of_mem 0 h
    · rw [Set.mem_preimage, hx, Set.mem_iUnion] at h
      obtain ⟨β, hβ⟩ := h
      obtain rfl : β = 0 := Subsingleton.elim _ _
      exact hβ
  let e := singular.{u}.mapIso (TopCat.isoOfHomeo (X := PBordStrGamma.morphismSpace p)
    (Y := TopCat.of (pieceAt (StableStrTuple.forget p) Set.univ
      (q, Over.mk (𝟙 (⦋0⦌ : SimplexCategory))))) (Homeomorph.setCongr h))
  exact ⟨(mappingMap f e.hom).hom,
    isEquivalenceOver_mappingMap f (@isWeakEquivalence_of_isIso _ _ e.hom (Iso.isIso_hom e))⟩

end IntegralTransform.Surface

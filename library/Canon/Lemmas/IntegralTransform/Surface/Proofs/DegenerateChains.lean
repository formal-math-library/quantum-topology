import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainEdges

/-!
# Chains of bordisms without cuts

Where all the cuts of a simplex of bordisms have the same interval, the pieces between any two
cuts are the same.  In a chain of simplices an entry that is the union of the entries over it then
has the mapping stack of the union: one entry gives an equivalence, two disjoint ones a product
over the base, and none the base.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `IntegralTransform.Surface.HasEqualCuts I`: all intervals of a family are the same.

## Main results

* `IntegralTransform.Surface.BordChain.isEquivalenceOver_chainStacks_map_of_hasEqualCuts`
* `IntegralTransform.Surface.BordChain.isEquivalenceOver_chainStacks_lift_of_disjoint`
* `IntegralTransform.Surface.BordChain.isEquivalenceOver_chainStacks_lift_pair`
* `IntegralTransform.Surface.BordChain.isEquivalenceOver_chainStacks_proj`
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface

section Cuts

variable {k k' l l' : ℕ}

/-- All intervals of a family of intervals are the first one. -/
def HasEqualCuts (I : IntSimplex k l) : Prop :=
  ∀ i, I.a i = I.a 0 ∧ I.b i = I.b 0

/-- A single interval is equal to itself. -/
theorem hasEqualCuts_zero (I : IntSimplex 0 l) : HasEqualCuts I := fun i => by
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨rfl, rfl⟩

/-- Selected intervals of equal ones are equal. -/
theorem HasEqualCuts.reindex {I : IntSimplex k l} (h : HasEqualCuts I)
    (g : Fin (k' + 1) →o Fin (k + 1)) : HasEqualCuts (I.reindex g) := fun i =>
  ⟨(h (g i)).1.trans (h (g 0)).1.symm, (h (g i)).2.trans (h (g 0)).2.symm⟩

/-- Equal intervals stay so over another extended simplex. -/
theorem HasEqualCuts.spatial {I : IntSimplex k l} (h : HasEqualCuts I)
    (g : Fin (l' + 1) → Fin (l + 1)) : HasEqualCuts (I.spatial g) := fun i =>
  ⟨funext fun _ => congrFun (h i).1 _, funext fun _ => congrFun (h i).2 _⟩

/-- With equal intervals the families of intervals between any two are the same. -/
theorem HasEqualCuts.slab_eq {I : IntSimplex k l} (h : HasEqualCuts I) (i j i' j' : Fin (k + 1)) :
    slab I i j = slab I i' j' := by
  simp only [slab, (h i).1, (h i').1, (h j).2, (h j').2]

/-- With equal intervals the pieces between any two cuts are the same. -/
theorem HasEqualCuts.piece_eq {n m : ℕ} {K : Fin 1 → ℕ} {p : StablePBordTuple n 1 m K l}
    (h : HasEqualCuts (p.1.1 0)) (S : Set (Fin m)) (i j i' j' : Fin (K 0 + 1)) :
    piece p S i j = piece p S i' j' := by
  rw [piece, piece, h.slab_eq i j i' j']

end Cuts

namespace ChainEntry

variable {N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}}

/-- The position itself is the only one over it at its own index. -/
theorem sel_diag (l : Fin (N + 1)) (i : Fin (V.obj l).card) :
    (⟨l, l, le_rfl, i⟩ : ChainEntry V).sel = {i} := by
  ext β
  show V.map (𝟙 l) β = some i ↔ _
  rw [congrFun (V.map_id l) β]
  exact Option.some_inj

/-- The positions that go to one at the same index are themselves. -/
theorem preimage_rfl (l : Fin (N + 1)) (T : Set (Fin (V.obj l).card)) :
    {β | ∃ γ ∈ T, V.map (homOfLE (le_refl l)) β = some γ} = T := by
  ext β
  show (∃ γ ∈ T, V.map (𝟙 l) β = some γ) ↔ _
  rw [congrFun (V.map_id l) β]
  exact ⟨fun ⟨γ, h, e⟩ => Option.some.inj e ▸ h, fun h => ⟨β, h, rfl⟩⟩

/-- When only its entry goes from the last index of the smaller of two entries to the larger,
the positions of the larger are those that go to the positions of the smaller. -/
theorem sel_eq_preimage_of_unique {x y : ChainEntry V} (h : x ≤ y)
    (hu : ∀ γ, V.map (homOfLE h.2.1) γ = some y.entry → γ = x.entry) :
    y.sel = {β | ∃ γ ∈ x.sel, V.map (homOfLE h.1) β = some γ} := by
  ext β
  refine ⟨fun hβ => ?_, fun ⟨γ, hγ, e⟩ => sel_map h e hγ⟩
  change V.map (homOfLE h.1 ≫ homOfLE x.le ≫ homOfLE h.2.1) β = some y.entry at hβ
  rw [V.map_comp, V.map_comp] at hβ
  obtain ⟨γ, e, hγ⟩ := Option.bind_eq_some_iff.1 hβ
  obtain ⟨δ, e', hδ⟩ := Option.bind_eq_some_iff.1 hγ
  exact ⟨γ, e'.trans (congrArg some (hu δ hδ)), e⟩

/-- For two entries with the same last index and entry, the positions of the larger are those
that go to the positions of the smaller. -/
theorem sel_eq_preimage {x y : ChainEntry V} (h : x ≤ y) (hlast : x.last = y.last) :
    y.sel = {β | ∃ γ ∈ x.sel, V.map (homOfLE h.1) β = some γ} := by
  obtain ⟨l, b, hlb, j⟩ := x
  obtain ⟨l', b', hlb', j'⟩ := y
  obtain rfl : b = b' := hlast
  refine sel_eq_preimage_of_unique h fun γ hγ => ?_
  exact Option.some.inj (((congrFun (V.map_id b) γ).symm.trans hγ).trans
    (h.2.2.symm.trans (congrFun (V.map_id b) j)))

end ChainEntry

/-- The singular simplicial set of an empty space has no simplices. -/
theorem isEmpty_singular_obj {A : Type} [TopologicalSpace A] [IsEmpty A] (c : SimplexCategoryᵒᵖ) :
    IsEmpty ((singular.{u}.obj (TopCat.of A)).obj c) :=
  ⟨fun σ => IsEmpty.false (α := A)
    ((TopCat.of A).toSSetObjEquiv c σ.down (Classical.arbitrary _))⟩

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- Two disjoint subspaces open in their union give a product over the base. -/
theorem isHomotopyPullback_spaceMap_proj_fibre {T : Type} [TopologicalSpace T] {A B D : Set T}
    (hD : D = A ∪ B) (hAB : Disjoint A B) (hA : IsOpen (Subtype.val ⁻¹' A : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set D)) {a : C(↥A, ↥D)} {b : C(↥B, ↥D)}
    (ha : ∀ y, (a y).1 = y.1) (hb : ∀ y, (b y).1 = y.1) (s : (animatedAlgebras k) _⦋0⦌) :
    IsHomotopyPullback (fibreOverMap (spaceMap f a).hom s) (fibreOverMap (spaceMap f b).hom s)
      (fibreOverMap (mappingStackOver.proj (singular.{u}.obj (TopCat.of ↥A)) f).hom s)
      (fibreOverMap (mappingStackOver.proj (singular.{u}.obj (TopCat.of ↥B)) f).hom s) := by
  let i : C(↥(A ∩ B), ↥A) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  let j : C(↥(A ∩ B), ↥B) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
  have : IsEmpty ↥(A ∩ B) := isEmpty_coe_sort.2 hAB.inter_eq
  have h := isHomotopyPullback_spaceMap_fibre_union f hD rfl hA hB (a := a) (b := b) (i := i)
    (j := j) ha hb (fun _ => rfl) (fun _ => rfl) s
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_proj_fibre_of_isEmpty f s
      (K := singular.{u}.obj (TopCat.of ↥(A ∩ B))) fun c => isEmpty_singular_obj c)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_ h.w ?_).1 h
  · refine (pathFibreProduct.fibreMap_comp _ _ s).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
    congr 1
    exact congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom (mappingMap_proj f _))
  · refine (pathFibreProduct.fibreMap_comp _ _ s).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
    congr 1
    exact congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom (mappingMap_proj f _))
  · exact pathFibreProduct.fibreMap_comm (congrArg InducedCategory.Hom.hom
      ((mappingMap_proj f _).trans (mappingMap_proj f _).symm)) s

/-- **Products of stacks up to weak equivalence.** If two spaces map by weak homotopy
equivalences to disjoint open parts of a space that cover it, maps out of the whole space are the
product over the base of the maps out of the two. -/
theorem isEquivalenceOver_lift_proj_union {T : Type} [TopologicalSpace T] {A B D : Set T}
    (hD : D = A ∪ B) (hAB : Disjoint A B) (hA : IsOpen (Subtype.val ⁻¹' A : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set D)) {A₁ B₁ : Type} [TopologicalSpace A₁]
    [TopologicalSpace B₁] {a : C(A₁, ↥D)} {b : C(B₁, ↥D)} {φ : C(A₁, ↥A)} {ψ : C(B₁, ↥B)}
    (hφ : ∀ y, (a y).1 = (φ y).1) (hψ : ∀ y, (b y).1 = (ψ y).1)
    (hφ' : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)))
    (hψ' : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom ψ)))
    (w : spaceMap f a ≫ mappingStackOver.proj _ f = spaceMap f b ≫ mappingStackOver.proj _ f) :
    IsEquivalenceOver (mappingStackOver (singular.{u}.obj (TopCat.of ↥D)) f).obj.hom
      (fibreProduct (mappingStackOver.proj (singular.{u}.obj (TopCat.of A₁)) f)
        (mappingStackOver.proj (singular.{u}.obj (TopCat.of B₁)) f)).obj.hom
      (fibreProduct.lift (spaceMap f a) (spaceMap f b) w).hom.left := by
  have := animatedAlgebras.quasicategory k
  let a₀ : C(↥A, ↥D) := ⟨inclusion (hD ▸ subset_union_left), continuous_inclusion _⟩
  let b₀ : C(↥B, ↥D) := ⟨inclusion (hD ▸ subset_union_right), continuous_inclusion _⟩
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property
    (fibreProduct (mappingStackOver.proj _ f) (mappingStackOver.proj _ f)).property _ fun s =>
      (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (mappingStackOver _ f).property
        (mappingStackOver _ f).property S.property _ _
        (congrArg InducedCategory.Hom.hom w) s).2 ?_
  have h₀ := isHomotopyPullback_spaceMap_proj_fibre f hD hAB hA hB (a := a₀) (b := b₀)
    (fun _ => rfl) (fun _ => rfl) s
  have e : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (x : C(P, Q))
      (y : C(Q, ↥D)), fibreOverMap (spaceMap f y).hom s ≫ fibreOverMap (spaceMap f x).hom s =
        fibreOverMap (spaceMap f (y.comp x)).hom s := by
    intro P Q _ _ x y
    rw [spaceMap, spaceMap, spaceMap, TopCat.ofHom_comp, Functor.map_comp, mappingMap_comp]
    exact (pathFibreProduct.fibreMap_comp _ _ s).symm
  have e' : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (x : C(P, Q)),
      fibreOverMap (spaceMap f x).hom s ≫
          fibreOverMap (mappingStackOver.proj (singular.{u}.obj (TopCat.of P)) f).hom s =
        fibreOverMap (mappingStackOver.proj (singular.{u}.obj (TopCat.of Q)) f).hom s ≫ 𝟙 _ := by
    intro P Q _ _ x
    refine (pathFibreProduct.fibreMap_comp _ _ s).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    congr 1
    exact congrArg CommaMorphism.left (congrArg InducedCategory.Hom.hom (mappingMap_proj f _))
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_spaceMap_fibre f s hφ') (isWeakEquivalence_spaceMap_fibre f s hψ')
    (isWeakEquivalence_id _) ?_ ?_ (e' φ).symm (e' ψ).symm h₀.w
    (pathFibreProduct.fibreMap_comm (congrArg InducedCategory.Hom.hom w) s)).1 h₀
  · rw [e, Category.id_comp]
    rw [show a₀.comp φ = a from ContinuousMap.ext fun y => Subtype.ext (hφ y).symm]
  · rw [e, Category.id_comp]
    rw [show b₀.comp ψ = b from ContinuousMap.ext fun y => Subtype.ext (hψ y).symm]

namespace BordChain

variable {n N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V)

/-- **Without cuts, maps that keep the entries go to equivalences.** -/
theorem isEquivalenceOver_chainStacks_map_of_hasEqualCuts {x y : ChainEntry V} (φ : x ⟶ y)
    (hy : HasEqualCuts ((C.tuple y.first).1.1 0))
    (hsel : y.sel = {β | ∃ γ ∈ x.sel, V.map (homOfLE (leOfHom φ).1) β = some γ}) :
    IsEquivalenceOver ((chainStacks f C).obj (op y)).left.obj.hom
      ((chainStacks f C).obj (op x)).left.obj.hom ((chainStacks f C).map φ.op).left.hom.left :=
  isEquivalenceOver_mappingMap f (isWeakEquivalence_singular_map
    (C.isWeakEquivalence_toPiece (leOfHom φ).1 hsel (Fin.zero_le _) (hy.piece_eq _ _ _ _ _)
      (C.subset_eq_spanSpace y) (C.pieces.map φ).hom fun _ => rfl))

/-- **Without cuts, disjoint unions go to products over the base.** -/
theorem isEquivalenceOver_chainStacks_lift_of_disjoint {x₁ x₂ y : ChainEntry V} (φ₁ : x₁ ⟶ y)
    (φ₂ : x₂ ⟶ y) (hy : HasEqualCuts ((C.tuple y.first).1.1 0))
    {T₁ T₂ : Set (Fin (V.obj y.first).card)}
    (hT₁ : T₁ = {β | ∃ γ ∈ x₁.sel, V.map (homOfLE (leOfHom φ₁).1) β = some γ})
    (hT₂ : T₂ = {β | ∃ γ ∈ x₂.sel, V.map (homOfLE (leOfHom φ₂).1) β = some γ})
    (hsel : y.sel = T₁ ∪ T₂) (hdisj : Disjoint T₁ T₂) :
    IsEquivalenceOver ((chainStacks f C).obj (op y)).left.obj.hom
      (fibreProduct ((chainStacks f C).obj (op x₁)).hom
        ((chainStacks f C).obj (op x₂)).hom).obj.hom
      (fibreProduct.lift ((chainStacks f C).map φ₁.op).left ((chainStacks f C).map φ₂.op).left
        ((Over.w _).trans (Over.w _).symm)).hom.left := by
  let p := C.tuple y.first
  let j := (C.operator y.le).toOrderHom 0
  have hD : C.subset y = piece p T₁ 0 j ∪ piece p T₂ 0 j := by
    rw [C.subset_eq_spanSpace, spanSpace, hsel, piece_union_entries]
  have hopen : ∀ {P Q : Set (Fin (V.obj y.first).card)} (_ : Disjoint P Q)
      (_ : C.subset y = piece p P 0 j ∪ piece p Q 0 j),
      IsOpen (Subtype.val ⁻¹' piece p P 0 j : Set (C.subset y)) := fun hPQ e => by
    rw [e]
    exact isOpen_piece_preimage_union p hPQ (Fin.zero_le _)
  have part : ∀ {x : ChainEntry V} (φ : x ⟶ y) {P : Set (Fin (V.obj y.first).card)}
      (_ : P = {β | ∃ γ ∈ x.sel, V.map (homOfLE (leOfHom φ).1) β = some γ}),
      ∃ ψ : C(↥(C.subset x), ↥(piece p P 0 j)),
        (∀ z, ((C.pieces.map φ).hom z).1 = (ψ z).1) ∧
          HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom ψ)) := by
    intro x φ P hP
    have e := hy.piece_eq P ((C.operator (leOfHom φ).1).toOrderHom 0)
      ((C.operator ((leOfHom φ).1.trans x.le)).toOrderHom 0) 0 j
    have eS : C.subset x =
        TotalInf.map (C.operator (leOfHom φ).1).toOrderHom ⁻¹' piece p P 0 j := by
      rw [C.subset_eq_spanSpace, C.spanSpace_eq_preimage (leOfHom φ).1 x.le, ← hP, e]
    refine ⟨⟨fun z => ⟨((C.pieces.map φ).hom z).1, (Set.ext_iff.1 eS z.1).1 z.2⟩,
      (continuous_subtype_val.comp (C.pieces.map φ).hom.continuous).subtype_mk _⟩, fun _ => rfl,
      C.isWeakEquivalence_toPiece (leOfHom φ).1 hP (Fin.zero_le j) e rfl _ fun _ => rfl⟩
  obtain ⟨ψ₁, h₁, h₁'⟩ := part φ₁ hT₁
  obtain ⟨ψ₂, h₂, h₂'⟩ := part φ₂ hT₂
  exact isEquivalenceOver_lift_proj_union f hD (disjoint_piece p hdisj _ _ _ _) (hopen hdisj hD)
    (hopen hdisj.symm (hD.trans (union_comm _ _))) h₁ h₂ h₁' h₂' _

/-- **Without cuts, the stack at an entry with two positions over it at the first index is the
product over the base of the stacks at the two positions.** -/
theorem isEquivalenceOver_chainStacks_lift_pair (y : ChainEntry V)
    (hy : HasEqualCuts ((C.tuple y.first).1.1 0)) {i₁ i₂ : Fin (V.obj y.first).card}
    (hi : i₁ ≠ i₂) (hsel : y.sel = {i₁, i₂})
    (φ₁ : (⟨y.first, y.first, le_rfl, i₁⟩ : ChainEntry V) ⟶ y)
    (φ₂ : (⟨y.first, y.first, le_rfl, i₂⟩ : ChainEntry V) ⟶ y) :
    IsEquivalenceOver ((chainStacks f C).obj (op y)).left.obj.hom
      (fibreProduct ((chainStacks f C).obj (op ⟨y.first, y.first, le_rfl, i₁⟩)).hom
        ((chainStacks f C).obj (op ⟨y.first, y.first, le_rfl, i₂⟩)).hom).obj.hom
      (fibreProduct.lift ((chainStacks f C).map φ₁.op).left ((chainStacks f C).map φ₂.op).left
        ((Over.w _).trans (Over.w _).symm)).hom.left :=
  C.isEquivalenceOver_chainStacks_lift_of_disjoint f φ₁ φ₂ hy (T₁ := {i₁}) (T₂ := {i₂})
    ((ChainEntry.sel_diag _ i₁).symm.trans (ChainEntry.preimage_rfl _ _).symm)
    ((ChainEntry.sel_diag _ i₂).symm.trans (ChainEntry.preimage_rfl _ _).symm)
    (hsel.trans (insert_eq i₁ {i₂})) (disjoint_singleton.2 hi)

/-- **An entry with nothing over it goes to the base.** -/
theorem isEquivalenceOver_chainStacks_proj (y : ChainEntry V) (hsel : y.sel = ∅) :
    IsEquivalenceOver ((chainStacks f C).obj (op y)).left.obj.hom S.obj.hom
      ((chainStacks f C).obj (op y)).hom.hom.left := by
  have := animatedAlgebras.quasicategory k
  have : IsEmpty ↥(C.subset y) := isEmpty_coe_sort.2 (by
    rw [C.subset_eq_spanSpace, spanSpace, piece, hsel, biUnion_empty, empty_inter])
  exact isEquivalenceOver_of_isWeakEquivalence_fibres
    (mappingStackOver (singular.{u}.obj (TopCat.of ↥(C.subset y))) f).property S.property _
    fun s => isWeakEquivalence_proj_fibre_of_isEmpty f s
      (K := singular.{u}.obj (TopCat.of ↥(C.subset y))) fun c => isEmpty_singular_obj c

end BordChain

end IntegralTransform.Surface

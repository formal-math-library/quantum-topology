import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainStacks
import Canon.Lemmas.IntegralTransform.Surface.Proofs.PieceFamilies

/-!
# Cartesian squares of the mapping stacks of a chain

For indices `l' ≤ l ≤ b ≤ b'` of a chain of simplices of bordisms, the piece over `[l', b']` is
glued from that over `[l', b]` and that over `[l, b']` along that over `[l, b]`, the latter two
being pulled back along the operator from the `l'`-th simplex to the `l`-th.  So the mapping
stacks form a fibre product by paths: the correspondences of a chain compose by base change.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `IntegralTransform.Surface.isEquivalenceOver_lift_pullback_union`: gluing after pulling back.
* `IntegralTransform.Surface.BordChain.isEquivalenceOver_lift_span`: the squares of a chain.
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface

/-- Overlapping families of intervals meet in the middle one. -/
theorem piece_inter_overlap {n m l : ℕ} {K : Fin 1 → ℕ} (p : StablePBordTuple n 1 m K l)
    (S : Set (Fin m)) {i i' j j' : Fin (K 0 + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    piece p S i j ∩ piece p S i' j' = piece p S i' j := by
  ext x
  exact ⟨fun h => ⟨h.1.1, h.2.2.1, h.1.2.2⟩, fun h => ⟨piece_mono p S hi le_rfl h,
    piece_mono p S le_rfl hj h⟩⟩

/-- Overlapping families of intervals cover their union. -/
theorem piece_union_overlap {n m l : ℕ} {K : Fin 1 → ℕ} (p : StablePBordTuple n 1 m K l)
    (S : Set (Fin m)) {i i' j j' : Fin (K 0 + 1)} (hi : i ≤ i') (h : i' ≤ j) (hj : j ≤ j') :
    piece p S i j ∪ piece p S i' j' = piece p S i j' :=
  subset_antisymm (union_subset (piece_mono p S le_rfl hj) (piece_mono p S hi le_rfl))
    ((piece_union p S (hi.trans h) hj).symm.subset.trans
      (union_subset_union subset_rfl (piece_mono p S h le_rfl)))

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- The map of mapping stacks of a map of spaces. -/
abbrev spaceMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (φ : C(A, B)) :
    mappingStackOver (singular.{u}.obj (TopCat.of B)) f ⟶
      mappingStackOver (singular.{u}.obj (TopCat.of A)) f :=
  mappingMap f (singular.{u}.map (TopCat.ofHom φ))

/-- Maps of spaces that commute give maps of mapping stacks that commute. -/
theorem spaceMap_comm {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {a : C(A, D)} {b : C(B, D)} {i : C(C, A)}
    {j : C(C, B)} (h : a.comp i = b.comp j) :
    spaceMap f a ≫ spaceMap f i = spaceMap f b ≫ spaceMap f j := by
  rw [← mappingMap_comp, ← mappingMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, h]

/-- A map of spaces that is a weak homotopy equivalence goes to one on the fibres. -/
theorem isWeakEquivalence_spaceMap_fibre (s : (animatedAlgebras k) _⦋0⦌) {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B] {φ : C(A, B)}
    (h : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ))) :
    HigherCat.IsWeakEquivalence (fibreOverMap (spaceMap f φ).hom s) :=
  isWeakEquivalence_mappingMap_fibre f s (isWeakEquivalence_singular_map h)

/-- Two subspaces open in their union glue. -/
theorem isHomotopyPullback_spaceMap_fibre_union {T : Type} [TopologicalSpace T] {A B D C : Set T}
    (hD : D = A ∪ B) (hC : C = A ∩ B) (hA : IsOpen (Subtype.val ⁻¹' A : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set D)) {a : C(↥A, ↥D)} {b : C(↥B, ↥D)} {i : C(↥C, ↥A)}
    {j : C(↥C, ↥B)} (ha : ∀ y, (a y).1 = y.1) (hb : ∀ y, (b y).1 = y.1)
    (hi : ∀ y, (i y).1 = y.1) (hj : ∀ y, (j y).1 = y.1) (s : (animatedAlgebras k) _⦋0⦌) :
    IsHomotopyPullback (fibreOverMap (spaceMap f a).hom s) (fibreOverMap (spaceMap f b).hom s)
      (fibreOverMap (spaceMap f i).hom s) (fibreOverMap (spaceMap f j).hom s) := by
  subst hD hC
  obtain rfl : a = ⟨inclusion subset_union_left, continuous_inclusion _⟩ :=
    ContinuousMap.ext fun y => Subtype.ext (ha y)
  obtain rfl : b = ⟨inclusion subset_union_right, continuous_inclusion _⟩ :=
    ContinuousMap.ext fun y => Subtype.ext (hb y)
  obtain rfl : i = ⟨inclusion inter_subset_left, continuous_inclusion _⟩ :=
    ContinuousMap.ext fun y => Subtype.ext (hi y)
  obtain rfl : j = ⟨inclusion inter_subset_right, continuous_inclusion _⟩ :=
    ContinuousMap.ext fun y => Subtype.ext (hj y)
  have := mono_singIncl (inter_subset_left : A ∩ B ⊆ A)
  have : Mono (SSet.uliftFunctor.{u + 1, 0}.map (singIncl (inter_subset_left : A ∩ B ⊆ A))) :=
    (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ he =>
      ULift.down_injective.eq_iff.1 ((mono_iff_injective _).1 inferInstance (congrArg ULift.down he))
  have sq := IsPushout.of_hasPushout (singIncl (inter_subset_left : A ∩ B ⊆ A))
    (singIncl (inter_subset_right : A ∩ B ⊆ B))
  let r := sq.desc (singIncl subset_union_left) (singIncl subset_union_right) rfl
  exact isHomotopyPullback_mappingMap_fibre f s (sq.map SSet.uliftFunctor.{u + 1, 0}) _
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff.{u + 1} r).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (isWeakEquivalence_desc_union hA hB sq r
          (sq.inl_desc _ _ _) (sq.inr_desc _ _ _)))))
    ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
      (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inl_desc _ _ _)))
    ((SSet.uliftFunctor.{u + 1, 0}.map_comp _ _).symm.trans
      (congrArg SSet.uliftFunctor.{u + 1, 0}.map (sq.inr_desc _ _ _)))

/-- **Gluing after pulling back.** Let `A` and `B` be open in their union and let `A₁` and `C₁`
map to `A` and to `A ∩ B` by weak homotopy equivalences over a map of the ambient spaces.  Then
maps out of the union are the fibre product by paths of those out of `B` and `A₁` over `C₁`. -/
theorem isEquivalenceOver_lift_pullback_union {T T' : Type} [TopologicalSpace T]
    [TopologicalSpace T'] (g : T' → T) {A B D : Set T} {A₁ C₁ : Set T'}
    (hD : D = A ∪ B) (hA : IsOpen (Subtype.val ⁻¹' A : Set D))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set D)) {a : C(↥A₁, ↥D)} {b : C(↥B, ↥D)}
    {i : C(↥C₁, ↥A₁)} {j : C(↥C₁, ↥B)} (ha : ∀ y, (a y).1 = g y.1) (hb : ∀ y, (b y).1 = y.1)
    (hi : ∀ y, (i y).1 = y.1) (hj : ∀ y, (j y).1 = g y.1)
    {φ : C(↥A₁, ↥A)} (hφ : ∀ y, (φ y).1 = g y.1)
    (hφ' : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)))
    {ψ : C(↥C₁, ↥(A ∩ B))} (hψ : ∀ y, (ψ y).1 = g y.1)
    (hψ' : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom ψ)))
    (w : spaceMap f a ≫ spaceMap f i = spaceMap f b ≫ spaceMap f j) :
    IsEquivalenceOver (mappingStackOver (singular.{u}.obj (TopCat.of ↥D)) f).obj.hom
      (fibreProduct (spaceMap f i) (spaceMap f j)).obj.hom
      (fibreProduct.lift _ _ w).hom.left := by
  have := animatedAlgebras.quasicategory k
  let a₀ : C(↥A, ↥D) := ⟨inclusion (hD ▸ subset_union_left), continuous_inclusion _⟩
  let i₀ : C(↥(A ∩ B), ↥A) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  let j₀ : C(↥(A ∩ B), ↥B) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
  have ea : a₀.comp φ = a := ContinuousMap.ext fun y => Subtype.ext ((hφ y).trans (ha y).symm)
  have ei : i₀.comp ψ = φ.comp i := ContinuousMap.ext fun y => Subtype.ext
    ((hψ y).trans ((congrArg g (hi y)).symm.trans (hφ (i y)).symm))
  have ej : j₀.comp ψ = j := ContinuousMap.ext fun y => Subtype.ext ((hψ y).trans (hj y).symm)
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property
    (fibreProduct (spaceMap f i) (spaceMap f j)).property _ fun s =>
      (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (mappingStackOver _ f).property
        (mappingStackOver _ f).property (mappingStackOver _ f).property _ _
        (congrArg InducedCategory.Hom.hom w) s).2 ?_
  have h₀ := isHomotopyPullback_spaceMap_fibre_union f hD rfl hA hB (a := a₀) (b := b) (i := i₀)
    (j := j₀) (fun _ => rfl) hb (fun _ => rfl) (fun _ => rfl) s
  have e : ∀ {P Q R : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
      (x : C(P, Q)) (y : C(Q, R)), fibreOverMap (spaceMap f y).hom s ≫
        fibreOverMap (spaceMap f x).hom s = fibreOverMap (spaceMap f (y.comp x)).hom s := by
    intro P Q R _ _ _ x y
    rw [spaceMap, spaceMap, spaceMap, TopCat.ofHom_comp, Functor.map_comp, mappingMap_comp]
    exact (pathFibreProduct.fibreMap_comp _ _ s).symm
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_spaceMap_fibre f s hφ') (isWeakEquivalence_id _)
    (isWeakEquivalence_spaceMap_fibre f s hψ') ?_ ?_ ?_ ?_ h₀.w
    (pathFibreProduct.fibreMap_comm (congrArg InducedCategory.Hom.hom w) s)).1 h₀
  · rw [e, ea, Category.id_comp]
  · rw [Category.comp_id, Category.id_comp]
  · rw [e, e, ei]
  · rw [e, ej, Category.id_comp]

namespace BordChain

variable {n N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V)

/-- The operator from the dimension at a later index to that at an earlier one. -/
abbrev operator {l b : Fin (N + 1)} (h : l ≤ b) :
    (C.cells.obj b).unop ⟶ (C.cells.obj l).unop :=
  (C.cells.map (homOfLE h)).unop

/-- The piece over an interval of a set of entries at its first index. -/
def spanSpace {l b : Fin (N + 1)} (h : l ≤ b) (T : Set (Fin (V.obj l).card)) :
    Set (TotalInf 1 (C.cells.obj l).unop.len) :=
  piece (C.tuple l) T 0 ((C.operator h).toOrderHom 0)

/-- The space at an entry is a piece over its interval. -/
theorem subset_eq_spanSpace (x : ChainEntry V) : C.subset x = C.spanSpace x.le x.sel :=
  Set.ext fun _ => C.mem_subset

/-- A piece over an interval is pulled back from the piece of an earlier simplex. -/
theorem spanSpace_eq_preimage {l' l b : Fin (N + 1)} (h : l' ≤ l) (h' : l ≤ b)
    (T : Set (Fin (V.obj l).card)) :
    C.spanSpace h' T = TotalInf.map (C.operator h).toOrderHom ⁻¹'
      piece (C.tuple l') {β | ∃ γ ∈ T, V.map (homOfLE h) β = some γ}
        ((C.operator h).toOrderHom 0) ((C.operator (h.trans h')).toOrderHom 0) := by
  rw [spanSpace, C.compat h, piece_gamma, piece_spatial, piece_reindex]
  congr 2
  · ext β
    refine exists_congr fun γ => and_congr_right fun _ => ?_
    change (V.map (homOfLE h) β).elim 0 Fin.succ = γ.succ ↔ _
    cases hV : V.map (homOfLE h) β with
    | none => simpa using (Fin.succ_ne_zero γ).symm
    | some c => simp [hV]
  · exact (congrArg (fun φ => SimplexCategory.Hom.toOrderHom φ.unop 0)
      ((congrArg C.cells.map (homOfLE_comp h h').symm).trans (C.cells.map_comp _ _))).symm

/-- **The squares of a chain are cartesian.**  For `l' ≤ l ≤ b ≤ b'` and entries `T` at `l`
with preimage `T'` at `l'`, maps out of the piece over `[l', b']` are the fibre product by paths
of those out of the pieces over `[l', b]` and `[l, b']` over those out of that over `[l, b]`. -/
theorem isEquivalenceOver_lift_span {l' l b b' : Fin (N + 1)} (h : l' ≤ l) (h₁ : l ≤ b)
    (h₂ : b ≤ b') (T : Set (Fin (V.obj l).card))
    {T' : Set (Fin (V.obj l').card)}
    (hT : T' = {β | ∃ γ ∈ T, V.map (homOfLE h) β = some γ})
    {a : C(↥(C.spanSpace (h₁.trans h₂) T), ↥(C.spanSpace (h.trans (h₁.trans h₂)) T'))}
    {c : C(↥(C.spanSpace (h.trans h₁) T'), ↥(C.spanSpace (h.trans (h₁.trans h₂)) T'))}
    {i : C(↥(C.spanSpace h₁ T), ↥(C.spanSpace (h₁.trans h₂) T))}
    {j : C(↥(C.spanSpace h₁ T), ↥(C.spanSpace (h.trans h₁) T'))}
    (ha : ∀ y, (a y).1 = TotalInf.map (C.operator h).toOrderHom y.1)
    (hc : ∀ y, (c y).1 = y.1) (hi : ∀ y, (i y).1 = y.1)
    (hj : ∀ y, (j y).1 = TotalInf.map (C.operator h).toOrderHom y.1)
    (w : spaceMap f a ≫ spaceMap f i = spaceMap f c ≫ spaceMap f j) :
    IsEquivalenceOver (mappingStackOver
        (singular.{u}.obj (TopCat.of ↥(C.spanSpace (h.trans (h₁.trans h₂)) T'))) f).obj.hom
      (fibreProduct (spaceMap f i) (spaceMap f j)).obj.hom
      (fibreProduct.lift _ _ w).hom.left := by
  let p := C.tuple l'
  let θ : (C.cells.obj l).unop ⟶ (C.cells.obj l').unop := C.operator h
  let i₀ := θ.toOrderHom 0
  let j₀ := (C.operator (h.trans h₁)).toOrderHom 0
  let j₁ := (C.operator (h.trans (h₁.trans h₂))).toOrderHom 0
  have hl : ∀ {x y : Fin (N + 1)} (hx : l' ≤ x) (hy : x ≤ y), (C.operator hx).toOrderHom 0 ≤
      (C.operator (hx.trans hy)).toOrderHom 0 := fun hx hy => by
    show (C.cells.map _).unop.toOrderHom 0 ≤ (C.cells.map _).unop.toOrderHom 0
    rw [show homOfLE (hx.trans hy) = homOfLE hx ≫ homOfLE hy from rfl, C.cells.map_comp]
    exact (C.cells.map (homOfLE hx)).unop.toOrderHom.monotone (Fin.zero_le _)
  have hij : i₀ ≤ j₀ := hl h h₁
  have hjj : j₀ ≤ j₁ := hl (h.trans h₁) h₂
  have hA : IsOpen (Subtype.val ⁻¹' piece p T' i₀ j₁ : Set (piece p T' 0 j₁)) :=
    isOpen_piece_preimage p T' inter_subset_left _ _
  have hB : IsOpen (Subtype.val ⁻¹' piece p T' 0 j₀ : Set (piece p T' 0 j₁)) :=
    isOpen_piece_preimage p T' inter_subset_left _ _
  have hAB : piece p T' i₀ j₁ ∩ piece p T' 0 j₀ = piece p T' i₀ j₀ := by
    rw [inter_comm, piece_inter_overlap p T' (Fin.zero_le _) hjj]
  have e₁ : C.spanSpace (h₁.trans h₂) T = TotalInf.map θ.toOrderHom ⁻¹' piece p T' i₀ j₁ :=
    hT ▸ C.spanSpace_eq_preimage h (h₁.trans h₂) T
  have e₀ : C.spanSpace h₁ T = TotalInf.map θ.toOrderHom ⁻¹' piece p T' i₀ j₀ :=
    hT ▸ C.spanSpace_eq_preimage h h₁ T
  have cont : Continuous (TotalInf.map (d := 1) θ.toOrderHom) :=
    (totalFunctor.map θ).hom.continuous
  have weak : ∀ {i' j' : Fin ((C.cells.obj l').unop.len + 1)} (_ : i' ≤ j')
      {Y : Set (TotalInf 1 (C.cells.obj l).unop.len)} {Z : Set (TotalInf 1 (C.cells.obj l').unop.len)}
      (_ : Y = TotalInf.map θ.toOrderHom ⁻¹' piece p T' i' j') (_ : Z = piece p T' i' j')
      (φ : C(↥Y, ↥Z)) (_ : ∀ y, (φ y).1 = TotalInf.map θ.toOrderHom y.1),
      HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)) := by
    intro i' j' hij' Y Z hY hZ φ hφ
    obtain rfl := hY.trans (piece_spatial θ.toOrderHom p T' i' j').symm
    subst hZ
    exact isWeakEquivalence_pieceMap p T' hij' θ.toOrderHom φ hφ
  let φ : C(↥(C.spanSpace (h₁.trans h₂) T), ↥(piece p T' i₀ j₁)) :=
    ⟨fun y => ⟨TotalInf.map θ.toOrderHom y.1, (Set.ext_iff.1 e₁ y.1).1 y.2⟩,
      (cont.comp continuous_subtype_val).subtype_mk _⟩
  let ψ : C(↥(C.spanSpace h₁ T), ↥(piece p T' i₀ j₁ ∩ piece p T' 0 j₀)) :=
    ⟨fun y => ⟨TotalInf.map θ.toOrderHom y.1,
        (Set.ext_iff.1 hAB _).2 ((Set.ext_iff.1 e₀ y.1).1 y.2)⟩,
      (cont.comp continuous_subtype_val).subtype_mk _⟩
  exact isEquivalenceOver_lift_pullback_union f (TotalInf.map θ.toOrderHom)
    ((union_comm _ _).trans (piece_union_overlap p T' (Fin.zero_le _) hij hjj)).symm hA hB ha hc hi
    hj (φ := φ) (fun _ => rfl) (weak (hij.trans hjj) e₁ rfl φ fun _ => rfl) (ψ := ψ) (fun _ => rfl)
    (weak hij e₀ hAB ψ fun _ => rfl) w

end BordChain

end IntegralTransform.Surface

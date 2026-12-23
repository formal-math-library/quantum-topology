import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainExchange

/-!
# The stages of the iterated fibre product over a position of a chain

For indices `l' ≤ l ≤ b ≤ b'` and a position `j` at `b'`, the stage of a set `R` of positions at
`b` is the piece over `[l, b']` of the `l'`-th simplex together with the pieces over `[l', b]` of
the positions in `R`.  The stage of no position is equivalent to the space at `([l, b'], j)`,
adding a position glues its space at `[l', b]` along that at `[l, b]`, and the stage of all
positions over `j` is the space at `([l', b'], j)`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `IntegralTransform.Surface.BordChain.stage`: the stages.

## Main results

* `IntegralTransform.Surface.BordChain.stage_insert`,
  `IntegralTransform.Surface.BordChain.stage_inter`, `IntegralTransform.Surface.BordChain.stage_all`.
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface.BordChain

variable {n N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V) {l' l b b' : Fin (N + 1)}
  (h : l' ≤ l) (h₁ : l ≤ b) (h₂ : b ≤ b') (j : Fin (V.obj b').card)

/-- The cut of the `l'`-th simplex that becomes the first one of a later simplex. -/
abbrev cutAt {b : Fin (N + 1)} (hb : l' ≤ b) : Fin ((C.cells.obj l').unop.len + 1) :=
  (C.operator hb).toOrderHom 0

/-- The cuts of later simplices come later. -/
theorem cutAt_mono (hb : l' ≤ b) (hb' : b ≤ b') : C.cutAt hb ≤ C.cutAt (hb.trans hb') := by
  show (C.cells.map _).unop.toOrderHom 0 ≤ (C.cells.map _).unop.toOrderHom 0
  rw [show homOfLE (hb.trans hb') = homOfLE hb ≫ homOfLE hb' from rfl, C.cells.map_comp]
  exact (C.cells.map (homOfLE hb)).unop.toOrderHom.monotone (Fin.zero_le _)

/-- The entries at the first index over a position. -/
abbrev entriesAbove {l b : Fin (N + 1)} (hb : l ≤ b) (i : Fin (V.obj b).card) :
    Set (Fin (V.obj l).card) :=
  (⟨l, b, hb, i⟩ : ChainEntry V).sel

/-- Entries over a position are the preimages of entries over it at a middle index. -/
theorem entriesAbove_eq_preimage (i : Fin (V.obj b).card) :
    entriesAbove (h.trans h₁) i = {β | ∃ γ ∈ entriesAbove h₁ i, V.map (homOfLE h) β = some γ} := by
  ext β
  show V.map (homOfLE (h.trans h₁)) β = some i ↔ _
  rw [show homOfLE (h.trans h₁) = homOfLE h ≫ homOfLE h₁ from rfl, V.map_comp]
  show (V.map (homOfLE h) β).bind (V.map (homOfLE h₁)) = some i ↔ _
  rw [Option.bind_eq_some_iff]
  exact exists_congr fun γ => And.comm

/-- A position over `j` has its entries among those over `j`. -/
theorem entriesAbove_subset {i : Fin (V.obj b).card} (hij : V.map (homOfLE h₂) i = some j)
    {l : Fin (N + 1)} (hl : l ≤ b) : entriesAbove hl i ⊆ entriesAbove (hl.trans h₂) j := fun β hβ => by
  show V.map (homOfLE (hl.trans h₂)) β = some j
  rw [show homOfLE (hl.trans h₂) = homOfLE hl ≫ homOfLE h₂ from rfl, V.map_comp]
  show (V.map (homOfLE hl) β).bind (V.map (homOfLE h₂)) = some j
  rw [show V.map (homOfLE hl) β = some i from hβ]
  exact hij

/-- **The stage of a set of positions.** -/
def stage (R : Set (Fin (V.obj b).card)) : Set (TotalInf 1 (C.cells.obj l').unop.len) :=
  piece (C.tuple l') (entriesAbove (h.trans (h₁.trans h₂)) j) (C.cutAt h)
      (C.cutAt (h.trans (h₁.trans h₂))) ∪
    piece (C.tuple l') (⋃ i ∈ R, entriesAbove (h.trans h₁) i) 0 (C.cutAt (h.trans h₁))

/-- The stage of no position is the piece over the upper interval. -/
theorem stage_empty : C.stage h h₁ h₂ j ∅ = piece (C.tuple l') (entriesAbove (h.trans (h₁.trans h₂)) j)
    (C.cutAt h) (C.cutAt (h.trans (h₁.trans h₂))) := by
  refine union_eq_left.2 fun x hx => ?_
  obtain ⟨β, hβ, -⟩ := mem_iUnion₂.1 hx.1
  simp at hβ

/-- The space at `([l, b'], j)` is pulled back from the stage of no position. -/
theorem spanSpace_eq_preimage_stage : C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j) =
    TotalInf.map (C.operator h).toOrderHom ⁻¹' C.stage h h₁ h₂ j ∅ := by
  rw [C.stage_empty, C.spanSpace_eq_preimage h (h₁.trans h₂),
    ← entriesAbove_eq_preimage h (h₁.trans h₂) j]

/-- Adding a position adds its space. -/
theorem stage_insert (R : Set (Fin (V.obj b).card)) (i : Fin (V.obj b).card) :
    C.stage h h₁ h₂ j (insert i R) =
      C.stage h h₁ h₂ j R ∪ C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) i) := by
  rw [stage, stage, biUnion_insert, piece_union_entries, union_comm (piece _ (entriesAbove _ i) _ _),
    ← union_assoc]
  rfl

/-- A new position meets a stage in its piece over the middle interval. -/
theorem stage_inter {R : Set (Fin (V.obj b).card)} {i : Fin (V.obj b).card} (hi : i ∉ R)
    (hij : V.map (homOfLE h₂) i = some j) :
    C.stage h h₁ h₂ j R ∩ C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) i) =
      piece (C.tuple l') (entriesAbove (h.trans h₁) i) (C.cutAt h) (C.cutAt (h.trans h₁)) := by
  have hd : Disjoint (⋃ a ∈ R, entriesAbove (h.trans h₁) a) (entriesAbove (h.trans h₁) i) :=
    disjoint_iUnion₂_left.2 fun a ha => Set.disjoint_left.2 fun β (hβ : V.map _ β = some a)
      (hβ' : V.map _ β = some i) => hi ((Option.some.inj (hβ.symm.trans hβ')) ▸ ha)
  have key : ∀ {A B Q : Set (TotalInf 1 (C.cells.obj l').unop.len)}, Disjoint B Q →
      (A ∪ B) ∩ Q = A ∩ Q := fun hBQ => by
    rw [union_inter_distrib_right, hBQ.inter_eq, union_empty]
  exact (key (disjoint_piece _ hd _ _ _ _)).trans
    (piece_inter_entries (C.tuple l') (entriesAbove_subset h₂ j hij (h.trans h₁)) (Fin.zero_le _)
      (C.cutAt_mono (h.trans h₁) h₂))

/-- **The stage of all positions over `j`** is the space at `([l', b'], j)`. -/
theorem stage_all {R : Set (Fin (V.obj b).card)}
    (hR : ∀ i, i ∈ R ↔ V.map (homOfLE h₂) i = some j) :
    C.stage h h₁ h₂ j R =
      C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j) := by
  have e : (⋃ i ∈ R, entriesAbove (h.trans h₁) i) = entriesAbove (h.trans (h₁.trans h₂)) j := by
    refine subset_antisymm (iUnion₂_subset fun i hi => entriesAbove_subset h₂ j ((hR i).1 hi) (h.trans h₁))
      fun β hβ => ?_
    have hβ' : V.map (homOfLE (h.trans (h₁.trans h₂))) β = some j := hβ
    rw [show homOfLE (h.trans (h₁.trans h₂)) = homOfLE (h.trans h₁) ≫ homOfLE h₂ from rfl,
      V.map_comp] at hβ'
    obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 hβ'
    exact mem_iUnion₂.2 ⟨i, (hR i).2 hij, hi⟩
  rw [stage, e, union_comm]
  exact piece_union_overlap (C.tuple l') _ (Fin.zero_le _) (C.cutAt_mono h h₁)
    (C.cutAt_mono (h.trans h₁) h₂)

/-- A stage lies in the space at `([l', b'], j)` when its positions are over `j`. -/
theorem stage_subset {R : Set (Fin (V.obj b).card)}
    (hR : ∀ i ∈ R, V.map (homOfLE h₂) i = some j) : C.stage h h₁ h₂ j R ⊆
      C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j) := by
  refine union_subset (piece_mono _ _ (Fin.zero_le _) le_rfl) ?_
  exact (piece_mono_entries _ (iUnion₂_subset fun i hi => entriesAbove_subset h₂ j (hR i hi) (h.trans h₁))
    _ _).trans (piece_mono _ _ le_rfl (C.cutAt_mono (h.trans h₁) h₂))

/-- A stage is open in the space at `([l', b'], j)`. -/
theorem isOpen_stage {R : Set (Fin (V.obj b).card)}
    (hR : ∀ i ∈ R, V.map (homOfLE h₂) i = some j)
    {D : Set (TotalInf 1 (C.cells.obj l').unop.len)}
    (hD : D ⊆ C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j)) :
    IsOpen (Subtype.val ⁻¹' C.stage h h₁ h₂ j R : Set D) := by
  rw [stage, preimage_union]
  exact (isOpen_piece_sub _ subset_rfl (Fin.zero_le _) (Fin.zero_le _) le_rfl hD).union
    (isOpen_piece_sub _ (iUnion₂_subset fun i hi => entriesAbove_subset h₂ j (hR i hi) (h.trans h₁))
      (Fin.zero_le _) le_rfl (C.cutAt_mono (h.trans h₁) h₂) hD)

/-- The space of a position over `j` is open in the space at `([l', b'], j)`. -/
theorem isOpen_position {i : Fin (V.obj b).card} (hij : V.map (homOfLE h₂) i = some j)
    {D : Set (TotalInf 1 (C.cells.obj l').unop.len)}
    (hD : D ⊆ C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j)) :
    IsOpen (Subtype.val ⁻¹' C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) i) : Set D) :=
  isOpen_piece_sub _ (entriesAbove_subset h₂ j hij (h.trans h₁)) (Fin.zero_le _) le_rfl
    (C.cutAt_mono (h.trans h₁) h₂) hD

/-- The operator pulls a piece back to a space weakly equivalent to it. -/
theorem isWeakEquivalence_pullback_piece {S : Set (Fin (V.obj l').card)}
    {i₁ j₁ : Fin ((C.cells.obj l').unop.len + 1)} (hij₁ : i₁ ≤ j₁)
    {Y : Set (TotalInf 1 (C.cells.obj l).unop.len)} {Z : Set (TotalInf 1 (C.cells.obj l').unop.len)}
    (hY : Y = TotalInf.map (C.operator h).toOrderHom ⁻¹' piece (C.tuple l') S i₁ j₁)
    (hZ : Z = piece (C.tuple l') S i₁ j₁) (φ : C(↥Y, ↥Z))
    (hφ : ∀ y, (φ y).1 = TotalInf.map (C.operator h).toOrderHom y.1) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)) := by
  obtain rfl := hY.trans (piece_spatial (C.operator h).toOrderHom (C.tuple l') S i₁ j₁).symm
  subst hZ
  exact isWeakEquivalence_pieceMap _ _ hij₁ _ φ hφ

/-- The stage of no position is weakly equivalent to the space at `([l, b'], j)`. -/
theorem isWeakEquivalence_stage_empty
    (φ : C(↥(C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j)),
      ↥(C.stage h h₁ h₂ j ∅)))
    (hφ : ∀ y, (φ y).1 = TotalInf.map (C.operator h).toOrderHom y.1) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom φ)) :=
  C.isWeakEquivalence_pullback_piece h (C.cutAt_mono h (h₁.trans h₂))
    ((C.spanSpace_eq_preimage_stage h h₁ h₂ j).trans
      (congrArg (TotalInf.map _ ⁻¹' ·) (C.stage_empty h h₁ h₂ j)))
    (C.stage_empty h h₁ h₂ j) φ hφ

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- **Adding a position** to a stage takes the fibre product by paths with its stack at `[l', b]`
over that at `[l, b]`. -/
theorem isWeakEquivalence_lift_stage {R : Set (Fin (V.obj b).card)}
    (hR : ∀ i ∈ R, V.map (homOfLE h₂) i = some j) {i : Fin (V.obj b).card} (hi : i ∉ R)
    (hij : V.map (homOfLE h₂) i = some j)
    {a : C(↥(C.stage h h₁ h₂ j R), ↥(C.stage h h₁ h₂ j (insert i R)))}
    {c : C(↥(C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) i)),
      ↥(C.stage h h₁ h₂ j (insert i R)))}
    {u₁ : C(↥(C.spanSpace h₁ (entriesAbove h₁ i)), ↥(C.stage h h₁ h₂ j R))}
    {u₂ : C(↥(C.spanSpace h₁ (entriesAbove h₁ i)),
      ↥(C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) i)))}
    (ha : ∀ y, (a y).1 = y.1) (hc : ∀ y, (c y).1 = y.1)
    (hu₁ : ∀ y, (u₁ y).1 = TotalInf.map (C.operator h).toOrderHom y.1)
    (hu₂ : ∀ y, (u₂ y).1 = TotalInf.map (C.operator h).toOrderHom y.1) {W : Prestack k}
    (e : mappingStackOver (singular.{u}.obj (TopCat.of ↥(C.stage h h₁ h₂ j R))) f ⟶ W)
    (he : ∀ s, HigherCat.IsWeakEquivalence (fibreOverMap e.hom s))
    (q : W ⟶ mappingStackOver
      (singular.{u}.obj (TopCat.of ↥(C.spanSpace h₁ (entriesAbove h₁ i)))) f)
    (hq : e ≫ q = spaceMap f u₁)
    (w : (spaceMap f a ≫ e) ≫ q = spaceMap f c ≫ spaceMap f u₂)
    (s : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreOverMap (fibreProduct.lift _ _ w).hom s) := by
  let θ : (C.cells.obj l).unop ⟶ (C.cells.obj l').unop := C.operator h
  have hD := C.stage_insert h h₁ h₂ j R i
  have hsub : C.stage h h₁ h₂ j (insert i R) ⊆
      C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j) :=
    C.stage_subset h h₁ h₂ j fun a ha => ha.elim (fun e => e ▸ hij) (hR a)
  have hI := C.stage_inter h h₁ h₂ j hi hij
  have e₀ : C.spanSpace h₁ (entriesAbove h₁ i) = TotalInf.map θ.toOrderHom ⁻¹'
      piece (C.tuple l') (entriesAbove (h.trans h₁) i) (C.cutAt h) (C.cutAt (h.trans h₁)) := by
    rw [C.spanSpace_eq_preimage h h₁, ← entriesAbove_eq_preimage h h₁ i]
  have cont : Continuous (TotalInf.map (d := 1) θ.toOrderHom) :=
    (totalFunctor.map θ).hom.continuous
  let ψ : C(↥(C.spanSpace h₁ (entriesAbove h₁ i)), ↥(C.stage h h₁ h₂ j R ∩
      C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) i))) :=
    ⟨fun y => ⟨TotalInf.map θ.toOrderHom y.1,
        (Set.ext_iff.1 hI _).2 ((Set.ext_iff.1 e₀ y.1).1 y.2)⟩,
      (cont.comp continuous_subtype_val).subtype_mk _⟩
  exact isWeakEquivalence_lift_step f (TotalInf.map θ.toOrderHom) hD
    (C.isOpen_stage h h₁ h₂ j hR hsub) (C.isOpen_position h h₁ h₂ j hij hsub) (ψ := ψ)
    (fun _ => rfl)
    (C.isWeakEquivalence_pullback_piece h (C.cutAt_mono h h₁) e₀ hI ψ fun _ => rfl)
    ha hc hu₁ hu₂ e he q hq w s

end IntegralTransform.Surface.BordChain

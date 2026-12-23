import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectFibreProduct
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.IntegralTransform.Surface.IteratedFibreProduct
import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainStages

/-!
# The squares of a chain are iterated fibre products

For indices `l' ≤ l ≤ b ≤ b'` of a chain of simplices of bordisms and a position `j` at `b'`, the
stack at `([l', b'], j)` is the iterated fibre product by paths of the stack at `([l, b'], j)`
with the stacks at `([l', b], i)` over those at `([l, b], i)`, for the positions `i` over `j` in
any order: the exchange condition of a correspondence of tuples.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `IntegralTransform.Surface.BordChain.isIteratedFibreProduct_stages`
* `IntegralTransform.Surface.BordChain.isIteratedFibreProduct_chainStacks`
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k]

/-- A map followed by a map to a fibre product by constant paths is the map by constant paths of
the composites. -/
theorem comp_fibreProduct_lift {X U V T T' : Prestack k} {f : X ⟶ V} {g : U ⟶ V} (c : T' ⟶ T)
    (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    c ≫ fibreProduct.lift a b h = fibreProduct.lift (c ≫ a) (c ≫ b)
      (by rw [Category.assoc, h, Category.assoc]) := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.lift_fst, fibreProduct.lift_fst]
  · rw [Category.assoc, fibreProduct.lift_snd, fibreProduct.lift_snd]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreProduct.lift_path a b h)).trans ?_)
    refine Eq.trans ?_ (fibreProduct.lift_path _ _ _).symm
    exact (Category.assoc _ _ _).symm

variable {X S : Prestack k} (f : X ⟶ S)

/-- Maps of spaces with composite `c` give maps of mapping stacks with composite that of `c`. -/
theorem spaceMap_comp {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {a : C(B, D)} {i : C(A, B)} {c : C(A, D)} (h : a.comp i = c) :
    spaceMap f a ≫ spaceMap f i = spaceMap f c := by
  subst h
  rw [← mappingMap_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]

namespace BordChain

variable {n N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V) {l' l b b' : Fin (N + 1)}
  (h : l' ≤ l) (h₁ : l ≤ b) (h₂ : b ≤ b') (j : Fin (V.obj b').card)

/-- **From a stage on.** If maps out of the stage of `R` are equivalent to a stack `W`, then maps
out of the whole are the iterated fibre product of `W` with the stacks of the positions left. -/
theorem isIteratedFibreProduct_stages : ∀ {m : ℕ} (σ : Fin m → Fin (V.obj b).card)
    (_ : Function.Injective σ) (R : Set (Fin (V.obj b).card))
    (_ : ∀ i ∈ R, V.map (homOfLE h₂) i = some j) (_ : ∀ a, V.map (homOfLE h₂) (σ a) = some j)
    (_ : ∀ a, σ a ∉ R) (_ : ∀ i, V.map (homOfLE h₂) i = some j → i ∈ R ∨ ∃ a, σ a = i)
    {D : Set (TotalInf 1 (C.cells.obj l').unop.len)}
    (_ : D = C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j))
    {P : Fin m → Set (TotalInf 1 (C.cells.obj l').unop.len)}
    (_ : ∀ a, P a = C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) (σ a)))
    {Q : Fin m → Set (TotalInf 1 (C.cells.obj l).unop.len)}
    (_ : ∀ a, Q a = C.spanSpace h₁ (entriesAbove h₁ (σ a)))
    {W : Prestack k} (e : mappingStackOver (singular.{u}.obj (TopCat.of ↥(C.stage h h₁ h₂ j R))) f ⟶ W)
    (_ : ∀ s, HigherCat.IsWeakEquivalence (fibreOverMap e.hom s))
    (v : C(↥(C.stage h h₁ h₂ j R), ↥D)) (_ : ∀ z, (v z).1 = z.1)
    (u₁ : ∀ a, C(↥(Q a), ↥(C.stage h h₁ h₂ j R)))
    (_ : ∀ a z, (u₁ a z).1 = TotalInf.map (C.operator h).toOrderHom z.1)
    (u₂ : ∀ a, C(↥(Q a), ↥(P a)))
    (_ : ∀ a z, (u₂ a z).1 = TotalInf.map (C.operator h).toOrderHom z.1)
    (c : ∀ a, C(↥(P a), ↥D)) (_ : ∀ a z, (c a z).1 = z.1)
    (q : mappingStackOver (singular.{u}.obj (TopCat.of ↥D)) f ⟶ W) (_ : q = spaceMap f v ≫ e)
    (g : ∀ a, W ⟶ mappingStackOver (singular.{u}.obj (TopCat.of ↥(Q a))) f)
    (_ : ∀ a, e ≫ g a = spaceMap f (u₁ a)),
    IsIteratedFibreProduct (fun a => spaceMap f (u₂ a)) q g (fun a => spaceMap f (c a)) := by
  intro m
  induction m with
  | zero =>
    intro σ _ R hR _ _ hall D hD P _ Q _ W e he v hv u₁ _ u₂ _ c _ q hq g _
    subst hq
    have hDR : C.stage h h₁ h₂ j R = D :=
      (C.stage_all h h₁ h₂ j fun i => ⟨hR i, fun hi => (hall i hi).elim id fun ⟨a, _⟩ =>
        a.elim0⟩).trans hD.symm
    subst hDR
    obtain rfl : v = ContinuousMap.id _ := ContinuousMap.ext fun z => Subtype.ext (hv z)
    rw [IsIteratedFibreProduct, show spaceMap f (ContinuousMap.id _) = 𝟙 _ by
      rw [spaceMap, show TopCat.ofHom (ContinuousMap.id ↥(C.stage h h₁ h₂ j R)) = 𝟙 _ from rfl,
        CategoryTheory.Functor.map_id, mappingMap_id], Category.id_comp]
    have := animatedAlgebras.quasicategory k
    have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
    have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
      inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
    have := SSet.quasicategory_tensor
      (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
      (Y := InfinityCat.NFin.{u + 1})
    have : SSet.Quasicategory (simplicialModuleFamily k) :=
      SSet.quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
    exact isEquivalence_underlyingMap_qcPullback e he
  | succ m ih =>
    intro σ hσ R hR hσj hσR hall D hD P hP Q hQ W e he v hv u₁ hu₁ u₂ hu₂ c hc q hq g hg
    obtain rfl : P = fun a => C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) (σ a)) :=
      funext hP
    obtain rfl : Q = fun a => C.spanSpace h₁ (entriesAbove h₁ (σ a)) := funext hQ
    subst hD hq
    let R' := insert (σ 0) R
    have hR' : ∀ i ∈ R', V.map (homOfLE h₂) i = some j := fun i hi =>
      hi.elim (fun e => e ▸ hσj 0) (hR i)
    have hsub := C.stage_subset h h₁ h₂ j hR'
    have hins := C.stage_insert h h₁ h₂ j R (σ 0)
    let v' : C(↥(C.stage h h₁ h₂ j R'),
        ↥(C.spanSpace (h.trans (h₁.trans h₂)) (entriesAbove (h.trans (h₁.trans h₂)) j))) :=
      ⟨inclusion hsub, continuous_inclusion _⟩
    have ha : C.stage h h₁ h₂ j R ⊆ C.stage h h₁ h₂ j R' := fun z hz =>
      (Set.ext_iff.1 hins z).2 (Or.inl hz)
    have hc' : C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) (σ 0)) ⊆
        C.stage h h₁ h₂ j R' := fun z hz => (Set.ext_iff.1 hins z).2 (Or.inr hz)
    let a₀ : C(↥(C.stage h h₁ h₂ j R), ↥(C.stage h h₁ h₂ j R')) :=
      ⟨inclusion ha, continuous_inclusion _⟩
    let c₀ : C(↥(C.spanSpace (h.trans h₁) (entriesAbove (h.trans h₁) (σ 0))),
        ↥(C.stage h h₁ h₂ j R')) :=
      ⟨inclusion hc', continuous_inclusion _⟩
    have ea : v'.comp a₀ = v := ContinuousMap.ext fun z => Subtype.ext
      (((coe_inclusion hsub _).trans (coe_inclusion ha z)).trans (hv z).symm)
    have ec : v'.comp c₀ = c 0 := ContinuousMap.ext fun z => Subtype.ext
      (((coe_inclusion hsub _).trans (coe_inclusion hc' z)).trans (hc 0 z).symm)
    have eu : v.comp (u₁ 0) = (c 0).comp (u₂ 0) := ContinuousMap.ext fun z => Subtype.ext
      (((hv _).trans (hu₁ 0 z)).trans ((hc 0 _).trans (hu₂ 0 z)).symm)
    have eu' : a₀.comp (u₁ 0) = c₀.comp (u₂ 0) := ContinuousMap.ext fun z => Subtype.ext
      (((coe_inclusion ha _).trans (hu₁ 0 z)).trans
        ((coe_inclusion hc' _).trans (hu₂ 0 z)).symm)
    have w : (spaceMap f a₀ ≫ e) ≫ g 0 = spaceMap f c₀ ≫ spaceMap f (u₂ 0) := by
      rw [Category.assoc, hg]
      exact spaceMap_comm f eu'
    have w' : (spaceMap f v ≫ e) ≫ g 0 = spaceMap f (c 0) ≫ spaceMap f (u₂ 0) := by
      rw [Category.assoc, hg]
      exact spaceMap_comm f eu
    refine ⟨w', ih (fun a => σ a.succ) (fun a a' haa => Fin.succ_injective _ (hσ haa)) R' hR'
      (fun a => hσj a.succ) ?_ ?_ rfl (fun _ => rfl) (fun _ => rfl)
      (fibreProduct.lift (spaceMap f a₀ ≫ e) (spaceMap f c₀) w) ?_ v'
      (coe_inclusion hsub) (fun a => a₀.comp (u₁ a.succ))
      (fun a z => (coe_inclusion ha _).trans (hu₁ a.succ z)) (fun a => u₂ a.succ)
      (fun a z => hu₂ a.succ z) (fun a => c a.succ) (fun a z => hc a.succ z) _ ?_ _ ?_⟩
    · intro a ha
      exact ha.elim (fun e => Fin.succ_ne_zero a (hσ e)) (hσR a.succ)
    · intro i hi
      rcases hall i hi with hi | ⟨a, rfl⟩
      · exact Or.inl (Or.inr hi)
      · exact a.cases (motive := fun a => σ a ∈ R' ∨ ∃ b, σ b.succ = σ a) (Or.inl (Or.inl rfl))
          fun a => Or.inr ⟨a, rfl⟩
    · exact fun s => C.isWeakEquivalence_lift_stage h h₁ h₂ j f hR (hσR 0) (hσj 0) (a := a₀)
        (c := c₀) (coe_inclusion ha) (coe_inclusion hc') (hu₁ 0) (hu₂ 0) e he (g 0) (hg 0) w s
    · rw [comp_fibreProduct_lift]
      congr 1
      · rw [← Category.assoc, spaceMap_comp f ea]
      · exact (spaceMap_comp f ec).symm
    · intro a
      rw [← Category.assoc, fibreProduct.lift_fst, Category.assoc, hg]
      exact spaceMap_comp f rfl

/-- The map of mapping stacks of a map of entries. -/
abbrev stackMap {x y : ChainEntry V} (hxy : x ≤ y) :
    ((chainStacks f C).obj (op y)).left ⟶ ((chainStacks f C).obj (op x)).left :=
  ((chainStacks f C).map (homOfLE hxy).op).left

/-- An entry lies below one with a smaller first index over the same position. -/
theorem entry_le_left {i : Fin (V.obj b).card} :
    (⟨l, b, h₁, i⟩ : ChainEntry V) ≤ ⟨l', b, h.trans h₁, i⟩ :=
  ⟨h, le_rfl, congrArg (fun f => f i) (V.map_id b)⟩

/-- An entry lies below one over its image at a later index. -/
theorem entry_le_right {i : Fin (V.obj b).card} {j : Fin (V.obj b').card}
    (hij : V.map (homOfLE h₂) i = some j) :
    (⟨l, b, h₁, i⟩ : ChainEntry V) ≤ ⟨l, b', h₁.trans h₂, j⟩ :=
  ⟨le_rfl, h₂, hij⟩

/-- **Exchange for a chain.** The stack at `([l', b'], j)` is the iterated fibre product of that at
`([l, b'], j)` with those at `([l', b], i)` over those at `([l, b], i)`, for the positions `i` over
`j` in any order. -/
theorem isIteratedFibreProduct_chainStacks {m : ℕ} (σ : Fin m → Fin (V.obj b).card)
    (hσ : Function.Injective σ) (hσj : ∀ a, V.map (homOfLE h₂) (σ a) = some j)
    (hall : ∀ i, V.map (homOfLE h₂) i = some j → ∃ a, σ a = i) :
    IsIteratedFibreProduct (fun a => stackMap f C (entry_le_left h h₁ (i := σ a)))
      (stackMap f C (entry_le_left h (h₁.trans h₂) (i := j)))
      (fun a => stackMap f C (entry_le_right h₁ h₂ (hσj a)))
      (fun a => stackMap f C (entry_le_right (h.trans h₁) h₂ (hσj a))) := by
  let x : Fin m → ChainEntry V := fun a => ⟨l, b, h₁, σ a⟩
  let y : ChainEntry V := ⟨l, b', h₁.trans h₂, j⟩
  have ey : C.subset y = C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j) :=
    C.subset_eq_spanSpace y
  have es : C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j) = _ :=
    C.spanSpace_eq_preimage_stage h h₁ h₂ j
  let φ₀ : C(↥(C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j)),
      ↥(C.stage h h₁ h₂ j ∅)) :=
    ⟨fun z => ⟨TotalInf.map (C.operator h).toOrderHom z.1, (Set.ext_iff.1 es z.1).1 z.2⟩,
      (((totalFunctor.map (C.operator h)).hom.continuous).comp
        continuous_subtype_val).subtype_mk _⟩
  let ψ : C(↥(C.subset y),
      ↥(C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j))) :=
    ⟨inclusion ey.subset, continuous_inclusion _⟩
  have hψ : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom ψ)) := by
    let e := TopCat.toSSet.mapIso (TopCat.isoOfHomeo
      (X := TopCat.of ↥(C.subset y))
      (Y := TopCat.of ↥(C.spanSpace (h₁.trans h₂) (entriesAbove (h₁.trans h₂) j)))
      (Homeomorph.setCongr ey))
    exact @isWeakEquivalence_of_isIso _ _ _ e.isIso_hom
  let v : C(↥(C.stage h h₁ h₂ j ∅), ↥(C.subset ⟨l', b', h.trans (h₁.trans h₂), j⟩)) :=
    ⟨inclusion ((C.stage_subset h h₁ h₂ j (R := ∅) fun i hi => hi.elim).trans
      (C.subset_eq_spanSpace ⟨l', b', h.trans (h₁.trans h₂), j⟩).symm.subset),
      continuous_inclusion _⟩
  let u₁ : ∀ a, C(↥(C.subset (x a)), ↥(C.stage h h₁ h₂ j ∅)) := fun a =>
    (φ₀.comp ψ).comp (C.pieces.map (homOfLE (entry_le_right h₁ h₂ (hσj a)))).hom
  have hid : ∀ {x y : ChainEntry V} (hxy : x ≤ y) (z : ↥(C.subset x)),
      ((C.pieces.map (homOfLE hxy)).hom z).1 =
        TotalInf.map (C.operator hxy.1).toOrderHom z.1 := fun _ _ => rfl
  have hrefl : ∀ {l : Fin (N + 1)} (z : TotalInf 1 (C.cells.obj l).unop.len),
      TotalInf.map (C.operator (le_refl l)).toOrderHom z = z := by
    intro l z
    rw [operator, show homOfLE (le_refl l) = 𝟙 l from rfl, C.cells.map_id]
    exact Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id z.2.2))
  refine isIteratedFibreProduct_stages f C h h₁ h₂ j σ hσ ∅ (fun i hi => hi.elim) hσj
    (fun a ha => ha.elim) (fun i hi => Or.inr (hall i hi))
    (C.subset_eq_spanSpace ⟨l', b', h.trans (h₁.trans h₂), j⟩)
    (fun a => C.subset_eq_spanSpace ⟨l', b, h.trans h₁, σ a⟩)
    (fun a => C.subset_eq_spanSpace (x a)) (spaceMap f (φ₀.comp ψ))
    (fun s => ?_) v (fun _ => rfl) u₁ (fun a z => ?_)
    (fun a => (C.pieces.map (homOfLE (entry_le_left h h₁ (i := σ a)))).hom)
    (fun a z => hid _ z)
    (fun a => (C.pieces.map (homOfLE (entry_le_right (h.trans h₁) h₂ (hσj a)))).hom)
    (fun a z => (hid _ z).trans (hrefl _)) _ ?_ _ (fun a => ?_)
  · refine isWeakEquivalence_spaceMap_fibre f s ?_
    rw [show TopCat.ofHom (φ₀.comp ψ) = TopCat.ofHom ψ ≫ TopCat.ofHom φ₀ from rfl,
      CategoryTheory.Functor.map_comp]
    exact hψ.comp (C.isWeakEquivalence_stage_empty h h₁ h₂ j φ₀ fun _ => rfl)
  · exact congrArg (TotalInf.map _) ((hid _ z).trans (hrefl _))
  · exact (spaceMap_comp f (a := v) (i := φ₀.comp ψ)
      (c := (C.pieces.map (homOfLE (entry_le_left h (h₁.trans h₂) (i := j)))).hom)
      (ContinuousMap.ext fun z => Subtype.ext
        (hid (entry_le_left h (h₁.trans h₂) (i := j)) z).symm)).symm
  · exact spaceMap_comp f rfl

end BordChain

end IntegralTransform.Surface

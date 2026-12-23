import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.DegreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelLifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.ColumnBlocks

/-!
# The maps of the letters after all strands are divided

The maps between the pieces of the weight filtration of a coloured diagram change the level of one
letter. Let all strands be divided. Then the Thom classes of the entries make the pieces constant
sheaves on closed parts. There the inverse image of a map to a piece is a sum of products with
powers of the Chern class of the column that is moved, and the last coefficient belongs to the
composite with the map of the letter. A letter without supports gains a column. The closed part
becomes smaller, and maps are restricted to it. A letter with supports loses a column. The closed
part becomes larger, and maps are multiplied with the Thom class of the column.

## Main definitions

* `FurtherNotions.WebsterWilliamson.levelClass`: the maps to a piece as classes on a closed part.
* `FurtherNotions.WebsterWilliamson.flagClass`: their inverse images where all strands are divided.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_flagClass_comp_closedRestrict`: the letters without supports.
* `FurtherNotions.WebsterWilliamson.exists_flagClass_comp_closedPair`: the letters with supports.
-/

universe w

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

namespace ClosedOver.IsOver

variable {k : Type} [CommRing k] {S X : QuotientStack k} {Q : ClosedOver S} {f : Map X Q.source}
  {U V U' V' : OpenPart X} (h : Q.IsOver f U V)

include h

/-- The open parts can be made smaller and larger. -/
theorem mono (hU : U'.1 ≤ U.1) (hV : V.1 ≤ V'.1) : Q.IsOver f U' V' where
  isSmooth := @h.isSmooth
  mem_support A _ _ x hx := h.mem_support A x (hU A _ _ hx)
  mem_closed A _ _ x hx := hV A _ _ (h.mem_closed A x hx)

/-- A smooth quotient stack with the inverse images of the two open parts. -/
theorem toPullback {T : QuotientStack k} {φ : Map T Q.source} (hφ : φ.IsSmooth) {g : Map X T}
    (hg : g.IsSmooth) (hf : φ.comp g = f) : (Q.pullback @hφ).IsOver g U V := by
  subst hf
  exact ⟨@hg, h.mem_support, h.mem_closed⟩

end ClosedOver.IsOver

section ClosedClass

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S T : QuotientStack k}
  {s b b' : ℤ}

/-- The maps to a direct image as classes on a closed part. The source of the map to `S` can be
replaced by an equal quotient stack. -/
theorem exists_closedClass {P : ClosedOver S} (h : P.source = T) {U : OpenPart P.source}
    {V : OpenPart T} (hU : HEq U V)
    (i : (Charts.closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ P.source b) ≅
      (P.sections F ℓ).obj (constantTwist F ℓ P.source b')) :
    ∃ e : (regularShift F ℓ S s ⟶ P.image F ℓ b') ≃ₗ[ℤ_[ℓ]] (regularShift F ℓ T s ⟶
        (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)),
      (∀ x, e (regularShiftEnd F ℓ S s ≫ x) = regularShiftEnd F ℓ T s ≫ e x) ∧
        ∀ {X : QuotientStack k} {f : Map X P.source} {g : Map X T} (_ : HEq f g) (hf : f.IsSmooth)
          (hg : g.IsSmooth) {U' : OpenPart X} (h : f.RespectsClosed U' U)
          (h' : g.RespectsClosed U' V) (x : regularShift F ℓ S s ⟶ P.image F ℓ b'),
          pullClosed F ℓ s b @hg h' (e x) = pullClosed F ℓ s b @hf h (P.toClass b' x ≫ i.inv) := by
  subst h
  obtain rfl := eq_of_heq hU
  let e : (regularShift F ℓ S s ⟶ P.image F ℓ b') →ₗ[ℤ_[ℓ]] (regularShift F ℓ P.source s ⟶
      (Charts.closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ P.source b)) :=
    { toFun x := P.toClass b' x ≫ i.inv
      map_add' x y := by rw [map_add, Preadditive.add_comp]
      map_smul' r x := (congrArg (· ≫ i.inv) (classPull_smul r P.isSmooth _ x)).trans
        (Linear.smul_comp _ _ _ r _ _) }
  refine ⟨.ofBijective e (i.symm.homToEquiv.bijective.comp P.bijective_toClass), fun x ↦ ?_, ?_⟩
  · exact (congrArg (· ≫ i.inv) (P.toClass_regularShiftEnd x)).trans (Category.assoc _ _ _)
  · intro X f g hfg hf hg U' h h' x
    obtain rfl := eq_of_heq hfg
    rfl

end ClosedClass

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {A B : ι → ℕ}
  {σ : ι → ℤˣ} {t : ι} {n : Fin (m t)} {k : Type} [Field k]

section Entries

variable {E E' : W.Vertex → Set (Fin N × Fin N)}

/-- The open parts for two sets of entries. -/
theorem entryOpen_mono (h : ∀ a, E a ⊆ E' a) : (entryOpen E k).1 ≤ (entryOpen E' k).1 :=
  (isUnion_nonzeroPart (k := k) (isBlockUnion_flags E') (isBlockUnion_flags E)
    (isBlockUnion_flags E') fun a ↦ Set.union_eq_self_of_subset_left (h a)).left_le

/-- The entries in a column of a square block. -/
theorem vertex_eq_of_mem_columnEntries (a : W.Vertex) :
    ∀ p ∈ columnEntries κ n a, W.vertex a p.1 = W.vertex a p.2 := by
  rintro ⟨_, _⟩ ⟨rfl, ⟨i, rfl⟩, rfl⟩
  exact (κ t).vertex_eq i n

variable (h : IsStep σ t n A B)

include h

/-- The levels of the letters with the other sign do not change. -/
theorem IsStep.indicator_eq {s : ℤˣ} (hs : σ t ≠ s) :
    {t | σ t = s}.indicator A = {t | σ t = s}.indicator B :=
  Set.indicator_congr fun _ ht ↦ h.eq_of_ne _ fun e ↦ hs (e ▸ ht)

/-- The entries for the letters with supports, after a change of the level. -/
theorem IsStep.entryOpen_neg_one_le : (entryOpen (W := W) (signEntries κ B σ (-1)) k).1 ≤
    (entryOpen (W := W) (signEntries κ A σ (-1)) k).1 :=
  entryOpen_mono fun a ↦ kernelEntries_mono (fun t ↦ Set.indicator_le_indicator' fun ht ↦ by
    have ht : σ t = -1 := ht
    simpa [ht] using h.mul_le t) a

/-- The entries for the letters without supports, after a change of the level. -/
theorem IsStep.entryOpen_one_le : (entryOpen (W := W) (signEntries κ A σ 1) k).1 ≤
    (entryOpen (W := W) (signEntries κ B σ 1) k).1 :=
  entryOpen_mono fun a ↦ kernelEntries_mono (fun t ↦ Set.indicator_le_indicator' fun ht ↦ by
    have ht : σ t = 1 := ht
    simpa [ht] using h.mul_le t) a

/-- The entries of the letters with the other sign do not change. -/
theorem IsStep.signEntries_eq {s : ℤˣ} (hs : σ t ≠ s) : signEntries κ A σ s = signEntries κ B σ s :=
  funext fun a ↦ congrArg (kernelEntries κ · a) (h.indicator_eq hs)

/-- A letter with supports loses the entries of a column. -/
theorem IsStep.kernelEntries_union (ht : σ t = -1) (a : W.Vertex) :
    kernelEntries κ B a ∪ columnEntries κ n a = kernelEntries κ A a :=
  have ⟨hA, hB⟩ := (h.eq_or.resolve_left fun h ↦ by simp [ht] at h).2
  (kernelEntries_eq_union hB hA h.eq_of_ne a).symm

/-- The zeros of the entries for the first level are those that are also zeros of the column. -/
theorem IsStep.isUnion_kernelEntries (ht : σ t = -1) :
    IsUnion (entryOpen (W := W) (kernelEntries κ A) k) (entryOpen (W := W) (kernelEntries κ B) k)
      (entryOpen (columnEntries κ n) k) :=
  isUnion_nonzeroPart _ _ _ (h.kernelEntries_union (κ := κ) ht)

/-- The letters with supports lose the entries of a column. -/
theorem IsStep.signEntries_union (ht : σ t = -1) (a : W.Vertex) :
    signEntries κ B σ (-1) a ∪ columnEntries κ n a = signEntries κ A σ (-1) a :=
  have ⟨hA, hB⟩ := (h.eq_or.resolve_left fun h ↦ by simp [ht] at h).2
  (kernelEntries_eq_union (κ := κ) ((Set.indicator_of_mem (s := {t | σ t = -1}) ht B).trans hB)
    ((Set.indicator_of_mem (s := {t | σ t = -1}) ht A).trans hA)
      (fun s hs ↦ by simp [Set.indicator, h.eq_of_ne s hs]) a).symm

/-- The zeros of the entries for the letters with supports, and those of the column. -/
theorem IsStep.isUnion_signEntries (ht : σ t = -1) :
    IsUnion (entryOpen (W := W) (signEntries κ A σ (-1)) k)
      (entryOpen (W := W) (signEntries κ B σ (-1)) k) (entryOpen (columnEntries κ n) k) :=
  isUnion_nonzeroPart _ _ _ (h.signEntries_union (κ := κ) ht)

omit [Field k] in
/-- The number of the entries that a letter with supports loses. -/
theorem IsStep.natCard_signEntries [Finite W.Vertex]
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) (ht : σ t = -1) :
    Nat.card (EntriesIn (signEntries κ A σ (-1))) = Nat.card (EntriesIn (signEntries κ B σ (-1))) +
      Nat.card (EntriesIn (columnEntries κ n)) := by
  refine natCard_entriesIn (h.signEntries_union ht) fun a ↦ Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl, -, j, hj, hj'⟩ ⟨hs, -, hn⟩
  obtain rfl := hκ (congrArg W.right hs)
  obtain rfl := (κ s).col.injective (hj'.trans hn)
  exact hj.not_ge ((Set.indicator_le_self _ _ s).trans
    (h.eq_or.resolve_left fun h ↦ by simp [ht] at h).2.2.le)

end Entries

variable (κ A B) in
/-- All strands are divided. -/
def flagsToMiddle : W.flags.Hom (middleWeb κ B A) :=
  (flagsToKernel κ B).toRefined fun _ _ _ h ↦ iff_of_eq (congrArg (· ∈ _) h)

/-- The quotient stack where all strands are divided lies over a correspondence. -/
theorem isOver_flagsToMiddle (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (h : IsStep σ t n A B) {U V : OpenPart (W.flags.stack k)}
    (hB : (kernelOver k hκ σ B).IsOver ((flagsToKernel κ B).map k) U V) :
    (levelCorrespondence hκ h).middle.IsOver ((flagsToMiddle κ A B).map k) U V :=
  hB.toPullback ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k)
    ((flagsToMiddle κ A B).isSmooth_map k Function.injective_id fun _ _ _ ↦ id)
      (Web.Hom.map_comp ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A))
        (flagsToMiddle κ A B))

variable [Finite W.Vertex] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

section Lifts

variable {r r' : ℕ} (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r)
  (hr' : Nat.card (EntriesIn (signEntries κ B σ (-1))) = r') {b b' : ℤ} (hb : b + r = b')

/-- The Thom classes of equal sets of entries. -/
theorem closedRestrict_comp_entryThom {E E' : W.Vertex → Set (Fin N × Fin N)}
    (hE : ∀ a, ∀ p ∈ E a, W.vertex a p.1 = W.vertex a p.2)
    (hE' : ∀ a, ∀ p ∈ E' a, W.vertex a p.1 = W.vertex a p.2) (hr : Nat.card (EntriesIn E) = r)
    (hr' : Nat.card (EntriesIn E') = r) (h : E = E') (h₀ : (entryOpen E k).1 ≤ (entryOpen E' k).1) :
    closedRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) h₀ ≫ entryThom hE' c hr' hb =
      entryThom hE c hr hb := by
  subst h
  have h₁ : closedRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) h₀ = 𝟙 _ :=
    hom_ext_toClosed (isZero_extension_closedPart_of_le h₀ _)
      ((toClosed_comp_closedRestrict h₀).trans (Category.comp_id _).symm)
  exact (congrArg (· ≫ entryThom hE' c hr' hb) h₁).trans (Category.id_comp _)

/-- The Thom classes commute with the powers of the classes of the strands. -/
theorem map_chernPow_comp_levelLift (x : W.Edge) (p : Fin N) {i : ℕ} {d d' : ℤ} (h' : d + r = d')
    (hi : d + i = b) (hi' : d' + i = b') :
    (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ A) k) false).map
        (chernPow c (W.flags.strandCharacter k x p fun _ ↦ id) i hi) ≫ levelLift A σ c hr hb =
      levelLift A σ c hr h' ≫ (sectionsOn F ℓ (entryOpen (W := W) (signEntries κ A σ (-1)) k)
        (entryOpen (W := W) (signEntries κ A σ 1) k)).map
          (chernPow c (W.flags.strandCharacter k x p fun _ ↦ id) i hi') :=
  ((isUnion_signEntries κ A σ k).closedLift_comp_map
    (map_chernPow_comp_entryThom _ c hr h' x p hb hi hi')).symm

variable (h : IsStep σ t n A B)
  (hU : (entryOpen (W := W) (signEntries κ B σ (-1)) k).1 ≤
    (entryOpen (W := W) (signEntries κ A σ (-1)) k).1)
  (hV : (entryOpen (W := W) (signEntries κ A σ 1) k).1 ≤
    (entryOpen (W := W) (signEntries κ B σ 1) k).1)

include h

/-- The Thom classes, if a letter without supports gains a column. -/
theorem levelLift_comp_sectionsRestrict (ht : σ t = 1)
    (hr' : Nat.card (EntriesIn (signEntries κ B σ (-1))) = r)
    (h₀ : (entryOpen (W := W) (kernelEntries κ A) k).1 ≤
      (entryOpen (W := W) (kernelEntries κ B) k).1) :
    levelLift (F := F) A σ c hr hb ≫
        sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b') hU hV =
      closedRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) h₀ ≫
        levelLift B σ c hr' hb := by
  have e : signEntries κ A σ (-1) = signEntries κ B σ (-1) :=
    h.signEntries_eq (by simp [ht])
  exact closedLift_comp_sectionsRestrict _ _ hU hV (entryOpen_mono fun a ↦ (congrFun e a).le) h₀
    (closedRestrict_comp_entryThom c hb _ _ hr hr' e _)

/-- The Thom classes, if a letter with supports loses a column. -/
theorem levelLift_comp_sectionsRestrict_of_eq_neg_one (ht : σ t = -1)
    {q : ℕ} (hq : Nat.card (EntriesIn (columnEntries κ n)) = q) {b₁ : ℤ} (hb₁ : b + q = b₁)
    (hb₂ : b₁ + r' = b') :
    levelLift (F := F) A σ c hr hb ≫
        sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b') hU hV =
      (h.isUnion_kernelEntries ht).closedPair F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) ≫
        (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ B) k) false).map
          (entryThom vertex_eq_of_mem_columnEntries c hq hb₁) ≫ levelLift B σ c hr' hb₂ :=
  closedLift_comp_sectionsRestrict_of_comp (isUnion_signEntries κ A σ k)
    (isUnion_signEntries κ B σ k) hV (h.isUnion_signEntries ht) (h.isUnion_kernelEntries ht)
      (closedPair_comp_entryThom _ c hr hb _ _ (h.signEntries_union (κ := κ) ht) hr' hq hb₂ hb₁)

end Lifts

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

section Classes

variable [Finite W.Edge] [Fintype ι] {r : ℕ}
  (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r) {b b' : ℤ} (hb : b + r = b')
  (hA : ∀ t, A t ≤ m t)

include hA in
/-- The maps to a piece are classes on the closed part where all first columns vanish. -/
theorem exists_levelClass (s : ℤ) : ∃ e : (regularShift F ℓ (W.stack k) s ⟶
      (kernelOver k hκ σ A).image F ℓ b') ≃ₗ[ℤ_[ℓ]] (regularShift F ℓ ((kernelWeb κ A).stack k) s ⟶
        (Charts.closedPart F ℤ_[ℓ] (levelOpen k hκ 1 A 1) false).obj
          (constantTwist F ℓ ((kernelWeb κ A).stack k) b)),
    (∀ x, e (regularShiftEnd F ℓ _ s ≫ x) = regularShiftEnd F ℓ _ s ≫ e x) ∧
      ∀ x, pullClosed F ℓ s b (isSmooth_flagsToKernel κ A k)
        (fun R _ _ x ↦ (mem_levelOpen_one_iff A hκ R x).2) (e x) ≫ levelLift A σ c hr hb =
          (isOver_flagsToKernel A σ hκ k).classMap F ℓ s b'
            ((kernelOver k hκ σ A).toClass b' x) := by
  obtain ⟨i, hi⟩ := exists_levelIso A σ hκ c hr hb hA
  obtain ⟨e, h₁, h₂⟩ := exists_closedClass (P := kernelOver k hκ σ A)
    (T := (kernelWeb κ A).stack k) rfl (U := levelOpen k hκ 1 A 1) (V := levelOpen k hκ 1 A 1)
      HEq.rfl i
  refine ⟨e, h₁, fun x ↦ ?_⟩
  have hφ : ((flagsToKernel κ A).map k).IsSmooth := isSmooth_flagsToKernel κ A k
  have h₃ := h₂ (f := (flagsToKernel κ A).map k) (g := (flagsToKernel κ A).map k) HEq.rfl
    @(isOver_flagsToKernel A σ hκ k).isSmooth @hφ
    (U' := entryOpen (W := W) (kernelEntries κ A) k)
    (fun R _ _ x ↦ (mem_levelOpen_one_iff A hκ R x).2)
    (fun R _ _ x ↦ (mem_levelOpen_one_iff A hκ R x).2) x
  refine (congrArg (· ≫ levelLift A σ c hr hb) h₃).trans ((hi.classMap_comp _).symm.trans ?_)
  refine congrArg ((isOver_flagsToKernel A σ hκ k).classMap F ℓ s b') ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) i.inv_hom_id).trans (Category.comp_id _))

variable {s : ℤ}

/-- The maps to a piece are classes on the closed part where all first columns vanish. -/
def levelClass : (regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ A).image F ℓ b') ≃ₗ[ℤ_[ℓ]]
    (regularShift F ℓ ((kernelWeb κ A).stack k) s ⟶
      (Charts.closedPart F ℤ_[ℓ] (levelOpen k hκ 1 A 1) false).obj
        (constantTwist F ℓ ((kernelWeb κ A).stack k) b)) :=
  (exists_levelClass c hκ hr hb hA s).choose

variable (x : regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ A).image F ℓ b')

/-- The Frobenius map on the classes for maps to a piece. -/
theorem levelClass_regularShiftEnd : levelClass c hκ hr hb hA (regularShiftEnd F ℓ _ s ≫ x) =
    regularShiftEnd F ℓ _ s ≫ levelClass c hκ hr hb hA x :=
  (exists_levelClass c hκ hr hb hA s).choose_spec.1 x

/-- The inverse image of the class for a map to a piece, where all strands are divided. -/
abbrev flagClass : regularShift F ℓ (W.flags.stack k) s ⟶
    (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ A) k) false).obj
      (constantTwist F ℓ (W.flags.stack k) b) :=
  pullClosed F ℓ s b (isSmooth_flagsToKernel κ A k)
    (fun R _ _ x ↦ (mem_levelOpen_one_iff A hκ R x).2) (levelClass c hκ hr hb hA x)

/-- The Thom class takes the inverse image to the one with supports. -/
theorem flagClass_comp_levelLift : flagClass c hκ hr hb hA x ≫ levelLift A σ c hr hb =
    (isOver_flagsToKernel A σ hκ k).classMap F ℓ s b' ((kernelOver k hκ σ A).toClass b' x) :=
  (exists_levelClass c hκ hr hb hA s).choose_spec.2 x

end Classes

section Step

variable [Finite W.Edge] (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  (h : IsStep σ t n A B) {s b : ℤ} {d : Fin (stepDegree σ n + 1) → ℤ} (hd : ∀ i, d i + (i : ℕ) = b)

variable (κ n k) in
/-- The character of the column that is moved. -/
abbrev columnCharacter : Character (W.flags.stack k) :=
  W.flags.strandCharacter k (W.right (κ t).vertex) ((κ t).col n) fun _ ↦ id

/-- The sections for a map to a piece are a sum of products with powers of a Chern class. The last
coefficient belongs to the composite with the map of the letter. -/
theorem exists_classMap_eq_sum {U V : OpenPart (W.flags.stack k)}
    (hA : (kernelOver k hκ σ A).IsOver ((flagsToKernel κ A).map k) U V)
    (hB : (kernelOver k hκ σ B).IsOver ((flagsToKernel κ B).map k) U V)
    (x : regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ A).image F ℓ b) :
    ∃ y : ∀ i, regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ B).image F ℓ (d i),
      y (Fin.last _) = x ≫ stepArrow c hκ hs hN h (hd (Fin.last _)) ∧
        hA.classMap F ℓ s b ((kernelOver k hκ σ A).toClass b x) =
          ∑ i, hB.classMap F ℓ s (d i) ((kernelOver k hκ σ B).toClass (d i) (y i)) ≫
            (sectionsOn F ℓ U V).map (chernPow c (columnCharacter κ n k) i (hd i)) :=
  Correspondence.exists_eq_sum
    (isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h)
    (isOver_flagsToMiddle hκ h hB) hA hB (Web.Hom.map_comp fromMiddleWeb (flagsToMiddle κ A B))
    (Web.Hom.map_comp ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A))
      (flagsToMiddle κ A B)) rfl hd x

variable [Fintype ι] {r r' : ℕ}
  (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r)
  (hr' : Nat.card (EntriesIn (signEntries κ B σ (-1))) = r') {a b' : ℤ} (ha : a + r = b')
  (hb : b + r' = b') (hA : ∀ t, A t ≤ m t) (hB : ∀ t, B t ≤ m t)
  {d' : Fin (stepDegree σ n + 1) → ℤ} (h' : ∀ i, d i + r' = d' i) (hd' : ∀ i, d' i + (i : ℕ) = b')

/-- The inverse image of a map to a piece as a sum, on the sections with supports. -/
theorem exists_flagClass_comp_eq_sum
    (x : regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ A).image F ℓ b') :
    ∃ y : ∀ i, regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ B).image F ℓ (d' i),
      y (Fin.last _) = x ≫ stepArrow c hκ hs hN h (hd' (Fin.last _)) ∧
        flagClass c hκ hr ha hA x ≫ levelLift A σ c hr ha ≫
            sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b')
              h.entryOpen_neg_one_le h.entryOpen_one_le =
          (∑ i, flagClass c hκ hr' (h' i) hB (y i) ≫
            (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ B) k) false).map
              (chernPow c (columnCharacter κ n k) i (hd i))) ≫ levelLift B σ c hr' hb := by
  obtain ⟨y, hy, key⟩ := exists_classMap_eq_sum c hκ hs hN h hd'
    ((isOver_flagsToKernel A σ hκ k).mono h.entryOpen_neg_one_le h.entryOpen_one_le)
      (isOver_flagsToKernel B σ hκ k) x
  refine ⟨y, hy, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (flagClass_comp_levelLift c hκ hr ha hA x)).trans ?_)
  refine ((isOver_flagsToKernel A σ hκ k).classMap_comp_sectionsRestrict _ _ _ _).trans
    (key.trans ?_)
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Preadditive.sum_comp ..).symm
  refine (congrArg (· ≫ _) (flagClass_comp_levelLift c hκ hr' (h' i) hB (y i)).symm).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (map_chernPow_comp_levelLift c hr' hb _ _ (h' i) (hd i) (hd' i)).symm

/-- **The letters without supports.** The inverse image of a map to a piece, on a smaller closed
part, is a sum of products with powers of a Chern class. The last coefficient belongs to the
composite with the map of the letter. -/
theorem exists_flagClass_comp_closedRestrict (ht : σ t = 1)
    (hr' : Nat.card (EntriesIn (signEntries κ B σ (-1))) = r) (hb : b + r = b')
    (h' : ∀ i, d i + r = d' i) (h₀ : (entryOpen (W := W) (kernelEntries κ A) k).1 ≤
      (entryOpen (W := W) (kernelEntries κ B) k).1)
    (x : regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ A).image F ℓ b') :
    ∃ y : ∀ i, regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ B).image F ℓ (d' i),
      y (Fin.last _) = x ≫ stepArrow c hκ hs hN h (hd' (Fin.last _)) ∧
        flagClass c hκ hr hb hA x ≫
            closedRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) h₀ =
          ∑ i, flagClass c hκ hr' (h' i) hB (y i) ≫
            (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ B) k) false).map
              (chernPow c (columnCharacter κ n k) i (hd i)) := by
  obtain ⟨y, hy, key⟩ :=
    exists_flagClass_comp_eq_sum c hκ hs hN h hd hr hr' hb hb hA hB h' hd' x
  have := isIso_levelLift (F := F) B σ hκ c hr' hb
  refine ⟨y, hy, (cancel_mono (levelLift B σ c hr' hb)).1 (Eq.trans ?_ key)⟩
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (levelLift_comp_sectionsRestrict c hr hb h _ _ ht hr' h₀).symm

/-- **The letters with supports.** The product of the inverse image of a map to a piece and the Thom
class of a column is a sum of products with powers of a Chern class. The last coefficient belongs to
the composite with the map of the letter. -/
theorem exists_flagClass_comp_closedPair (ht : σ t = -1) {q : ℕ}
    (hq : Nat.card (EntriesIn (columnEntries κ n)) = q) (hb₁ : a + q = b)
    (x : regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ A).image F ℓ b') :
    ∃ y : ∀ i, regularShift F ℓ (W.stack k) s ⟶ (kernelOver k hκ σ B).image F ℓ (d' i),
      y (Fin.last _) = x ≫ stepArrow c hκ hs hN h (hd' (Fin.last _)) ∧
        flagClass c hκ hr ha hA x ≫ (h.isUnion_kernelEntries ht).closedPair F ℤ_[ℓ]
              (constantTwist F ℓ (W.flags.stack k) a) ≫
            (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ B) k) false).map
              (entryThom vertex_eq_of_mem_columnEntries c hq hb₁) =
          ∑ i, flagClass c hκ hr' (h' i) hB (y i) ≫
            (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ B) k) false).map
              (chernPow c (columnCharacter κ n k) i (hd i)) := by
  have hb : b + r' = b' := by rw [← hd 0, ← hd' 0, ← h' 0, add_right_comm]
  obtain ⟨y, hy, key⟩ :=
    exists_flagClass_comp_eq_sum c hκ hs hN h hd hr hr' ha hb hA hB h' hd' x
  have := isIso_levelLift (F := F) B σ hκ c hr' hb
  refine ⟨y, hy, (cancel_mono (levelLift B σ c hr' hb)).1 (Eq.trans ?_ key)⟩
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (levelLift_comp_sectionsRestrict_of_eq_neg_one c hr hr' ha h _ _ ht hq hb₁ hb).symm

end Step

end FurtherNotions.WebsterWilliamson

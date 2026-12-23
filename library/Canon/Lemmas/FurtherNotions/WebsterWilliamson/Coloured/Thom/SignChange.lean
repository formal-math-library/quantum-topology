import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.FlagMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SignFamilies
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelSteps

/-!
# Change of the signs of the other letters

The pieces of the weight filtration depend on the signs of all letters. For two families of signs
they are isomorphic up to twists. We construct isomorphisms that commute with the maps of a letter,
if the sign of this letter does not change. For the proof all strands are divided. Then the Thom
classes identify the sections with supports with constant sheaves on closed parts, and the inverse
image to the quotient stack of flags is a monomorphism.

## Main definitions

* `FurtherNotions.WebsterWilliamson.levelChange`: the isomorphism between the pieces.

## Main results

* `FurtherNotions.WebsterWilliamson.stepArrow_comp_levelChange`: it commutes with the maps of a letter.
* `FurtherNotions.WebsterWilliamson.isExactFamily_letterArrow_of_eq`: the maps of a letter are exact, if
  they are for other signs of the other letters.
-/

universe w

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Squares

variable {C : Type*} [Category* C] {X X' Y Y' M M₀ M' M₀' L L₀ L' L₀' : C}

/-- Four squares that give a fifth one. -/
theorem comp_comp_eq_of_squares {l : X ⟶ M} {l' : X' ⟶ M'} {p : X ⟶ L₀} {p' : X' ⟶ L₀'}
    {m : M ⟶ L} {m' : M' ⟶ L'} {R : L₀ ⟶ L} {R' : L₀' ⟶ L'} {f : L ⟶ L'} {f₀ : L₀ ⟶ L₀'}
    {θ : X ⟶ X'} (h₁ : l ≫ m = p ≫ R) (h₂ : f₀ ≫ R' = R ≫ f) (h₃ : θ ≫ p' = p ≫ f₀)
    (h₄ : l' ≫ m' = p' ≫ R') : l ≫ m ≫ f = θ ≫ l' ≫ m' := by
  rw [reassoc_of% h₁, ← h₂, ← reassoc_of% h₃, h₄]

/-- The squares for a product with a class. -/
theorem comp_comp_eq_of_products {r : Y ⟶ M₀} {r' : Y' ⟶ M₀'} {u : M₀ ⟶ M} {u' : M₀' ⟶ M'}
    {m : M ⟶ L} {m' : M' ⟶ L'} {m₀ : M₀ ⟶ L₀} {m₀' : M₀' ⟶ L₀'} {p : Y ⟶ L₀} {p' : Y' ⟶ L₀'}
    {R : L₀ ⟶ L} {R' : L₀' ⟶ L'} {f : L ⟶ L'} {f₀ : L₀ ⟶ L₀'} {θ : Y ⟶ Y'} (h₁ : r ≫ m₀ = p)
    (h₁' : r' ≫ m₀' = p') (h₂ : u ≫ m = m₀ ≫ R) (h₂' : u' ≫ m' = m₀' ≫ R') (h₃ : R ≫ f = f₀ ≫ R')
    (h₄ : θ ≫ p' = p ≫ f₀) : (r ≫ u) ≫ m ≫ f = θ ≫ (r' ≫ u') ≫ m' := by
  rw [Category.assoc, reassoc_of% h₂, reassoc_of% h₁, h₃, ← reassoc_of% h₄, ← h₁', Category.assoc,
    Category.assoc, h₂']

end Squares

section Basis

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} [Fintype ι] {Q Q' N N' Z : C}
  {M M' : ι → C} {ξ : ∀ i, M i ⟶ N} {ξ' : ∀ i, M' i ⟶ N'}

/-- The coefficients of two maps, if both bases are compared after a monomorphism. -/
theorem IsImageBasis.coefficient_comp_eq (h : IsImageBasis (𝟭 C) ξ) (h' : IsImageBasis (𝟭 C) ξ')
    {l : Q ⟶ N} {l' : Q' ⟶ N'} {θ : Q ⟶ Q'} {η : ∀ i, M i ⟶ M' i} {j : N ⟶ Z} {j' : N' ⟶ Z}
    [Mono j'] (hl : l ≫ j = θ ≫ l' ≫ j') (hξ : ∀ i, ξ i ≫ j = η i ≫ ξ' i ≫ j') (i : ι) :
    h.coefficient (X := Q) l i ≫ η i = θ ≫ h'.coefficient (X := Q') l' i := by
  have key := h'.coefficient_comp θ l' i
  refine Eq.trans ?_ key
  refine (congrFun (h'.coefficient_eq (y := fun i ↦ h.coefficient (X := Q) l i ≫ η i)
    ((cancel_mono j').1 ?_)) i).symm
  rw [Preadditive.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) ((Preadditive.sum_comp ..).symm.trans
    ((congrArg (· ≫ j) (h.sum_coefficient (X := Q) l)).trans (hl.trans (Category.assoc ..).symm)))
  simp only [Functor.id_map, Category.assoc, hξ]

end Basis

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

section Arrows

variable {c} {S : QuotientStack k} {Q Q₁ Q' Q₁' : ClosedOver S} {K : Correspondence Q Q₁}
  {K' : Correspondence Q' Q₁'} {n : ℕ} (hK : K.right.IsSplit c K.character n)
  (hK' : K'.right.IsSplit c K'.character n) {b b' : ℤ} {t t' : Fin (n + 1) → ℤ}
  (ht : ∀ i, t i + (i : ℕ) = b) (ht' : ∀ i, t' i + (i : ℕ) = b')
  {θ : Q.image F ℓ b ⟶ Q'.image F ℓ b'} {η : ∀ i, Q₁.image F ℓ (t i) ⟶ Q₁'.image F ℓ (t' i)}

/-- The maps that two correspondences give, if these are compared after a monomorphism. -/
theorem Correspondence.arrow_comp_eq {Z : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    {j : K.middle.image F ℓ b ⟶ Z} {j' : K'.middle.image F ℓ b' ⟶ Z} (hj' : Mono j')
    (hl : K.left.pull F ℓ b ≫ j = θ ≫ K'.left.pull F ℓ b' ≫ j')
    (hξ : ∀ i, (K.right.pull F ℓ (t i) ≫ ClosedOver.mulPow c K.character (ht i)) ≫ j =
      η i ≫ (K'.right.pull F ℓ (t' i) ≫ ClosedOver.mulPow c K'.character (ht' i)) ≫ j') :
    Correspondence.arrow hK (ht (Fin.last _)) ≫ η (Fin.last _) =
      θ ≫ Correspondence.arrow hK' (ht' (Fin.last _)) := by
  rw [Correspondence.arrow_eq, Correspondence.arrow_eq]
  exact (hK b t ht).coefficient_comp_eq (hK' b' t' ht') hl hξ _

end Arrows

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {A B : ι → ℕ}
  {σ σ' : ι → ℤˣ} {t : ι} {n : Fin (m t)} [Finite W.Vertex] [Finite W.Edge] [IsAlgClosed F]
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

section Flags

variable {r r' : ℕ} (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r)
  (hr' : Nat.card (EntriesIn (signEntries κ A σ' (-1))) = r') {a b b' : ℤ} (h : a + r = b)
  (h' : a + r' = b')

/-- The change of the signs of letters, where all strands are divided. -/
def flagChange : (sectionsOn F ℓ (entryOpen (W := W) (signEntries κ A σ (-1)) k)
      (entryOpen (W := W) (signEntries κ A σ 1) k)).obj (constantTwist F ℓ (W.flags.stack k) b) ⟶
    (sectionsOn F ℓ (entryOpen (W := W) (signEntries κ A σ' (-1)) k)
      (entryOpen (W := W) (signEntries κ A σ' 1) k)).obj (constantTwist F ℓ (W.flags.stack k) b') :=
  (@asIso _ _ _ _ _ (isIso_levelLift A σ hκ c hr h)).inv ≫ levelLift A σ' c hr' h'

/-- The change of the signs takes the Thom classes to each other. -/
theorem levelLift_comp_flagChange :
    levelLift A σ c hr h ≫ flagChange c hκ hr hr' h h' = levelLift A σ' c hr' h' :=
  (@asIso _ _ _ _ _ (isIso_levelLift A σ hκ c hr h)).hom_inv_id_assoc _

/-- The change of the signs commutes with the powers of the classes of the strands. -/
theorem map_chernPow_comp_flagChange (x : W.Edge) (p : Fin N) {i : ℕ} {a₁ d d' : ℤ}
    (h₁ : a₁ + r = d) (h₁' : a₁ + r' = d') (hi : d + i = b) (hi' : d' + i = b') :
    (sectionsOn F ℓ (entryOpen (W := W) (signEntries κ A σ (-1)) k)
        (entryOpen (W := W) (signEntries κ A σ 1) k)).map
          (chernPow c (W.flags.strandCharacter k x p fun _ ↦ id) i hi) ≫
        flagChange c hκ hr hr' h h' =
      flagChange c hκ hr hr' h₁ h₁' ≫
        (sectionsOn F ℓ (entryOpen (W := W) (signEntries κ A σ' (-1)) k)
          (entryOpen (W := W) (signEntries κ A σ' 1) k)).map
            (chernPow c (W.flags.strandCharacter k x p fun _ ↦ id) i hi') := by
  have := isIso_levelLift (F := F) A σ hκ c hr h₁
  have ha : a₁ + i = a := by lia
  have h₂ := map_chernPow_comp_levelLift (F := F) c (κ := κ) (A := A) hr h x p h₁ ha hi
  have h₃ := map_chernPow_comp_levelLift (F := F) c (κ := κ) (A := A) hr' h' x p h₁' ha hi'
  refine (cancel_epi (levelLift A σ c hr h₁)).1 ?_
  rw [← Category.assoc, ← h₂, Category.assoc, levelLift_comp_flagChange, ← Category.assoc,
    levelLift_comp_flagChange, h₃]

end Flags

section Restrict

variable (h : IsStep σ t n A B) (ht : σ t = σ' t)

variable {r r' q q' : ℕ} (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r)
  (hr' : Nat.card (EntriesIn (signEntries κ A σ' (-1))) = r')
  (hq : Nat.card (EntriesIn (signEntries κ B σ (-1))) = q)
  (hq' : Nat.card (EntriesIn (signEntries κ B σ' (-1))) = q') {a a' b b' : ℤ} (ha : a + r = b)
  (hb : a + r' = b') (ha' : a' + q = b) (hb' : a' + q' = b')

/-- The change of the signs of the other letters commutes with the restriction for a step. -/
theorem flagChange_comp_sectionsRestrict :
    flagChange c hκ hr hr' ha hb ≫ sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b')
        (h.of_eq ht).entryOpen_neg_one_le (h.of_eq ht).entryOpen_one_le =
      sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) h.entryOpen_neg_one_le
        h.entryOpen_one_le ≫ flagChange c hκ hq hq' ha' hb' := by
  have := isIso_levelLift (F := F) A σ hκ c hr ha
  have h' := h.of_eq ht
  refine (cancel_epi (levelLift A σ c hr ha)).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (levelLift_comp_flagChange c hκ hr hr' ha hb)).trans
      (Eq.trans ?_ (Category.assoc _ _ _))))
  obtain hσ | hσ := Int.units_eq_one_or (σ t)
  · have hσ' : σ' t = 1 := ht ▸ hσ
    have e : signEntries κ A σ (-1) = signEntries κ B σ (-1) := h.signEntries_eq (by simp [hσ])
    have e' : signEntries κ A σ' (-1) = signEntries κ B σ' (-1) := h'.signEntries_eq (by simp [hσ'])
    obtain rfl : r = q := by rw [← hr, ← hq, e]
    obtain rfl : r' = q' := by rw [← hr', ← hq', e']
    obtain rfl : a = a' := by lia
    have h₀ : (entryOpen (W := W) (kernelEntries κ A) k).1 ≤
        (entryOpen (W := W) (kernelEntries κ B) k).1 :=
      entryOpen_mono fun a ↦ kernelEntries_mono (fun s ↦ by
        obtain rfl | hs := eq_or_ne s t
        · have := (h.eq_or.resolve_right fun h ↦ by simp [hσ] at h).2
          lia
        · exact (h.eq_of_ne s hs).le) a
    have h₁ := levelLift_comp_sectionsRestrict (F := F) c hr ha h h.entryOpen_neg_one_le
      h.entryOpen_one_le hσ hq h₀
    have h₂ := levelLift_comp_sectionsRestrict (F := F) c hr' hb h' h'.entryOpen_neg_one_le
      h'.entryOpen_one_le hσ' hq' h₀
    refine h₂.trans (Eq.trans ?_ (congrArg (· ≫ flagChange c hκ hq hq' ha' hb') h₁).symm)
    exact (congrArg (_ ≫ ·) (levelLift_comp_flagChange c hκ hq hq' ha' hb')).symm.trans
      (Category.assoc _ _ _).symm
  · have hσ' : σ' t = -1 := ht ▸ hσ
    have h₀ := h.natCard_signEntries hκ hσ
    have ha₁ : a + Nat.card (EntriesIn (columnEntries κ n)) = a' := by lia
    have h₁ := levelLift_comp_sectionsRestrict_of_eq_neg_one (F := F) c hr hq ha h
      h.entryOpen_neg_one_le h.entryOpen_one_le hσ rfl ha₁ ha'
    have h₂ := levelLift_comp_sectionsRestrict_of_eq_neg_one (F := F) c hr' hq' hb h'
      h'.entryOpen_neg_one_le h'.entryOpen_one_le hσ' rfl ha₁ hb'
    refine h₂.trans (Eq.trans ?_ (congrArg (· ≫ flagChange c hκ hq hq' ha' hb') h₁).symm)
    refine (congrArg (_ ≫ _ ≫ ·) (levelLift_comp_flagChange c hκ hq hq' ha' hb')).symm.trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Restrict

section Levels

variable (k W) in
omit [Fintype k] [Finite W.Vertex] [Finite W.Edge] in
/-- The quotient stack where all strands are divided is smooth over the given one. -/
theorem isSmooth_fromFlags : (W.fromFlags.map k).IsSmooth :=
  W.isFlag_fromFlags.isSmooth

omit [Fintype k] [Finite W.Vertex] [Finite W.Edge] in
/-- The map from the quotient stack where all strands are divided. -/
theorem map_comp_flagsToKernel :
    (kernelOver k hκ σ A).map.comp ((flagsToKernel κ A).map k) = W.fromFlags.map k :=
  Web.Hom.map_comp (W.fromRefined (kernelColumns κ A)) (flagsToKernel κ A)

variable (k F ℓ A σ) in
/-- The inverse image of a piece of the weight filtration, where all strands are divided. -/
def flagPull (b : ℤ) : (kernelOver k hκ σ A).image F ℓ b ⟶
    (partsOver (isSmooth_fromFlags k W) (entryOpen (W := W) (signEntries κ A σ (-1)) k)
      (entryOpen (W := W) (signEntries κ A σ 1) k)).image F ℓ b :=
  ((isOver_flagsToKernel A σ hκ k).hom (isSmooth_fromFlags k W)
    (map_comp_flagsToKernel hκ)).pull F ℓ b

variable [Fintype ι] {r r' : ℕ} (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r)
  (hr' : Nat.card (EntriesIn (signEntries κ A σ' (-1))) = r') {a b b' : ℤ} (h : a + r = b)
  (h' : a + r' = b')

/-- The pieces for two choices of the signs are isomorphic. -/
theorem exists_levelChange (hA : ∀ t, A t ≤ m t) :
    ∃ θ : (kernelOver k hκ σ A).image F ℓ b ≅ (kernelOver k hκ σ' A).image F ℓ b',
      θ.hom ≫ flagPull k F ℓ A σ' hκ b' =
        flagPull k F ℓ A σ hκ b ≫ partMap (isSmooth_fromFlags k W)
          (flagChange c hκ hr hr' h h') := by
  have h₁ := isIso_levelLift (F := F) A σ hκ c hr h
  obtain ⟨i, hi⟩ := exists_levelIso (F := F) A σ hκ c hr h hA
  obtain ⟨i', hi'⟩ := exists_levelIso (F := F) A σ' hκ c hr' h' hA
  refine ⟨partIso (W.isSmooth_fromRefined (kernelColumns κ A) k) (i.symm ≪≫ i'), ?_⟩
  exact partMap_comp_pull (T := (kernelWeb κ A).stack k)
    (W.isSmooth_fromRefined (kernelColumns κ A) k) (isSmooth_fromFlags k W)
    (map_comp_flagsToKernel (A := A) (σ := σ) hκ)
    (isOver_flagsToKernel A σ hκ k) (isOver_flagsToKernel A σ' hκ k)
    (map_inv_comp_sectionsMap (W.isSmooth_fromRefined (kernelColumns κ A) k)
      (l := @asIso _ _ _ _ _ h₁) hi hi')

end Levels

section Step

variable (h : IsStep σ t n A B)

include h in
omit [Fintype k] [Finite W.Vertex] [Finite W.Edge] in
/-- The map from the quotient stack where all strands are divided. -/
theorem map_comp_flagsToMiddle : (levelCorrespondence hκ h).middle.map.comp
    ((flagsToMiddle κ A B).map k) = W.fromFlags.map k :=
  (congrArg (Map.comp · ((flagsToMiddle κ A B).map k)) (Web.Hom.map_comp
    (W.fromRefined (kernelColumns κ B)) ((kernelWeb κ B).fromRefined
      (kernelColumns (W := W) κ A)))).trans (Web.Hom.map_comp _ (flagsToMiddle κ A B))

variable (k F ℓ) in
/-- The inverse image of a correspondence, where all strands are divided. -/
def middlePull (b : ℤ) : (levelCorrespondence hκ h).middle.image F ℓ b ⟶
    (partsOver (isSmooth_fromFlags k W) (entryOpen (W := W) (signEntries κ B σ (-1)) k)
      (entryOpen (W := W) (signEntries κ B σ 1) k)).image F ℓ b :=
  ((isOver_flagsToMiddle hκ h (isOver_flagsToKernel B σ hκ k)).hom (isSmooth_fromFlags k W)
    (map_comp_flagsToMiddle hκ h)).pull F ℓ b

variable {b b' : ℤ}

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [Finite W.Vertex] [Finite W.Edge] [IsAlgClosed F] in
/-- The inverse images for the left side of a correspondence. -/
theorem left_pull_comp_middlePull :
    (levelCorrespondence hκ h).left.pull F ℓ b ≫ middlePull k F ℓ hκ h b =
      flagPull k F ℓ A σ hκ b ≫ partMap (isSmooth_fromFlags k W)
        (sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) h.entryOpen_neg_one_le
          h.entryOpen_one_le) := by
  have h₁ := (isOver_flagsToKernel A σ hκ k).mono h.entryOpen_neg_one_le h.entryOpen_one_le
  refine (ClosedOver.Hom.pull_comp_pull _ _ (h₁.hom (isSmooth_fromFlags k W)
    (map_comp_flagsToKernel hκ)) (Web.Hom.map_comp fromMiddleWeb (flagsToMiddle κ A B)) b).trans ?_
  exact ((isOver_flagsToKernel A σ hκ k).pull_comp_partMap (isSmooth_fromFlags k W)
    (map_comp_flagsToKernel hκ) h₁ h.entryOpen_neg_one_le h.entryOpen_one_le).symm

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [Finite W.Vertex] [Finite W.Edge] [IsAlgClosed F] in
/-- The inverse images for the right side of a correspondence. -/
theorem right_pull_comp_middlePull :
    (levelCorrespondence (k := k) hκ h).right.pull F ℓ b ≫ middlePull k F ℓ hκ h b =
      flagPull k F ℓ B σ hκ b :=
  ClosedOver.Hom.pull_comp_pull (F := F) (ℓ := ℓ) _ _
    ((isOver_flagsToKernel B σ hκ k).hom (isSmooth_fromFlags k W) (map_comp_flagsToKernel hκ))
    (Web.Hom.map_comp ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A))
      (flagsToMiddle κ A B)) b

omit [Finite W.Vertex] [Finite W.Edge] [IsAlgClosed F] in
/-- The inverse images of products with powers of the Chern class of a correspondence. -/
theorem mulPow_comp_middlePull {i : ℕ} {d : ℤ} (hi : d + i = b) :
    ClosedOver.mulPow c (levelCorrespondence hκ h).character hi ≫ middlePull k F ℓ hκ h b =
      middlePull k F ℓ hκ h d ≫ partMap (isSmooth_fromFlags k W)
        ((sectionsOn F ℓ (entryOpen (W := W) (signEntries κ B σ (-1)) k)
          (entryOpen (W := W) (signEntries κ B σ 1) k)).map
            (chernPow c (columnCharacter κ n k) i hi)) :=
  ClosedOver.Hom.mulPow_comp_pull c _ rfl hi

include c in
/-- The inverse images of a correspondence are monomorphisms. -/
theorem mono_middlePull (hN : ClosedBaseChange N k F ℓ) : Mono (middlePull k F ℓ hκ h b) := by
  have : Finite (middleWeb κ B A).Vertex := ‹Finite W.Vertex›
  have : Finite (middleWeb κ B A).Edge := ‹Finite W.Edge›
  have : Nonempty (middleWeb κ B A).Edge := ⟨W.right (κ t).vertex⟩
  have : NeZero N := ⟨fun h ↦ (h ▸ (κ t).col n).elim0⟩
  have h₁ := isMonoPull_fromFlags (V := middleWeb κ B A) c hN
  have h₂ := Web.Hom.map_comp (k := k) ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A))
    (flagsToMiddle κ A B)
  have h₃ := isOver_flagsToMiddle hκ h (isOver_flagsToKernel B σ hκ k)
  exact h₃.mono_pull (isSmooth_fromFlags k W) (map_comp_flagsToMiddle hκ h)
    (ClosedOver.mem_of_mem_support_pullback (Q := kernelOver k hκ σ B)
      ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k) h₂
        fun R _ _ x ↦ (mem_levelOpen_iff B σ hκ (-1) R x).2)
    (ClosedOver.mem_closed_pullback_of_mem (Q := kernelOver k hκ σ B)
      ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k) h₂
        fun R _ _ x ↦ (mem_levelOpen_iff B σ hκ 1 R x).1)
    (h₁ _ _ (levelCorrespondence hκ h).middle.isSmooth (levelCorrespondence hκ h).middle.support
      (levelCorrespondence hκ h).middle.closed h₃.isSmooth b)

end Step

section Change

variable [Fintype ι] {b b' b₁ b₁' : ℤ} (hA : ∀ t, A t ≤ m t) (hB : ∀ t, B t ≤ m t)

variable (κ σ) in
/-- The number of the entries in the first columns of the letters with supports. -/
abbrev supportCard (A : ι → ℕ) : ℕ :=
  Nat.card (EntriesIn (signEntries κ A σ (-1)))

/-- The isomorphism between the pieces for two choices of the signs. -/
def levelChange (hb : b + supportCard κ σ' A = b' + supportCard κ σ A) :
    (kernelOver k hκ σ A).image F ℓ b ≅ (kernelOver k hκ σ' A).image F ℓ b' :=
  (exists_levelChange (a := b - supportCard κ σ A) c hκ rfl rfl (sub_add_cancel _ _)
    (by lia) hA).choose

/-- The inverse image of the isomorphism, where all strands are divided. -/
theorem levelChange_hom_comp_flagPull (hb : b + supportCard κ σ' A = b' + supportCard κ σ A) :
    (levelChange c hκ hA hb).hom ≫ flagPull k F ℓ A σ' hκ b' =
      flagPull k F ℓ A σ hκ b ≫ partMap (isSmooth_fromFlags k W)
        (flagChange (a := b - supportCard κ σ A) c hκ rfl rfl (sub_add_cancel _ _) (by lia)) :=
  (exists_levelChange (a := b - supportCard κ σ A) c hκ rfl rfl (sub_add_cancel _ _)
    (by lia) hA).choose_spec

variable (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  (h : IsStep σ t n A B) (ht : σ t = σ' t)

/-- **Change of the signs of the other letters.** The maps of a letter commute with the isomorphisms
between the pieces for two choices of the signs that agree at this letter. -/
theorem stepArrow_comp_levelChange (hb : b + supportCard κ σ' A = b' + supportCard κ σ A)
    (hb₁ : b₁ + supportCard κ σ' B = b₁' + supportCard κ σ B) (e : b₁ + stepDegree σ n = b)
    (e' : b₁' + stepDegree σ' n = b') :
    stepArrow c hκ hs hN h e ≫ (levelChange c hκ hB hb₁).hom =
      (levelChange c hκ hA hb).hom ≫ stepArrow c hκ hs hN (h.of_eq ht) e' := by
  have hd : stepDegree σ n = stepDegree σ' n := by rw [stepDegree, stepDegree, ht]
  have h' := h.of_eq ht
  have hK := isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h
  suffices key : ∀ (d : ℕ) (_ : stepDegree σ n = d) (hK' : (levelCorrespondence (k := k) hκ
      h').right.IsSplit c (levelCorrespondence hκ h').character d) (e' : b₁' + d = b'),
      Correspondence.arrow hK e ≫ (levelChange c hκ hB hb₁).hom =
        (levelChange c hκ hA hb).hom ≫ Correspondence.arrow hK' e' from
    key _ hd (isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h') e'
  rintro _ rfl hK' e'
  let s (i : Fin (stepDegree σ n + 1)) : ℤ := b - (i : ℕ)
  let s' (i : Fin (stepDegree σ n + 1)) : ℤ := b' - (i : ℕ)
  obtain rfl : b₁ = s (Fin.last _) := eq_sub_of_add_eq e
  obtain rfl : b₁' = s' (Fin.last _) := eq_sub_of_add_eq e'
  have hs (i : Fin (stepDegree σ n + 1)) : s i + supportCard κ σ' B = s' i + supportCard κ σ B := by
    have : (Fin.last (stepDegree σ n) : ℕ) = stepDegree σ n := rfl
    lia
  have hB' : b + supportCard κ σ' B = b' + supportCard κ σ B := by
    have := hs 0
    simpa [s, s'] using this
  refine Correspondence.arrow_comp_eq hK hK' (t := s) (t' := s') (fun i ↦ sub_add_cancel b _)
    (fun i ↦ sub_add_cancel b' _) (η := fun i ↦ (levelChange c hκ hB (hs i)).hom)
    (j := middlePull k F ℓ hκ h b ≫ partMap (isSmooth_fromFlags k W)
      (flagChange (a := b - supportCard κ σ B) c hκ rfl rfl (sub_add_cancel _ _) (by lia)))
    (mono_middlePull c hκ h' hN) ?_ fun i ↦ ?_
  · have h₁ := left_pull_comp_middlePull (k := k) (F := F) (ℓ := ℓ) (b := b) hκ h
    have h₂ := left_pull_comp_middlePull (k := k) (F := F) (ℓ := ℓ) (b := b') hκ h'
    have h₃ := levelChange_hom_comp_flagPull c hκ hA hb
    refine comp_comp_eq_of_squares h₁ ?_ h₃ h₂
    refine (partMap_comp_partMap ..).trans (Eq.trans ?_ (partMap_comp_partMap ..).symm)
    exact congrArg (partMap _) (flagChange_comp_sectionsRestrict c hκ h ht ..)
  · have h₁ := right_pull_comp_middlePull (k := k) (F := F) (ℓ := ℓ) (b := s i) hκ h
    have h₂ := right_pull_comp_middlePull (k := k) (F := F) (ℓ := ℓ) (b := s' i) hκ h'
    have h₃ := mulPow_comp_middlePull c hκ h (sub_add_cancel b (i : ℕ))
    have h₄ := mulPow_comp_middlePull c hκ h' (sub_add_cancel b' (i : ℕ))
    have h₅ := levelChange_hom_comp_flagPull c hκ hB (hs i)
    refine comp_comp_eq_of_products h₁ h₂ h₃ h₄ ?_ h₅
    refine (partMap_comp_partMap ..).trans (Eq.trans ?_ (partMap_comp_partMap ..).symm)
    exact congrArg (partMap _) (map_chernPow_comp_flagChange c hκ ..)

end Change

section Exact

omit [Finite W.Edge] in
include hκ in
/-- For a step of a letter, the numbers of entries with supports change in the same way for all
signs of the other letters. -/
theorem IsStep.supportCard_add (h : IsStep σ t n A B) (ht : σ t = σ' t) :
    supportCard κ σ' A + supportCard κ σ B = supportCard κ σ' B + supportCard κ σ A := by
  obtain hσ | hσ := Int.units_eq_one_or (σ t)
  · have e : signEntries κ A σ (-1) = signEntries κ B σ (-1) := h.signEntries_eq (by simp [hσ])
    have e' : signEntries κ A σ' (-1) = signEntries κ B σ' (-1) :=
      (h.of_eq ht).signEntries_eq (by simp [← ht, hσ])
    simp only [supportCard, e, e']
  · have h₁ := h.natCard_signEntries hκ hσ
    have h₂ := (h.of_eq ht).natCard_signEntries hκ (ht ▸ hσ)
    lia

variable [Fintype ι] [DecidableEq ι] {M : ι → ℕ} (hM : ∀ t, M t ≤ m t)
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)

include hM in
/-- **Exactness for other signs.** The maps of a letter are exact, if they are for other signs of
the other letters and all twists of the pieces. -/
theorem isExactFamily_letterArrow_of_eq {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {H : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) ⥤ 𝒜} [H.Additive]
    (ht : σ t = σ' t) (h : ∀ {b : (∀ t, Fin (M t + 1)) → ℤ}
      (hb : ∀ {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)},
        IsStep σ t n (fun t ↦ I t) (fun t ↦ J t) → b J + stepDegree σ n = b I),
      IsExactFamily H (twistedArrow c hκ hs hN hb)) :
    IsExactFamily H fun I J : ∀ t, Fin (M t + 1) ↦
      letterArrow hκ σ' c hs hN t (fun t ↦ I t) fun t ↦ J t := by
  have hI (I : ∀ t, Fin (M t + 1)) (t : ι) : (I t : ℕ) ≤ m t := (I t).is_le.trans (hM t)
  let b (I : ∀ t, Fin (M t + 1)) : ℤ := levelTwist m σ' (fun t ↦ I t) +
    supportCard κ σ (fun t ↦ I t) - supportCard κ σ' (fun t ↦ I t)
  have hb {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)}
      (h : IsStep σ t n (fun t ↦ I t) (fun t ↦ J t)) : b J + stepDegree σ n = b I := by
    have h₁ := h.supportCard_add hκ ht
    have h₂ := levelTwist_add (h.of_eq ht)
    have h₃ : stepDegree σ n = stepDegree σ' n := by rw [stepDegree, stepDegree, ht]
    simp only [b]
    lia
  refine isExactFamily_letterArrow_of_iso c hκ hs hN hb ht
    (fun I ↦ levelChange c hκ (hI I) (sub_add_cancel _ _)) (fun {n I J} h ↦ ⟨1, ?_⟩) (h hb)
  rw [one_smul]
  exact stepArrow_comp_levelChange c hκ (hI I) (hI J) hs hN h ht _ _ _ _

end Exact

end FurtherNotions.WebsterWilliamson

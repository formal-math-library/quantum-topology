/-
The translated mirror image of the differentials of Rickard complexes.
-/
import Canon.Lemmas.FoamCategories.Rickard.Differentials
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslateCompletion
import Canon.Lemmas.FoamCategories.Invariance.RickardOrder

/-!
# The translated mirror image of a cup between two blocks

The translated mirror image sends the cup between a block of `a` letters `(ε, i)` and a block of
`b` letters `(-ε, i)` to a unit multiple of the cup between the blocks in the other order
(`FoamCat.mirrorCell_cupDiagram`), and so the differential between two terms of a Rickard complex
to a unit multiple of the cup between the terms with the blocks in the other order
(`FoamCat.exists_translated_cup`).  So for a weight `v` on which the coroots vanish it sends
`T_i 1_λ` to `T_i 1_(v - s_i λ)` (`FoamCat.nonempty_translated_rickardComplex`).

## Main results

* `FoamCat.mirrorCell_cupDiagram`, `FoamCat.exists_translated_cup`.
* `FoamCat.nonempty_translated_rickardComplex`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Generic

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R] {ε : ℤˣ} {i : I} {lam mu : X} {a b : ℕ}

/-- The idempotent before a cup between blocks is absorbed by the cup and the idempotent after
it. -/
theorem divIdem_cupCell_absorb (hQ0 : Q i i = 0)
    (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
    (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu) :
    divIdem _ lam mu hw₀ ≫ cupCell (R := R) (k := k) hw₀ hw₁ ≫ divIdem _ lam mu hw₁ =
      cupCell (R := R) (k := k) hw₀ hw₁ ≫ divIdem _ lam mu hw₁ := by
  rw [divIdem_eq_toEnd, divIdem_eq_toEnd]
  exact idem_cup_absorb (R := R) hQ0 (plainWord_twoBlock ε i a b)
    (plainWord_twoBlock ε i (a + 1) (b + 1)) _

end Generic

variable {h : I → X →+ ℤ}

section Mirror

variable {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}

omit [CommRing k] in
/-- The translated mirror image of the generator of a cup. -/
theorem translatedMirrorGen_cupGen (v : X) (ε : ℤˣ) (i : I) (μ : X) :
    translatedMirrorGen α v (cupGen ε i μ) = cupGen (-ε) i (v - μ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [translatedMirrorGen, regionGen, mirrorGen, cupGen, Gen.lunit, Gen.unit, Gen.extra,
      Gen.reg, leftReg, neg_add_eq_sub]

/-- The scalar of a cup in the translated mirror image is a unit. -/
theorem isUnit_translatedMirrorSign_cupGen (v : X) (ε : ℤˣ) (i : I) (μ : X) :
    IsUnit (translatedMirrorSign α c c' v (cupGen ε i μ)) := by
  refine IsUnit.mul ?_ (Units.isUnit _)
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [mirrorSign, cupGen, Gen.lunit, Gen.unit, Gen.extra]

/-- The translated mirror image of a cup between two blocks is a unit multiple of the cup between
the blocks in the other order. -/
theorem mirrorCell_cupDiagram (v lam M : X) (ε : ℤˣ) (i : I) (a b : ℕ)
    (hM : v - wordAct (act α) (List.replicate a (ε, i) ++ List.replicate b (-ε, i)) lam = M) :
    ∃ u : kˣ, mirrorCell k (translatedMirrorGen α v) (translatedMirrorSign α c c' v)
        (cupDiagram k α lam ε i a b) = (u : k) • cupDiagram k α M (-ε) i b a := by
  refine ⟨(isUnit_translatedMirrorSign_cupGen (c := c) (c' := c') (α := α) v ε i
    (wordAct (act α) (List.replicate b (-ε, i)) lam)).unit, ?_⟩
  subst hM
  simp only [cupDiagram, gen, mirrorCell_ι, IsUnit.unit_spec, translatedMirrorGen_cupGen,
    List.reverse_replicate, neg_neg, wordAct_append]
  congr 3
  have h1 := wordAct_reverse (neg := fun x => v - x) (act_sub_mirror (α := α) v)
    (List.replicate a (ε, i)) (wordAct (act α) (List.replicate b (-ε, i)) lam)
  rw [List.reverse_replicate] at h1
  rw [h1]

variable [Fact (IsBubbleCompatible α h Q c)] [Fact (IsBubbleCompatible α h Q c')]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (v : X) (hv : ∀ i, h i v = 0) {i : I} {lam : X} {ε : ℤˣ} {a b : ℕ}

omit hα hQ in
include hQ0 in
/-- The translated mirror image of a 2-morphism between products of divided powers cut down by
their idempotents, when the idempotent before the image is absorbed. -/
theorem translated_sandwich {w₀ w₁ w₀' w₁' : List (ℤˣ × I × ℕ)} {mu : X}
    {hw₀ : lam + QuantumGroup.Udot.wtDiv α w₀ = mu} {hw₁ : lam + QuantumGroup.Udot.wtDiv α w₁ = mu}
    (r₀ : w₀.reverse = w₀') (r₁ : w₁.reverse = w₁')
    {hw₀' : v - mu + QuantumGroup.Udot.wtDiv α w₀' = v - lam}
    {hw₁' : v - mu + QuantumGroup.Udot.wtDiv α w₁' = v - lam}
    (p₀ : translatedHom (c' := c') v (U.word k α h Q c w₀ lam mu hw₀) =
      U.word k α h Q c' w₀' (v - mu) (v - lam) hw₀')
    (p₁ : translatedHom (c' := c') v (U.word k α h Q c w₁ lam mu hw₁) =
      U.word k α h Q c' w₁' (v - mu) (v - lam) hw₁')
    (x : U.word k α h Q c w₀ lam mu hw₀ ⟶ U.word k α h Q c w₁ lam mu hw₁)
    {y : U.word k α h Q c' w₀' (v - mu) (v - lam) hw₀' ⟶
      U.word k α h Q c' w₁' (v - mu) (v - lam) hw₁'}
    (hy : eqToHom p₀.symm ≫ translatedMirror hQs v hv x ≫ eqToHom p₁ = y)
    (habs : U.divIdem k α h Q c' _ _ _ hw₀' ≫ y ≫ U.divIdem k α h Q c' _ _ _ hw₁' =
      y ≫ U.divIdem k α h Q c' _ _ _ hw₁') :
    eqToHom p₀.symm ≫ translatedMirror hQs v hv
        (U.divIdem k α h Q c _ _ _ hw₀ ≫ x ≫ U.divIdem k α h Q c _ _ _ hw₁) ≫
        eqToHom p₁ ≫ U.divIdem k α h Q c' _ _ _ hw₁' =
      U.divIdem k α h Q c' _ _ _ hw₀' ≫ y ≫ U.divIdem k α h Q c' _ _ _ hw₁' := by
  subst r₀ r₁ hy
  have hm := isMirror_translated_fact (α := α) (c := c) (c' := c') hQs v hv
  have key : ∀ {a b : U k α h Q c'} {f₀ f₁ : a ⟶ b} {g₀ g₁ : a ⟶ b} (p₀ : f₀ = g₀) (p₁ : f₁ = g₁)
      (e₀ : f₀ ⟶ f₀) (e₁ : f₁ ⟶ f₁) (z : f₀ ⟶ f₁) (d₀ : g₀ ⟶ g₀) (d₁ : g₁ ⟶ g₁),
      (eqToHom p₀.symm ≫ e₀ ≫ eqToHom p₀) ≫ d₀ = d₀ →
      (eqToHom p₁.symm ≫ e₁ ≫ eqToHom p₁) ≫ d₁ = d₁ →
      d₀ ≫ (eqToHom p₀.symm ≫ z ≫ eqToHom p₁) ≫ d₁ =
        (eqToHom p₀.symm ≫ z ≫ eqToHom p₁) ≫ d₁ →
      eqToHom p₀.symm ≫ (e₀ ≫ z ≫ e₁) ≫ eqToHom p₁ ≫ d₁ =
        d₀ ≫ (eqToHom p₀.symm ≫ z ≫ eqToHom p₁) ≫ d₁ := by
    intro a b f₀ f₁ g₀ g₁ p₀ p₁ e₀ e₁ z d₀ d₁ h₀ h₁ h₂
    subst p₀ p₁
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₀ h₁ h₂ ⊢
    rw [Category.assoc, Category.assoc, h₁]
    conv_lhs => rw [← h₂, ← Category.assoc, h₀]
  rw [show translatedMirror hQs v hv (U.divIdem k α h Q c w₀ lam mu hw₀ ≫ x ≫
      U.divIdem k α h Q c w₁ lam mu hw₁) =
      translatedMirror (c' := c') hQs v hv (U.divIdem k α h Q c w₀ lam mu hw₀) ≫
        translatedMirror hQs v hv x ≫
          translatedMirror hQs v hv (U.divIdem k α h Q c w₁ lam mu hw₁) from
    (hm.homMap_comp _ _).trans (congrArg (_ ≫ ·) (hm.homMap_comp _ _))]
  exact key p₀ p₁ _ _ _ _ _
    (homMap_translated_divIdem_absorb hm hv Fact.out Fact.out hQs hQ0 hw₀ rfl).1
    (homMap_translated_divIdem_absorb hm hv Fact.out Fact.out hQs hQ0 hw₁ rfl).1 habs

/-- A class conjugated by equalities of 1-morphisms is a multiple of a class with the same
underlying span. -/
theorem eqToHom_cell_eqToHom {L : Type*} {G : Type*} {Y : Type*} {actY : L → Y → Y} {reg : G → Y}
    {dom cod : G → List L} {R : Y → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k actY reg dom cod R} {f f' g g' : a ⟶ b} (e : f = f') (e' : g = g')
    {x x' : PreCell k L G} {r : k} (hxx : x = r • x')
    (hx : x ∈ cells k actY reg dom cod a.as f.1 g.1)
    (hx' : x' ∈ cells k actY reg dom cod a.as f'.1 g'.1) :
    eqToHom e.symm ≫ cell f g x hx ≫ eqToHom e' = r • cell f' g' x' hx' := by
  subst e e' hxx
  simpa using cell_smul r hx'

omit hα hQ in
include hQ0 in
/-- **The translated mirror image of a cup between two products of divided powers**: a unit
multiple of the cup between the blocks in the other order. -/
theorem exists_translated_cup {mu : X} {η : ℤˣ} {a' : ℕ} (hη : -ε = η) (ha : a = a')
    (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
    (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
    (hw₀' : v - mu + QuantumGroup.Udot.wtDiv α (twoBlock η i b a') = v - lam)
    (hw₁' : v - mu + QuantumGroup.Udot.wtDiv α (twoBlock η i (b + 1) (a' + 1)) = v - lam)
    (p₀ : translatedHom (c' := c') v (U.word k α h Q c (twoBlock ε i a b) lam mu hw₀) =
      U.word k α h Q c' (twoBlock η i b a') (v - mu) (v - lam) hw₀')
    (p₁ : translatedHom (c' := c') v (U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam mu hw₁) =
      U.word k α h Q c' (twoBlock η i (b + 1) (a' + 1)) (v - mu) (v - lam) hw₁') :
    ∃ u : kˣ, eqToHom p₀.symm ≫ translatedMirror hQs v hv
        (U.divIdem k α h Q c _ _ _ hw₀ ≫ cupCell hw₀ hw₁ ≫ U.divIdem k α h Q c _ _ _ hw₁) ≫
        eqToHom p₁ ≫ U.divIdem k α h Q c' _ _ _ hw₁' =
      (u : k) • (U.divIdem k α h Q c' _ _ _ hw₀' ≫ cupCell hw₀' hw₁' ≫
        U.divIdem k α h Q c' _ _ _ hw₁') := by
  subst hη ha
  have : HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c' lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_left⟩
  obtain ⟨u, hu⟩ := mirrorCell_cupDiagram (α := α) (c := c) (c' := c') v lam (v - mu) ε i a b
    (by rw [← plainWord_twoBlock, wordAct_plainWord, hw₀])
  have hy : eqToHom p₀.symm ≫ translatedMirror hQs v hv (cupCell hw₀ hw₁) ≫ eqToHom p₁ =
      (u : k) •
        (cupCell hw₀' hw₁' : (U.word k α h Q c' _ _ _ hw₀') ⟶ U.word k α h Q c' _ _ _ hw₁') := by
    refine Eq.trans (congrArg (fun z => eqToHom p₀.symm ≫ z ≫ eqToHom p₁)
      ((isMirror_translated_fact (α := α) (c := c) (c' := c') hQs v hv).homMap_cell _ _)) ?_
    exact eqToHom_cell_eqToHom p₀ p₁ hu _ _
  have hrev : ∀ A B : ℕ, (twoBlock ε i A B).reverse = twoBlock (-ε) i B A := fun A B => by
    simp [twoBlock]
  have habs := divIdem_cupCell_absorb (R := fun lam x y => coreRel k α Q lam x y ∪
    extendedRel k α h c' lam x y) (k := k) (hQ0 i) hw₀' hw₁'
  have key : ∀ {D : Type _} [Category D] [Preadditive D] [Linear k D] {A B : D} (d₀ : A ⟶ A)
      (y : A ⟶ B) (d₁ : B ⟶ B) (r : k), d₀ ≫ (r • y) ≫ d₁ = r • (d₀ ≫ y ≫ d₁) :=
    fun d₀ y d₁ r => by simp
  refine ⟨u, (translated_sandwich hQ0 hQs v hv (hrev a b) (hrev (a + 1) (b + 1)) p₀ p₁ _ hy
    ((key _ _ _ _).trans ((congrArg ((u : k) • ·) habs).trans
      (Linear.smul_comp _ _ _ _ _ _).symm))).trans (key _ _ _ _)⟩

/-- The translated mirror image of a product of divided powers, with the reversed sequence written
as another one. -/
def translatedReverseIso {w w' : List (ℤˣ × I × ℕ)} {mu : X}
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (r : w.reverse = w')
    (hw' : v - mu + QuantumGroup.Udot.wtDiv α w' = v - lam) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := U.grading k α h Q c' C hα hQ0 hQ
    ((translatedMirrorData C hα hQ0 hQ hQs v hv).completed
        (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))).obj
        (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t) ≅
      U.divPowObj k α h Q c' C hα hQ0 hQ w' (v - mu) (v - lam) hw' t :=
  translatedDivPowIso C hα hQ0 hQ hQs v hv w lam mu hw t ≪≫ eqToIso (by subst r; rfl)

/-- The entry of the image of a morphism between products of divided powers, with the reversed
sequences written as other ones. -/
theorem divEntry_translated_reverse {w₀ w₁ w₀' w₁' : List (ℤˣ × I × ℕ)} {mu : X}
    {hw₀ : lam + QuantumGroup.Udot.wtDiv α w₀ = mu} {hw₁ : lam + QuantumGroup.Udot.wtDiv α w₁ = mu}
    (r₀ : w₀.reverse = w₀') (r₁ : w₁.reverse = w₁')
    {hw₀' : v - mu + QuantumGroup.Udot.wtDiv α w₀' = v - lam}
    {hw₁' : v - mu + QuantumGroup.Udot.wtDiv α w₁' = v - lam} {t t' : ℤ}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ w₀ lam mu hw₀ t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w₁ lam mu hw₁ t')
    (p₀ : translatedHom (c' := c') v (U.word k α h Q c w₀ lam mu hw₀) =
      U.word k α h Q c' w₀' (v - mu) (v - lam) hw₀')
    (p₁ : translatedHom (c' := c') v (U.word k α h Q c w₁ lam mu hw₁) =
      U.word k α h Q c' w₁' (v - mu) (v - lam) hw₁') :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := U.grading k α h Q c' C hα hQ0 hQ
    divEntry ((translatedReverseIso C hα hQ0 hQ hQs v hv hw₀ r₀ hw₀' t).inv ≫
        ((translatedMirrorData (c' := c') C hα hQ0 hQ hQs v hv).completed
          (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))).map φ ≫
        (translatedReverseIso C hα hQ0 hQ hQs v hv hw₁ r₁ hw₁' t').hom) =
      eqToHom p₀.symm ≫ translatedMirror hQs v hv (divEntry φ) ≫ eqToHom p₁ ≫
        U.divIdem k α h Q c' _ _ _ hw₁' := by
  subst r₀ r₁
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := U.grading k α h Q c' C hα hQ0 hQ
  refine Eq.trans (congrArg divEntry ?_) (divEntry_translated_conj C hα hQ0 hQ hQs v hv φ)
  exact congrArg₂ (fun a b => a ≫ _ ≫ b) (Category.id_comp _) (Category.comp_id _)

omit [Fact (IsBubbleCompatible α h Q c')] hα hQ in
/-- The cup between two terms is a unit multiple of the plain cup between their idempotents. -/
theorem blocksCup_eq_smul (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    ∃ u : kˣ, blocksCup k α h Q c ε i lam a b hab =
      (u : k) • (U.divIdem k α h Q c _ _ _ (add_wtDiv_twoBlock α h hab) ≫
        cupCell (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
        U.divIdem k α h Q c _ _ _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab))) := by
  refine ⟨cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam), ?_⟩
  have key : ∀ {D : Type _} [Category D] [Preadditive D] [Linear k D] {A B : D} (d₀ : A ⟶ A)
      (y : A ⟶ B) (d₁ : B ⟶ B) (r : k), d₀ ≫ (r • y) ≫ d₁ = r • (d₀ ≫ y ≫ d₁) :=
    fun d₀ y d₁ r => by simp
  exact (congrArg (fun z => U.divIdem k α h Q c _ _ _ (add_wtDiv_twoBlock α h hab) ≫ z ≫
      U.divIdem k α h Q c _ _ _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab)))
    (cell_smul _ _)).trans (key _ _ _ _)

/-- **The translated mirror image of a differential**, in entries. -/
theorem exists_translated_cupHom {η : ℤˣ} {a' : ℕ} (hη : -ε = η) (ha : a = a')
    (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (r : (twoBlock ε i a b).reverse = twoBlock η i b a')
    (r' : (twoBlock ε i (a + 1) (b + 1)).reverse = twoBlock η i (b + 1) (a' + 1))
    (hw : v - (lam - h i lam • α i) + QuantumGroup.Udot.wtDiv α (twoBlock η i b a') = v - lam)
    (hw' : v - (lam - h i lam • α i) + QuantumGroup.Udot.wtDiv α
      (twoBlock η i (b + 1) (a' + 1)) = v - lam) (t t' : ℤ)
    (φ : blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) t')
    (hφ : divEntry φ = blocksCup k α h Q c ε i lam a b hab) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := U.grading k α h Q c' C hα hQ0 hQ
    ∃ u : kˣ, divEntry ((translatedReverseIso C hα hQ0 hQ hQs v hv (add_wtDiv_twoBlock α h hab)
          r hw t).inv ≫
        ((translatedMirrorData (c' := c') C hα hQ0 hQ hQs v hv).completed
          (Shifted.mk (U.obj k α h Q c lam))
          (Shifted.mk (U.obj k α h Q c (lam - h i lam • α i)))).map φ ≫
        (translatedReverseIso C hα hQ0 hQ hQs v hv
          (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) r' hw' t').hom) =
      (u : k) • (U.divIdem k α h Q c' _ _ _ hw ≫ cupCell hw hw' ≫
        U.divIdem k α h Q c' _ _ _ hw') := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := U.grading k α h Q c' C hα hQ0 hQ
  have p₀ : translatedHom (c' := c') v (U.word k α h Q c _ lam _ (add_wtDiv_twoBlock α h hab)) =
      U.word k α h Q c' _ _ (v - lam) hw :=
    (reverseHom_sub_word v _ lam _ _).trans (Subtype.ext (congrArg plainWord r))
  have p₁ : translatedHom (c' := c') v
      (U.word k α h Q c _ lam _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab))) =
      U.word k α h Q c' _ _ (v - lam) hw' :=
    (reverseHom_sub_word v _ lam _ _).trans (Subtype.ext (congrArg plainWord r'))
  obtain ⟨u, hu⟩ := exists_translated_cup (c' := c') hQ0 hQs v hv hη ha
    (add_wtDiv_twoBlock α h hab) (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) hw hw' p₀ p₁
  obtain ⟨u₀, hu₀⟩ := blocksCup_eq_smul (k := k) (α := α) (c := c) (Q := Q) hab
  refine ⟨u₀ * u, (divEntry_translated_reverse C hα hQ0 hQ hQs v hv r r' _ p₀ p₁).trans ?_⟩
  refine (congrArg (fun z => eqToHom p₀.symm ≫ translatedMirror hQs v hv z ≫ eqToHom p₁ ≫
    U.divIdem k α h Q c' _ _ _ hw')
    (hφ.trans hu₀)).trans ?_
  have key : ∀ {D : Type _} [Category D] [Preadditive D] [Linear k D] {A B B' A' : D}
      (q₀ : A ⟶ B) (q₁ : B' ⟶ A') (y : B ⟶ B') (z : A ⟶ A') (u₀ u : kˣ),
      q₀ ≫ y ≫ q₁ = (u : k) • z → q₀ ≫ ((u₀ : k) • y) ≫ q₁ = ((u₀ * u : kˣ) : k) • z :=
    fun q₀ q₁ y z u₀ u hz => by
      rw [Linear.smul_comp, Linear.comp_smul, hz, smul_smul, Units.val_mul]
  rw [LinearMap.map_smul]
  exact key _ _ _ _ u₀ u hu

end Mirror

section Complex

universe w'

variable {F : Type w'} [Field F] {Q : I → I → MvPolynomial (Fin 2) F} {c c' : X → I → Fˣ}
  [Fact (IsBubbleCompatible α h Q c)] [Fact (IsBubbleCompatible α h Q c')]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (v : X) (hv : ∀ i, h i v = 0) (i : I) (lam : X)

omit [Fact (IsBubbleCompatible α h Q c')] in
/-- A complex with the terms of a Rickard complex in the other order of the blocks, to a weight
equal to the reflected one, is that Rickard complex. -/
theorem nonempty_iso_rickardComplex_of_otherOrder' {mu : X} (hmu : lam - h i lam • α i = mu)
    (K : letI := U.grading F α h Q c C hα hQ0 hQ
      CochainComplex (Idempotents.Karoubi (Mat_ ((Shifted.mk (U.obj F α h Q c lam) :
        Shifted (U F α h Q c)) ⟶ Shifted.mk (U.obj F α h Q c mu)))) ℤ)
    (hneg : ∀ s : ℕ, Limits.IsZero (K.X (Int.negSucc s)))
    (hw : ∀ s : ℕ, lam + QuantumGroup.Udot.wtDiv α
      (twoBlock (-rickardSign (h i lam)) i s ((h i lam).natAbs + s)) = mu)
    (hw' : ∀ s : ℕ, lam + QuantumGroup.Udot.wtDiv α
      (twoBlock (-rickardSign (h i lam)) i (s + 1) ((h i lam).natAbs + s + 1)) = mu)
    (e : ∀ s : ℕ, K.X s ≅ U.divPowObj F α h Q c C hα hQ0 hQ _ lam mu (hw s)
      (-((C.d i : ℤ) * s)))
    (hd : ∀ s : ℕ, ∃ u : Fˣ,
      divEntry ((e s).inv ≫ K.d (Int.ofNat s) (Int.ofNat (s + 1)) ≫ (e (s + 1)).hom) =
        (u : F) • (U.divIdem F α h Q c _ _ _ (hw s) ≫ cupCell (hw s) (hw' s) ≫
          U.divIdem F α h Q c _ _ _ (hw' s))) :
    Nonempty (K ≅ hmu ▸ rickardComplex F α h Q c C hα hQ0 hQ i lam) := by
  subst hmu
  have hab : ∀ s : ℕ, ((-rickardSign (h i lam) : ℤˣ) : ℤ) * h i lam =
      (((h i lam).natAbs + s : ℕ) : ℤ) - (s : ℤ) := fun s => by
    rw [Units.val_neg, neg_mul, rickardSign_mul _ s]
    ring
  refine nonempty_iso_rickardComplex_of_otherOrder K hneg hab e fun s => ?_
  obtain ⟨u, hu⟩ := hd s
  obtain ⟨u', hu'⟩ := blocksCup_eq_smul (k := F) (α := α) (Q := Q) (c := c) (hab s)
  refine ⟨u * u'⁻¹, hu.trans ?_⟩
  rw [hu', Units.val_mul, smul_smul, mul_assoc, Units.inv_mul, mul_one]

include hα hv in
/-- The translated reflected weight has the same coroot. -/
theorem coroot_sub_reflect : h i (v - (lam - h i lam • α i)) = h i lam := by
  rw [map_sub, map_sub, map_zsmul, hv, hα, C.cartan_diag, smul_eq_mul]
  ring

include hα hv in
/-- The translated reflected weight reflects to `v` minus the weight. -/
theorem sub_reflect_reflect :
    v - (lam - h i lam • α i) - h i (v - (lam - h i lam • α i)) • α i = v - lam := by
  rw [coroot_sub_reflect C hα v hv]
  abel

/-- **The translated mirror image of a Rickard complex** is the Rickard complex at `v` minus the
reflected weight. -/
theorem nonempty_translated_rickardComplex :
    letI := U.grading F α h Q c C hα hQ0 hQ
    letI := U.grading F α h Q c' C hα hQ0 hQ
    letI := (translatedMirrorData (c' := c') C hα hQ0 hQ hQs v hv).completed_additive
      (Shifted.mk (U.obj F α h Q c lam)) (Shifted.mk (U.obj F α h Q c (lam - h i lam • α i)))
    Nonempty ((((translatedMirrorData (c' := c') C hα hQ0 hQ hQs v hv).completed
        (Shifted.mk (U.obj F α h Q c lam))
        (Shifted.mk (U.obj F α h Q c (lam - h i lam • α i)))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (rickardComplex F α h Q c C hα hQ0 hQ i lam) ≅
      (sub_reflect_reflect C hα v hv i lam ▸
        rickardComplex F α h Q c' C hα hQ0 hQ i (v - (lam - h i lam • α i)) :
        CochainComplex (Idempotents.Karoubi (Mat_
          ((Shifted.mk (U.obj F α h Q c' (v - (lam - h i lam • α i))) :
              Shifted (U F α h Q c')) ⟶ Shifted.mk (U.obj F α h Q c' (v - lam))))) ℤ)) := by
  let _ := U.grading F α h Q c C hα hQ0 hQ
  let _ := U.grading F α h Q c' C hα hQ0 hQ
  let _ := (translatedMirrorData (c' := c') C hα hQ0 hQ hQs v hv).completed_additive
    (Shifted.mk (U.obj F α h Q c lam)) (Shifted.mk (U.obj F α h Q c (lam - h i lam • α i)))
  have hn := coroot_sub_reflect C hα v hv i lam
  have r : ∀ s : ℕ, (twoBlock (rickardSign (h i lam)) i ((h i lam).natAbs + s) s).reverse =
      twoBlock (-rickardSign (h i (v - (lam - h i lam • α i)))) i s
        ((h i (v - (lam - h i lam • α i))).natAbs + s) := fun s => by
    simp [twoBlock, hn]
  have r' : ∀ s : ℕ,
      (twoBlock (rickardSign (h i lam)) i ((h i lam).natAbs + s + 1) (s + 1)).reverse =
      twoBlock (-rickardSign (h i (v - (lam - h i lam • α i)))) i (s + 1)
        ((h i (v - (lam - h i lam • α i))).natAbs + s + 1) := fun s => r (s + 1)
  have hw : ∀ s : ℕ, v - (lam - h i lam • α i) + QuantumGroup.Udot.wtDiv α
      (twoBlock (-rickardSign (h i (v - (lam - h i lam • α i)))) i s
        ((h i (v - (lam - h i lam • α i))).natAbs + s)) = v - lam := fun s => by
    rw [← r]
    exact sub_add_wtDiv_reverse (add_wtDiv_twoBlock α h (rickardSign_mul _ s))
  refine nonempty_iso_rickardComplex_of_otherOrder' C hα hQ0 hQ i _
    (sub_reflect_reflect C hα v hv i lam) _
    (fun s => Functor.map_isZero ((translatedMirrorData (c' := c') C hα hQ0 hQ hQs v hv).completed
      (Shifted.mk (U.obj F α h Q c lam)) (Shifted.mk (U.obj F α h Q c (lam - h i lam • α i))))
      (isZero_reflectZero F α h Q c C hα hQ0 hQ i lam)) hw
    (fun s => hw (s + 1))
    (fun s => translatedReverseIso C hα hQ0 hQ hQs v hv
      (add_wtDiv_twoBlock α h (rickardSign_mul (h i lam) s)) (r s) (hw s) _) fun s => ?_
  have hdiff : (rickardComplex F α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s)
      (Int.ofNat (s + 1)) = cupHom F α h Q c C hα hQ0 hQ (rickardSign_mul (h i lam) s)
        (-((C.d i : ℤ) * s)) (-((C.d i : ℤ) * (s + 1 : ℕ))) (by push_cast; ring) :=
    CochainComplex.of_d (rickardTerm F α h Q c C hα hQ0 hQ i lam)
      (rickardDiff F α h Q c C hα hQ0 hQ i lam) (Int.ofNat s)
  exact exists_translated_cupHom (c := c) (c' := c') C hα hQ0 hQ hQs v hv
    (η := -rickardSign (h i (v - (lam - h i lam • α i))))
    (a' := (h i (v - (lam - h i lam • α i))).natAbs + s) (by rw [hn]) (by rw [hn])
    (rickardSign_mul (h i lam) s) (r s) (r' s) (hw s) (hw (s + 1)) (-((C.d i : ℤ) * s))
    (-((C.d i : ℤ) * (s + 1 : ℕ)))
    ((rickardComplex F α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s) (Int.ofNat (s + 1)))
    ((congrArg divEntry hdiff).trans rfl)

end Complex

end FoamCat

end

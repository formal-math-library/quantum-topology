/-
The scalar 6j-symbols of a relative spherical category.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Symbols
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.VertexBases
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralIdentities

/-!
# The symbol system of a relative spherical category

Dual bases are chosen once for every pair of an object and a tensor product of two objects. The
scalar symbol of a positive tetrahedron is the weighted scalar of the composite of its four basis
vectors, that of a negative one of the mirror composite. The five-term identity is the
Biedenharn–Elliott identity, the orthonormality relation is that of tetrahedral composites and
the fusion law is the multiplicativity of the weight, read through duality.

## Main definitions

* `SpineCalculus.symbolSystem`: the symbol system of basic data and a weight.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

section ChosenBases

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (U P : C)

/-- `U` is generic simple and has dual bases at `P`. -/
def HasBases : Prop :=
  ∃ hU : IsGenericSimple k 𝒞 X U, Nonempty (hC.isTrivalentAmbidextrous.DualBases hU P)

/-- The chosen dual bases. -/
noncomputable def chosenBases (h : HasBases hC U P) :
    hC.isTrivalentAmbidextrous.DualBases h.1 P :=
  h.2.some

open Classical in
/-- The number of chosen basis vectors, none where there are no bases. -/
noncomputable def baseCard : ℕ :=
  if h : HasBases hC U P then (chosenBases hC U P h).card else 0

open Classical in
/-- The chosen vector of a given number into `P`. -/
noncomputable def baseInto (r : ℕ) : U ⟶ P :=
  if h : HasBases hC U P then
    if hr : r < (chosenBases hC U P h).card then (chosenBases hC U P h).into ⟨r, hr⟩ else 0
  else 0

open Classical in
/-- The chosen vector of a given number out of `P`. -/
noncomputable def baseOut (r : ℕ) : P ⟶ U :=
  if h : HasBases hC U P then
    if hr : r < (chosenBases hC U P h).card then (chosenBases hC U P h).out ⟨r, hr⟩ else 0
  else 0

variable {hC U P} (h : HasBases hC U P)

/-- The number of basis vectors. -/
theorem baseCard_eq : baseCard hC U P = (chosenBases hC U P h).card :=
  dif_pos h

/-- A number below the count names a basis vector into `P`. -/
theorem baseInto_eq (r : Fin (chosenBases hC U P h).card) :
    baseInto hC U P r = (chosenBases hC U P h).into r := by
  rw [baseInto, dif_pos h, dif_pos r.2]

/-- A number below the count names a basis vector out of `P`. -/
theorem baseOut_eq (r : Fin (chosenBases hC U P h).card) :
    baseOut hC U P r = (chosenBases hC U P h).out r := by
  rw [baseOut, dif_pos h, dif_pos r.2]

/-- A sum over the numbers below the count is a sum over the basis. -/
theorem sum_range_baseCard {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.range (baseCard hC U P), f r = ∑ r : Fin (chosenBases hC U P h).card, f r := by
  rw [baseCard_eq h, Finset.sum_range]

/-- The weighted scalars of the chosen vectors are Kronecker deltas. -/
theorem value_baseInto_baseOut {r s : ℕ} (hr : r < baseCard hC U P) (hs : s < baseCard hC U P) :
    hC.isTrivalentAmbidextrous.value h.1 (baseInto hC U P r ≫ baseOut hC U P s) =
      if r = s then 1 else 0 := by
  rw [baseCard_eq h] at hr hs
  rw [baseInto_eq h ⟨r, hr⟩, baseOut_eq h ⟨s, hs⟩, (chosenBases hC U P h).value_comp]
  simp [Fin.ext_iff]

end ChosenBases

/-- The scalar symbol of a tetrahedron, positive or negative, with labels `i, j, e, l, m, n` and
indices on its faces. -/
noncomputable def categorySixJ (hC : IsAmbidextrousSpherical k 𝒞 X d) (pos : Bool) (i j e l m n : C)
    (a₁ a₂ a₃ a₄ : ℕ) : k :=
  d m * endScalar k (match pos with
    | true => tetraComp (baseInto hC m (e ⊗ l) a₁) (baseInto hC e (i ⊗ j) a₂)
        (baseOut hC n (j ⊗ l) a₃) (baseOut hC m (i ⊗ n) a₄)
    | false => tetraCompMirror (baseInto hC m (i ⊗ n) a₄) (baseInto hC n (j ⊗ l) a₃)
        (baseOut hC e (i ⊗ j) a₂) (baseOut hC m (e ⊗ l) a₁))

section Labels

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (A : RepresentativeSystem k 𝒞 X)

/-- Labels whose degrees add to a generic degree have bases. -/
theorem hasBases_of_mem {g g' : G} (hgg' : g + g' ∉ X) {U V W : C}
    (hU : IsGenericSimple k 𝒞 X U) (hV : V ∈ degreeLabels A g) (hW : W ∈ degreeLabels A g') :
    HasBases hC U (V ⊗ W) :=
  ⟨hU, exists_dualBases_of_generic hC hU hgg'
    (hC.grading.tensor_mem (degree_of_mem hV) (degree_of_mem hW))⟩

/-- The chosen bases over the labels of a degree resolve the identity. -/
theorem sum_chosenBases {g g' : G} (hgg' : g + g' ∉ X) {V W : C} (hV : V ∈ degreeLabels A g)
    (hW : W ∈ degreeLabels A g') :
    ∑ x : ↥(degreeLabels A (g + g')), d (x : C) •
      ∑ r, (chosenBases hC _ _ (hasBases_of_mem hC A hgg' (isGenericSimple_of_mem x.2) hV hW)).out r
        ≫ (chosenBases hC _ _
          (hasBases_of_mem hC A hgg' (isGenericSimple_of_mem x.2) hV hW)).into r = 𝟙 (V ⊗ W) :=
  sum_dualBases_of_generic hC hgg'
    (hC.grading.tensor_mem (degree_of_mem hV) (degree_of_mem hW))
    (isRepresentingFamily_degreeLabels A hgg') _

end Labels

section Identities

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (A : RepresentativeSystem k 𝒞 X)

/-- The five-term identity of the chosen bases. -/
theorem fiveTerm_categorySixJ {g₁ g₂ g₃ g₄ : G} (h₂₃ : g₂ + g₃ ∉ X)
    (h₁₂₃ : g₁ + g₂ + g₃ ∉ X) (h₂₃₄ : g₂ + g₃ + g₄ ∉ X) (h₁₂₃₄ : g₁ + g₂ + g₃ + g₄ ∉ X)
    {a b c e q p m s t : C} (ha : a ∈ degreeLabels A g₁) (hb : b ∈ degreeLabels A g₂)
    (hc : c ∈ degreeLabels A g₃) (he : e ∈ degreeLabels A g₄)
    (hq : q ∈ degreeLabels A (g₁ + g₂)) (hp : p ∈ degreeLabels A (g₁ + g₂ + g₃))
    (hm : m ∈ degreeLabels A (g₁ + g₂ + g₃ + g₄)) (hs : s ∈ degreeLabels A (g₃ + g₄))
    (ht : t ∈ degreeLabels A (g₂ + g₃ + g₄)) (u₁ u₂ u₃ v₃ v₂ v₁ : ℕ) :
    ∑ r ∈ Finset.range (baseCard hC m (q ⊗ s)),
        categorySixJ hC true q c p e m s u₁ u₂ v₃ r *
          categorySixJ hC true a b q s m t r u₃ v₂ v₁ =
      ∑ x ∈ degreeLabels A (g₂ + g₃), d x * ∑ r ∈ Finset.range (baseCard hC x (b ⊗ c)),
        ∑ y ∈ Finset.range (baseCard hC p (a ⊗ x)), ∑ z ∈ Finset.range (baseCard hC t (x ⊗ e)),
          categorySixJ hC true a b q c p x u₂ u₃ r y *
            categorySixJ hC true a x p e m t u₁ y z v₁ *
              categorySixJ hC true b c x e t s z r v₃ v₂ := by
  have h₃₄' : (g₁ + g₂) + (g₃ + g₄) ∉ X := by rwa [← add_assoc]
  have hD := hasBases_of_mem hC A h₃₄' (isGenericSimple_of_mem hm) hq hs
  have hE := fun x : ↥(degreeLabels A (g₂ + g₃)) =>
    hasBases_of_mem hC A h₂₃ (isGenericSimple_of_mem x.2) hb hc
  have hF := fun x : ↥(degreeLabels A (g₂ + g₃)) => hasBases_of_mem hC A
    (g := g₁) (g' := g₂ + g₃) (by rwa [← add_assoc]) (isGenericSimple_of_mem hp) ha x.2
  have hG := fun x : ↥(degreeLabels A (g₂ + g₃)) => hasBases_of_mem hC A
    (g := g₂ + g₃) (g' := g₄) h₂₃₄ (isGenericSimple_of_mem ht) x.2 he
  have key := hC.isTrivalentAmbidextrous.biedenharnElliott (isGenericSimple_of_mem hm)
    (isGenericSimple_of_mem hp) (isGenericSimple_of_mem ht) (baseInto hC m (p ⊗ e) u₁)
    (baseInto hC p (q ⊗ c) u₂) (baseInto hC q (a ⊗ b) u₃) (baseOut hC s (c ⊗ e) v₃)
    (baseOut hC t (b ⊗ s) v₂) (baseOut hC m (a ⊗ t) v₁) (chosenBases hC _ _ hD)
    (fun x : ↥(degreeLabels A (g₂ + g₃)) => isGenericSimple_of_mem x.2)
    (fun x => chosenBases hC _ _ (hE x)) (sum_chosenBases hC A h₂₃ hb hc)
    (fun x => chosenBases hC _ _ (hF x)) (fun x => chosenBases hC _ _ (hG x))
  simp only [value_eq_endScalar] at key
  rw [sum_range_baseCard hD, ← Finset.sum_coe_sort (degreeLabels A (g₂ + g₃))]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (key.trans ?_)
  · simp only [categorySixJ, baseInto_eq hD, baseOut_eq hD]
  · refine Finset.sum_congr rfl fun x _ => congrArg (d x * ·) ?_
    rw [sum_range_baseCard (hE x)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_range_baseCard (hF x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_range_baseCard (hG x)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [categorySixJ, baseInto_eq (hE x), baseOut_eq (hE x), baseInto_eq (hF x),
      baseOut_eq (hF x), baseInto_eq (hG x), baseOut_eq (hG x)]

open Classical in
/-- The orthonormality relation of the chosen bases. -/
theorem orthonormality_categorySixJ {g₁ g₂ g₃ : G} (h₁₂ : g₁ + g₂ ∉ X) (h₂₃ : g₂ + g₃ ∉ X)
    (h₁₂₃ : g₁ + g₂ + g₃ ∉ X) {i j l e e' m : C} (hi : i ∈ degreeLabels A g₁)
    (hj : j ∈ degreeLabels A g₂) (hl : l ∈ degreeLabels A g₃)
    (he : e ∈ degreeLabels A (g₁ + g₂)) (he' : e' ∈ degreeLabels A (g₁ + g₂))
    (hm : m ∈ degreeLabels A (g₁ + g₂ + g₃)) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ < baseCard hC m (e ⊗ l)) (ha₂ : a₂ < baseCard hC e (i ⊗ j))
    (hb₁ : b₁ < baseCard hC m (e' ⊗ l)) (hb₂ : b₂ < baseCard hC e' (i ⊗ j)) :
    ∑ n ∈ degreeLabels A (g₂ + g₃), d n * ∑ r ∈ Finset.range (baseCard hC n (j ⊗ l)),
        ∑ s ∈ Finset.range (baseCard hC m (i ⊗ n)),
          categorySixJ hC true i j e l m n a₁ a₂ r s *
            categorySixJ hC false i j e' l m n b₁ b₂ r s =
      if e = e' ∧ a₁ = b₁ ∧ a₂ = b₂ then (d e)⁻¹ else 0 := by
  have hE := hasBases_of_mem hC A h₁₂ (isGenericSimple_of_mem he) hi hj
  have hM := hasBases_of_mem hC A (g := g₁ + g₂) (g' := g₃) h₁₂₃ (isGenericSimple_of_mem hm) he hl
  have hD := fun n : ↥(degreeLabels A (g₂ + g₃)) =>
    hasBases_of_mem hC A h₂₃ (isGenericSimple_of_mem n.2) hj hl
  have hD' := fun n : ↥(degreeLabels A (g₂ + g₃)) => hasBases_of_mem hC A
    (g := g₁) (g' := g₂ + g₃) (by rwa [← add_assoc]) (isGenericSimple_of_mem hm) hi n.2
  have key := hC.isTrivalentAmbidextrous.orthonormality (isGenericSimple_of_mem hm)
    (baseInto hC m (e ⊗ l) a₁) (baseInto hC e (i ⊗ j) a₂) (baseOut hC e' (i ⊗ j) b₂)
    (baseOut hC m (e' ⊗ l) b₁) (fun n : ↥(degreeLabels A (g₂ + g₃)) => isGenericSimple_of_mem n.2)
    (fun n => chosenBases hC _ _ (hD n)) (sum_chosenBases hC A h₂₃ hj hl)
    (fun n => chosenBases hC _ _ (hD' n))
  rw [← Finset.sum_coe_sort (degreeLabels A (g₂ + g₃))]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => congrArg (d n * ·) ?_) (key.trans ?_)
  · rw [sum_range_baseCard (hD n)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_range_baseCard (hD' n)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [categorySixJ, value_eq_endScalar, baseInto_eq (hD n), baseOut_eq (hD n),
      baseInto_eq (hD' n), baseOut_eq (hD' n)]
  by_cases hee : e = e'
  · subst hee
    obtain ⟨x, hx⟩ := hC.isTrivalentAmbidextrous.exists_smul_id (isGenericSimple_of_mem he)
      (baseInto hC e (i ⊗ j) a₂ ≫ baseOut hC e (i ⊗ j) b₂)
    have hx' := value_baseInto_baseOut hE ha₂ hb₂
    rw [hx, FurtherTheory.IsTrivalentAmbidextrous.value_smul_id] at hx'
    rw [hx, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, map_smul, value_baseInto_baseOut hM ha₁ hb₁,
      smul_eq_mul]
    have hd0 := hC.dim_ne_zero e (isGenericSimple_of_mem he)
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂] at hx' ⊢
    · exact eq_inv_of_mul_eq_one_right hx'
    · exact hx'.resolve_left hd0
  · have hz : baseInto hC e (i ⊗ j) a₂ ≫ baseOut hC e' (i ⊗ j) b₂ = 0 :=
      hom_eq_zero_of_isEmpty hC e e' (isGenericSimple_of_mem he) (isGenericSimple_of_mem he')
        ⟨fun f => hee (eq_of_iso_label he he' f)⟩ _
    simp [hz, hee]

variable {hC}

/-- Dual bases count the morphisms out of `P` too. -/
theorem card_eq_finrank_out {U P : C} {hU : IsGenericSimple k 𝒞 X U}
    (D : hC.isTrivalentAmbidextrous.DualBases hU P) : D.card = Module.finrank k (P ⟶ U) := by
  have hli : LinearIndependent k D.out := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have h₁ := congrArg (fun y => hC.isTrivalentAmbidextrous.value hU (D.into r ≫ y)) hg
    simpa [Preadditive.comp_sum, Linear.comp_smul, D.value_comp] using h₁
  have hsp : ⊤ ≤ Submodule.span k (Set.range D.out) := by
    intro g _
    rw [D.expand_out g]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

omit [PivotalCategoryB C] in
/-- Moving a tensor factor to the other side keeps the dimension of a space of morphisms. -/
theorem finrank_hom_tensor_eq {U W W' Z : C} (e : (Wᘁ : C) ≅ W') :
    Module.finrank k (U ⟶ Z ⊗ W') = Module.finrank k (U ⊗ W ⟶ Z) := by
  refine (LinearEquiv.finrank_eq (R := k)
    { toEquiv := (tensorRightHomEquiv U W (Wᘁ : C) Z).trans
        ((whiskerLeftIso Z e).homToEquiv)
      map_add' := fun f g => by simp [tensorRightHomEquiv]
      map_smul' := fun c f => by simp [tensorRightHomEquiv] }).symm

variable (hC)

/-- The fusion law in terms of the chosen bases. -/
theorem fusion_baseCard (hb : IsStateSumWeight k 𝒞 X b) {g g' : G} (hg' : g' ∉ X)
    (hgg' : g + g' ∉ X) {e : C} (he : e ∈ degreeLabels A g) :
    ∑ l ∈ degreeLabels A g', ∑ m ∈ degreeLabels A (g + g'),
      b l * b m * (baseCard hC m (e ⊗ l) : k) = b e := by
  classical
  have hn := hC.small.neg_notMem hg'
  have he' : e ∈ degreeLabels A (g + g' + -g') := by simpa using he
  choose w hwm hwi using fun l (hl : l ∈ degreeLabels A g') => exists_dual_label hl hn
  rw [weight_eq_sum_degreeLabels hb hgg' hn he', Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_bij w (fun l hl => hwm l hl) (fun l hl l' hl' h => ?_) (fun W hW => ?_)
    fun l hl => ?_
  · obtain ⟨f⟩ := hwi l hl
    obtain ⟨f'⟩ := hwi l' hl'
    obtain ⟨f''⟩ := nonempty_rightDual_iso (f ≪≫ eqToIso h ≪≫ f'.symm)
    exact eq_of_iso_label hl hl' (pivotalIso _ ≪≫ f'' ≪≫ (pivotalIso _).symm)
  · obtain ⟨l, hl, ⟨f⟩⟩ := exists_dual_label hW (by rwa [neg_neg])
    rw [neg_neg] at hl
    obtain ⟨f'⟩ := nonempty_rightDual_iso f
    obtain ⟨f''⟩ := hwi l hl
    exact ⟨l, hl, (eq_of_iso_label hW (hwm l hl) (pivotalIso W ≪≫ f' ≪≫ f'')).symm⟩
  · have hbw : b (w l hl) = b l := by
      obtain ⟨f⟩ := hwi l hl
      rw [← hb.rightDual l (isGenericSimple_of_mem hl)]
      exact (hb.eq_of_iso _ _ (hC.isGenericSimple_rightDual (isGenericSimple_of_mem hl)) f).symm
    have hB := hasBases_of_mem hC A hgg' (isGenericSimple_of_mem hm) he hl
    rw [hbw, mul_comm (b m), baseCard_eq hB,
      card_eq_finrank_out (hC := hC) (chosenBases hC _ _ hB),
      finrank_hom_tensor_eq (Classical.choice (hwi l hl))]


end Identities

/-- The symbol system of a relative spherical category with representatives and a weight. -/
noncomputable def symbolSystem [DecidableEq C] (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) (A : RepresentativeSystem k 𝒞 X) :
    SymbolSystem G X k C where
  label := degreeLabels A
  dim := d
  weight := b
  mult U V W := baseCard hC U (V ⊗ W)
  sixJ := categorySixJ hC
  dim_ne_zero _ _ _ hx := hC.dim_ne_zero _ (isGenericSimple_of_mem hx)
  five_term _ _ _ _ _ _ _ _ _ h₂₃ _ h₁₂₃ h₂₃₄ h₁₂₃₄ _ ha _ hb _ hc _ he _ hq _ hp _ hm _ hs _ ht
      u₁ _ u₂ _ u₃ _ v₃ _ v₂ _ v₁ _ :=
    fiveTerm_categorySixJ hC A h₂₃ h₁₂₃ h₂₃₄ h₁₂₃₄ ha hb hc he hq hp hm hs ht
      u₁ u₂ u₃ v₃ v₂ v₁
  orthonormality _ _ _ _ _ _ h₁₂ h₂₃ h₁₂₃ _ hi _ hj _ hl _ he _ he' _ hm _ ha₁ _ ha₂
      _ hb₁ _ hb₂ := by
    convert orthonormality_categorySixJ hC A h₁₂ h₂₃ h₁₂₃ hi hj hl he he' hm ha₁ ha₂ hb₁ hb₂
  fusion _ _ _ hg' hgg' _ he := fusion_baseCard hC A hb hg' hgg' he

end SpineCalculus

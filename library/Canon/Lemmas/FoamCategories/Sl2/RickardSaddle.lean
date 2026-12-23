/-
The differential of a Rickard complex between two uprights labelled `1` is a saddle.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.ImageValues
import Canon.Lemmas.FoamCategories.Sl2.RickardTerms

/-!
# Saddles from Rickard complexes

The foamation sends the products of two divided powers with exponents at most `1` to their ladders
and the cups and caps between exponents `0`, `0` and `1`, `1` to the creation and the annihilation
of the I-shaped web, up to sign.

* `FoamCat.Sl2.blockImageIso`: the ladder of such a product.
* `FoamCat.Sl2.exists_saddle_cupHom`, `FoamCat.Sl2.exists_saddle_capHom`: the differentials.
-/

open CategoryTheory Bicategory PresentedBicategory FurtherNotions.Foamation

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} (N : ℕ) {lam : Fin (m - 1) → ℤ} {i : Fin (m - 1)}

/-- An isomorphism followed by a sign. -/
def signIso {C : Type*} [Category C] [Preadditive C] {X Y : C} (e : X ≅ Y) (r : ℤˣ) : X ≅ Y where
  hom := (r : ℤ) • e.hom
  inv := (r : ℤ) • e.inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Int.units_coe_mul_self,
      one_smul, e.hom_inv_id]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Int.units_coe_mul_self,
      one_smul, e.inv_hom_id]

/-- A sign of the last isomorphism comes out of a composite. -/
theorem comp_signIso {C : Type*} [Category C] [Preadditive C] {W V X Y : C} (f : W ⟶ V)
    (g : V ⟶ X) (e : X ≅ Y) (r : ℤˣ) :
    f ≫ g ≫ (signIso e r).hom = (r : ℤ) • (f ≫ g ≫ e.hom) := by
  simp [signIso]

/-- A morphism between the composites of two isomorphisms. -/
theorem conj_trans {C : Type*} [Category C] {X Y Z X' Y' Z' : C} (A : X ≅ Y) (B : Y ≅ Z)
    (A' : X' ≅ Y') (B' : Y' ≅ Z') (f : X ⟶ X') :
    (A ≪≫ B).inv ≫ f ≫ (A' ≪≫ B').hom = B.inv ≫ (A.inv ≫ f ≫ A'.hom) ≫ B'.hom := by
  simp

/-- A sign of a matrix of foams is represented by the sign of its representative. -/
theorem rep_units_smul {a b : Foam m} {M M' : a ⟶ b} {A : M ⟶ M'} {ρ : M.ι → M'.ι → Cell m}
    (h : Rep A ρ) (r : ℤˣ) : Rep ((r : ℤ) • A) fun i j => (r : ℤ) • ρ i j := fun i j => by
  obtain ⟨hm, e⟩ := h i j
  refine ⟨Submodule.smul_mem _ _ hm, ?_⟩
  exact (congrArg ((r : ℤ) • ·) e).trans (cell_smul _ _).symm

variable (e : ℤˣ) {a b : ℕ} (hab : (e : ℤ) * slCoroot m i lam = (b : ℤ) - a) (t : ℤ)

/-- The term of exponents `a`, `b` of a Rickard complex. -/
abbrev blockTerm : UdotSl.obj m lam ⟶ UdotSl.obj m (lam - slCoroot m i lam • slRoot m i) :=
  (blocksObj ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
    (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous e i lam a b hab t :)

/-- The one summand of such a term. -/
abbrev blockWord :
    SlDiagrams.weightObj m lam ⟶ SlDiagrams.weightObj m (lam - slCoroot m i lam • slRoot m i) :=
  (blockTerm e hab t).X.X PUnit.unit

/-- **The idempotents of exponents at most `1` become identities.** -/
theorem foamation_map₂_blocks (ha : a ≤ 1) (hb : b ≤ 1) :
    (CategorifiedSl.foamation N).1.map₂ (blockTerm e hab t).p = 𝟙 _ := by
  refine (foams_eq N _).trans ((translation true N).sumMap₂_eq_id
    (ρ := fun _ _ => KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock e i a b) [])
    (fun _ _ => ⟨KacMoody.seqIdem_mem_cells lam (twoBlock e i a b) [], rfl⟩) fun p q => ?_)
  refine (congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _)
  refine (congrArg _ (seqIdem_twoBlock_eq_one i e ha hb)).trans ((map_one _).trans ?_)
  rw [oneMat]
  exact (if_pos (show id p = q from Subtype.ext rfl)).symm

/-- The ladder of a term does not meet the zero object. -/
abbrev HasLadder (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) (e : ℤˣ) (a b : ℕ) : Prop :=
  (translation true N).Good lam (KacMoody.plainWord (twoBlock e i a b))

/-- The ladder of a term with its shift. -/
abbrev blockLadder (hg : HasLadder N i lam e a b) :
    Foam.obj m (ofWeight N (lam ∘ Fin.rev)) ⟶
      Foam.obj m (ofWeight N ((lam - slCoroot m i lam • slRoot m i) ∘ Fin.rev)) :=
  (translation true N).wordImage (a := FormalSums.of (SlDiagrams.weightObj m lam))
    (b := FormalSums.of (SlDiagrams.weightObj m (lam - slCoroot m i lam • slRoot m i)))
    (blockWord e hab t) hg

/-- A term of exponents at most `1` goes to its ladder. -/
def blockImageIso (ha : a ≤ 1) (hb : b ≤ 1) (hg : HasLadder N i lam e a b) :
    (foamation N).1.map (blockTerm e hab t) ≅ blockLadder N e hab t hg :=
  (splitting N (blockTerm e hab t)).isoMap (foamation_map₂_blocks N e hab t ha hb) ≪≫
    (translation true N).sumMapOfGood (a := FormalSums.of (SlDiagrams.weightObj m lam))
      (b := FormalSums.of (SlDiagrams.weightObj m (lam - slCoroot m i lam • slRoot m i)))
      (blockWord e hab t) hg

/-- A morphism between two such terms, seen between their ladders. -/
theorem rep_blockImageIso_conj {a' b' : ℕ} (hab' : (e : ℤ) * slCoroot m i lam = (b' : ℤ) - a')
    (t' : ℤ) (ha : a ≤ 1) (hb : b ≤ 1) (ha' : a' ≤ 1) (hb' : b' ≤ 1)
    (hg : HasLadder N i lam e a b) (hg' : HasLadder N i lam e a' b')
    (φ : blockTerm e hab t ⟶ blockTerm e hab' t') {ρ : SlCell m} (hρ : Rep φ.f fun _ _ => ρ) :
    Rep ((blockImageIso N e hab t ha hb hg).inv ≫ (foamation N).1.map₂ φ ≫
        (blockImageIso N e hab' t' ha' hb' hg').hom)
      fun _ _ => diagramFoam true (ofWeight N (lam ∘ Fin.rev)) ρ := by
  let S := splitting N (blockTerm e hab t)
  let S' := splitting N (blockTerm e hab' t')
  have hp := foamation_map₂_blocks N e hab t ha hb
  have hp' := foamation_map₂_blocks N e hab' t' ha' hb'
  have key : (S.isoMap hp).inv ≫ S.mapHom S' φ.f ≫ (S'.isoMap hp').hom =
      (translation true N).toPseudofunctor.map₂ φ.f := by
    rw [IdempotentImage.mapHom_comp_isoMap S S' φ.f hp hp', Iso.inv_hom_id_assoc]
    exact foams_eq N φ.f
  have h := (translation true N).rep_sumMapOfGood_conj
    (a := FormalSums.of (SlDiagrams.weightObj m lam))
    (b := FormalSums.of (SlDiagrams.weightObj m (lam - slCoroot m i lam • slRoot m i)))
    (f := blockWord e hab t) (g := blockWord e hab' t') hg hg' hρ
  refine (congrArg (fun z => Rep z _) (conj_trans (S.isoMap hp) _ (S'.isoMap hp') _ _)).mpr ?_
  show Rep (_ ≫ ((S.isoMap hp).inv ≫ S.mapHom S' φ.f ≫ (S'.isoMap hp').hom) ≫ _) _
  rw [key]
  exact h

/-- A morphism between two such terms whose diagram has, up to sign, a given foam is this foam
between their ladders, for suitable isomorphisms. -/
theorem exists_rep_blockImageIso {a' b' : ℕ} (hab' : (e : ℤ) * slCoroot m i lam = (b' : ℤ) - a')
    (t' : ℤ) (ha : a ≤ 1) (hb : b ≤ 1) (ha' : a' ≤ 1) (hb' : b' ≤ 1)
    (hg : HasLadder N i lam e a b) (hg' : HasLadder N i lam e a' b')
    (φ : blockTerm e hab t ⟶ blockTerm e hab' t') {ρ : SlCell m} (hρ : Rep φ.f fun _ _ => ρ)
    {d : Cell m}
    (h : ∃ r : ℤˣ, diagramFoam true (ofWeight N (lam ∘ Fin.rev)) ρ = (r : ℤ) • d) :
    ∃ (φ₀ : (foamation N).1.map (blockTerm e hab t) ≅ blockLadder N e hab t hg)
      (φ₁ : (foamation N).1.map (blockTerm e hab' t') ≅ blockLadder N e hab' t' hg'),
      Rep (φ₀.inv ≫ (foamation N).1.map₂ φ ≫ φ₁.hom) fun _ _ => d := by
  obtain ⟨r, hr⟩ := h
  refine ⟨blockImageIso N e hab t ha hb hg, signIso (blockImageIso N e hab' t' ha' hb' hg') r, ?_⟩
  refine (congrArg (fun z => Rep z _) (comp_signIso _ _ _ r)).mpr ?_
  have h' := rep_units_smul (rep_blockImageIso_conj N e hab t hab' t' ha hb ha' hb' hg hg' φ hρ) r
  rw [hr, smul_smul, Int.units_coe_mul_self, one_smul] at h'
  exact h'

variable {N} in
/-- The empty word has a ladder at the weights of labels. -/
theorem hasLadder_zero {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) :
    HasLadder N i lam (-1) 0 0 := by
  change wordAct Rung.act (ladderOf true (KacMoody.plainWord (twoBlock (-1) i 0 0)))
    (ofWeight N (lam ∘ Fin.rev)) ≠ none
  simp [plainWord_twoBlock, hℓ]

variable {N} in
/-- The word of the I-shaped web has a ladder between two uprights labelled `1`. -/
theorem hasLadder_one {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ)
    (h11 : BothOne ℓ i.rev) : HasLadder N i lam (-1) 1 1 := by
  have h := wordAct_digon_one (b := ((-1, i.rev) : Step m)) (ℓ := ℓ)
    ((labels_ends i.rev ℓ).1.trans h11.2) ((labels_ends i.rev ℓ).2.1.trans h11.1)
  change wordAct Rung.act (ladderOf true (KacMoody.plainWord (twoBlock (-1) i 1 1)))
    (ofWeight N (lam ∘ Fin.rev)) ≠ none
  simp only [Step.reverse] at h
  simp [plainWord_twoBlock, nodeFrom, hℓ] at h ⊢
  simp [h]

/-- The diagrams of a cup between exponents `0`, `0` and `1`, `1`. -/
theorem rep_cupHom {t t' : ℤ} (ht : t - t' = ((QuantumGroup.glCartan m).d i : ℤ))
    (hab : ((-1 : ℤˣ) : ℤ) * slCoroot m i lam = ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
    (φ : blockTerm (-1) hab t ⟶ blockTerm (-1) (succ_sub_succ (slCoroot m) hab) t')
    (hφ : φ = (cupHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous hab t t' ht :)) :
    Rep φ.f fun _ _ => KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock (-1) i 0 0) [] *
      ((cupScale (slBubble ℤ m) (-1) i
          (wordAct (KacMoody.act (slRoot m)) (List.replicate 0 (-(-1 : ℤˣ), i)) lam) : ℤ) •
        cupDiagram ℤ (slRoot m) lam (-1) i 0 0 *
        KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock (-1) i 1 1) []) := by
  subst hφ
  exact fun _ _ => ⟨_, rfl⟩

/-- The diagrams of a cap between exponents `1`, `1` and `0`, `0`. -/
theorem rep_capHom {t t' : ℤ} (ht : t - t' = ((QuantumGroup.glCartan m).d i : ℤ))
    (hab : ((-1 : ℤˣ) : ℤ) * slCoroot m i lam = ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
    (φ : blockTerm (-1) (succ_sub_succ (slCoroot m) hab) t ⟶ blockTerm (-1) hab t')
    (hφ : φ = (capHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous hab t t' ht :)) :
    Rep φ.f fun _ _ => KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock (-1) i 1 1) [] *
      ((capScale (slBubble ℤ m) (-1) i
          (wordAct (KacMoody.act (slRoot m)) (List.replicate 0 (-(-1 : ℤˣ), i)) lam) : ℤ) •
        capDiagram ℤ (slRoot m) lam (-1) i 0 0 *
        KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock (-1) i 0 0) []) := by
  subst hφ
  exact fun _ _ => ⟨_, rfl⟩

/-- A sign of a diagram and idempotents of exponents at most `1` change its foam by a sign. -/
theorem exists_diagramFoam_conj {x : Option (Labels m)} {c : SlCell m} {d : Cell m} (r : ℤˣ)
    {a b a' b' : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (ha' : a' ≤ 1) (hb' : b' ≤ 1)
    (h : ∃ r' : ℤˣ, diagramFoam true x c = (r' : ℤ) • d) :
    ∃ r' : ℤˣ, diagramFoam true x (KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock e i a b) [] *
      ((r : ℤ) • c * KacMoody.seqIdem ℤ (slRoot m) lam (twoBlock e i a' b') [])) =
        (r' : ℤ) • d := by
  obtain ⟨r', h⟩ := h
  refine ⟨r * r', ?_⟩
  rw [seqIdem_twoBlock_eq_one i e ha hb, seqIdem_twoBlock_eq_one i e ha' hb', one_mul, mul_one,
    map_zsmul, h, Units.val_mul, mul_smul]

/-- **The cup between exponents `0`, `0` and `1`, `1` is, up to sign, a creation.** -/
theorem exists_saddle_cupHom {t t' : ℤ} (ht : t - t' = ((QuantumGroup.glCartan m).d i : ℤ))
    (hab : ((-1 : ℤˣ) : ℤ) * slCoroot m i lam = ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) {ℓ : Labels m}
    (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (h11 : BothOne ℓ i.rev)
    (φ : blockTerm (-1) hab t ⟶ blockTerm (-1) (succ_sub_succ (slCoroot m) hab) t')
    (hφ : φ = (cupHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous hab t t' ht :)) :
    ∃ (φ₀ : (foamation N).1.map (blockTerm (-1) hab t) ≅
        blockLadder N (-1) hab t (hasLadder_zero hℓ))
      (φ₁ : (foamation N).1.map (blockTerm (-1) (succ_sub_succ (slCoroot m) hab) t') ≅
        blockLadder N (-1) (succ_sub_succ (slCoroot m) hab) t' (hasLadder_one hℓ h11)),
      Rep (φ₀.inv ≫ (foamation N).1.map₂ φ ≫ φ₁.hom)
        fun _ _ => foamCell (ofWeight N (lam ∘ Fin.rev)) [] (.create (downStep i.rev)) [] :=
  exists_rep_blockImageIso N (-1) hab t _ t' zero_le_one zero_le_one le_rfl le_rfl
    (hasLadder_zero hℓ) (hasLadder_one hℓ h11) φ (rep_cupHom ht hab φ hφ)
    (exists_diagramFoam_conj _ _ zero_le_one zero_le_one le_rfl le_rfl
      (exists_diagramFoam_cupDiagram i _))

/-- **The cap between exponents `1`, `1` and `0`, `0` is, up to sign, an annihilation.** -/
theorem exists_saddle_capHom {t t' : ℤ} (ht : t - t' = ((QuantumGroup.glCartan m).d i : ℤ))
    (hab : ((-1 : ℤˣ) : ℤ) * slCoroot m i lam = ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) {ℓ : Labels m}
    (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ) (h11 : BothOne ℓ i.rev)
    (φ : blockTerm (-1) (succ_sub_succ (slCoroot m) hab) t ⟶ blockTerm (-1) hab t')
    (hφ : φ = (capHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
      (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous hab t t' ht :)) :
    ∃ (φ₁ : (foamation N).1.map (blockTerm (-1) (succ_sub_succ (slCoroot m) hab) t) ≅
        blockLadder N (-1) (succ_sub_succ (slCoroot m) hab) t (hasLadder_one hℓ h11))
      (φ₀ : (foamation N).1.map (blockTerm (-1) hab t') ≅
        blockLadder N (-1) hab t' (hasLadder_zero hℓ)),
      Rep (φ₁.inv ≫ (foamation N).1.map₂ φ ≫ φ₀.hom)
        fun _ _ => foamCell (ofWeight N (lam ∘ Fin.rev)) [] (.annihilate (downStep i.rev)) [] :=
  exists_rep_blockImageIso N (-1) _ t hab t' le_rfl le_rfl zero_le_one zero_le_one
    (hasLadder_one hℓ h11) (hasLadder_zero hℓ) φ (rep_capHom ht hab φ hφ)
    (exists_diagramFoam_conj _ _ le_rfl le_rfl zero_le_one zero_le_one
      (exists_diagramFoam_capDiagram i _))

end FoamCat.Sl2

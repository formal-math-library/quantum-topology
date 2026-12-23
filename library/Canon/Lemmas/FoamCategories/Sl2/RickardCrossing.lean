/-
The images at parameter zero of the Rickard complexes are the complexes of crossings.
-/
import Canon.Lemmas.FoamCategories.Rickard.EdgeDifferentials
import Canon.Lemmas.FoamCategories.Sl2.RickardCrossingValues
import Canon.Lemmas.FoamCategories.Sl2.RickardSingle
import Mathlib.Algebra.Homology.Homotopy

/-!
# The complexes of crossings as images of Rickard complexes

At parameter zero the foamation sends the Rickard complexes at a node between two uprights labelled
`1` to the complexes of crossings and the others to single shifted ladders.

* `FoamCat.Sl2.exists_rickard_pos_diff`, `FoamCat.Sl2.exists_rickard_neg_diff`: the differential
  is the zip, respectively the unzip, foam.
* `FoamCat.Sl2.nonempty_crossing_iso`: between two uprights labelled `1`.
* `FoamCat.Sl2.exists_crossing_homotopyEquiv_single`: otherwise.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {N : ℕ} {lam : Fin (m - 1) → ℤ} {i : Fin (m - 1)}

/-- Two uprights labelled `1` have gap `0`. -/
theorem slCoroot_eq_zero_of_bothOne {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ)
    (h11 : BothOne ℓ i) : slCoroot m i.rev lam = 0 := by
  rw [slCoroot_eq_gap hℓ (1, i)]
  obtain ⟨h₁, h₂⟩ := h11
  simp only [Step.source, Step.target, if_true] at h₁ h₂
  simp [Step.gap, h₁, h₂]

/-- `T_i 1_λ` as the Rickard complex. -/
theorem rickard_one :
    rickardStep (1, i) lam = (rickardComplex ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i lam :) :=
  if_pos rfl

/-- `T_i⁻¹ 1_λ` as the inverse Rickard complex. -/
theorem rickard_neg_one :
    rickardStep (-1, i) lam = (rickardComplexInv ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
      (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
      slQ_isWeightedHomogeneous i lam :) :=
  if_neg (by simp)

/-- The differential out of degree `0` of `T_i 1_λ`. -/
theorem rickard_d_zero :
    (rickardStep (1, i) lam).X 0 = blockTerm (rickardSign (slCoroot m i lam))
        (rickardSign_mul (slCoroot m i lam) 0) (-(((QuantumGroup.glCartan m).d i : ℤ) * (0 : ℕ))) ∧
      (rickardStep (1, i) lam).X 1 = blockTerm (rickardSign (slCoroot m i lam))
        (succ_sub_succ (slCoroot m) (rickardSign_mul (slCoroot m i lam) 0))
        (-(((QuantumGroup.glCartan m).d i : ℤ) * ((0 : ℕ) + 1 : ℕ))) ∧
      HEq ((rickardStep (1, i) lam).d 0 1)
        (cupHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
          (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous
          (rickardSign_mul (slCoroot m i lam) 0) (-(((QuantumGroup.glCartan m).d i : ℤ) * (0 : ℕ)))
          (-(((QuantumGroup.glCartan m).d i : ℤ) * ((0 : ℕ) + 1 : ℕ))) (by push_cast; ring)) := by
  rw [rickard_one]
  obtain ⟨h0, h1, hd⟩ := rickardComplex_d_zero ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m)
    (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
    slQ_isWeightedHomogeneous i lam
  refine ⟨?_, ?_, ?_⟩
  · exact h0
  · exact h1
  · exact hd

/-- The differential into degree `0` of `T_i⁻¹ 1_λ`. -/
theorem rickard_d_neg_one :
    (rickardStep (-1, i) lam).X (-1) = blockTerm (rickardInvSign (slCoroot m i lam))
        (succ_sub_succ (slCoroot m) (rickardInvSign_mul (slCoroot m i lam) 0))
        (((QuantumGroup.glCartan m).d i : ℤ) * ((0 : ℕ) + 1 : ℕ)) ∧
      (rickardStep (-1, i) lam).X 0 = blockTerm (rickardInvSign (slCoroot m i lam))
        (rickardInvSign_mul (slCoroot m i lam) 0) 0 ∧
      HEq ((rickardStep (-1, i) lam).d (-1) 0)
        (capHom ℤ (slRoot m) (slCoroot m) (slQ ℤ m) (slBubble ℤ m) (QuantumGroup.glCartan m)
          (fun _ _ => rfl) (fun j => by simp [slQ]) slQ_isWeightedHomogeneous
          (rickardInvSign_mul (slCoroot m i lam) 0)
          (((QuantumGroup.glCartan m).d i : ℤ) * ((0 : ℕ) + 1 : ℕ)) 0 (by simp)) := by
  rw [rickard_neg_one]
  obtain ⟨h0, h1, hd⟩ := rickardComplexInv_d_neg_one ℤ (slRoot m) (slCoroot m) (slQ ℤ m)
    (slBubble ℤ m) (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun j => by simp [slQ])
    slQ_isWeightedHomogeneous i lam
  refine ⟨?_, ?_, ?_⟩
  · exact h0
  · exact h1
  · exact hd

/-- The image of a complex that is zero outside two neighbouring degrees. -/
theorem nonempty_map_iso_double {V W : Type*} [Category V] [Category W] [Preadditive V]
    [Preadditive W] [HasZeroObject V] (G : W ⥤ V) [G.Additive] (K : CochainComplex W ℤ)
    {j j' : ℤ} (hrel : (ComplexShape.up ℤ).Rel j j') {A B : V} {f : A ⟶ B} (p : G.obj (K.X j) ≅ A)
    (q : G.obj (K.X j') ≅ B) (hf : p.inv ≫ G.map (K.d j j') ≫ q.hom = f)
    (hz : ∀ k, k ≠ j → k ≠ j' → IsZero (G.obj (K.X k))) :
    Nonempty ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      HomologicalComplex.double f hrel) :=
  nonempty_iso_double_of_isZero ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) hrel f p q
    (show p.inv ≫ G.map (K.d j j') = f ≫ q.inv by
      rw [← hf, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]) hz

/-- The zip foam represents itself. -/
theorem rep_zipFoam (a : Step m) {ℓ : Labels m} (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Rep (zipFoam a hl hr) fun _ _ => foamCell (some ℓ) [] (.create a.down) [] :=
  fun _ _ => ⟨_, rfl⟩

/-- The unzip foam represents itself. -/
theorem rep_unzipFoam (a : Step m) {ℓ : Labels m} (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Rep (unzipFoam a hl hr) fun _ _ => foamCell (some ℓ) [] (.annihilate a.down) [] :=
  fun _ _ => ⟨_, rfl⟩

/-- The complex of the crossing of `T_i`. -/
theorem crossingComplex_one {ℓ : Labels m} (hl : ℓ (Step.left ((1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((1, i) : Step m)) = 1)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))] :
    crossingComplex ((1, i) : Step m) hl hr =
      HomologicalComplex.double (zipFoam ((1, i) : Step m) hl hr)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) :=
  if_pos rfl

/-- The complex of the crossing of `T_i⁻¹`. -/
theorem crossingComplex_neg_one {ℓ : Labels m} (hl : ℓ (Step.left ((-1, i) : Step m)) = 1)
    (hr : ℓ (Step.right ((-1, i) : Step m)) = 1)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))] :
    crossingComplex ((-1, i) : Step m) hl hr =
      HomologicalComplex.double (unzipFoam ((-1, i) : Step m) hl hr)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) :=
  if_neg (by simp)

/-- A functor that sends a complex with two terms to the zip foam sends it to the complex of the
crossing of `T_i`. -/
theorem nonempty_iso_crossingComplex_one {ℓ : Labels m}
    (hl : ℓ (Step.left ((1, i) : Step m)) = 1) (hr : ℓ (Step.right ((1, i) : Step m)) = 1)
    {W : Type*} [Category W] [Preadditive W]
    (G : W ⥤ (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))) [G.Additive]
    (K : CochainComplex W ℤ)
    (h : ∃ (p : G.obj (K.X 0) ≅ FoamZero.web [] 0 rfl)
      (q : G.obj (K.X 1) ≅ FoamZero.web (iWord ((1, i) : Step m)) (-1) (wordAct_iWord _ hl hr)),
      Rep (p.inv ≫ G.map (K.d 0 1) ≫ q.hom)
        fun _ _ => foamCell (some ℓ) [] (.create (downStep i)) [])
    (hz : ∀ k, k ≠ 0 → k ≠ 1 → IsZero (G.obj (K.X k))) :
    Nonempty ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      crossingComplex ((1, i) : Step m) hl hr) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨p, q, hpq⟩ := h
  rw [crossingComplex_one]
  exact nonempty_map_iso_double G K _ p q (hpq.ext (rep_zipFoam _ hl hr) fun _ _ => rfl) hz

/-- A functor that sends a complex with two terms to the unzip foam sends it to the complex of the
crossing of `T_i⁻¹`. -/
theorem nonempty_iso_crossingComplex_neg_one {ℓ : Labels m}
    (hl : ℓ (Step.left ((-1, i) : Step m)) = 1) (hr : ℓ (Step.right ((-1, i) : Step m)) = 1)
    {W : Type*} [Category W] [Preadditive W]
    (G : W ⥤ (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))) [G.Additive]
    (K : CochainComplex W ℤ)
    (h : ∃ (q : G.obj (K.X (-1)) ≅
        FoamZero.web (iWord ((-1, i) : Step m)) 1 (wordAct_iWord _ hl hr))
      (p : G.obj (K.X 0) ≅ FoamZero.web [] 0 rfl),
      Rep (q.inv ≫ G.map (K.d (-1) 0) ≫ p.hom)
        fun _ _ => foamCell (some ℓ) [] (.annihilate (downStep i)) [])
    (hz : ∀ k, k ≠ -1 → k ≠ 0 → IsZero (G.obj (K.X k))) :
    Nonempty ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      crossingComplex ((-1, i) : Step m) hl hr) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨q, p, hqp⟩ := h
  rw [crossingComplex_neg_one]
  exact nonempty_map_iso_double G K _ q p (hqp.ext (rep_unzipFoam _ hl hr) fun _ _ => rfl) hz

/-- **The image of the first differential of `T_i 1_λ`** is the zip foam. -/
theorem exists_rickard_pos_diff {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ)
    (h11 : BothOne ℓ i) {x : Option (Labels m)} (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N ((lam - slCoroot m i.rev lam • slRoot m i.rev) ∘ Fin.rev) = x)
    (hv : wordAct Rung.act (iWord ((1, i) : Step m)) x = x) :
    ∃ (p : (imageZero N lam (lam - slCoroot m i.rev lam • slRoot m i.rev) hx hy).obj
          ((rickardStep (1, i.rev) lam).X 0) ≅ FoamZero.web [] 0 rfl)
      (q : (imageZero N lam (lam - slCoroot m i.rev lam • slRoot m i.rev) hx hy).obj
          ((rickardStep (1, i.rev) lam).X 1) ≅
            FoamZero.web (iWord ((1, i) : Step m)) (-1) hv),
      Rep (p.inv ≫ (imageZero N lam (lam - slCoroot m i.rev lam • slRoot m i.rev) hx hy).map
          ((rickardStep (1, i.rev) lam).d 0 1) ≫ q.hom)
        fun _ _ => foamCell x [] (.create (downStep i)) [] := by
  have h0 := slCoroot_eq_zero_of_bothOne hℓ h11
  obtain ⟨hA, hB, hd⟩ := rickard_d_zero (i := i.rev) (lam := lam)
  generalize (rickardStep (1, i.rev) lam).d 0 1 = D at hd ⊢
  generalize (rickardStep (1, i.rev) lam).X 0 = A at hA D hd ⊢
  generalize (rickardStep (1, i.rev) lam).X 1 = B at hB D hd ⊢
  subst hA hB
  exact exists_imageZero_rep hx hy rfl hv _
    (fun x => foamCell x [] (.create (downStep i)) []) fun hu' hv' =>
      exists_crossing_cup (e := rickardSign (slCoroot m i.rev lam))
        (a := (slCoroot m i.rev lam).natAbs + 0) (b := 0)
        (t := -(((QuantumGroup.glCartan m).d i.rev : ℤ) * (0 : ℕ)))
        (t' := -(((QuantumGroup.glCartan m).d i.rev : ℤ) * ((0 : ℕ) + 1 : ℕ)))
        (by simp [rickardSign, h0]) (by simp [h0]) rfl (rickardSign_mul _ 0)
        (by simp) (by simp) (by simp [QuantumGroup.glCartan]; rfl) hℓ (Fin.rev_rev i) h11 D
        (eq_of_heq hd) hu' hv'

/-- **The image of the last differential of `T_i⁻¹ 1_λ`** is the unzip foam. -/
theorem exists_rickard_neg_diff {ℓ : Labels m} (hℓ : ofWeight N (lam ∘ Fin.rev) = some ℓ)
    (h11 : BothOne ℓ i) {x : Option (Labels m)} (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N ((lam - slCoroot m i.rev lam • slRoot m i.rev) ∘ Fin.rev) = x)
    (hv : wordAct Rung.act (iWord ((-1, i) : Step m)) x = x) :
    ∃ (q : (imageZero N lam (lam - slCoroot m i.rev lam • slRoot m i.rev) hx hy).obj
          ((rickardStep (-1, i.rev) lam).X (-1)) ≅
            FoamZero.web (iWord ((-1, i) : Step m)) 1 hv)
      (p : (imageZero N lam (lam - slCoroot m i.rev lam • slRoot m i.rev) hx hy).obj
          ((rickardStep (-1, i.rev) lam).X 0) ≅ FoamZero.web [] 0 rfl),
      Rep (q.inv ≫ (imageZero N lam (lam - slCoroot m i.rev lam • slRoot m i.rev) hx hy).map
          ((rickardStep (-1, i.rev) lam).d (-1) 0) ≫ p.hom)
        fun _ _ => foamCell x [] (.annihilate (downStep i)) [] := by
  have h0 := slCoroot_eq_zero_of_bothOne hℓ h11
  obtain ⟨hA, hB, hd⟩ := rickard_d_neg_one (i := i.rev) (lam := lam)
  generalize (rickardStep (-1, i.rev) lam).d (-1) 0 = D at hd ⊢
  generalize (rickardStep (-1, i.rev) lam).X (-1) = A at hA D hd ⊢
  generalize (rickardStep (-1, i.rev) lam).X 0 = B at hB D hd ⊢
  subst hA hB
  exact exists_imageZero_rep hx hy hv rfl _
    (fun x => foamCell x [] (.annihilate (downStep i)) []) fun hu' hv' =>
      exists_crossing_cap (e := rickardInvSign (slCoroot m i.rev lam)) (a := 0)
        (b := (slCoroot m i.rev lam).natAbs + 0)
        (t := ((QuantumGroup.glCartan m).d i.rev : ℤ) * ((0 : ℕ) + 1 : ℕ)) (t' := 0)
        (by simp [rickardInvSign, h0]) rfl (by simp [h0])
        (rickardInvSign_mul _ 0) (by simp) (by simp [QuantumGroup.glCartan]; rfl) rfl hℓ
        (Fin.rev_rev i) h11 D (eq_of_heq hd) hu' hv'

/-- **Between two uprights labelled `1` the complex of a crossing is that of the zip, respectively
the unzip, foam.** -/
theorem nonempty_crossing_iso (a : Step m) {ℓ : Labels m}
    (h : (Letter.crossing a).act (some ℓ) = some ℓ) (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    Nonempty ((Letter.crossing a).complex h ≅ crossingComplex a hl hr) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨d, i⟩ := a
  have hℓ := ofWeight_weight (ℓ := ℓ) rfl
  have h11 : BothOne ℓ i := ⟨hr, hl⟩
  have hy : ofWeight (total ℓ) ((weight ℓ - slCoroot m i.rev (weight ℓ) • slRoot m i.rev) ∘
      Fin.rev) = some ℓ :=
    Letter.ofWeight_weightAct (.crossing (d, i)) rfl h
  let G := imageZero (total ℓ) (weight ℓ)
    (weight ℓ - slCoroot m i.rev (weight ℓ) • slRoot m i.rev) hℓ hy
  have : G.Additive := imageZero_additive _ _ _ _
  have hz (k : ℤ) (hk₀ : k ≠ 0) (hk₁ : k ≠ (d : ℤ)) :
      IsZero (G.obj ((rickardStep (d, i.rev) (weight ℓ)).X k)) :=
    isZero_imageZero_rickard (d, i) hℓ hℓ hy k hk₀ fun hk => absurd hk hk₁
  have e : ((Letter.crossing (d, i)).complex h) =
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (rickardStep (d, i.rev) (weight ℓ)) := by
    simp only [Letter.complex]
    rfl
  rw [e]
  rcases Int.units_eq_one_or d with rfl | rfl
  · exact nonempty_iso_crossingComplex_one hl hr G _
      (exists_rickard_pos_diff hℓ h11 hℓ hy (wordAct_iWord _ hl hr))
      fun k hk₀ hk₁ => hz k hk₀ (by simpa using hk₁)
  · exact nonempty_iso_crossingComplex_neg_one hl hr G _
      (exists_rickard_neg_diff hℓ h11 hℓ hy (wordAct_iWord _ hl hr))
      fun k hk₁ hk₀ => hz k hk₀ (by simpa using hk₁)

/-- **Otherwise the complex of a crossing is a single shifted ladder.** -/
theorem exists_crossing_homotopyEquiv_single (a : Step m) {ℓ ℓ' : Labels m}
    (h : (Letter.crossing a).act (some ℓ) = some ℓ') (hnot : ¬(ℓ a.left = 1 ∧ ℓ a.right = 1)) :
    haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) :=
      hasZeroObject_of_hasFiniteBiproducts _
    ∃ (v : List (Rung m)) (t p : ℤ) (hv : wordAct Rung.act v (some ℓ) = some ℓ'),
      Nonempty (HomotopyEquiv ((Letter.crossing a).complex h)
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj (FoamZero.web v t hv))) := by
  have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨v, hv, -, -, e⟩ :=
    nonempty_crossing_iso_single a h fun h11 => hnot ⟨h11.2, h11.1⟩
  exact ⟨v, 0, 0, hv, e.map HomotopyEquiv.ofIso⟩

end FoamCat.Sl2

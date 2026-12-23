/-
Values and degrees of the images in foams of the generators of categorified sl_m.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweRelations

/-!
# Values and degrees in foams

The images of the generators of categorified quantum `sl_m` are, up to sign and modulo the
relations, the elementary foams: for the cups and caps of the second duality between two
uprights labelled `1` this is a creation or annihilation followed by the sideways move, which
straightens by the folds.  The images have the degrees of the generators.

* `FoamCat.Sl2.uGenImage`: the image of a generator; `FoamCat.Sl2.cellTranslate_uGenImage`.
* `FoamCat.Sl2.exists_uGenImage_dot`, `_cross`, `_unit`, `_counit`, `_lunit`, `_lcounit`: the
  values up to sign.
* `FoamCat.Sl2.uGenImage_lunit_sub_mem`, `FoamCat.Sl2.uGenImage_lcounit_sub_mem`: the exact
  signs of the second duality.
* `FoamCat.Sl2.genImage_mem_degreePart`, `FoamCat.Sl2.uGenImage_mem_degreePart`: the degrees.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x y : Option (Labels m)}

/-- The generators of the 2-category of Khovanov and Lauda for `sl_m`. -/
abbrev UGen (m : ℕ) : Type :=
  KacMoody.Gen (Fin (m - 1)) (Fin (m - 1) → ℤ) (KacMoody.LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ))

/-- The image of a generator over the labels `y`. -/
def uGenImage (g : UGen m) (y : Option (Labels m)) : Cell m :=
  foamImage y (KacMoody.imgUA ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) g)

omit [FoamRelations m] in
/-- Translating by the images of the generators gives the image of a combination. -/
theorem cellTranslate_uGenImage (x : Option (Labels m)) :
    cellTranslate Rung.act Rung.single uGenImage x = uFoamImage x := by
  refine FreeAlgebra.hom_ext (funext fun l => ?_)
  simp only [Function.comp_apply]
  rw [cellTranslate_ι]
  simp only [uFoamImage, AlgHom.comp_apply, subst_ι, foamImage_whisk, uGenImage]

omit [FoamRelations m] in
/-- A digon brings the labels `1`, `1` back. -/
theorem wordAct_digon_one {b : Step m} {ℓ : Labels m} (hs : ℓ b.source = 1) (ht : ℓ b.target = 1) :
    wordAct Rung.act [.single b, .single b.reverse] (some ℓ) = some ℓ :=
  wordAct_digon (by rw [ht]; decide) (by rw [hs]; decide)

/-- Where one of two equal signs multiplies, the difference is zero. -/
theorem exists_unit_smul_sub_mem {s t : List (Rung m)} {c : Cell m} {r : ℤ} (hr : r * r = 1) :
    ∃ u : ℤˣ, r • c - (u : ℤ) • c ∈ foamIdeal x s t :=
  ⟨⟨r, r, hr, hr⟩, by rw [sub_self]; exact zero_mem _⟩

omit [FoamRelations m] in
/-- The image of a generator goes between the thin ladders of its words. -/
theorem uGenImage_mem_cells (g : UGen m) :
    uGenImage g y ∈ foamCells y (singles (KacMoody.Gen.dom KacMoody.leftDom g))
      (singles (KacMoody.Gen.cod KacMoody.leftCod g)) :=
  foamImage_mem_cells (KacMoody.imgUA_mem_cells ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) g)

open KacMoody in
/-- The image of a dot is, up to sign, a dot on the rung. -/
theorem exists_uGenImage_dot (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    ∃ r : ℤˣ, uGenImage (Gen.dot i lam) y - (r : ℤ) • foamCell y [] (.rungDot (upStep i)) [] ∈
      foamIdeal y [.single (upStep i)] [.single (upStep i)] := by
  refine ⟨-1, ?_⟩
  show foamImage y (gen ℤ (slRoot m) lam [] (Gen.dot i) []) - _ ∈ _
  rw [foamImage_dot]
  simp

open KacMoody in
/-- The image of a crossing is, up to sign, a rung passing another. -/
theorem exists_uGenImage_cross (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    ∃ r : ℤˣ, uGenImage (Gen.cross i j lam) y - (r : ℤ) • pass y [] (upStep i) (upStep j) [] ∈
      foamIdeal y [.single (upStep i), .single (upStep j)]
        [.single (upStep j), .single (upStep i)] := by
  refine ⟨1, ?_⟩
  show foamImage y (gen ℤ (slRoot m) lam [] (Gen.cross i j) []) - _ ∈ _
  rw [foamImage_cross]
  simp

open KacMoody in
/-- The image of a unit is, up to sign, a creation. -/
theorem exists_uGenImage_unit (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    ∃ r : ℤˣ, uGenImage (Gen.unit i lam) y - (r : ℤ) • foamCell y [] (.create (downStep i)) [] ∈
      foamIdeal y [] [.single (downStep i), .single (upStep i)] := by
  refine ⟨1, ?_⟩
  show foamImage y (gen ℤ (slRoot m) lam [] (Gen.unit i) []) - _ ∈ _
  rw [foamImage_unit]
  simp

open KacMoody in
/-- The image of a counit is, up to sign, an annihilation. -/
theorem exists_uGenImage_counit (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    ∃ r : ℤˣ,
      uGenImage (Gen.counit i lam) y - (r : ℤ) • foamCell y [] (.annihilate (upStep i)) [] ∈
      foamIdeal y [.single (upStep i), .single (downStep i)] [] := by
  refine ⟨1, ?_⟩
  show foamImage y (gen ℤ (slRoot m) lam [] (Gen.counit i) []) - _ ∈ _
  rw [foamImage_counit]
  simp

omit [FoamRelations m] in
/-- The left label decides the sign of a digon between labels that differ. -/
theorem digonSign_upStep (i : Fin (m - 1)) {ℓ : Labels m}
    (h : (ℓ (Step.left (upStep i)) : ℕ) = ℓ (Step.right (upStep i)) + 1) :
    digonSign (upStep i) ℓ = (-1) ^ ((ℓ (Step.left (upStep i)) : ℕ) + 1) := by
  simp [digonSign, h, pow_add]

open KacMoody in
/-- **The cup of the second duality is a creation with the sign `(-1)^(ℓ_i + 1) c`.** -/
theorem uGenImage_lunit_sub_mem (i : Fin (m - 1)) {lam : Fin (m - 1) → ℤ} {ℓ : Labels m}
    (hy : IsOver (some ℓ) lam) :
    uGenImage (Gen.lunit i lam) (some ℓ) -
        ((slBubble ℤ m lam i : ℤ) * (-1) ^ ((ℓ (Step.left (upStep i)) : ℕ) + 1)) •
          foamCell (some ℓ) [] (.create (upStep i)) [] ∈
      foamIdeal (some ℓ) [] [.single (upStep i), .single (downStep i)] := by
  have hmem : uGenImage (Gen.lunit i lam) (some ℓ) ∈
      foamCells (some ℓ) [] [.single (upStep i), .single (downStep i)] :=
    uGenImage_mem_cells (KacMoody.Gen.lunit i lam)
  have hC : foamCell (some ℓ) [] (.create (upStep i)) [] ∈
      foamCells (some ℓ) [] [.single (upStep i), .single (downStep i)] := foamCell_mem_of_eq rfl rfl
  by_cases hnone :
      wordAct Rung.act [.single (upStep i), .single (downStep i)] (some ℓ) = none
  · exact mem_foamIdeal_of_none (Or.inr hnone) (sub_mem hmem (Submodule.smul_mem _ _ hC))
  have htl : (upStep i).target = Step.left (upStep i) := if_pos rfl
  have hsr : (upStep i).source = Step.right (upStep i) := if_pos rfl
  have hlab : (ℓ (upStep i).target : ℕ) ≠ 0 ∧ (ℓ (upStep i).source : ℕ) ≠ 2 :=
    not_or.1 fun h => hnone (wordAct_digon_eq_none h)
  have hd : ((ℓ (upStep i).target : ℕ) : ℤ) - (ℓ (upStep i).source : ℕ) = slCoroot m i lam := by
    rw [show slCoroot m i lam = lam i from rfl, ← hy ℓ rfl i]
    simp [Step.gap, Step.target, Step.source]
  have hb := (ℓ (upStep i).target).isLt
  have hb' := (ℓ (upStep i).source).isLt
  rw [htl, hsr] at hlab hd
  rw [htl] at hb
  rw [hsr] at hb'
  by_cases hpos : 0 < slCoroot m i lam
  · rw [uGenImage, imgUA_lunit_of_pos i lam hpos, map_smul, foamImage_phi]
    simp only [digonCreate, Option.elim, htl, hsr]
    split_ifs with h2 hn
    · omega
    · have e₁ : (ℓ (Step.left (upStep i)) : ℕ) = 2 := by omega
      have e₂ : (ℓ (Step.right (upStep i)) : ℕ) = 0 := by omega
      simp [digonSign, e₁, e₂]
    · simp [digonSign_upStep i (ℓ := ℓ) (by omega), mul_assoc]
  have h11 : ℓ (downStep i).source = 1 ∧ ℓ (downStep i).target = 1 := by
    rw [show (downStep i).source = (upStep i).target from (upStep i).source_reverse,
      show (downStep i).target = (upStep i).source from (upStep i).target_reverse, htl, hsr]
    constructor <;> apply Fin.ext <;> simp <;> omega
  have e1 : (ℓ (Step.left (upStep i)) : ℕ) = 1 := by omega
  rw [uGenImage, imgUA_lunit_of_nonpos i lam (not_lt.1 hpos),
    show (-slCoroot m i lam).toNat = 0 by omega,
    pow_zero, mul_one, map_neg, map_smul, map_mul, foamImage_unit, foamImage_psi, if_pos rfl,
    e1, show ((-1 : ℤ) ^ (1 + 1)) = 1 by norm_num, mul_one]
  have h := neg_mem (Submodule.smul_mem _ (slBubble ℤ m lam i : ℤ)
    (FoamRelations.create_sideways _ rfl h11.1 h11.2))
  have hr : (upStep i : Step m) = (downStep i).reverse := by simp [Step.reverse]
  simp only [← hr] at h
  convert h using 1
  rw [smul_add]
  simp only [List.map_nil]
  abel

open KacMoody in
/-- **The cup of the second duality is, up to sign, a creation.** -/
theorem exists_uGenImage_lunit (i : Fin (m - 1)) {lam : Fin (m - 1) → ℤ} (hy : IsOver y lam) :
    ∃ r : ℤˣ, uGenImage (Gen.lunit i lam) y - (r : ℤ) • foamCell y [] (.create (upStep i)) [] ∈
      foamIdeal y [] [.single (upStep i), .single (downStep i)] := by
  rcases y with _ | ℓ
  · exact ⟨1, mem_foamIdeal_of_none (Or.inr (wordAct_none _))
      (sub_mem (uGenImage_mem_cells (KacMoody.Gen.lunit i lam))
        (Submodule.smul_mem _ _ (foamCell_mem_of_eq rfl rfl)))⟩
  · exact ⟨slBubble ℤ m lam i * (-1) ^ ((ℓ (Step.left (upStep i)) : ℕ) + 1),
      by simpa using uGenImage_lunit_sub_mem i hy⟩

open KacMoody in
/-- **The cap of the second duality is an annihilation with the sign `(-1)^(ℓ_i) c⁻¹`.** -/
theorem uGenImage_lcounit_sub_mem (i : Fin (m - 1)) {lam : Fin (m - 1) → ℤ} {ℓ : Labels m}
    (hy : IsOver (some ℓ) lam) :
    uGenImage (Gen.lcounit i lam) (some ℓ) -
        (((slBubble ℤ m lam i)⁻¹ : ℤˣ) * (-1 : ℤ) ^ (ℓ (Step.left (upStep i)) : ℕ)) •
          foamCell (some ℓ) [] (.annihilate (downStep i)) [] ∈
      foamIdeal (some ℓ) [.single (downStep i), .single (upStep i)] [] := by
  have hr : (upStep i : Step m) = (downStep i).reverse := by simp [Step.reverse]
  have hmem : uGenImage (Gen.lcounit i lam) (some ℓ) ∈
      foamCells (some ℓ) [.single (downStep i), .single (upStep i)] [] :=
    uGenImage_mem_cells (KacMoody.Gen.lcounit i lam)
  have hA : foamCell (some ℓ) [] (.annihilate (downStep i)) [] ∈
      foamCells (some ℓ) [.single (downStep i), .single (upStep i)] [] := by
    rw [hr]
    exact foamCell_mem_of_eq rfl rfl
  by_cases hnone :
      wordAct Rung.act [.single (downStep i), .single (upStep i)] (some ℓ) = none
  · exact mem_foamIdeal_of_none (Or.inl hnone) (sub_mem hmem (Submodule.smul_mem _ _ hA))
  have hlab : (ℓ (downStep i).target : ℕ) ≠ 0 ∧ (ℓ (downStep i).source : ℕ) ≠ 2 :=
    not_or.1 fun h => hnone (hr ▸ wordAct_digon_eq_none h)
  have hdt : (downStep i).target = (upStep i).source := (upStep i).target_reverse
  have hds : (downStep i).source = (upStep i).target := (upStep i).source_reverse
  have htl : (upStep i).target = Step.left (upStep i) := if_pos rfl
  have hsr : (upStep i).source = Step.right (upStep i) := if_pos rfl
  have hd : ((ℓ (downStep i).source : ℕ) : ℤ) - (ℓ (downStep i).target : ℕ) =
      slCoroot m i lam := by
    rw [hdt, hds, show slCoroot m i lam = lam i from rfl, ← hy ℓ rfl i]
    simp [Step.gap, Step.target, Step.source]
  have hb := (ℓ (downStep i).target).isLt
  have hb' := (ℓ (downStep i).source).isLt
  rw [hdt, hsr] at hb
  rw [hds, htl] at hb'
  rw [hdt, hds, htl, hsr] at hlab hd
  by_cases hneg : slCoroot m i lam < 0
  · rw [uGenImage, imgUA_lcounit_of_neg i lam hneg, map_smul, foamImage_chi]
    simp only [digonAnnihilate, Option.elim, hdt, hds, htl, hsr]
    have hsign : digonSign (downStep i) ℓ = -(-1) ^ (ℓ (Step.right (upStep i)) : ℕ) := by
      simp [digonSign, Step.right]
    split_ifs with h2 hn
    · omega
    · have e₁ : (ℓ (Step.left (upStep i)) : ℕ) = 0 := by omega
      have e₂ : (ℓ (Step.right (upStep i)) : ℕ) = 2 := by omega
      simp [hsign, e₁, e₂]
    · simp [hsign, show (ℓ (Step.right (upStep i)) : ℕ) = ℓ (Step.left (upStep i)) + 1 by omega,
        pow_succ, mul_assoc]
  have h11 : ℓ (downStep i).source = 1 ∧ ℓ (downStep i).target = 1 := by
    rw [hdt, hds, htl, hsr]
    constructor <;> apply Fin.ext <;> simp <;> omega
  rw [uGenImage, imgUA_lcounit_of_nonneg i lam (not_lt.1 hneg),
    show (slCoroot m i lam).toNat = 0 by omega,
    pow_zero, mul_one, map_smul, map_mul, foamImage_psi, if_pos rfl, foamImage_counit,
    show (ℓ (Step.left (upStep i)) : ℕ) = 1 by omega, pow_one, mul_neg, mul_one]
  have h := Submodule.smul_mem _ (((slBubble ℤ m lam i)⁻¹ : ℤˣ) : ℤ)
    (FoamRelations.sideways_annihilate _ rfl h11.1 h11.2)
  simp only [← hr, foamCell_annihilate_congr hr.symm] at h
  convert h using 1
  rw [smul_add, neg_smul, sub_neg_eq_add]
  simp only [List.map_nil]

open KacMoody in
/-- **The cap of the second duality is, up to sign, an annihilation.** -/
theorem exists_uGenImage_lcounit (i : Fin (m - 1)) {lam : Fin (m - 1) → ℤ} (hy : IsOver y lam) :
    ∃ r : ℤˣ,
      uGenImage (Gen.lcounit i lam) y - (r : ℤ) • foamCell y [] (.annihilate (downStep i)) [] ∈
      foamIdeal y [.single (downStep i), .single (upStep i)] [] := by
  rcases y with _ | ℓ
  · exact ⟨1, mem_foamIdeal_of_none (Or.inl (wordAct_none _))
      (sub_mem (uGenImage_mem_cells (KacMoody.Gen.lcounit i lam))
        (Submodule.smul_mem _ _ (by simp [foamCell])))⟩
  · exact ⟨(slBubble ℤ m lam i)⁻¹ * (-1) ^ (ℓ (Step.left (upStep i)) : ℕ),
      by simpa using uGenImage_lcounit_sub_mem i hy⟩

omit [FoamRelations m] in
/-- The Cartan datum of `sl_m` has all symmetrizers `1`. -/
theorem glCartan_d (i : Fin (m - 1)) : ((QuantumGroup.glCartan m).d i : ℤ) = 1 := by
  simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]

omit [FoamRelations m] in
/-- **The images of the generators of Rouquier's 2-category have their degrees.** -/
theorem genImage_mem_degreePart (g : AGen m)
    (hy : IsOver y (KacMoody.Gen.reg (KacMoody.invReg (slCoroot m)) g)) :
    genImage y g ∈ degreePart (KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
      (KacMoody.invDeg (QuantumGroup.glCartan m) (slCoroot m)) g) := by
  rcases y with _ | ℓ
  · have h0 : ∀ (u : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi) (v : List (Rung m)),
        foamCell (none : Option (Labels m)) u p v = 0 := fun u _ _ p v => by
      simp [foamCell, wordAct_none]
    rcases g with _ | ⟨i, j, _⟩ | _ | _ | ⟨i, j, _⟩ | ⟨⟨i, _⟩, n⟩ | ⟨⟨i, _⟩, n⟩ <;>
      simp [genImage, invImage, pass, mergeSplit, sideways, digonCreate, digonAnnihilate, h0]
  have hgap : ∀ (a : Step m), a.gapAt (some ℓ) = (upStep a.2).gap ℓ := fun a => rfl
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · show -_ ∈ degreePart (2 * _)
    rw [glCartan_d]
    exact neg_mem rungDot_mem
  · show pass _ _ _ _ _ ∈ degreePart (-(_ * _))
    rw [glCartan_d, one_mul]
    refine mem_homogeneousPart_of_eq pass_mem ?_
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
      CartanMatrix.A, Adjacent, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [genImage, KacMoody.Gen.deg]
    rw [glCartan_d, one_mul]
    refine mem_homogeneousPart_of_eq create_mem ?_
    have hy' : (upStep i).gap ℓ = lam i := hy ℓ rfl i
    simp [hgap, hy', slCoroot]
  · simp only [genImage, KacMoody.Gen.deg]
    rw [glCartan_d, one_mul]
    refine mem_homogeneousPart_of_eq annihilate_mem ?_
    have hy' : (upStep i).gap ℓ = lam i := hy ℓ rfl i
    simp [hgap, hy', slCoroot]
  · show (if _ then _ else _) ∈ degreePart 0
    split_ifs
    · exact sideways_mem _
    · exact mem_homogeneousPart_of_eq exchange_mem
        (if_neg fun e => absurd e.1 (by simp only; decide))
  all_goals
    have hy' : (upStep i).gap ℓ = lam i := hy ℓ rfl i
    have hd : (ℓ (upStep i).target : ℤ) - (ℓ (upStep i).source : ℕ) = slCoroot m i lam := by
      rw [show slCoroot m i lam = lam i from rfl, ← hy']
      simp [Step.gap, Step.target, Step.source]
    have hn := n.isLt
    simp only at hn
    have hb := (ℓ (upStep i).target).isLt
    have hb' := (ℓ (upStep i).source).isLt
    have hl : slCoroot m i lam = lam i := rfl
  · simp only [genImage, invImage, KacMoody.Gen.deg, KacMoody.invDeg]
    rw [glCartan_d, one_mul]
    simp only [digonCreate, Option.elim]
    split_ifs with h2 hn'
    · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart create_mem rungDot_mem) ?_)
      simp [hgap, hy']
      omega
    · refine neg_mem (Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq create_mem ?_))
      simp [hgap, hy']
      omega
    · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq create_mem ?_)
      simp [hgap, hy']
      omega
  · simp only [genImage, invImage, KacMoody.Gen.deg, KacMoody.invDeg]
    rw [glCartan_d, one_mul]
    simp only [digonAnnihilate, Option.elim,
      show (downStep i).target = (upStep i).source from (upStep i).target_reverse,
      show (downStep i).source = (upStep i).target from (upStep i).source_reverse]
    split_ifs with h2 hn'
    · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart rungDot_mem annihilate_mem) ?_)
      simp [hgap, hy']
      omega
    · refine neg_mem (Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq annihilate_mem ?_))
      simp [hgap, hy']
      omega
    · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq annihilate_mem ?_)
      simp [hgap, hy']
      omega

omit [FoamRelations m] in
open KacMoody in
/-- **The images of the generators of categorified `sl_m` have their degrees.** -/
theorem uGenImage_mem_degreePart (g : UGen m)
    (hy : IsOver y (KacMoody.Gen.reg KacMoody.leftReg g)) :
    uGenImage g y ∈ degreePart (Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
      (leftDeg (QuantumGroup.glCartan m) (slCoroot m)) g) := by
  have hι : ∀ a : AGen m,
      foamImage y (FreeAlgebra.ι ℤ (([] : List (Step m)), a, ([] : List (Step m)))) =
      genImage y a := fun a => by
    rw [foamImage_ι, layerImage]
    simp only [List.map_nil, PresentedBicategory.wordAct_nil, whisk_nil]
  have hval : ∀ (a : AGen m) (e : ℤ),
      IsOver y (KacMoody.Gen.reg (KacMoody.invReg (slCoroot m)) a) →
      KacMoody.Gen.deg (QuantumGroup.glCartan m) (slCoroot m)
        (invDeg (QuantumGroup.glCartan m) (slCoroot m)) a = e →
      foamImage y (FreeAlgebra.ι ℤ (([] : List (Step m)), a, ([] : List (Step m)))) ∈
        degreePart e := fun a e ha he => by
    rw [hι, ← he]
    exact genImage_mem_degreePart a ha
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact hval (Gen.dot i lam) _ hy rfl
  · exact hval (Gen.cross i j lam) _ hy rfl
  · exact hval (Gen.unit i lam) _ hy rfl
  · exact hval (Gen.counit i lam) _ hy rfl
  · show uGenImage (Gen.lunit i lam) y ∈
      degreePart (((QuantumGroup.glCartan m).d i : ℤ) * (1 - slCoroot m i lam))
    rw [glCartan_d, one_mul]
    by_cases hpos : 0 < slCoroot m i lam
    · rw [uGenImage, imgUA_lunit_of_pos i lam hpos, map_smul, phi]
      refine Submodule.smul_mem _ _ (hval _ _ hy ?_)
      show (_ : ℤ) * _ = _
      rw [glCartan_d, one_mul]
      simp
      omega
    · rw [uGenImage, imgUA_lunit_of_nonpos i lam (not_lt.1 hpos), map_neg, map_smul, map_mul,
        map_mul, map_pow, foamImage_unit, foamImage_dot, foamImage_psi, if_pos rfl]
      rcases y with _ | ℓ
      · simp [foamCell]
      refine neg_mem (Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart create_mem
          (pow_mem_homogeneousPart (neg_mem rungDot_mem) _)) (sideways_mem _)) ?_))
      have hy' : (upStep i).gap ℓ = lam i := hy ℓ rfl i
      have hl : slCoroot m i lam = lam i := rfl
      simp [Step.gapAt, show Step.gap (downStep i) ℓ = (upStep i).gap ℓ from rfl, hy', hl]
      omega
  · show uGenImage (Gen.lcounit i lam) y ∈
      degreePart (((QuantumGroup.glCartan m).d i : ℤ) * (1 + slCoroot m i lam))
    rw [glCartan_d, one_mul]
    by_cases hneg : slCoroot m i lam < 0
    · rw [uGenImage, imgUA_lcounit_of_neg i lam hneg, map_smul, chi]
      refine Submodule.smul_mem _ _ (hval _ _ hy ?_)
      show -((_ : ℤ) * _) = _
      rw [glCartan_d, one_mul]
      simp
      omega
    · rw [uGenImage, imgUA_lcounit_of_nonneg i lam (not_lt.1 hneg), map_smul, map_mul,
        map_mul, map_pow, foamImage_psi, if_pos rfl, foamImage_counit, foamImage_dot]
      rcases y with _ | ℓ
      · simp [foamCell]
      refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart (sideways_mem _)
          (pow_mem_homogeneousPart (neg_mem rungDot_mem) _)) annihilate_mem) ?_)
      have hy' : (upStep i).gap ℓ = lam i := hy ℓ rfl i
      have hl : slCoroot m i lam = lam i := rfl
      simp [Step.gapAt, hy', hl]
      omega

end FoamCat.Sl2

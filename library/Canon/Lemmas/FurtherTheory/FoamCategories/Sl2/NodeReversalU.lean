/-
The symmetry of categorified quantum sl_m that counts the nodes from the other end.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FurtherTheory.Bicategory.PresentedTranslation
import Canon.Lemmas.FurtherTheory.Bicategory.StrictCompletion
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.NodeReversal

/-!
# The symmetry of categorified quantum `sl_m`

Under Brundan's isomorphism the symmetry of Rouquier's 2-category that counts the nodes from the
other end becomes one of the 2-category of Khovanov and Lauda.  It changes the sign of the dots and
of the crossings of two strands of one colour, and multiplies the cups and caps of the second
duality by signs that depend on the weight.
-/

open CategoryTheory Bicategory KacMoody PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.NodeReversal

variable {m : ℕ}

/-- The sign of the cup of the second duality. -/
def cupSign (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) : ℤˣ :=
  (-1) ^ (lam i + 1) * slBubble ℤ m lam i * (slBubble ℤ m (lam ∘ Fin.rev) i.rev)⁻¹

/-- The sign that a generator gets. -/
def uSign : UGen m → ℤˣ
  | Sum.inl _ => -1
  | Sum.inr (Sum.inl (i, j, _)) => if i = j then -1 else 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) => cupSign i lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) => cupSign i lam

/-- The generating diagram with its nodes numbered from the other end. -/
def uReverseGen : UGen m → UGen m :=
  let r : Fin (m - 1) × (Fin (m - 1) → ℤ) → Fin (m - 1) × (Fin (m - 1) → ℤ) :=
    Prod.map Fin.rev (· ∘ Fin.rev)
  Sum.map r (Sum.map (Prod.map Fin.rev r) (Sum.map r (Sum.map r (Sum.map r r))))

/-- The weight of a generator whose nodes are numbered from the other end. -/
theorem reg_uReverseGen (g : UGen m) :
    (uReverseGen g).reg leftReg = g.reg leftReg ∘ Fin.rev := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;> rfl

/-- Brundan's substitution. -/
abbrev toA (g : UGen m) : ACell m := imgUA ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) g

/-- Its inverse. -/
abbrev toU (g : AGen m) : UCell m := imgAU ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) g

/-- A power of `-1` depends on the parity of its exponent. -/
theorem neg_one_zpow_eq {a : ℤ} {n : ℕ} (h : Even (a - n)) :
    (((-1 : ℤˣ) ^ a : ℤˣ) : ℤ) = (-1) ^ n := by
  obtain ⟨k, hk⟩ := h
  rw [sub_eq_iff_eq_add.1 hk, zpow_add, Even.neg_one_zpow ⟨k, rfl⟩, one_mul, zpow_natCast]
  simp

/-- The coroots from the other end. -/
theorem slCoroot_rev (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    slCoroot m i.rev (lam ∘ Fin.rev) = slCoroot m i lam := by
  simp [slCoroot]

/-- The sign of the cup of the second duality against the scalar of Brundan's substitution. -/
theorem cupSign_mul_slBubble {i : Fin (m - 1)} {lam : Fin (m - 1) → ℤ} {n : ℕ}
    (hn : Even (lam i + 1 - n)) :
    (cupSign i lam : ℤ) * (slBubble ℤ m (lam ∘ Fin.rev) i.rev : ℤ) =
      slBubble ℤ m lam i * (-1) ^ n := by
  rw [← Units.val_mul, cupSign, inv_mul_cancel_right, Units.val_mul, neg_one_zpow_eq hn, mul_comm]

/-- The cup of the second duality from the other end. -/
theorem reverse_toA_lunit (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    reverse (toA (Gen.lunit i lam)) =
      (cupSign i lam : ℤ) • toA (Gen.lunit i.rev (lam ∘ Fin.rev)) := by
  have hd := slCoroot_rev i lam
  have hl : slCoroot m i lam = lam i := rfl
  by_cases h : 0 < slCoroot m i lam
  · rw [toA, imgUA_lunit_of_pos i lam h, toA, imgUA_lunit_of_pos i.rev _ (hd ▸ h), map_smul,
      reverse_phi]
    refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
    refine congrArg₂ (· • ·) (cupSign_mul_slBubble ⟨1, ?_⟩).symm (congrArg _ (Fin.ext ?_))
    · simp
      omega
    · simp [hd]
  · have e := cupSign_mul_slBubble (i := i) (lam := lam) (n := (-slCoroot m i lam).toNat + 1)
      ⟨lam i, by omega⟩
    rw [toA, imgUA_lunit_of_nonpos i lam (not_lt.1 h), toA,
      imgUA_lunit_of_nonpos i.rev _ (hd ▸ not_lt.1 h), map_neg, map_smul, map_mul, map_mul, map_pow,
      reverse_unit, reverse_dot_pow, reverse_psi, hd, if_pos rfl, neg_one_smul, mul_neg,
      mul_smul_comm, smul_mul_assoc, smul_neg, neg_neg, smul_neg]
    refine (smul_smul _ _ _).trans (Eq.trans ?_ (congrArg Neg.neg (smul_smul _ _ _).symm))
    rw [e, pow_succ, mul_neg_one, mul_neg, neg_smul, neg_neg]
    rfl

/-- The cap of the second duality from the other end. -/
theorem reverse_toA_lcounit (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
    reverse (toA (Gen.lcounit i lam)) =
      (cupSign i lam : ℤ) • toA (Gen.lcounit i.rev (lam ∘ Fin.rev)) := by
  have hd := slCoroot_rev i lam
  have hl : slCoroot m i lam = lam i := rfl
  by_cases h : slCoroot m i lam < 0
  · rw [toA, imgUA_lcounit_of_neg i lam h, toA, imgUA_lcounit_of_neg i.rev _ (hd ▸ h), map_smul,
      reverse_chi, Int.units_inv_eq_self, Int.units_inv_eq_self]
    refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
    refine congrArg₂ (· • ·) (cupSign_mul_slBubble ⟨lam i + 1, ?_⟩).symm (congrArg _ (Fin.ext ?_))
    · simp
      omega
    · simp [hd]
  · have e := cupSign_mul_slBubble (i := i) (lam := lam) (n := (slCoroot m i lam).toNat + 1)
      ⟨0, by omega⟩
    rw [toA, imgUA_lcounit_of_nonneg i lam (not_lt.1 h), toA,
      imgUA_lcounit_of_nonneg i.rev _ (hd ▸ not_lt.1 h), map_smul, map_mul, map_mul, map_pow,
      reverse_counit, reverse_dot_pow, reverse_psi, hd, if_pos rfl, neg_one_smul, neg_mul,
      mul_smul_comm, neg_mul, smul_mul_assoc, Int.units_inv_eq_self, Int.units_inv_eq_self,
      ← smul_neg]
    refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
    rw [e, pow_succ, mul_neg_one, mul_neg, neg_smul, smul_neg]
    rfl

/-- Brundan's substitution commutes with counting from the other end on the generators. -/
theorem reverse_toA (g : UGen m) : reverse (toA g) = (uSign g : ℤ) • toA (uReverseGen g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact (reverse_dot lam [] [] i).trans (neg_one_smul ..).symm
  · refine (reverse_cross lam [] [] i j).trans ?_
    by_cases h : i = j <;> simp [uSign, h] <;> rfl
  · exact (reverse_unit lam [] [] i).trans (one_smul ..).symm
  · exact (reverse_counit lam [] [] i).trans (one_smul ..).symm
  · exact reverse_toA_lunit i lam
  · exact reverse_toA_lcounit i lam

/-- The diagrams with the nodes counted from the other end. -/
def uReverse : UCell m →ₐ[ℤ] UCell m :=
  cellTranslate (act (slRoot m)) letter
    (fun g _ => (uSign g : ℤ) • FreeAlgebra.ι ℤ ([], uReverseGen g, [])) 0

/-- It does not depend on the weight from which the diagrams are seen. -/
theorem cellTranslate_eq_uReverse (lam : Fin (m - 1) → ℤ) :
    cellTranslate (act (slRoot m)) letter
      (fun g _ => (uSign g : ℤ) • FreeAlgebra.ι ℤ ([], uReverseGen g, [])) lam = uReverse :=
  rfl

/-- One layer. -/
theorem uReverse_ι (l : Layer (Letter (Fin (m - 1))) (UGen m)) :
    uReverse (FreeAlgebra.ι ℤ l) = (uSign l.2.1 : ℤ) •
      FreeAlgebra.ι ℤ (l.1.map letter, uReverseGen l.2.1, l.2.2.map letter) := by
  rw [uReverse, cellTranslate_ι, map_smul, whisk_ι]
  simp

/-- Brundan's substitution commutes with counting from the other end. -/
theorem subst_uReverse (c : UCell m) :
    subst toA (uReverse c) = reverse (subst toA c) := by
  have h : (subst toA).comp uReverse = (reverse (m := m)).comp (subst toA) := by
    apply FreeAlgebra.hom_ext
    funext l
    change subst toA (uReverse (FreeAlgebra.ι ℤ l)) = reverse (subst toA (FreeAlgebra.ι ℤ l))
    rw [uReverse_ι, map_smul, subst_ι, subst_ι, reverse, cellTranslate_whisk,
      cellTranslate_eq_reverse, reverse_toA, map_smul]
  exact DFunLike.congr_fun h c

/-- The combinations of diagrams between two words. -/
abbrev uCells (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1)))) :
    Submodule ℤ (UCell m) :=
  cells ℤ (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y

/-- The combinations that vanish. -/
abbrev uRel (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1)))) :
    Submodule ℤ (UCell m) :=
  U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) lam x y

/-- A generator goes to a diagram between the words read from the other end. -/
theorem ι_reverse_mem_cells (g : UGen m) :
    (uSign g : ℤ) • (FreeAlgebra.ι ℤ ([], uReverseGen g, []) : UCell m) ∈
      uCells (Gen.reg leftReg g ∘ Fin.rev) ((Gen.dom leftDom g).map letter)
        ((Gen.cod leftCod g).map letter) := by
  refine Submodule.smul_mem _ _ ?_
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact gen_dot_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact gen_cross_mem_cells (lam ∘ Fin.rev) [] i.rev j.rev []
  · exact gen_unit_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact gen_counit_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact gen_lunit_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact gen_lcounit_mem_cells (lam ∘ Fin.rev) [] i.rev []

variable {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))} {c : UCell m}

/-- Diagrams go to diagrams. -/
theorem uReverse_mem_cells (h : c ∈ uCells lam x y) :
    uReverse c ∈ uCells (lam ∘ Fin.rev) (x.map letter) (y.map letter) := by
  rw [← cellTranslate_eq_uReverse (lam ∘ Fin.rev)]
  exact cellTranslate_mem_cells (C := fun a b => b = a ∘ Fin.rev)
    (fun l a b h => by rw [h, act_letter]) (fun g b h => h ▸ ι_reverse_mem_cells g) rfl h

/-- **Counting the nodes from the other end keeps what vanishes.** -/
theorem uReverse_mem_rel (h : c ∈ uRel lam x y) :
    uReverse c ∈ uRel (lam ∘ Fin.rev) (x.map letter) (y.map letter) := by
  have h₁ : subst toA (uReverse c) ∈ A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (lam ∘ Fin.rev)
      (x.map letter) (y.map letter) := by
    rw [subst_uReverse]
    exact reverse_mem_rel (subst_imgUA_mem_A_ideal (QuantumGroup.glCartan m) (fun _ _ => rfl)
      (fun i => by simp [slQ]) slQ_symm slQ_isWeightedHomogeneous (slScalar ℤ m)
      (fun _ _ hij => coeff_slQ hij) (fun i => by simp [slScalar]) (slBubble ℤ m)
      slBubble_add_slRoot h)
  have h₂ : subst toU (subst toA (uReverse c)) ∈
      uRel (lam ∘ Fin.rev) (x.map letter) (y.map letter) :=
    subst_mem_ideal (imgAU_mem_cells ℤ (slRoot m) (slCoroot m) (slBubble ℤ m))
      (subst_imgAU_mem_rel (fun lam x y ρ hρ =>
        U.subst_imgAU_mem_rel_of_mem_invRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) (slQ ℤ m)
          lam x y ρ hρ)) h₁
  have h₃ : subst toU (subst toA (uReverse c)) - uReverse c ∈
      uRel (lam ∘ Fin.rev) (x.map letter) (y.map letter) :=
    subst_subst_sub_mem_ideal (imgUA_mem_cells ℤ (slRoot m) (slCoroot m) (slBubble ℤ m))
      (imgAU_mem_cells ℤ (slRoot m) (slCoroot m) (slBubble ℤ m))
      (subst_imgAU_imgUA_sub_mem_rel fun e =>
        U.subst_imgAU_imgUA_sub_mem_rel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) (slQ ℤ m) e)
      (uReverse_mem_cells (ideal_le_cells _ _ _ h))
  simpa using sub_mem h₂ h₃

/-- The degree of a generator. -/
abbrev uDegree (g : UGen m) : ℤ :=
  g.deg (QuantumGroup.glCartan m) (slCoroot m) (leftDeg (QuantumGroup.glCartan m) (slCoroot m))

/-- Counting from the other end keeps the degrees of the generators. -/
theorem uDegree_reverse (g : UGen m) : uDegree (uReverseGen g) = uDegree g := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · rfl
  · exact congrArg (fun n : ℤ => -(1 * n)) (slRoot_rev j i)
  · exact congrArg (fun n : ℤ => 1 * (1 + n)) (slCoroot_rev i lam)
  · exact congrArg (fun n : ℤ => 1 * (1 - n)) (slCoroot_rev i lam)
  · exact congrArg (fun n : ℤ => 1 * (1 - n)) (slCoroot_rev i lam)
  · exact congrArg (fun n : ℤ => 1 * (1 + n)) (slCoroot_rev i lam)

/-- Counting from the other end keeps the degrees. -/
theorem uReverse_mem_homogeneousPart {n : ℤ} (h : c ∈ PreCell.homogeneousPart ℤ uDegree n) :
    uReverse c ∈ PreCell.homogeneousPart ℤ uDegree n := by
  induction h using Submodule.span_induction with
  | mem c h =>
    obtain ⟨d, rfl, rfl⟩ := h
    induction d with
    | nil => simpa using one_mem_homogeneousPart (k := ℤ) (gdeg := uDegree (m := m))
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, uReverse_ι, layersDeg_cons]
      refine mul_mem_homogeneousPart (Submodule.smul_mem _ _ ?_) ih
      rw [← uDegree_reverse]
      exact ι_mem_homogeneousPart (l.1.map letter, uReverseGen l.2.1, l.2.2.map letter)
  | zero => simp
  | add c c' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul r c _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- The relations are homogeneous. -/
theorem relation_homogeneous (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1))))
    (ρ : UCell m) (hρ : ρ ∈ coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) (_ : ρ ∈ uCells lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart ℤ uDegree n :=
  hρ.elim (coreRel_homogeneous _ (fun _ _ => rfl)
    (isHomogeneous_of_isWeightedHomogeneous _ slQ_isWeightedHomogeneous) (fun i => by simp [slQ])
      lam x y) (extendedRel_homogeneous (fun _ _ => rfl) _ lam x y)

variable (m)

/-- The symmetry as maps of weights, letters and diagrams. -/
def reversal : Renaming (k := ℤ) (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod)
    (fun lam x y => coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y)
    (act (slRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (fun lam x y => coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) where
  obj lam := lam ∘ Fin.rev
  letter := letter
  wordAct_map := wordAct_letter
  diag := uReverse
  diag_whisk u v c := cellTranslate_whisk _ _ _ u v c
  diag_mem := uReverse_mem_cells
  diag_ideal := uReverse_mem_rel

/-- The 2-functor on diagrams that counts the nodes from the other end. -/
def onDiagrams : StrictPseudofunctor (SlDiagrams ℤ m) (SlDiagrams ℤ m) :=
  (reversal m).toStrict

variable {m} in
/-- It preserves degrees. -/
theorem onDiagrams_map₂_mem_deg {a b : SlDiagrams ℤ m} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (hη : η ∈ Grading.deg f g n) :
    (onDiagrams m).map₂ η ∈ Grading.deg ((onDiagrams m).map f) ((onDiagrams m).map g) n :=
  (reversal m).map₂_mem_deg relation_homogeneous relation_homogeneous uReverse_mem_homogeneousPart
    hη

variable {m} in
/-- It is additive. -/
theorem onDiagrams_map₂_add {a b : SlDiagrams ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (onDiagrams m).map₂ (η + θ) = (onDiagrams m).map₂ η + (onDiagrams m).map₂ θ :=
  map_add (reversal m).map₂ η θ

/-- The 2-functor on shifted words. -/
def onShifted : StrictPseudofunctor (Shifted (SlDiagrams ℤ m)) (Shifted (SlDiagrams ℤ m)) :=
  strictShifted (F := onDiagrams m) onDiagrams_map₂_mem_deg

variable {m} in
/-- It is additive on shifted words. -/
theorem onShifted_map₂_add {a b : Shifted (SlDiagrams ℤ m)} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (onShifted m).map₂ (η + θ) = (onShifted m).map₂ η + (onShifted m).map₂ θ :=
  Subtype.ext (onDiagrams_map₂_add η.1 θ.1)

/-- The 2-functor on formal sums of shifted words. -/
def onSums : StrictPseudofunctor (CategorifiedSl ℤ m) (CategorifiedSl ℤ m) :=
  strictFormalSums (F := onShifted m) onShifted_map₂_add

/-- **The 2-functor on `U̇_Q(sl_m)` that counts the nodes from the other end.** -/
def onUdot : StrictPseudofunctor (UdotSl ℤ m) (UdotSl ℤ m) :=
  strictKaroubi (onSums m)

end FurtherTheory.NodeReversal

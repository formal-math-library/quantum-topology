/-
Counting the nodes of categorified quantum sl_m from the other end.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweValues
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ScalarMatrix

/-!
# The nodes of categorified quantum `sl_m` from the other end

Counting the nodes of `sl_m` from the other end turns the entries of the matrix `Q` of Lauda,
Queffelec and Rose into their values at minus the dots.  So it is a symmetry of Rouquier's
2-category if the dots and the crossings of two strands of one colour change their sign.

* `FurtherTheory.NodeReversal.reverse`: the diagrams with the nodes counted from the other end.
* `FurtherTheory.NodeReversal.reverse_mem_rel`: relations go to relations.
-/

open KacMoody PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.NodeReversal

variable {m : ℕ}

/-- The letter with its node counted from the other end. -/
def letter (l : Letter (Fin (m - 1))) : Letter (Fin (m - 1)) := (l.1, l.2.rev)

/-- Counting twice from the other end changes no weight. -/
theorem comp_rev_rev (lam : Fin (m - 1) → ℤ) : (lam ∘ Fin.rev) ∘ Fin.rev = lam :=
  funext fun i => congrArg lam (Fin.rev_rev i)

/-- Counting twice from the other end changes no word. -/
theorem map_letter_letter (w : List (Letter (Fin (m - 1)))) :
    (w.map letter).map letter = w := by
  simp [Function.comp_def, letter]

/-- The simple roots are the same from the other end. -/
theorem slRoot_rev (i j : Fin (m - 1)) : slRoot m i.rev j.rev = slRoot m i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [slRoot, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
    QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

/-- The letters act on the weights read from the other end. -/
theorem act_letter (l : Letter (Fin (m - 1))) (lam : Fin (m - 1) → ℤ) :
    act (slRoot m) (letter l) (lam ∘ Fin.rev) = act (slRoot m) l lam ∘ Fin.rev := by
  funext j
  have h := slRoot_rev l.2 j.rev
  rw [Fin.rev_rev] at h
  simp [act, letter, h]

/-- Words act on the weights read from the other end. -/
theorem wordAct_letter (w : List (Letter (Fin (m - 1)))) (lam : Fin (m - 1) → ℤ) :
    wordAct (act (slRoot m)) (w.map letter) (lam ∘ Fin.rev) =
      wordAct (act (slRoot m)) w lam ∘ Fin.rev := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [List.map_cons, wordAct_cons, ih, act_letter, wordAct_cons]

/-- A generator of Rouquier's 2-category with its nodes counted from the other end. -/
def reverseGen : AGen m → AGen m
  | Sum.inl (i, lam) => Gen.dot i.rev (lam ∘ Fin.rev)
  | Sum.inr (Sum.inl (i, j, lam)) => Gen.cross i.rev j.rev (lam ∘ Fin.rev)
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => Gen.unit i.rev (lam ∘ Fin.rev)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => Gen.counit i.rev (lam ∘ Fin.rev)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, lam))))) =>
    Gen.extra (Sum.inl (i.rev, j.rev, lam ∘ Fin.rev))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, lam), n⟩))))) =>
    Gen.extra (Sum.inr (Sum.inl ⟨(i.rev, lam ∘ Fin.rev), n.cast (by simp [slCoroot])⟩))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, lam), n⟩))))) =>
    Gen.extra (Sum.inr (Sum.inr ⟨(i.rev, lam ∘ Fin.rev), n.cast (by simp [slCoroot])⟩))

/-- The sign that a generator gets. -/
def sign : AGen m → ℤ
  | Sum.inl _ => -1
  | Sum.inr (Sum.inl (i, j, _)) => if i = j then -1 else 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, _))))) => if i = j then -1 else 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, n⟩))))) => (-1) ^ (n : ℕ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, n⟩))))) => (-1) ^ (n : ℕ)

/-- The diagrams with the nodes counted from the other end. -/
def reverse : ACell m →ₐ[ℤ] ACell m :=
  cellTranslate (act (slRoot m)) letter (fun g _ => sign g • FreeAlgebra.ι ℤ ([], reverseGen g, []))
    0

/-- It does not depend on the weight from which the diagrams are seen. -/
theorem cellTranslate_eq_reverse (lam : Fin (m - 1) → ℤ) :
    cellTranslate (act (slRoot m)) letter
      (fun g _ => sign g • FreeAlgebra.ι ℤ ([], reverseGen g, [])) lam = reverse :=
  rfl

/-- One layer. -/
theorem reverse_ι (l : Layer (Letter (Fin (m - 1))) (AGen m)) :
    reverse (FreeAlgebra.ι ℤ l) =
      sign l.2.1 • FreeAlgebra.ι ℤ (l.1.map letter, reverseGen l.2.1, l.2.2.map letter) := by
  rw [reverse, cellTranslate_ι, map_smul, whisk_ι]
  simp

section Gens

variable (lam : Fin (m - 1) → ℤ) (u v : List (Letter (Fin (m - 1)))) (i j : Fin (m - 1))

/-- A dot changes its sign. -/
theorem reverse_dot : reverse (gen ℤ (slRoot m) lam u (Gen.dot i) v) =
    -gen ℤ (slRoot m) (lam ∘ Fin.rev) (u.map letter) (Gen.dot i.rev) (v.map letter) := by
  rw [gen, gen, reverse_ι, wordAct_letter]
  exact neg_one_smul ..

/-- The powers of a dot. -/
theorem reverse_dot_pow (n : ℕ) : reverse (gen ℤ (slRoot m) lam u (Gen.dot i) v) ^ n =
    (-1 : ℤ) ^ n •
      gen ℤ (slRoot m) (lam ∘ Fin.rev) (u.map letter) (Gen.dot i.rev) (v.map letter) ^ n := by
  rw [reverse_dot, ← smul_pow, neg_one_smul]

/-- A crossing of two strands of one colour changes its sign. -/
theorem reverse_cross : reverse (gen ℤ (slRoot m) lam u (Gen.cross i j) v) =
    (if i = j then -1 else 1 : ℤ) •
      gen ℤ (slRoot m) (lam ∘ Fin.rev) (u.map letter) (Gen.cross i.rev j.rev) (v.map letter) := by
  rw [gen, gen, reverse_ι, wordAct_letter]
  rfl

/-- A unit keeps its sign. -/
theorem reverse_unit : reverse (gen ℤ (slRoot m) lam u (Gen.unit i) v) =
    gen ℤ (slRoot m) (lam ∘ Fin.rev) (u.map letter) (Gen.unit i.rev) (v.map letter) := by
  rw [gen, gen, reverse_ι, wordAct_letter]
  exact one_smul ..

/-- A counit keeps its sign. -/
theorem reverse_counit : reverse (gen ℤ (slRoot m) lam u (Gen.counit i) v) =
    gen ℤ (slRoot m) (lam ∘ Fin.rev) (u.map letter) (Gen.counit i.rev) (v.map letter) := by
  rw [gen, gen, reverse_ι, wordAct_letter]
  exact one_smul ..

/-- The sideways crossings. -/
theorem reverse_sigma : reverse (sigma ℤ (slRoot m) lam i j) =
    (if i = j then -1 else 1 : ℤ) • sigma ℤ (slRoot m) (lam ∘ Fin.rev) i.rev j.rev := by
  rw [sigma, map_mul, map_mul, reverse_unit, reverse_cross, reverse_counit, mul_smul_comm,
    smul_mul_assoc, sigma]
  simp only [eq_comm (a := j)]
  rfl

/-- Their inverses. -/
theorem reverse_psi : reverse (psi ℤ (slCoroot m) lam i j) =
    (if i = j then -1 else 1 : ℤ) • psi ℤ (slCoroot m) (lam ∘ Fin.rev) i.rev j.rev := by
  rw [psi, reverse_ι]
  rfl

/-- The entries of the inverses that end at a pair of strands. -/
theorem reverse_phi (n : Fin (slCoroot m i lam).toNat) :
    reverse (phi ℤ (slCoroot m) lam i n) = (-1 : ℤ) ^ (n : ℕ) •
      phi ℤ (slCoroot m) (lam ∘ Fin.rev) i.rev (n.cast (by simp [slCoroot])) := by
  rw [phi, reverse_ι]
  rfl

/-- The entries of the inverses that start at a pair of strands. -/
theorem reverse_chi (n : Fin (-slCoroot m i lam).toNat) :
    reverse (chi ℤ (slCoroot m) lam i n) = (-1 : ℤ) ^ (n : ℕ) •
      chi ℤ (slCoroot m) (lam ∘ Fin.rev) i.rev (n.cast (by simp [slCoroot])) := by
  rw [chi, reverse_ι]
  rfl

end Gens

/-- A generator goes to a diagram between the words read from the other end. -/
theorem ι_reverseGen_mem_cells (g : AGen m) :
    sign g • (FreeAlgebra.ι ℤ ([], reverseGen g, []) : ACell m) ∈
      aCells (KacMoody.Gen.reg (invReg (slCoroot m)) g ∘ Fin.rev)
        ((KacMoody.Gen.dom (invDom (slCoroot m)) g).map letter)
        ((KacMoody.Gen.cod (invCod (slCoroot m)) g).map letter) := by
  refine Submodule.smul_mem _ _ ?_
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · exact gen_dot_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact gen_cross_mem_cells (lam ∘ Fin.rev) [] i.rev j.rev []
  · exact gen_unit_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact gen_counit_mem_cells (lam ∘ Fin.rev) [] i.rev []
  · exact psi_mem_cells (slCoroot m) (lam ∘ Fin.rev) i.rev j.rev
  · exact phi_mem_cells (slCoroot m) (lam ∘ Fin.rev) i.rev _
  · exact chi_mem_cells (slCoroot m) (lam ∘ Fin.rev) i.rev _

variable {lam : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))} {ρ : ACell m}

/-- Diagrams go to diagrams. -/
theorem reverse_mem_cells (h : ρ ∈ aCells lam x y) :
    reverse ρ ∈ aCells (lam ∘ Fin.rev) (x.map letter) (y.map letter) := by
  rw [← cellTranslate_eq_reverse (lam ∘ Fin.rev)]
  exact cellTranslate_mem_cells (C := fun a b => b = a ∘ Fin.rev)
    (fun l a b h => by rw [h, act_letter]) (fun g b h => h ▸ ι_reverseGen_mem_cells g) rfl h

/-- A relation goes to a relation, up to sign. -/
theorem reverse_mem_rel_of_mem
    (h : ρ ∈ coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪ invRel ℤ (slRoot m) (slCoroot m) lam x y)
    (hc : ρ ∈ aCells lam x y) :
    reverse ρ ∈ A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (lam ∘ Fin.rev) (x.map letter)
      (y.map letter) := by
  have hc' := reverse_mem_cells hc
  have key : ∀ {ρ' : ACell m} (s : ℤˣ),
      ρ' ∈ coreRel ℤ (slRoot m) (slQ ℤ m) (lam ∘ Fin.rev) (x.map letter) (y.map letter) ∪
        invRel ℤ (slRoot m) (slCoroot m) (lam ∘ Fin.rev) (x.map letter) (y.map letter) →
      reverse ρ = (s : ℤ) • ρ' → reverse ρ ∈ A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m)
        (lam ∘ Fin.rev) (x.map letter) (y.map letter) := by
    intro ρ' s h e
    rw [e] at hc' ⊢
    refine Submodule.smul_mem _ _ (mem_ideal_of_mem h ?_)
    have := Submodule.smul_mem _ ((s⁻¹ : ℤˣ) : ℤ) hc'
    rwa [smul_smul, Units.inv_mul, one_smul] at this
  rcases h with (⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩) |
    (⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, n', hn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, n', hn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩)
  · refine key 1 (.inl (.inl ⟨i.rev, j.rev, rfl, rfl, rfl⟩)) ?_
    rw [map_sub, map_mul, KLRAlgebra.map_evalTwo, evalTwo_slQ_rev]
    simp only [reverse_dot, reverse_cross, map_one]
    by_cases hij : i = j
    · subst hij
      simp [slQ]
    · simp [hij, Ne.symm hij, letter]
  · refine key (-1) (.inl (.inr (.inl ⟨i.rev, j.rev, Fin.rev_injective.ne hij, rfl, rfl, rfl⟩))) ?_
    simp only [map_sub, map_mul, reverse_dot, reverse_cross, if_neg hij, one_smul]
    simp [letter]
    abel
  · refine key (-1) (.inl (.inr (.inr (.inl
      ⟨i.rev, j.rev, Fin.rev_injective.ne hij, rfl, rfl, rfl⟩)))) ?_
    simp only [map_sub, map_mul, reverse_dot, reverse_cross, if_neg hij, one_smul]
    simp [letter]
    abel
  · refine key 1 (.inl (.inr (.inr (.inr (.inl ⟨i.rev, rfl, rfl, rfl⟩))))) ?_
    simp only [map_sub, map_mul, map_one, reverse_dot, reverse_cross]
    simp [letter]
  · refine key 1 (.inl (.inr (.inr (.inr (.inr (.inl ⟨i.rev, rfl, rfl, rfl⟩)))))) ?_
    simp only [map_sub, map_add, map_mul, map_one, reverse_dot, reverse_cross]
    simp [letter]
  · refine key ((if i = j then -1 else 1) * if j = l then -1 else 1)
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i.rev, j.rev, l.rev, Fin.rev_injective.ne hil, rfl, rfl, rfl⟩))))))) ?_
    simp only [map_sub, map_mul, reverse_cross, if_neg hil, one_smul]
    split_ifs <;> simp [letter] <;> abel
  · refine key (-1) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i.rev, j.rev, rfl, rfl, rfl⟩)))))))) ?_
    simp only [map_sub, map_mul, map_one, reverse_cross, KLRAlgebra.map_divDiff]
    rw [divDiff_slQ_rev i j _ _ _ (reverse (gen ℤ (slRoot m) lam [] (Gen.dot i) [(1, j), (1, i)]))
      (reverse (gen ℤ (slRoot m) lam [(1, i)] (Gen.dot j) [(1, i)]))
      (reverse (gen ℤ (slRoot m) lam [(1, i), (1, j)] (Gen.dot i) []))]
    simp only [eq_comm (a := j)]
    split_ifs <;> simp [letter] <;> abel
  · refine key 1 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i.rev, rfl, rfl, rfl⟩))))))))) ?_
    simp only [map_sub, map_mul, map_one, reverse_unit, reverse_counit]
    simp [letter]
  · refine key 1 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨i.rev, rfl, rfl, rfl⟩))))))))) ?_
    simp only [map_sub, map_mul, map_one, reverse_unit, reverse_counit]
    simp [letter]
  · refine key 1 (.inr (.inl ⟨i.rev, j.rev, Fin.rev_injective.ne hij, rfl, rfl, rfl⟩)) ?_
    simp only [map_sub, map_mul, map_one, reverse_sigma, reverse_psi, if_neg hij, one_smul]
    simp
  · refine key 1 (.inr (.inr (.inl ⟨i.rev, j.rev, Fin.rev_injective.ne hij, rfl, rfl, rfl⟩))) ?_
    simp only [map_sub, map_mul, map_one, reverse_sigma, reverse_psi, if_neg hij, one_smul]
    simp
  · refine key 1 (.inr (.inr (.inr (.inl ⟨i.rev, rfl, rfl, rfl⟩)))) ?_
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, reverse_sigma, reverse_psi,
      reverse_dot_pow, reverse_counit, reverse_phi, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← mul_pow, if_true, neg_mul_neg, one_mul, one_pow, one_smul, Units.val_one]
    congr 2
    exact Fintype.sum_equiv (finCongr (by simp [slCoroot])) _ _ fun n => rfl
  · refine key 1 (.inr (.inr (.inr (.inr (.inl ⟨i.rev, rfl, rfl, rfl⟩))))) ?_
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, reverse_sigma, reverse_psi,
      reverse_dot_pow, reverse_unit, reverse_chi, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← mul_pow, if_true, neg_mul_neg, one_mul, one_pow, one_smul, Units.val_one]
    congr 2
    exact Fintype.sum_equiv (finCongr (by simp [slCoroot])) _ _ fun n => rfl
  · refine key (-(-1) ^ (n : ℕ)) (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), rfl, rfl, rfl⟩)))))) ?_
    simp only [map_mul, map_pow, reverse_psi, reverse_dot_pow, reverse_counit, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    simp [letter]
  · refine key (-(-1) ^ (n : ℕ)) (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), rfl, rfl, rfl⟩))))))) ?_
    simp only [map_mul, reverse_phi, reverse_sigma, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp
  · refine key ((-1) ^ (n : ℕ) * (-1) ^ (n' : ℕ)) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), n'.cast (by simp [slCoroot]),
        fun e => hn (Fin.cast_injective _ e), rfl, rfl, rfl⟩)))))))) ?_
    simp only [map_mul, map_pow, reverse_phi, reverse_dot_pow, reverse_counit, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    simp [letter]
  · refine key 1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), rfl, rfl, rfl⟩))))))))) ?_
    simp only [map_sub, map_one, map_mul, map_pow, reverse_phi, reverse_dot_pow, reverse_counit,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow]
    simp [letter]
  · refine key (-(-1) ^ (n : ℕ)) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), rfl, rfl, rfl⟩)))))))))) ?_
    simp only [map_mul, reverse_chi, reverse_sigma, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp
  · refine key (-(-1) ^ (n : ℕ)) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), rfl, rfl, rfl⟩))))))))))) ?_
    simp only [map_mul, map_pow, reverse_psi, reverse_dot_pow, reverse_unit, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    simp [letter]
  · refine key ((-1) ^ (n' : ℕ) * (-1) ^ (n : ℕ)) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl
      ⟨i.rev, n.cast (by simp [slCoroot]), n'.cast (by simp [slCoroot]),
        fun e => hn (Fin.cast_injective _ e), rfl, rfl, rfl⟩)))))))))))) ?_
    simp only [map_mul, map_pow, reverse_chi, reverse_dot_pow, reverse_unit, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    simp [letter]
  · refine key 1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨i.rev, n.cast (by simp [slCoroot]), rfl, rfl, rfl⟩)))))))))))) ?_
    simp only [map_sub, map_one, map_mul, map_pow, reverse_chi, reverse_dot_pow, reverse_unit,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow]
    simp [letter]

/-- **Counting the nodes from the other end keeps what vanishes in Rouquier's 2-category.** -/
theorem reverse_mem_rel (h : ρ ∈ A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) lam x y) :
    reverse ρ ∈ A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (lam ∘ Fin.rev) (x.map letter)
      (y.map letter) := by
  rw [← cellTranslate_eq_reverse (lam ∘ Fin.rev)]
  refine cellTranslate_mem_ideal (C := fun a b => b = a ∘ Fin.rev)
    (fun l a b h => by rw [h, act_letter]) (fun g b h => h ▸ ι_reverseGen_mem_cells g)
    (fun a b u v ρ h hρ hc => ?_) rfl h
  rw [cellTranslate_eq_reverse, h]
  exact reverse_mem_rel_of_mem hρ hc

end FurtherTheory.NodeReversal

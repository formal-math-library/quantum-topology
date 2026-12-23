import Canon.Lemmas.Checks.QuantumGroup.CorepDecomposition
import Canon.Lemmas.Links.CompactQuantumGroup.ClebschGordan
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ClebschGordan
import Canon.Lemmas.Semisimple.TensorClass
import Canon.Published.CompactQuantumGroup.ClebschGordan

/-!
# The Clebsch–Gordan rule

`Published.CompactQuantumGroup.IsClebschGordanSequence` asks that corepresentations `u 0, u 1, …` of
a compact matrix quantum group represent the classes of irreducible ones, and that `u k ⊗ u l` is
the direct sum of the `u (k + l - 2 i)` for `0 ≤ i ≤ min k l`, for all `k` and `l`.
`FreeOrth.HasStep` asks the second condition for the products of `u 1, u 2, …` with `u 1` alone, and
it does not ask the first one.

A sequence satisfies `IsClebschGordanSequence` exactly when it represents the classes of irreducible
corepresentations and satisfies `HasStep`: the products with `u 1` then make `u 0` trivial and
determine all other products, because direct summands can be cancelled. The first condition cannot
be left out: the multiples of the trivial corepresentation satisfy `HasStep` too.

## Main results

* `Published.Links.ClebschGordan.fusionMult_eq`: the two forms of the multiplicities are equal.
* `Published.Links.ClebschGordan.isClebschGordanSequence_iff`: the two conditions agree for
  representatives of the irreducible corepresentations.
* `Published.Links.ClebschGordan.isClebschGordanSequence_iff_of_submatrix`: the same for matrices
  whose rows are not numbered.
* `Published.Links.ClebschGordan.forall_nonempty_iso_iff_hasStep`: the two forms of the rule agree
  for all sequences that begin with the trivial corepresentation.
* `Published.Links.ClebschGordan.exists_hasStep_and_not`: for sequences of reducible
  corepresentations the two conditions differ.
-/

namespace Published.Links.ClebschGordan

open CategoryTheory Limits MonoidalCategory FreeOrth Published.CompactQuantumGroup Module Matrix

open scoped Kronecker

/-! ### Multiplicities -/

/-- **The multiplicities agree.** The Clebsch–Gordan multiplicities `FreeOrth.fusionMult` and
`Published.CompactQuantumGroup.clebschGordanMultiplicity` are equal. -/
theorem fusionMult_eq (k l j : ℕ) : fusionMult k l j = clebschGordanMultiplicity k l j := by
  unfold fusionMult clebschGordanMultiplicity
  split_ifs with h
  · refine (Finset.card_eq_one.2 ⟨(k + l - j) / 2, ?_⟩).symm
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i hi => ?_)).symm
    rw [Finset.mem_range] at hi
    omega

/-! ### From one step to the whole rule -/

/-- The summands of the product of `u k`, `u (l + 1)` and `u 1`, counted in two ways. -/
theorem sum_step (g : ℕ → ℕ) (k l : ℕ) :
    ∑ i ∈ Finset.range (min k (l + 1) + 1),
        ∑ b ∈ Finset.range (min (k + (l + 1) - 2 * i) 1 + 1), g (k + (l + 1) - 2 * i + 1 - 2 * b) =
      ∑ i ∈ Finset.range (min k (l + 2) + 1), g (k + (l + 2) - 2 * i) +
        ∑ i ∈ Finset.range (min k l + 1), g (k + l - 2 * i) := by
  have h1 : ∀ m, 0 < m → ∑ b ∈ Finset.range (min m 1 + 1), g (m + 1 - 2 * b) =
      g (m + 1) + g (m - 1) := fun m hm => by
    rw [Nat.min_eq_right hm, Finset.sum_range_succ, Finset.sum_range_one]
    congr 2
  rcases le_or_gt k l with h | h
  · rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [h1 _ (by omega)]
    congr 2 <;> omega
  · rw [min_eq_right (by omega : l + 1 ≤ k), min_eq_right h.le, Finset.sum_range_succ]
    have h2 : ∑ i ∈ Finset.range (l + 1), ∑ b ∈ Finset.range (min (k + (l + 1) - 2 * i) 1 + 1),
        g (k + (l + 1) - 2 * i + 1 - 2 * b) = ∑ i ∈ Finset.range (l + 1), g (k + (l + 2) - 2 * i) +
          ∑ i ∈ Finset.range (l + 1), g (k + l - 2 * i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [h1 _ (by omega)]
      congr 2 <;> omega
    rw [h2]
    rcases Nat.lt_or_ge (l + 1) k with h' | h'
    · rw [min_eq_right (by omega : l + 2 ≤ k), Finset.sum_range_succ _ (l + 2),
        Finset.sum_range_succ _ (l + 1), h1 _ (by omega),
        show k + (l + 1) - 2 * (l + 1) + 1 = k + (l + 2) - 2 * (l + 1) by omega,
        show k + (l + 1) - 2 * (l + 1) - 1 = k + (l + 2) - 2 * (l + 2) by omega]
      ring
    · obtain rfl : k = l + 1 := by omega
      rw [min_eq_left (by omega : l + 1 ≤ l + 2), Finset.sum_range_succ _ (l + 1),
        show l + 1 + (l + 1) - 2 * (l + 1) = 0 by omega, Nat.zero_min, Finset.sum_range_one,
        show l + 1 + (l + 2) - 2 * (l + 1) = 1 by omega]
      ring

section Category

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- The spaces of morphisms into isomorphic objects have the same dimension. -/
theorem finrank_hom_congr (X : C) {V W : C} (e : V ≅ W) :
    finrank ℂ (X ⟶ V) = finrank ℂ (X ⟶ W) :=
  (Linear.homCongr ℂ (Iso.refl X) e).finrank_eq

variable [HasFiniteBiproducts C] [MonoidalCategory C] [∀ X Y : C, Module.Finite ℂ (X ⟶ Y)]
  {u : ℕ → C} (h0 : Nonempty (u 0 ≅ 𝟙_ C))
  (hstep : ∀ k, Nonempty (u (k + 1) ⊗ u 1 ≅ ⨁ fun b : Bool => u (cond b (k + 2) k)))
include h0 hstep

/-- The rule for the products with `u 1`. -/
theorem finrank_hom_tensor_one (X : C) : ∀ k, finrank ℂ (X ⟶ u k ⊗ u 1) =
    ∑ i ∈ Finset.range (min k 1 + 1), finrank ℂ (X ⟶ u (k + 1 - 2 * i))
  | 0 => by
    rw [finrank_hom_congr X ((tensorIso h0.some (Iso.refl _)) ≪≫ λ_ (u 1)), Nat.zero_min,
      Finset.sum_range_one]
  | k + 1 => by
    rw [finrank_hom_congr X (hstep k).some, Semisimple.finrank_hom_biproduct_eq_sum,
      Fintype.sum_bool, min_eq_right (by omega), Finset.sum_range_succ, Finset.sum_range_one]
    rfl

variable [MonoidalPreadditive C]

/-- If objects are determined by the dimensions of the spaces of morphisms into them, then the rule
for the products with `u 1` gives the whole Clebsch–Gordan rule: `u k ⊗ u l` receives as many
morphisms as the sum of the `u (k + l - 2 i)`. -/
theorem finrank_hom_tensor
    (hC : ∀ V W : C, (∀ X : C, finrank ℂ (X ⟶ V) = finrank ℂ (X ⟶ W)) → Nonempty (V ≅ W)) :
    ∀ (l k : ℕ) (X : C), finrank ℂ (X ⟶ u k ⊗ u l) =
      ∑ i ∈ Finset.range (min k l + 1), finrank ℂ (X ⟶ u (k + l - 2 * i))
  | 0, k, X => by
    rw [finrank_hom_congr X ((tensorIso (Iso.refl _) h0.some) ≪≫ ρ_ (u k)), Nat.min_zero,
      Finset.sum_range_one]
    rfl
  | 1, k, X => finrank_hom_tensor_one h0 hstep X k
  | l + 2, k, X => by
    obtain ⟨e⟩ : Nonempty (u k ⊗ u (l + 1) ≅
        ⨁ fun i : Fin (min k (l + 1) + 1) => u (k + (l + 1) - 2 * (i : ℕ))) := hC _ _ fun Y => by
      rw [finrank_hom_tensor hC (l + 1) k Y, Semisimple.finrank_hom_biproduct_eq_sum,
        Fin.sum_univ_eq_sum_range fun i => finrank ℂ (Y ⟶ u (k + (l + 1) - 2 * i))]
    have h1 : finrank ℂ (X ⟶ (u k ⊗ u (l + 1)) ⊗ u 1) =
        finrank ℂ (X ⟶ u k ⊗ u (l + 2)) + finrank ℂ (X ⟶ u k ⊗ u l) := by
      rw [finrank_hom_congr X (α_ _ _ _ ≪≫ tensorIso (Iso.refl _) (hstep l).some ≪≫
        leftDistributor _ _), Semisimple.finrank_hom_biproduct_eq_sum, Fintype.sum_bool]
      rfl
    rw [finrank_hom_congr X (tensorIso e (Iso.refl _) ≪≫ rightDistributor _ _),
      Semisimple.finrank_hom_biproduct_eq_sum,
      Fin.sum_univ_eq_sum_range fun i => finrank ℂ (X ⟶ u (k + (l + 1) - 2 * i) ⊗ u 1),
      Finset.sum_congr rfl fun i _ => finrank_hom_tensor_one h0 hstep X (k + (l + 1) - 2 * i),
      sum_step fun m => finrank ℂ (X ⟶ u m), finrank_hom_tensor hC l k X] at h1
    exact (Nat.add_right_cancel h1).symm

end Category

/-! ### Orthogonal decompositions -/

section Frame

variable {A : Type*} [Ring A] [Algebra ℂ A] {J : Type*} [Fintype J] {τ : J → Type*}
  [∀ j, Fintype (τ j)] [∀ j, DecidableEq (τ j)] {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

/-- The matrices `S j` intertwine the matrices `v j` with `w`. They are isometric, and their ranges
are orthogonal to each other and fill the space. -/
structure IsFrame (v : ∀ j, Matrix (τ j) (τ j) A) (w : Matrix κ κ A) (S : ∀ j, Matrix κ (τ j) ℂ) :
    Prop where
  mem_intertwiners : ∀ j, S j ∈ intertwiners (v j) w
  isometry : ∀ j, (S j)ᴴ * S j = 1
  orthogonal : ∀ i j, i ≠ j → (S i)ᴴ * S j = 0
  sum_eq_one : ∑ j, S j * (S j)ᴴ = 1

variable {v : ∀ j, Matrix (τ j) (τ j) A} {w : Matrix κ κ A} {S : ∀ j, Matrix κ (τ j) ℂ}

/-- A frame followed by a unitary intertwiner. -/
theorem IsFrame.mul (h : IsFrame v w S) {w' : Matrix κ' κ' A} {T : Matrix κ' κ ℂ}
    (hT : T ∈ intertwiners w w') (h₁ : Tᴴ * T = 1) (h₂ : T * Tᴴ = 1) :
    IsFrame v w' fun j => T * S j := by
  have key (i j : J) : (T * S i)ᴴ * (T * S j) = (S i)ᴴ * S j := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, h₁, Matrix.one_mul]
  refine ⟨fun j => mul_mem_intertwiners hT (h.mem_intertwiners j), fun j => ?_, fun i j hij => ?_,
    ?_⟩
  · rw [key, h.isometry]
  · rw [key, h.orthogonal i j hij]
  · calc ∑ j, T * S j * (T * S j)ᴴ = T * (∑ j, S j * (S j)ᴴ) * Tᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h.sum_eq_one, Matrix.mul_one, h₂]

/-- A frame for a matrix in another numbering. -/
theorem IsFrame.exists_submatrix (h : IsFrame v w S) (e : κ' ≃ κ) {w' : Matrix κ' κ' A}
    (hw : w.submatrix e e = w') : ∃ S, IsFrame v w' S := by
  subst hw
  have hT := reindex_mem_intertwiners_symm e w
  exact ⟨_, h.mul hT.1 (by simp) (by simpa using hT.2.1)⟩

end Frame

/-! ### Corepresentations -/

section Corep

universe u

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- The spaces of intertwiners have finite dimension. -/
theorem finite_hom (X Y : UnitaryCorep G) : Module.Finite ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℂ (UnitaryCorep.intertwiners X Y))

/-- Isomorphic corepresentations are related by a unitary intertwiner. -/
theorem exists_unitary_of_iso {V W : UnitaryCorep G} (e : V ≅ W) :
    ∃ U ∈ intertwiners V.mat W.mat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 :=
  exists_unitary_intertwiner V.mat_mem_unitary W.mat_mem_unitary
    (T := UnitaryCorep.Hom.matrix e.hom) e.hom.2 (S := UnitaryCorep.Hom.matrix e.inv)
    (congrArg UnitaryCorep.Hom.matrix e.hom_inv_id) (congrArg UnitaryCorep.Hom.matrix e.inv_hom_id)

/-- A frame presents a corepresentation as a biproduct. -/
theorem IsFrame.exists_iso_biproduct {J : Type} [Fintype J] {V : J → UnitaryCorep G}
    {W : UnitaryCorep G} {S : ∀ j, Matrix (Fin W.dim) (Fin (V j).dim) ℂ}
    (h : IsFrame (fun j => (V j).mat) W.mat S) : ∃ _ : HasBiproduct V, Nonempty (W ≅ ⨁ V) := by
  classical
  let b : Bicone V :=
    { pt := W
      ι := fun j => UnitaryCorep.homMk (S j) (h.mem_intertwiners j)
      π := fun j => UnitaryCorep.homMk (S j)ᴴ
        (UnitaryCorep.conjTranspose_mem_intertwiners (h.mem_intertwiners j))
      ι_π := fun i j => by
        split_ifs with hij
        · subst hij
          exact UnitaryCorep.hom_ext (h.isometry i)
        · exact UnitaryCorep.hom_ext (h.orthogonal j i (Ne.symm hij)) }
  have hB : b.IsBilimit := isBilimitOfTotal b
    (Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans h.sum_eq_one))
  have : HasBiproduct V := ⟨⟨b, hB⟩⟩
  exact ⟨this, ⟨biproduct.uniqueUpToIso V hB⟩⟩

/-- The inclusions of the summands form a frame of a direct sum. -/
theorem exists_isFrame_directSum {N : ℕ} (V : Fin N → UnitaryCorep G) :
    ∃ S, IsFrame (fun i => (V i).mat) (UnitaryCorep.directSum V).mat S :=
  IsFrame.exists_submatrix ⟨blockIncl_mem_intertwiners fun i => (V i).mat,
    blockIncl_conjTranspose_mul_self, fun _ _ => blockIncl_conjTranspose_mul_of_ne,
    sum_blockIncl⟩ (finSigmaFinEquiv (n := fun i => (V i).dim)).symm rfl

/-- Finite-dimensional unitary corepresentations have finite biproducts. -/
theorem hasFiniteBiproducts (G : CompactMatrixQuantumGroup.{u} n) :
    HasFiniteBiproducts (UnitaryCorep G) :=
  ⟨fun _ => ⟨fun V => (exists_isFrame_directSum V).choose_spec.exists_iso_biproduct.choose⟩⟩

/-- The dimension of the space of intertwiners into a direct sum. -/
theorem finrank_hom_directSum (X : UnitaryCorep G) {N : ℕ} (V : Fin N → UnitaryCorep G) :
    finrank ℂ (X ⟶ UnitaryCorep.directSum V) = ∑ i, finrank ℂ (X ⟶ V i) := by
  obtain ⟨S, hS⟩ := exists_isFrame_directSum V
  obtain ⟨_, ⟨e⟩⟩ := hS.exists_iso_biproduct
  have := fun i => finite_hom X (V i)
  rw [finrank_hom_congr X e, Semisimple.finrank_hom_biproduct_eq_sum]

/-- A finite-dimensional unitary corepresentation is determined by the dimensions of the spaces of
intertwiners into it. -/
theorem nonempty_iso_of_finrank_eq (V W : UnitaryCorep G)
    (h : ∀ X : UnitaryCorep G, finrank ℂ (X ⟶ V) = finrank ℂ (X ⟶ W)) : Nonempty (V ≅ W) := by
  let r : Setoid {X : UnitaryCorep G // X.IsIrreducible} :=
    ⟨fun X Y => Nonempty (X.1 ≅ Y.1), fun X => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩
  let ρ : Quotient r → UnitaryCorep G := fun j => j.out.1
  have hend : ∀ X : UnitaryCorep G, X.IsIrreducible → ∀ T ∈ intertwiners X.mat X.mat,
      ∃ a : ℂ, T = a • 1 := fun X hX T hT => by
    obtain ⟨a, ha⟩ := hX.2 ⟨T, hT⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  have hρ : IsIrreducibleFamily (σ := fun j => Fin (ρ j).dim) fun j => (ρ j).mat := by
    refine ⟨fun j => (ρ j).mat_mem_unitary, fun j => ⟨⟨0, Nat.pos_of_ne_zero j.out.2.1⟩⟩,
      fun j => hend _ j.out.2, fun i j hij T hT => ?_⟩
    by_contra hT0
    obtain ⟨U, hU, h₁, h₂⟩ := exists_unitary_of_irreducible (ρ i).mat_mem_unitary
      (ρ j).mat_mem_unitary (hend _ i.out.2) (hend _ j.out.2) hT hT0
    exact hij (Quotient.out_equiv_out.1 ⟨isoOfUnitary (V := ρ i) (W := ρ j) U hU h₁ h₂⟩)
  have hgen : ∀ X : UnitaryCorep G,
      IsGenerated (σ := fun j => Fin (ρ j).dim) (fun j => (ρ j).mat) X.mat := fun X => by
    obtain ⟨ι, _, P, hP, hs⟩ := Checks.CorepDecomposition.exists_irreducible_frames X
    let j : ι → Quotient r := fun i => ⟦⟨(P i).1, (hP i).1⟩⟧
    have hj (i : ι) : Nonempty (ρ (j i) ≅ (P i).1) := Quotient.mk_out (s := r) ⟨(P i).1, (hP i).1⟩
    choose U hU h₁ h₂ using fun i => exists_unitary_of_iso (hj i).some
    refine .of_fintype j (fun i => (P i).2 * U i)
      (fun i => mul_mem_intertwiners (hP i).2.1 (hU i)) (Eq.trans ?_ hs)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i), h₂, Matrix.one_mul]
  obtain ⟨U, hU, h₁, h₂⟩ := hρ.exists_unitary_of_finrank_eq V.mat_mem_unitary W.mat_mem_unitary
    (hgen V) (hgen W) fun j => h (ρ j)
  exact ⟨isoOfUnitary (V := V) (W := W) U hU h₁ h₂⟩

/-- **The two forms of the rule agree** for sequences that begin with the trivial corepresentation:
all products decompose by the Clebsch–Gordan rule exactly when `FreeOrth.HasStep` holds, that is,
when the products with `u 1` do. The corepresentations need not be irreducible. -/
theorem forall_nonempty_iso_iff_hasStep {u : ℕ → UnitaryCorep G}
    (h0 : Nonempty (u 0 ≅ UnitaryCorep.trivial G)) :
    (∀ k l, Nonempty ((u k).tensor (u l) ≅
      UnitaryCorep.directSum fun i : Fin (min k l + 1) => u (k + l - 2 * (i : ℕ)))) ↔
      HasStep (σ := fun k => Fin (u k).dim) fun k => (u k).mat := by
  constructor
  · intro h k
    obtain ⟨e⟩ : Nonempty ((u (k + 1)).tensor (u 1) ≅
        UnitaryCorep.directSum ![u (k + 2), u k]) := nonempty_iso_of_finrank_eq _ _ fun X => by
      rw [finrank_hom_congr X (h (k + 1) 1).some, finrank_hom_directSum, finrank_hom_directSum,
        Fin.sum_univ_eq_sum_range fun i => finrank ℂ (X ⟶ u (k + 1 + 1 - 2 * i)),
        min_eq_right (by omega), Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_one]
      rfl
    obtain ⟨T, hT, h₁, h₂⟩ := exists_unitary_of_iso e.symm
    obtain ⟨S, hS⟩ := exists_isFrame_directSum ![u (k + 2), u k]
    obtain ⟨R, hR⟩ := (hS.mul hT h₁ h₂).exists_submatrix finProdFinEquiv
      (Matrix.ext fun p q => finKron_apply (u (k + 1)).mat (u 1).mat p.1 p.2 q.1 q.2)
    exact ⟨_, _, hR.mem_intertwiners 0, hR.mem_intertwiners 1, hR.isometry 0, hR.isometry 1,
      hR.orthogonal 0 1 (by decide), (Fin.sum_univ_two _).symm.trans hR.sum_eq_one⟩
  · intro h k l
    have := hasFiniteBiproducts G
    have := fun X Y : UnitaryCorep G => finite_hom X Y
    have hstep (k : ℕ) :
        Nonempty (u (k + 1) ⊗ u 1 ≅ ⨁ fun b : Bool => u (cond b (k + 2) k)) := by
      obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hs⟩ := h k
      have hS : IsFrame (fun b : Bool => (u (cond b (k + 2) k)).mat)
          ((u (k + 1)).mat ⊗ₖ (u 1).mat) (Bool.rec V U) := by
        refine ⟨Bool.rec hV hU, Bool.rec hVV hUU, ?_, (Fintype.sum_bool _).trans hs⟩
        rintro (_ | _) (_ | _) h
        exacts [absurd rfl h, by simpa using congrArg conjTranspose hUV, hUV, absurd rfl h]
      obtain ⟨R, hR⟩ := hS.exists_submatrix finProdFinEquiv.symm rfl
      exact (IsFrame.exists_iso_biproduct (W := u (k + 1) ⊗ u 1) hR).choose_spec
    refine nonempty_iso_of_finrank_eq _ _ fun X => ?_
    rw [finrank_hom_directSum, Fin.sum_univ_eq_sum_range fun i => finrank ℂ (X ⟶ u (k + l - 2 * i))]
    exact finrank_hom_tensor h0 hstep nonempty_iso_of_finrank_eq l k X

/-- Representatives of the irreducible corepresentations with `FreeOrth.HasStep` begin with the
trivial one. -/
theorem nonempty_iso_trivial_of_hasStep {u : ℕ → UnitaryCorep G}
    (hu : IsRepresentativeSystem G.comul fun k => (u k).mat)
    (h : HasStep (σ := fun k => Fin (u k).dim) fun k => (u k).mat) :
    Nonempty (u 0 ≅ UnitaryCorep.trivial G) := by
  refine nonempty_iso_trivial_of_exists_hom hu fun k => ?_
  obtain ⟨U, -, hU, -, hUU, -⟩ := h k
  refine ⟨⟨_, submatrix_mem_intertwiners (Equiv.refl _) finProdFinEquiv.symm hU⟩, fun h0 => ?_⟩
  have h1 : U = 0 := Matrix.ext fun p q => (congrArg (fun x => U x q)
    (finProdFinEquiv.symm_apply_apply p)).symm.trans
      (congrFun (congrFun (congrArg UnitaryCorep.Hom.matrix h0) (finProdFinEquiv p)) q)
  have h2 : 0 < (u (k + 2)).dim := (hu.isIrreducibleMatrix (k + 2)).1
  have h3 := congrFun (congrFun hUU ⟨0, h2⟩) ⟨0, h2⟩
  simp [h1] at h3

/-- **The two conditions agree on representatives of the irreducible corepresentations.** Unitary
corepresentations `u 0, u 1, …` satisfy `Published.CompactQuantumGroup.IsClebschGordanSequence`
exactly when they represent the classes of irreducible corepresentations and their matrices satisfy
`FreeOrth.HasStep`. -/
theorem isClebschGordanSequence_iff (u : ℕ → UnitaryCorep G) :
    IsClebschGordanSequence u ↔ IsRepresentativeSystem G.comul (fun k => (u k).mat) ∧
      HasStep (σ := fun k => Fin (u k).dim) fun k => (u k).mat :=
  ⟨fun h => ⟨h.1, (forall_nonempty_iso_iff_hasStep h.nonempty_iso_trivial).1 h.2⟩,
    fun h => ⟨h.1, (forall_nonempty_iso_iff_hasStep (nonempty_iso_trivial_of_hasStep h.1 h.2)).2 h.2⟩⟩

/-- `FreeOrth.HasStep` does not depend on the numbering of the rows. -/
theorem hasStep_submatrix {A : Type*} [Ring A] [Algebra ℂ A] {σ τ : ℕ → Type*}
    [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)] [∀ k, Fintype (τ k)] [∀ k, DecidableEq (τ k)]
    {u : ∀ k, Matrix (σ k) (σ k) A} (h : HasStep u) (e : ∀ k, τ k ≃ σ k) :
    HasStep fun k => (u k).submatrix (e k) (e k) := by
  intro k
  obtain ⟨U, V, hU, hV, h₁, h₂, h₃, h₄⟩ := h k
  let f := (e (k + 1)).prodCongr (e 1)
  have hm : (u (k + 1) ⊗ₖ u 1).submatrix f f =
      (u (k + 1)).submatrix (e (k + 1)) (e (k + 1)) ⊗ₖ (u 1).submatrix (e 1) (e 1) := by
    ext
    rfl
  have hU' := submatrix_mem_intertwiners (e (k + 2)) f hU
  have hV' := submatrix_mem_intertwiners (e k) f hV
  rw [hm] at hU' hV'
  refine ⟨_, _, hU', hV', ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, h₁, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, h₂, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, h₃]
    rfl
  · rw [conjTranspose_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      ← submatrix_one_equiv f, ← h₄]
    rfl

/-- The two conditions agree also for corepresentations on spaces with arbitrary finite bases: the
corepresentations `v k` have the matrices `u k` in another numbering. -/
theorem isClebschGordanSequence_iff_of_submatrix {σ : ℕ → Type*} [∀ k, Fintype (σ k)]
    [∀ k, DecidableEq (σ k)] {u : ∀ k, Matrix (σ k) (σ k) G.carrier} {v : ℕ → UnitaryCorep G}
    (e : ∀ k, Fin (v k).dim ≃ σ k) (hv : ∀ k, (v k).mat = (u k).submatrix (e k) (e k)) :
    IsClebschGordanSequence v ↔
      IsRepresentativeSystem G.comul (fun k => (v k).mat) ∧ HasStep u := by
  rw [isClebschGordanSequence_iff]
  refine and_congr_right fun _ => ?_
  rw [funext hv]
  exact ⟨fun h => by simpa using hasStep_submatrix h fun k => (e k).symm,
    fun h => hasStep_submatrix h e⟩

/-- Identity matrices of the sizes `1, 2, …` satisfy `FreeOrth.HasStep`. -/
theorem hasStep_one {A : Type*} [Ring A] [Algebra ℂ A] {σ : ℕ → Type*} [∀ k, Fintype (σ k)]
    [∀ k, DecidableEq (σ k)] {u : ∀ k, Matrix (σ k) (σ k) A} (hu : ∀ k, u k = 1)
    (hσ : ∀ k, Fintype.card (σ k) = k + 1) : HasStep u := by
  intro k
  obtain ⟨e⟩ : Nonempty (σ (k + 1) × σ 1 ≃ σ (k + 2) ⊕ σ k) := by
    rw [← Fintype.card_eq, Fintype.card_prod, Fintype.card_sum, hσ, hσ, hσ, hσ]
    ring
  let I : Matrix (σ (k + 2) ⊕ σ k) (σ (k + 2) ⊕ σ k) ℂ := 1
  refine ⟨I.submatrix e Sum.inl, I.submatrix e Sum.inr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_intertwiners, hu, hu, hu, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  · rw [mem_intertwiners, hu, hu, hu, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv]
    ext i j
    simp [I, one_apply]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv]
    ext i j
    simp [I, one_apply]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv]
    ext i j
    simp [I]
  · ext p q
    obtain ⟨p, rfl⟩ := e.symm.surjective p
    obtain ⟨q, rfl⟩ := e.symm.surjective q
    rcases p with p | p <;> rcases q with q | q <;> simp [I, Matrix.mul_apply, one_apply, eq_comm]

/-- The condition on the representatives cannot be left out: the multiples of the trivial
corepresentation begin with the trivial one and satisfy `FreeOrth.HasStep`, but not
`Published.CompactQuantumGroup.IsClebschGordanSequence`. -/
theorem exists_hasStep_and_not (G : CompactMatrixQuantumGroup.{u} n) :
    ∃ u : ℕ → UnitaryCorep G, Nonempty (u 0 ≅ UnitaryCorep.trivial G) ∧
      HasStep (σ := fun k => Fin (u k).dim) (fun k => (u k).mat) ∧ ¬IsClebschGordanSequence u := by
  let u (k : ℕ) : UnitaryCorep G := UnitaryCorep.directSum fun _ : Fin (k + 1) =>
    UnitaryCorep.trivial G
  have hd (k : ℕ) : (u k).dim = k + 1 := by
    simp [u, UnitaryCorep.directSum, UnitaryCorep.trivial]
  have hm (k : ℕ) : (u k).mat = 1 :=
    (congrArg (fun M => Matrix.submatrix M _ _) blockDiagonal'_one).trans
      (submatrix_one_equiv (finSigmaFinEquiv (n := fun _ : Fin (k + 1) => 1)).symm)
  refine ⟨u, ⟨UnitaryCorep.castIso (hd 0) ?_⟩, hasStep_one hm fun k => ?_, fun h => ?_⟩
  · rw [hm]
    exact (submatrix_one_equiv (finCongr (hd 0))).symm
  · rw [Fintype.card_fin, hd]
  · let i : Fin (u 1).dim := ⟨0, by rw [hd]; omega⟩
    let j : Fin (u 1).dim := ⟨1, by rw [hd]; omega⟩
    obtain ⟨c, hc⟩ := (h.isRepresentativeSystem.isIrreducibleMatrix 1).2 (single i j 1) (by
      rw [hm, Matrix.mul_one, Matrix.one_mul])
    simpa [i, j] using congrFun (congrFun hc i) j

end Corep

end Published.Links.ClebschGordan

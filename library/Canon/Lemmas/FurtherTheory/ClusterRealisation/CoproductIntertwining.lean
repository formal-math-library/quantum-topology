import Canon.Lemmas.FurtherTheory.ClusterRealisation.Intertwining
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtension
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRProduct
import Canon.QuantumGroup.BorelDouble.Coproduct

/-!
# The quasi R-matrix and the coproducts of the generators

For every `n`, conjugation by the Cartan factor, followed by that by the quasi R-matrix, carries the
images of the coproducts of `E i` and `F i` in `D_n ⊗ D_n` to those of the opposite coproducts.

## Main results

* `FurtherTheory.ClusterRealisation.quasiRMatrix_mul_comul_E`,
  `FurtherTheory.ClusterRealisation.quasiRMatrix_mul_comul_F`: the two equations, free of inverses.
-/

namespace FurtherTheory.ClusterRealisation

open Cluster Skein TensorProduct QuasiRFactorisation
open QuantumGroup QuantumGroup.ClusterRealisation
open QuantumGroup.TypeAStraightening hiding pathWeight

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- The path sums of the `V`-paths as power series in the degree, by the nodes of `E`. -/
noncomputable abbrev raisingSeries (v : kˣ) (n : ℕ) : ℕ → PowerSeries (DoubleTorus k v n) :=
  exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (eWord n)

/-- Minus the path sums of the `Λ`-paths as power series in the degree, by the nodes of `F`. -/
noncomputable abbrev loweringSeries (v : kˣ) (n : ℕ) : ℕ → PowerSeries (DoubleTorus k v n) :=
  fun l => -exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (fWord n) l

/-- The quasi R-matrix is the product over the root vectors of these two families. -/
theorem quasiRMatrix_eq_theta (hq : IsGeneric ((v : k) ^ 2)) :
    quasiRMatrix v = HahnSeries.ofPowerSeries ℤ _
      (theta ((v : k) ^ 2) (raisingSeries v n) (loweringSeries v n) n) := by
  rw [theta_eq_prod, map_list_prod, List.map_flatMap, quasiRMatrix]
  simp only [toCompletion_tensorEmbedding_neg_tmul, map_intervalRootVector (v ^ 2) (signedHom v),
    (signedHom_values v _).1, (signedHom_values v _).2.1,
    firstFactor_mul_secondFactor_rootVector (one_mul (-1 : k))]
  rw [map_normalOrdering _ (fun a d => HahnSeries.ofPowerSeries ℤ _
    (rootFactor ((v : k) ^ 2) (raisingSeries v n) (loweringSeries v n) a d)) fun i j d hd => by
      rw [rootArgument_eq hq i j hd, dilogSeries_ofPowerSeries hq]
      · rfl
      · exact constantCoeff_rootArgument i.val d]
  simp only [List.map_map, Function.comp_def]

/-- `D_q(𝔟)` in the first factor of the completion of `D_n ⊗ D_n`. -/
noncomputable abbrev leftMap (v : kˣ) (n : ℕ) : BorelDouble k (v ^ 2) n →ₐ[k] Completion k v n :=
  (toCompletion v).comp ((firstFactor v).comp (signedHom v))

/-- `D_q(𝔟)` in the second factor of the completion of `D_n ⊗ D_n`. -/
noncomputable abbrev rightMap (v : kˣ) (n : ℕ) : BorelDouble k (v ^ 2) n →ₐ[k] Completion k v n :=
  (toCompletion v).comp ((secondFactor v).comp (signedHom v))

/-- The two factors commute. -/
theorem commute_leftMap_rightMap (x y : BorelDouble k (v ^ 2) n) :
    Commute (leftMap v n x) (rightMap v n y) :=
  (commute_firstFactor_secondFactor v _ _).map (toCompletion v)

/-- Power series embed in the completion. -/
theorem ofPowerSeries_inj {x y : PowerSeries (DoubleTorus k v n)} :
    HahnSeries.ofPowerSeries ℤ _ x = HahnSeries.ofPowerSeries ℤ _ y ↔ x = y :=
  HahnSeries.ofPowerSeries_injective.eq_iff

/-- The two families in the completion. -/
theorem ofPowerSeries_families (i : Fin n) :
    HahnSeries.ofPowerSeries ℤ _ (raisingSeries v n i) =
        leftMap v n (BorelDouble.E k (v ^ 2) n i) ∧
      HahnSeries.ofPowerSeries ℤ _ (loweringSeries v n i) =
        rightMap v n (BorelDouble.F k (v ^ 2) n i) := by
  constructor
  · rw [raisingSeries, ofPowerSeries_exponentFamily isExponentWord_eWord.pos, torusFamily_eWord]
    simp only [AlgHom.comp_apply, (signedHom_values v i).1, one_smul]
    rfl
  · rw [loweringSeries, map_neg, ofPowerSeries_exponentFamily isExponentWord_fWord.pos, ← map_neg,
      torusFamily_fWord]
    simp only [AlgHom.comp_apply, (signedHom_values v i).2.1, neg_one_smul]
    rfl

/-- The two families vanish beyond the last node. -/
theorem families_eq_zero {l : ℕ} (hl : n ≤ l) :
    raisingSeries v n l = 0 ∧ loweringSeries v n l = 0 := by
  constructor <;> rw [← ofPowerSeries_inj]
  · rw [raisingSeries, ofPowerSeries_exponentFamily isExponentWord_eWord.pos,
      torusFamily_eq_zero isExponentWord_eWord hl, map_zero, map_zero]
  · rw [loweringSeries, map_neg, ofPowerSeries_exponentFamily isExponentWord_fWord.pos,
      torusFamily_eq_zero isExponentWord_fWord hl, map_zero, map_zero, neg_zero]

/-- The combinations of the monomials of positive degree in `D_n`. -/
abbrev positivePart (v : kˣ) (n : ℕ) : Submodule k (DiscTorus k v n) :=
  Submodule.span k (QuantumTorus.e v _ '' {a | 0 < ∑ x, a x})

/-- Each of the two copies of an element of positive degree is a power series without constant
term. -/
theorem exists_series {y : DiscTorus k v n} (hy : y ∈ positivePart v n) :
    (∃ P, HahnSeries.ofPowerSeries ℤ _ P = toCompletion v (firstFactor v y) ∧
        PowerSeries.constantCoeff P = 0) ∧
      ∃ P, HahnSeries.ofPowerSeries ℤ _ P = toCompletion v (secondFactor v y) ∧
        PowerSeries.constantCoeff P = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h1 : 0 < totalDegree n (firstExponent n a) := by
      simpa [totalDegree, firstExponent, Fintype.sum_sum_type] using ha
    have h2 : 0 < totalDegree n (secondExponent n a) := by
      simpa [totalDegree, secondExponent, Fintype.sum_sum_type] using ha
    rw [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e,
      toCompletion_eq_torusToHahn, torusToHahn_e, torusToHahn_e]
    exact ⟨⟨_, ofPowerSeries_gradedMonomial h1.le, constantCoeff_gradedMonomial h1⟩,
      ⟨_, ofPowerSeries_gradedMonomial h2.le, constantCoeff_gradedMonomial h2⟩⟩
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | add y z _ _ hy hz =>
    obtain ⟨⟨P, hP, hP0⟩, ⟨Q, hQ, hQ0⟩⟩ := hy
    obtain ⟨⟨P', hP', hP0'⟩, ⟨Q', hQ', hQ0'⟩⟩ := hz
    exact ⟨⟨P + P', by simp [hP, hP', hP0, hP0']⟩, ⟨Q + Q', by simp [hQ, hQ', hQ0, hQ0']⟩⟩
  | smul c y _ hy =>
    obtain ⟨⟨P, hP, hP0⟩, ⟨Q, hQ, hQ0⟩⟩ := hy
    have h0 : ∀ P : PowerSeries (DoubleTorus k v n), PowerSeries.constantCoeff P = 0 →
        PowerSeries.constantCoeff (c • P) = 0 := fun P h => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h, smul_zero]
    exact ⟨⟨c • P, by rw [ofPowerSeries_smul, hP, map_smul, map_smul], h0 P hP0⟩,
      ⟨c • Q, by rw [ofPowerSeries_smul, hQ, map_smul, map_smul], h0 Q hQ0⟩⟩

/-- The images of the generators have positive degree. -/
theorem signedHom_mem_positivePart (v : kˣ) (i : Fin n) :
    signedHom v (BorelDouble.E k (v ^ 2) n i) ∈ positivePart v n ∧
      signedHom v (BorelDouble.F k (v ^ 2) n i) ∈ positivePart v n ∧
      signedHom v (BorelDouble.K k (v ^ 2) n i) ∈ positivePart v n ∧
      signedHom v (BorelDouble.K' k (v ^ 2) n i) ∈ positivePart v n := by
  obtain ⟨hE, hF, hK, hK'⟩ := signedHom_values (k := k) v i
  have hp : ∀ (s : Bool) (i : Fin n), pathImage v s i ∈ positivePart (k := k) v n := fun s i =>
    Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨_, by
      rw [Finset.mem_Icc] at hj
      show 0 < ∑ x, pathExponent s i j x
      rw [sum_pathExponent s i (by omega)]
      omega, rfl⟩
  rw [hE, hF, hK, hK', imageK, imageK']
  refine ⟨Submodule.smul_mem _ _ (hp _ _), Submodule.smul_mem _ _ (hp _ _),
    Submodule.subset_span ⟨_, ?_, rfl⟩, Submodule.subset_span ⟨_, ?_, rfl⟩⟩
  · show 0 < ∑ x, exponentK i x
    rw [exponentK, sum_pathExponent false i le_rfl]
    omega
  · show 0 < ∑ x, exponentK' i x
    rw [exponentK', sum_pathExponent true i.rev le_rfl]
    omega

/-- The scalar of a letter is the power of the parameter by minus the Cartan entry. -/
theorem letterScalar_eq_cartan (q : kˣ) (i j : Fin n) :
    letterScalar (q : k) i j = ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [letterScalar, if_pos rfl, show CartanMatrix.A n i i = 2 by simp [CartanMatrix.A], zpow_neg,
      Units.val_inv_eq_inv_val]
    rfl
  · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [letterScalar, if_neg hne]
    split_ifs with h
    · rw [BorelDouble.cartan_adjacent h, neg_neg, zpow_one]
    · rw [BorelDouble.cartan_far (by omega), neg_zero, zpow_zero, Units.val_one]

/-- Power series whose images in the completion satisfy the relations of the generators of `D_q(𝔟)`
satisfy the conditions of the intertwining. -/
theorem isRaising_of_relations {G : ℕ → PowerSeries (DoubleTorus k v n)} {g : Fin n → Completion k v n}
    (hG : ∀ j : Fin n, HahnSeries.ofPowerSeries ℤ _ (G j) = g j) (hG0 : ∀ l, n ≤ l → G l = 0)
    {i : Fin n} {x κ κ' : PowerSeries (DoubleTorus k v n)} {X K K' : Completion k v n}
    (hx : HahnSeries.ofPowerSeries ℤ _ x = X)
    (hκ : HahnSeries.ofPowerSeries ℤ _ κ = K ∧ PowerSeries.constantCoeff κ = 0)
    (hκ' : HahnSeries.ofPowerSeries ℤ _ κ' = K' ∧ PowerSeries.constantCoeff κ' = 0)
    (hne : ∀ j ≠ i, Commute X (g j))
    (hself : X * g i - g i * X = (((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ)) • (K - K'))
    (hK : ∀ j, K * g j = (((v ^ 2) ^ (-CartanMatrix.A n i j) : kˣ) : k) • (g j * K))
    (hK' : ∀ j, K' * g j = (((v ^ 2) ^ CartanMatrix.A n i j : kˣ) : k) • (g j * K')) :
    IsRaising ((v : k) ^ 2) G i x κ κ' := by
  obtain ⟨hκ, hκ0⟩ := hκ
  obtain ⟨hκ', hκ0'⟩ := hκ'
  have hs : ∀ j : Fin n, letterScalar ((v : k) ^ 2) i j =
      (((v ^ 2) ^ (-CartanMatrix.A n i j) : kˣ) : k) := fun j => by
    rw [← letterScalar_eq_cartan, Units.val_pow_eq_pow_val]
  refine ⟨fun j hj => ?_, ?_, ⟨hκ0, fun j => ?_⟩, hκ0', fun j => ?_⟩
  · rcases Nat.lt_or_ge j n with h | h
    · show _ = _
      rw [← ofPowerSeries_inj, map_mul, map_mul, hx, hG ⟨j, h⟩]
      exact (hne ⟨j, h⟩ fun e => hj (congrArg Fin.val e)).eq
    · rw [hG0 j h]
      exact Commute.zero_right _
  · rw [← ofPowerSeries_inj, map_sub, map_mul, map_mul, ofPowerSeries_smul, map_sub, hx, hκ, hκ',
      hG, hself, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  · rcases Nat.lt_or_ge j n with h | h
    · rw [← ofPowerSeries_inj, ofPowerSeries_smul, map_mul, map_mul, hκ, hG ⟨j, h⟩, hs ⟨j, h⟩, hK]
    · simp [hG0 j h]
  · rcases Nat.lt_or_ge j n with h | h
    · rw [← ofPowerSeries_inj, ofPowerSeries_smul, map_mul, map_mul, hκ', hG ⟨j, h⟩, hs ⟨j, h⟩, hK',
        smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    · simp [hG0 j h]

/-- The Serre relations pass from the completion to the power series. -/
theorem isChainSerre_of_relations {G : ℕ → PowerSeries (DoubleTorus k v n)}
    {g : Fin n → Completion k v n}
    (hG : ∀ j : Fin n, HahnSeries.ofPowerSeries ℤ _ (G j) = g j) (hG0 : ∀ l, n ≤ l → G l = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + 1 < j → Commute (g i) (g j))
    (hs : ∀ i j : Fin n, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      g i * g i * g j + g j * g i * g i =
        ((v : k) ^ 2 + ((v : k) ^ 2)⁻¹) • (g i * g j * g i)) :
    IsChainSerre ((v : k) ^ 2) G := by
  have e : G = extendZero fun i : Fin n => G i := funext fun l => by
    rcases Nat.lt_or_ge l n with h | h
    · rw [extendZero, dif_pos h]
    · rw [extendZero_of_le _ h, hG0 l h]
  rw [e]
  refine isChainSerre_extendZero _ (fun i j h => ?_) fun i j h => ?_
  · show _ = _
    rw [← ofPowerSeries_inj, map_mul, map_mul, hG, hG]
    exact (hc i j h).eq
  · simp only [← ofPowerSeries_inj, ofPowerSeries_smul, map_add, map_mul, hG]
    exact hs i j h

/-- Both families satisfy the Serre relations, commute and have no constant terms. -/
theorem families_relations (v : kˣ) (n : ℕ) :
    (IsChainSerre ((v : k) ^ 2) (raisingSeries v n) ∧
      IsChainSerre ((v : k) ^ 2) (loweringSeries v n)) ∧
      (∀ a b, Commute (raisingSeries v n a) (loweringSeries v n b)) ∧
      (∀ a, PowerSeries.constantCoeff (raisingSeries v n a) = 0) ∧
      ∀ a, PowerSeries.constantCoeff (loweringSeries v n a) = 0 := by
  have hE := fun j => (ofPowerSeries_families (v := v) (n := n) j).1
  have hF := fun j => (ofPowerSeries_families (v := v) (n := n) j).2
  have hE0 := fun l hl => (families_eq_zero (v := v) (n := n) (l := l) hl).1
  have hF0 := fun l hl => (families_eq_zero (v := v) (n := n) (l := l) hl).2
  have hinv : (((v ^ 2 : kˣ) : k) + (((v ^ 2)⁻¹ : kˣ) : k)) = (v : k) ^ 2 + ((v : k) ^ 2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hsq : ∀ a b : Completion k v n, a * a * b + b * a * a = a ^ 2 * b + b * a ^ 2 :=
    fun a b => by rw [sq, mul_assoc b]
  have h0 : ∀ {G : ℕ → PowerSeries (DoubleTorus k v n)} {y : Fin n → DoubleTorus k v n},
      (∀ j : Fin n, HahnSeries.ofPowerSeries ℤ _ (G j) = toCompletion v (y j)) →
      (∀ l, n ≤ l → G l = 0) →
      (∀ j, ∃ P, HahnSeries.ofPowerSeries ℤ _ P = toCompletion v (y j) ∧
        PowerSeries.constantCoeff P = 0) → ∀ a, PowerSeries.constantCoeff (G a) = 0 := by
    intro G y hG hG0 hy a
    rcases Nat.lt_or_ge a n with h | h
    · obtain ⟨P, hP, hP0⟩ := hy ⟨a, h⟩
      rwa [← ofPowerSeries_inj.1 (hP.trans (hG ⟨a, h⟩).symm)]
    · rw [hG0 a h, map_zero]
  refine ⟨⟨isChainSerre_of_relations hE hE0 (fun i j h => Commute.map (show _ = _ by
      simpa [BorelDouble.E] using BorelDouble.mk_eq_of_rel
        (.comm_E (k := k) (q := v ^ 2) i j (BorelDouble.cartan_far (Or.inl h)))) _)
      fun i j h => ?_, isChainSerre_of_relations hF hF0 (fun i j h => Commute.map (show _ = _ by
      simpa [BorelDouble.F] using BorelDouble.mk_eq_of_rel
        (.comm_F (k := k) (q := v ^ 2) i j (BorelDouble.cartan_far (Or.inl h)))) _)
      fun i j h => ?_⟩, fun a b => ?_,
    h0 hE hE0 fun j => (exists_series (signedHom_mem_positivePart v j).1).1,
    h0 hF hF0 fun j => (exists_series (signedHom_mem_positivePart v j).2.1).2⟩
  · have := congrArg (leftMap v n) (BorelDouble.mk_eq_of_rel
      (.serre_E (k := k) (q := v ^ 2) i j (BorelDouble.cartan_adjacent h)))
    simp only [map_add, map_mul, map_smul, map_pow, hinv] at this
    exact (hsq _ _).trans this
  · have := congrArg (rightMap v n) (BorelDouble.mk_eq_of_rel
      (.serre_F (k := k) (q := v ^ 2) i j (BorelDouble.cartan_adjacent h)))
    simp only [map_add, map_mul, map_smul, map_pow, hinv] at this
    exact (hsq _ _).trans this
  · rcases Nat.lt_or_ge a n with ha | ha
    · rcases Nat.lt_or_ge b n with hb | hb
      · show _ = _
        rw [← ofPowerSeries_inj, map_mul, map_mul, hE ⟨a, ha⟩, hF ⟨b, hb⟩]
        exact (commute_leftMap_rightMap _ _).eq
      · rw [hF0 b hb]
        exact Commute.zero_right _
    · rw [hE0 a ha]
      exact Commute.zero_left _

/-- The product over the root vectors is symmetric in two commuting families. -/
theorem theta_comm {A : Type*} [Ring A] [Algebra k A] {q : k} {E F : ℕ → PowerSeries A}
    (h : ∀ a b, Commute (E a) (F b)) (n : ℕ) : theta q E F n = theta q F E n := by
  rw [theta_eq_prod, theta_eq_prod]
  have e : ∀ a d, rootFactor q E F a d = rootFactor q F E a d := fun a d => by
    have hc : Commute (rootVec q E a d) (rootVec q F a d) :=
      commute_rootVector (fun j => (commute_rootVector (fun l => (h l j).symm) a d).symm) a d
    rw [rootFactor, rootFactor, lowerRootVector, lowerRootVector, mul_smul_comm, mul_smul_comm,
      hc.eq]
  simp only [e]

/-- The quasi R-matrix moves the image of `E i` in the second factor by the term in `K i` and that in
`K' i`. -/
theorem quasiRMatrix_mul_right (hq : IsGeneric ((v : k) ^ 2)) (i : Fin n) :
    quasiRMatrix v * (rightMap v n (BorelDouble.E k (v ^ 2) n i) +
        leftMap v n (BorelDouble.E k (v ^ 2) n i) * rightMap v n (BorelDouble.K' k (v ^ 2) n i)) =
      (rightMap v n (BorelDouble.E k (v ^ 2) n i) +
        leftMap v n (BorelDouble.E k (v ^ 2) n i) * rightMap v n (BorelDouble.K k (v ^ 2) n i)) *
      quasiRMatrix v := by
  obtain ⟨⟨sE, sF⟩, cEF, -, zF⟩ := families_relations v n
  obtain ⟨pE, -, pK, pK'⟩ := signedHom_mem_positivePart (k := k) v i
  obtain ⟨x, hx, -⟩ := (exists_series pE).2
  obtain ⟨κ, hκ⟩ := (exists_series pK).2
  obtain ⟨κ', hκ'⟩ := (exists_series pK').2
  have hc : ∀ {y : PowerSeries (DoubleTorus k v n)} {z : BorelDouble k (v ^ 2) n},
      HahnSeries.ofPowerSeries ℤ _ y = rightMap v n z → ∀ a, Commute (raisingSeries v n a) y := by
    intro y z hy a
    rcases Nat.lt_or_ge a n with ha | ha
    · show _ = _
      rw [← ofPowerSeries_inj, map_mul, map_mul, hy, (ofPowerSeries_families ⟨a, ha⟩).1]
      exact (commute_leftMap_rightMap _ _).eq
    · rw [(families_eq_zero ha).1]
      exact Commute.zero_left _
  have main := (CanIntertwine.mk hq sE sF cEF (hc hx) (hc hκ.1) (hc hκ'.1) zF
    (isRaising_of_relations (fun j => (ofPowerSeries_families j).2)
      (fun l hl => (families_eq_zero hl).2) hx hκ hκ' ?_ ?_ ?_ ?_)).mul_theta i.isLt
  · have h := congrArg (HahnSeries.ofPowerSeries ℤ (DoubleTorus k v n)) main
    rw [map_mul, map_mul, map_add, map_add, map_mul, map_mul, hx, hκ.1, hκ'.1,
      (ofPowerSeries_families i).1, ← quasiRMatrix_eq_theta hq] at h
    exact h.symm
  · intro j hj
    have := congrArg (rightMap v n) (BorelDouble.mk_eq_of_rel
      (.E_F_ne (k := k) (q := v ^ 2) i j hj.symm))
    rwa [map_mul, map_mul, map_mul, map_mul] at this
  · have := congrArg (rightMap v n) (BorelDouble.mk_eq_of_rel (.E_F (k := k) (q := v ^ 2) i))
    simp only [map_mul, map_sub, map_smul] at this
    exact this
  · intro j
    have := congrArg (rightMap v n) (BorelDouble.mk_eq_of_rel (.K_F (k := k) (q := v ^ 2) i j))
    simp only [map_mul, map_smul] at this
    exact this
  · intro j
    have := congrArg (rightMap v n) (BorelDouble.mk_eq_of_rel (.K'_F (k := k) (q := v ^ 2) i j))
    simp only [map_mul, map_smul] at this
    exact this

/-- The quasi R-matrix moves the image of `F i` in the first factor by the term in `K i` and that in
`K' i`. -/
theorem quasiRMatrix_mul_left (hq : IsGeneric ((v : k) ^ 2)) (i : Fin n) :
    quasiRMatrix v * (leftMap v n (BorelDouble.F k (v ^ 2) n i) +
        rightMap v n (BorelDouble.F k (v ^ 2) n i) * leftMap v n (BorelDouble.K k (v ^ 2) n i)) =
      (leftMap v n (BorelDouble.F k (v ^ 2) n i) +
        rightMap v n (BorelDouble.F k (v ^ 2) n i) * leftMap v n (BorelDouble.K' k (v ^ 2) n i)) *
      quasiRMatrix v := by
  obtain ⟨⟨sE, sF⟩, cEF, zE, -⟩ := families_relations v n
  obtain ⟨-, pF, pK, pK'⟩ := signedHom_mem_positivePart (k := k) v i
  obtain ⟨x, hx, -⟩ := (exists_series pF).1
  obtain ⟨κ, hκ⟩ := (exists_series pK').1
  obtain ⟨κ', hκ'⟩ := (exists_series pK).1
  have hc : ∀ {y : PowerSeries (DoubleTorus k v n)} {z : BorelDouble k (v ^ 2) n},
      HahnSeries.ofPowerSeries ℤ _ y = leftMap v n z → ∀ a, Commute (loweringSeries v n a) y := by
    intro y z hy a
    rcases Nat.lt_or_ge a n with ha | ha
    · show _ = _
      rw [← ofPowerSeries_inj, map_mul, map_mul, hy, (ofPowerSeries_families ⟨a, ha⟩).2]
      exact (commute_leftMap_rightMap _ _).eq.symm
    · rw [(families_eq_zero ha).2]
      exact Commute.zero_left _
  have main := (CanIntertwine.mk hq sF sE (fun a b => (cEF b a).symm) (hc hx) (hc hκ.1) (hc hκ'.1) zE
    (isRaising_of_relations (fun j => (ofPowerSeries_families j).1)
      (fun l hl => (families_eq_zero hl).1) hx hκ hκ' ?_ ?_ ?_ ?_)).mul_theta i.isLt
  · have h := congrArg (HahnSeries.ofPowerSeries ℤ (DoubleTorus k v n)) main
    rw [theta_comm (fun a b => (cEF b a).symm), map_mul, map_mul, map_add, map_add, map_mul, map_mul,
      hx, hκ.1, hκ'.1, (ofPowerSeries_families i).2, ← quasiRMatrix_eq_theta hq] at h
    exact h.symm
  · intro j hj
    have := congrArg (leftMap v n) (BorelDouble.mk_eq_of_rel (.E_F_ne (k := k) (q := v ^ 2) j i hj))
    rw [map_mul, map_mul, map_mul, map_mul] at this
    exact this.symm
  · have := congrArg (leftMap v n) (BorelDouble.mk_eq_of_rel (.E_F (k := k) (q := v ^ 2) i))
    simp only [map_mul, map_sub, map_smul] at this
    refine (neg_sub _ _).symm.trans ((congrArg Neg.neg this).trans ?_)
    rw [← smul_neg, neg_sub]
    rfl
  · intro j
    have := congrArg (leftMap v n) (BorelDouble.mk_eq_of_rel (.K'_E (k := k) (q := v ^ 2) i j))
    simp only [map_mul, map_smul] at this
    exact this
  · intro j
    have := congrArg (leftMap v n) (BorelDouble.mk_eq_of_rel (.K_E (k := k) (q := v ^ 2) i j))
    simp only [map_mul, map_smul] at this
    exact this

/-- The combinations of the monomials of `D_n` of one weight: those `X` with
`K i X = q ^ (∑ a i l w l) X K i`. -/
abbrev weightPart (v : kˣ) (n : ℕ) (w : Fin n → ℤ) : Submodule k (DiscTorus k v n) :=
  Submodule.span k (QuantumTorus.e v _ '' {a | pathWeight n a = w})

/-- Conjugation by the Cartan factor multiplies an element of weight `w` in the first factor by the
`K' j ^ w j` in the second, and one in the second factor by the `K i ^ (-w i)` in the first. -/
theorem adCartan_of_mem_weightPart {w : Fin n → ℤ} {y : DiscTorus k v n}
    (hy : y ∈ weightPart v n w) :
    adCartan v (firstFactor v y) =
        firstFactor v y * secondFactor v (QuantumTorus.e v _ (∑ j, w j • exponentK' j)) ∧
      adCartan v (secondFactor v y) =
        firstFactor v (QuantumTorus.e v _ (-∑ i, w i • exponentK i)) * secondFactor v y := by
  have h : ∀ a, adCartan v (QuantumTorus.e v (quiverForm (doubleMatrix n)) a) =
      QuantumTorus.e v _ (cartanShift a) := fun a => by
    rw [adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis]
  have hm : ∀ a b : DiscVertex n → ℤ, firstFactor (k := k) v (QuantumTorus.e v _ a) *
      secondFactor v (QuantumTorus.e v _ b) = QuantumTorus.e v _ (Sum.elim a b) := fun a b => by
    rw [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e, QuantumTorus.e_mul_e,
      show firstExponent n a = Sum.elim a (0 : DiscVertex n → ℤ) from rfl,
      show secondExponent n b = Sum.elim (0 : DiscVertex n → ℤ) b from rfl, form_doubleMatrix,
      ← Sum.elim_add_add]
    simp
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [hm, hm]
    constructor
    · rw [firstFactor, QuantumTorus.map_e, h, cartanShift_eq]
      congr 1
      show Sum.elim (a - ∑ i, pathWeight n 0 i • exponentK i) (0 + _) = _
      rw [map_zero]
      simp [← ha.symm, firstExponent]
    · rw [secondFactor, QuantumTorus.map_e, h, cartanShift_eq]
      congr 1
      show Sum.elim (0 - _) (a + ∑ j, pathWeight n 0 j • exponentK' j) = _
      rw [map_zero]
      simp [← ha.symm, secondExponent]
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [map_add, hy.1, hy.2, hz.1, hz.2, add_mul, mul_add, and_self]
  | smul c y _ hy =>
    simp only [map_smul, hy.1, hy.2, smul_mul_assoc, mul_smul_comm, and_self]

/-- The images of `E i`, `F i`, `K i`, `K' i` have the weights `α_i`, `-α_i`, `0` and `0`. -/
theorem signedHom_mem_weightPart (v : kˣ) (i : Fin n) :
    signedHom v (BorelDouble.E k (v ^ 2) n i) ∈ weightPart v n (Pi.single i 1) ∧
      signedHom v (BorelDouble.F k (v ^ 2) n i) ∈ weightPart v n (-Pi.single i 1) ∧
      signedHom v (BorelDouble.K k (v ^ 2) n i) ∈ weightPart v n 0 ∧
      signedHom v (BorelDouble.K' k (v ^ 2) n i) ∈ weightPart v n 0 := by
  obtain ⟨hE, hF, hK, hK'⟩ := signedHom_values (k := k) v i
  have hp : ∀ (s : Bool) (i : Fin n),
      pathImage v s i ∈ weightPart (k := k) v n (pieceWeight s i 1) := fun s i =>
    Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨_, by
      rw [Finset.mem_Icc] at hj
      show pathWeight n (pathExponent s i j) = _
      rw [pathWeight_pathExponent s i (by omega), pieceWeight, pieceWeight,
        if_pos (by omega : 0 < j ∧ j ≤ 2 * (i : ℕ) + 2),
        if_pos (by omega : 0 < 1 ∧ 1 ≤ 2 * (i : ℕ) + 2)], rfl⟩
  have h1 := hp false i
  have h2 := hp true i.rev
  rw [pieceWeight, if_pos (by omega)] at h1 h2
  rw [if_pos rfl, Fin.rev_rev] at h2
  rw [hE, hF, hK, hK', imageK, imageK']
  exact ⟨Submodule.smul_mem _ _ h1, Submodule.smul_mem _ _ h2,
    Submodule.subset_span ⟨_, pathWeight_exponentK i, rfl⟩,
    Submodule.subset_span ⟨_, pathWeight_exponentK' i, rfl⟩⟩

/-- The image of a coproduct in `D_n ⊗ D_n`. -/
noncomputable abbrev comulImage (v : kˣ) (x : BorelDouble k (v ^ 2) n) : DoubleTorus k v n :=
  tensorEmbedding v (signedHom v) (BorelDouble.comul k (v ^ 2) n x)

/-- The image of a tensor. -/
theorem tensorEmbedding_tmul (x y : BorelDouble k (v ^ 2) n) :
    tensorEmbedding v (signedHom v) (x ⊗ₜ y) =
      firstFactor v (signedHom v x) * secondFactor v (signedHom v y) :=
  Algebra.TensorProduct.lift_tmul _ _ _ x y

/-- The flip exchanges the two factors. -/
theorem flip_factors (y : DiscTorus k v n) :
    ClusterRealisation.flip v (firstFactor v y) = secondFactor v y ∧ ClusterRealisation.flip v (secondFactor v y) = firstFactor v y := by
  have h1 : (ClusterRealisation.flip v).comp (firstFactor v) = secondFactor (n := n) v :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, ClusterRealisation.flip, firstFactor, secondFactor, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
  have h2 : (ClusterRealisation.flip v).comp (secondFactor v) = firstFactor (n := n) v :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, ClusterRealisation.flip, firstFactor, secondFactor, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
  exact ⟨AlgHom.congr_fun h1 y, AlgHom.congr_fun h2 y⟩

/-- The images of the coproducts of the generators. -/
theorem comulImage_values (v : kˣ) (i : Fin n) :
    comulImage v (BorelDouble.E k (v ^ 2) n i) =
        firstFactor v (signedHom v (BorelDouble.E k (v ^ 2) n i)) +
          firstFactor v (signedHom v (BorelDouble.K k (v ^ 2) n i)) *
            secondFactor v (signedHom v (BorelDouble.E k (v ^ 2) n i)) ∧
      comulImage v (BorelDouble.F k (v ^ 2) n i) =
        firstFactor v (signedHom v (BorelDouble.F k (v ^ 2) n i)) *
            secondFactor v (signedHom v (BorelDouble.K' k (v ^ 2) n i)) +
          secondFactor v (signedHom v (BorelDouble.F k (v ^ 2) n i)) ∧
      comulImage v (BorelDouble.K k (v ^ 2) n i) =
        firstFactor v (signedHom v (BorelDouble.K k (v ^ 2) n i)) *
          secondFactor v (signedHom v (BorelDouble.K k (v ^ 2) n i)) ∧
      comulImage v (BorelDouble.K' k (v ^ 2) n i) =
        firstFactor v (signedHom v (BorelDouble.K' k (v ^ 2) n i)) *
          secondFactor v (signedHom v (BorelDouble.K' k (v ^ 2) n i)) := by
  have hc : ∀ x, BorelDouble.comul k (v ^ 2) n
      (BorelDouble.mk k (v ^ 2) n (FreeAlgebra.ι k x)) = BorelDouble.comulGen k (v ^ 2) n x :=
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)
  refine ⟨(congrArg (tensorEmbedding v (signedHom v)) (hc (.E i))).trans ?_,
    (congrArg (tensorEmbedding v (signedHom v)) (hc (.F i))).trans ?_,
    (congrArg (tensorEmbedding v (signedHom v)) (hc (.K i))).trans ?_,
    (congrArg (tensorEmbedding v (signedHom v)) (hc (.K' i))).trans ?_⟩ <;>
  simp only [BorelDouble.comulGen, map_add, tensorEmbedding_tmul, map_one, mul_one, one_mul]

/-- Conjugation by the Cartan factor carries the image of `Δ (E i)` to
`E i ⊗ K' i + 1 ⊗ E i` and that of `Δ (F i)` to `F i ⊗ 1 + K i ⊗ F i`. -/
theorem adCartan_comulImage (v : kˣ) (i : Fin n) :
    adCartan v (comulImage v (BorelDouble.E k (v ^ 2) n i)) =
        firstFactor v (signedHom v (BorelDouble.E k (v ^ 2) n i)) *
            secondFactor v (signedHom v (BorelDouble.K' k (v ^ 2) n i)) +
          secondFactor v (signedHom v (BorelDouble.E k (v ^ 2) n i)) ∧
      adCartan v (comulImage v (BorelDouble.F k (v ^ 2) n i)) =
        firstFactor v (signedHom v (BorelDouble.F k (v ^ 2) n i)) +
          firstFactor v (signedHom v (BorelDouble.K k (v ^ 2) n i)) *
            secondFactor v (signedHom v (BorelDouble.F k (v ^ 2) n i)) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_eq_adCartan (n := n) v
  have hm : ∀ x y : DoubleTorus k v n, adCartan v (x * y) = adCartan v x * adCartan v y :=
    fun x y => by simp only [← hσ, map_mul]
  obtain ⟨wE, wF, wK, wK'⟩ := signedHom_mem_weightPart (k := k) v i
  have h0 : ∀ {y : DiscTorus k v n}, y ∈ weightPart v n 0 →
      adCartan v (firstFactor v y) = firstFactor v y ∧
        adCartan v (secondFactor v y) = secondFactor v y := fun {y} hy => by
    simpa [QuantumTorus.e_zero] using adCartan_of_mem_weightPart hy
  have hE := adCartan_of_mem_weightPart wE
  have hF := adCartan_of_mem_weightPart wF
  have s1 : ∀ κ : Fin n → DiscVertex n → ℤ,
      ∑ j, (Pi.single i 1 : Fin n → ℤ) j • κ j = κ i := fun κ => by
    simp [Pi.single_apply]
  have s2 : ∀ κ : Fin n → DiscVertex n → ℤ,
      ∑ j, (-Pi.single i 1 : Fin n → ℤ) j • κ j = -κ i := fun κ => by
    simp [Pi.single_apply]
  rw [s1, s1] at hE
  rw [s2, s2, neg_neg] at hF
  have hK : signedHom v (BorelDouble.K k (v ^ 2) n i) = QuantumTorus.e v _ (exponentK i) :=
    (signedHom_values v i).2.2.1
  have hK' : signedHom v (BorelDouble.K' k (v ^ 2) n i) = QuantumTorus.e v _ (exponentK' i) :=
    (signedHom_values v i).2.2.2
  have hinv : ∀ a : DiscVertex n → ℤ,
      QuantumTorus.e v (quiverForm (discMatrix n)) a * QuantumTorus.e v _ (-a) = 1 ∧
        QuantumTorus.e v (quiverForm (discMatrix n)) (-a) * QuantumTorus.e v _ a = 1 := fun a => by
    have h : quiverForm (discMatrix n) a a = 0 := by
      have := form_discMatrix_swap a a
      omega
    constructor <;>
    simp [QuantumTorus.e_mul_e, h, QuantumTorus.e_zero]
  rw [(comulImage_values v i).1, (comulImage_values v i).2.1]
  constructor
  · rw [map_add, hm, hE.1, hE.2, (h0 wK).1, hK, hK', ← mul_assoc, ← map_mul, (hinv _).1, map_one,
      one_mul]
  · rw [map_add, hm, hF.1, hF.2, (h0 wK').2, hK, hK', mul_assoc, ← map_mul, (hinv _).2, map_one,
      mul_one]

/-- `R̄ Ad_𝒦(Δ (E i)) = Δᵒᵖ(E i) R̄` in the completion of `D_n ⊗ D_n`. -/
theorem quasiRMatrix_mul_comul_E (hq : IsGeneric ((v : k) ^ 2)) (i : Fin n) :
    quasiRMatrix v * toCompletion v (adCartan v (comulImage v (BorelDouble.E k (v ^ 2) n i))) =
      toCompletion v (ClusterRealisation.flip v (comulImage v (BorelDouble.E k (v ^ 2) n i))) *
        quasiRMatrix v := by
  have h := quasiRMatrix_mul_right hq i
  simp only [AlgHom.comp_apply] at h
  rw [(adCartan_comulImage v i).1, (comulImage_values v i).1, map_add, map_mul, map_add, map_add,
    map_mul, map_mul, (flip_factors _).1, (flip_factors _).1, (flip_factors _).2, add_comm, h,
    ← map_mul, (commute_firstFactor_secondFactor v _ _).eq, map_mul]

/-- `R̄ Ad_𝒦(Δ (F i)) = Δᵒᵖ(F i) R̄` in the completion of `D_n ⊗ D_n`. -/
theorem quasiRMatrix_mul_comul_F (hq : IsGeneric ((v : k) ^ 2)) (i : Fin n) :
    quasiRMatrix v * toCompletion v (adCartan v (comulImage v (BorelDouble.F k (v ^ 2) n i))) =
      toCompletion v (ClusterRealisation.flip v (comulImage v (BorelDouble.F k (v ^ 2) n i))) *
        quasiRMatrix v := by
  have h := quasiRMatrix_mul_left hq i
  simp only [AlgHom.comp_apply] at h
  rw [(adCartan_comulImage v i).2, (comulImage_values v i).2.1, map_add, map_mul, map_add, map_add,
    map_mul, map_mul, (flip_factors _).1, (flip_factors _).2, (flip_factors _).2, ← map_mul,
    (commute_firstFactor_secondFactor v _ _).eq, map_mul, h, add_comm]

end FurtherTheory.ClusterRealisation

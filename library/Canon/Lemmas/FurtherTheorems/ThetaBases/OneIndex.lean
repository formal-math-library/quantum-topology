import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.TropicalARun
import Canon.Cluster.UpperAlgebras
import Canon.Cluster.XMutationRun
import Canon.Lemmas.Checks.Cluster.RegularFunctions
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OneExchangeable
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ThetaAction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Mathlib.Tactic.FieldSimp

/-!
# Cluster data with one exchangeable index

With one exchangeable index there are two seeds, and every run of mutations ends in one of them.
This is shown for the variables, for the coordinates of the Poisson variety and for the tropical
points of both.  The initial wall alone is a cluster diagram, for any multipliers, and a theta
function of negative height has the terms of one wall crossing.

## Main statements

* `FurtherTheorems.ThetaBases.eq_or_eq_exchange`;
* `FurtherTheorems.ThetaBases.eq_or_eq_xMutationValue`;
* `FurtherTheorems.ThetaBases.exists_isClusterDiagram_of_singleton`;
* `FurtherTheorems.ThetaBases.multiplierTheta_of_singleton`.
-/

noncomputable section

namespace FurtherTheorems.ThetaBases

open Checks.RegularFunctions Cluster GarsideBaxter.DonaldsonThomas GarsideBaxter.OneExchangeable

/-- The exchange matrix of type `B₂`. -/
def typeBTwo : Matrix (Fin 2) (Fin 2) ℤ := !![0, -2; 1, 0]

variable {J : Type*} [DecidableEq J] [Fintype J] {F : Type*} [Field F]

/-- The exchange of the variable `k`. -/
def exchange (ε : Matrix J J ℤ) (k : J) (x : J → F) : J → F :=
  Function.update x k ((∏ j, x j ^ (ε k j).toNat + ∏ j, x j ^ (-ε k j).toNat) / x k)

/-- On the part of `A_prin` with the coefficients `1` a mutation exchanges one variable. -/
theorem principalARun_cons (ε : Matrix J J ℤ) (k : J) (ks : List J) (x : J → F) :
    principalARun ε (k :: ks) (Sum.elim x 1) =
      principalARun (matrixMutation id ε k) ks (Sum.elim (exchange ε k x) 1) := by
  rw [principalARun]
  congr 1
  funext i
  rcases i with i | i
  · simp only [principalAMutation, Sum.elim_inl, exchange]
    congr 1
    simp [div_eq_inv_mul]
  · simp [principalAMutation]

omit [Fintype J] in
/-- Every family of integers is that of the coordinates of a tropical point after a run. -/
theorem exists_tropicalXRun_eq (η : Matrix J J ℤ) (ks : List J) (a : J → ℤ) :
    ∃ q, tropicalXRun η ks q = a := by
  refine ⟨tropicalXRun (ks.foldl (matrixMutation id) η) ks.reverse a, ?_⟩
  have h := tropicalXRun_reverse (ks.foldl (matrixMutation id) η) ks.reverse a
  rwa [List.reverse_reverse, foldl_matrixMutation_reverse] at h

/-- Exchanging twice gives the variables back. -/
theorem exchange_exchange {ε : Matrix J J ℤ} {k : J} (hkk : ε k k = 0) {x : J → F}
    (h : ∏ j, x j ^ (ε k j).toNat + ∏ j, x j ^ (-ε k j).toNat ≠ 0) :
    exchange (matrixMutation id ε k) k (exchange ε k x) = x := by
  have hrow : ∀ j, matrixMutation id ε k k j = -ε k j := fun j => by simp [matrixMutation]
  have key : ∀ e : J → ℤ, e k = 0 →
      ∏ j, exchange ε k x j ^ (e j).toNat = ∏ j, x j ^ (e j).toNat := fun e he =>
    Finset.prod_congr rfl fun j _ => by
      by_cases hj : j = k
      · simp [hj, he]
      · rw [exchange, Function.update_of_ne hj]
  funext i
  by_cases hi : i = k
  · subst hi
    rw [exchange, Function.update_self]
    simp only [hrow, neg_neg]
    rw [key _ hkk, key _ (by simp [hkk]), add_comm, exchange, Function.update_self,
      div_div_cancel₀ h]
  · rw [exchange, Function.update_of_ne hi, exchange, Function.update_of_ne hi]

/-- With one exchangeable index the mutations of the variables, and of the tropical points of the
dual variety, go to and fro. -/
theorem eq_or_eq_exchange {ε : Matrix J J ℤ} {ex : Finset J} {k : J} (hex : ∀ j ∈ ex, j = k)
    (hkk : ε k k = 0) {x : J → F}
    (h : ∏ j, x j ^ (ε k j).toNat + ∏ j, x j ^ (-ε k j).toNat ≠ 0) (η : Matrix J J ℤ) (q : J → ℤ)
    (ks : List ex) :
    (∀ i, principalARun ε (ks.map Subtype.val) (Sum.elim x 1) (.inl i) = x i) ∧
        tropicalXRun η (ks.map Subtype.val) q = q ∨
      (∀ i, principalARun ε (ks.map Subtype.val) (Sum.elim x 1) (.inl i) = exchange ε k x i) ∧
        tropicalXRun η (ks.map Subtype.val) q = tropicalXMutation η k q := by
  suffices H : ∀ (ks : List J), (∀ j ∈ ks, j = k) →
      ((fun i => principalARun ε ks (Sum.elim x 1) (.inl i), tropicalXRun η ks q) = (x, q) ∨
        (fun i => principalARun ε ks (Sum.elim x 1) (.inl i), tropicalXRun η ks q) =
          (exchange ε k x, tropicalXMutation η k q)) ∧
      ((fun i => principalARun (matrixMutation id ε k) ks (Sum.elim (exchange ε k x) 1) (.inl i),
          tropicalXRun (matrixMutation id η k) ks (tropicalXMutation η k q)) = (x, q) ∨
        (fun i => principalARun (matrixMutation id ε k) ks (Sum.elim (exchange ε k x) 1) (.inl i),
          tropicalXRun (matrixMutation id η k) ks (tropicalXMutation η k q)) =
            (exchange ε k x, tropicalXMutation η k q)) from
    by simpa only [Prod.mk.injEq, funext_iff (f := fun i => principalARun _ _ _ _)] using
      (H (ks.map Subtype.val) fun j hj => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
        exact hex i i.2).1
  intro ks
  induction ks with
  | nil => exact fun _ => ⟨.inl rfl, .inr rfl⟩
  | cons j ks ih =>
    intro hks
    obtain rfl := hks j List.mem_cons_self
    have ih' := ih fun i hi => hks i (List.mem_cons_of_mem _ hi)
    simp only [principalARun_cons, tropicalXRun, exchange_exchange hkk h,
      matrixMutation_matrixMutation, tropicalXMutation_mutation]
    exact ⟨ih'.2, ih'.1⟩

/-- With one exchangeable index the mutations of the coordinates of the Poisson variety, and of the
tropical points of its dual, go to and fro. -/
theorem eq_or_eq_xMutationValue {J : Type} [Fintype J] [DecidableEq J] {ex : Finset J} {k : J}
    (hex : ∀ j ∈ ex, j = k) (ε : Matrix J J ℤ) {x : J → F} (hk : x k ≠ 0) (hk' : 1 + x k ≠ 0)
    {η : Matrix J J ℤ} (hη : ∀ i, η i i = 0) (n : J → ℤ) (ks : List ex) :
    xMutationRun ε (ks.map Subtype.val) x = x ∧ tropicalARun η (ks.map Subtype.val) n = n ∨
      xMutationRun ε (ks.map Subtype.val) x = xMutationValue ε k x ∧
        tropicalARun η (ks.map Subtype.val) n = tropicalAMutation η k n := by
  suffices H : ∀ (ks : List J), (∀ j ∈ ks, j = k) →
      ((xMutationRun ε ks x, tropicalARun η ks n) = (x, n) ∨
        (xMutationRun ε ks x, tropicalARun η ks n) =
          (xMutationValue ε k x, tropicalAMutation η k n)) ∧
      ((xMutationRun (matrixMutation id ε k) ks (xMutationValue ε k x),
          tropicalARun (matrixMutation id η k) ks (tropicalAMutation η k n)) = (x, n) ∨
        (xMutationRun (matrixMutation id ε k) ks (xMutationValue ε k x),
          tropicalARun (matrixMutation id η k) ks (tropicalAMutation η k n)) =
            (xMutationValue ε k x, tropicalAMutation η k n)) from
    by simpa only [Prod.mk.injEq] using (H (ks.map Subtype.val) fun j hj => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
      exact hex i i.2).1
  intro ks
  induction ks with
  | nil => exact fun _ => ⟨.inl rfl, .inr rfl⟩
  | cons j ks ih =>
    intro hks
    obtain rfl := hks j List.mem_cons_self
    have ih' := ih fun i hi => hks i (List.mem_cons_of_mem _ hi)
    simp only [xMutationRun, tropicalARun, xMutationValue_xMutationValue ε _ hk hk',
      tropicalAMutation_mutation hη, matrixMutation_matrixMutation]
    exact ⟨ih'.2, ih'.1⟩

section Diagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {e : ex}
  {d : ι → ℕ+}

omit [DecidableEq ι] in
/-- A diagram whose only wall is a whole hyperplane has no singular point. -/
theorem singularLocus_eq_empty {𝔇 : ScatteringDiagram B ℚ} {W : Wall B ℚ} (hW : 𝔇.walls = {W})
    (hs : W.support = wallHyperplane W.normal) : 𝔇.singularLocus = ∅ := by
  have hdim := W.support_dim
  have hfr : intrinsicFrontier ℝ W.support = ∅ := by
    rw [hs, show wallHyperplane W.normal = {x : ι → ℝ |
        (Int.cast ∘ wallNormal W.normal : ι → ℝ) ⬝ᵥ x = 0 ∧
          ∀ a ∈ (∅ : Finset (ι → ℝ)), 0 ≤ a ⬝ᵥ x} by
        ext x
        simp [wallHyperplane, intPairing],
      intrinsicFrontier_polyhedralCone _ ∅ (p := 0) (by simp) (by simp)]
    simp
  ext x
  simp only [ScatteringDiagram.singularLocus, hW, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, exists_eq_left, hfr, Set.mem_empty_iff_false, false_or,
    Set.inter_self, iff_false]
  rintro ⟨-, h⟩
  rw [Set.inter_self] at h
  omega

/-- **The initial wall alone is a cluster diagram** of fixed data with one exchangeable index, for
any multipliers. -/
theorem exists_singleWall (he : ∀ j : ex, j = e) (hd : HasMultipliers B d)
    (h0 : B e e = 0) (hinj : Function.Injective B.mulVec) :
    ∃ (𝔇 : ScatteringDiagram B ℚ) (W : Wall B ℚ), 𝔇.walls = {W} ∧
      W.support = wallHyperplane W.normal ∧ W.normal = Finsupp.single e 1 ∧
      W.series = 1 + PowerSeries.X ∧ 𝔇.IsClusterDiagram d := by
  obtain ⟨𝔇, W, hw, hs, hn, hf, -⟩ := exists_isClusterDiagram he h0 hinj
  refine ⟨𝔇, W, hw, by rw [hs, hn], hn, hf, hd, ?_, fun j => ⟨W, by rw [hw]; rfl, by
    rw [he j]; exact ⟨hn, hs, hf⟩⟩, ?_⟩
  · refine ScatteringDiagram.isConsistent_of_isQuantumConsistent_rescale hd ?_
    refine ScatteringDiagram.isQuantumConsistent_of_walls_eq_singleton _ 1 (W := W.rescale d) ?_ ?_
    · change Wall.rescale d '' 𝔇.walls = _
      rw [hw, Set.image_singleton]
    · rw [Wall.rescale_support, Wall.rescale_normal, hn, hs]
  · intro W' hW' h
    obtain rfl : W' = W := by rwa [hw] at hW'
    exact absurd ⟨hn, hs, hf⟩ (h e)

/-- There is a cluster diagram of fixed data with one exchangeable index and any multipliers. -/
theorem exists_isClusterDiagram_of_singleton (he : ∀ j : ex, j = e) (hd : HasMultipliers B d)
    (h0 : B e e = 0) (hinj : Function.Injective B.mulVec) :
    ∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram d :=
  let ⟨𝔇, _, _, _, _, _, h⟩ := exists_singleWall he hd h0 hinj
  ⟨𝔇, h⟩

/-- **The theta functions of fixed data with one exchangeable index** and any multipliers, on the
positive side: the wall crossing of an exponent of negative height. -/
theorem multiplierTheta_of_singleton {𝔇 : ScatteringDiagram B ℚ} (h : 𝔇.IsClusterDiagram d)
    (he : ∀ j : ex, j = e) (hinj : Function.Injective B.mulVec) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQe : 0 < Q e) {m : ι → ℤ} (hm : IsMultiplierExponent d m)
    (hme : m e < 0) (a : ι → ℤ) :
    𝔇.multiplierTheta d Q m a =
      ∑ j ∈ Finset.range ((dualNormalPairing d (Finsupp.single e 1) m).natAbs + 1),
        if a = m + j • B.col e then
          ((dualNormalPairing d (Finsupp.single e 1) m).natAbs.choose j : ℚ) else 0 := by
  have h0 : B e e = 0 := by
    have := h.skew e e
    omega
  have hinj' : Function.Injective (wallExponent B) := fun μ μ' hμ =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (hinj hμ) j)
  have hw : ∀ ν : ex →₀ ℕ, wallExponent B ν = ν e • B.col e := fun ν => by
    funext i
    rw [wallExponent_apply he]
    simp [mul_comm]
  have hj : ∀ i j : ℕ, m + i • B.col e = m + j • B.col e ↔ i = j := fun i j => by
    refine ⟨fun hij => ?_, fun hij => by rw [hij]⟩
    have := hinj' (a₁ := Finsupp.single e i) (a₂ := Finsupp.single e j) (by
      rw [hw, hw]
      simpa using hij)
    simpa using congrArg (fun ν : ex →₀ ℕ => ν e) this
  obtain ⟨𝔇', W, hW, hs, hn, hf, h'⟩ := exists_singleWall he h.1 h0 hinj
  rw [h.multiplierTheta_eq h' hinj' hQ hm]
  set N := (dualNormalPairing d (Finsupp.single e 1) m).natAbs with hN
  by_cases ha : ∃ j : ℕ, a = m + j • B.col e
  · obtain ⟨j, rfl⟩ := ha
    have key := multiplierTheta_singleWall hW hf hs (singularLocus_eq_empty hW hs) h.1 hm
      (by rwa [hn, wallHeight_single]) (by rwa [hn, intPairing_wallNormal_single]) j
    rw [hw, hn, Finsupp.single_eq_same, one_smul] at key
    rw [key]
    simp only [hj, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hlt
    · rfl
    · exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun hj => ha ⟨j, hj⟩]
    by_contra hne
    obtain ⟨ν, hν⟩ := (h'.exists_nat_multiplierTheta h'.skew Q hm a).2 hne
    exact ha ⟨ν e, by rw [hν, hw]⟩

end Diagram

end FurtherTheorems.ThetaBases

end

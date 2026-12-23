/-
The classes that define Υ in the complex with one variable equal to one.
-/
import Canon.Lemmas.Grid.Concordance.WeightCycle
import Canon.Lemmas.Grid.UnitQuotient
import Canon.Lemmas.Grid.WeightClass

/-!
# The complex with one variable equal to one

The chains of one Maslov grading of the grid complex lose nothing when the variable `U_μ` is set
to one, and the weight of a monomial becomes the weight `(t / 2) j + (1 - t / 2) i` of the
monomial in `CFK^∞`.  So the homology of the complex with `U_μ = 1` is one-dimensional, and its
classes below a level are the level classes of the diagram and the classes of a weight level.

## Main results

* `Grid.Diagram.spannedBelowLevel_singleton_iff`: the homology is one-dimensional.
* `Grid.Diagram.hasLevelClass_iff_hasClassBelowLevel`,
  `Grid.Diagram.hasWeightClass_iff_hasClassBelowLevel`,
  `Grid.Diagram.hasWeightClass_iff_hasLevelClass`: the classes.
-/

open Finset MvPolynomial Homology

namespace Grid.Diagram

variable {n : ℕ}

/-- The chains of the grid complex with `U_μ` equal to one. -/
private noncomputable def toUnit (μ : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) : UnitChains n {μ} :=
  c.mapRange (setOne {μ}).toRingHom (map_zero _)

private theorem toUnit_add (μ : Fin n)
    (c c' : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    toUnit μ (c + c') = toUnit μ c + toUnit μ c' :=
  Finsupp.mapRange_add (map_add _) c c'

private theorem toUnit_sub (μ : Fin n)
    (c c' : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    toUnit μ (c - c') = toUnit μ c - toUnit μ c' :=
  Finsupp.mapRange_sub (map_sub _) c c'

private theorem toUnit_apply (μ : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (x : Equiv.Perm (Fin n)) :
    toUnit μ c x = setOne {μ} (c x) :=
  rfl

private theorem toUnit_X_pow_smul (μ : Fin n) (k : ℕ)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    toUnit μ ((MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) ^ k • c) = toUnit μ c := by
  rw [toUnit, mapRange_smul']
  simp [setOne, toUnit]

private theorem unitDiff_toUnit (G : Diagram n) (μ : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.unitDiff {μ} (toUnit μ c) = toUnit μ (G.differential (ZMod 2) (fun _ => 1) c) :=
  coeffsMap_mapRange (setOne {μ}).toRingHom _ c

/-- The exponents of the variables other than `U_μ`. -/
private theorem sum_restrict (μ : Fin n) {a : Fin n →₀ ℕ}
    {b : {i : Fin n // i ∉ ({μ} : Finset (Fin n))} →₀ ℕ} (h : ∀ i, b i = a i.1) :
    ∑ i, (b i : ℝ) = ∑ i, (a i : ℝ) - a μ := by
  rw [eq_sub_iff_add_eq, Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ μ)
    (fun i => (a i : ℝ))]
  congr 1
  rw [Finset.sum_subtype (p := fun i => i ∉ ({μ} : Finset (Fin n))) (univ \ {μ}) (by simp)
    fun i => (a i : ℝ)]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- A monomial with `U_μ` equal to one comes from a monomial. -/
private theorem exists_of_mem_support {μ : Fin n} {q : MvPolynomial (Fin n) (ZMod 2)}
    {b : {i : Fin n // i ∉ ({μ} : Finset (Fin n))} →₀ ℕ} (hb : b ∈ (setOne {μ} q).support) :
    ∃ a ∈ q.support, ∀ i, b i = a i.1 := by
  classical
  rw [← support_sum_monomial_coeff q, map_sum] at hb
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  refine ⟨a, ha, ?_⟩
  obtain ⟨b', hb', hb''⟩ := exists_setOne_monomial {μ} a
  rw [show monomial a (coeff a q) = coeff a q • monomial a 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, hb'] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset (support_smul hb))]
  exact hb''

/-- A monomial of a chain of one grading survives setting `U_μ` to one. -/
private theorem exists_mem_support (G : Diagram n) {μ : Fin n} {D : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) D) {x : Equiv.Perm (Fin n)} {a : Fin n →₀ ℕ}
    (ha : a ∈ (c x).support) :
    ∃ b ∈ (toUnit μ c x).support, ∀ i, b i = a i.1 := by
  classical
  obtain ⟨b, hb, hb'⟩ := exists_setOne_monomial {μ} a
  refine ⟨b, ?_, hb'⟩
  rw [mem_support_iff, toUnit_apply, ← support_sum_monomial_coeff (c x), map_sum, coeff_sum,
    Finset.sum_eq_single a]
  · rw [show monomial a (coeff a (c x)) = coeff a (c x) • monomial a 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, hb, coeff_smul, coeff_monomial,
      if_pos rfl, smul_eq_mul, mul_one]
    exact mem_support_iff.1 ha
  · intro a' ha' hne
    obtain ⟨b₁, hb₁, hb₁'⟩ := exists_setOne_monomial {μ} a'
    rw [show monomial a' (coeff a' (c x)) = coeff a' (c x) • monomial a' 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, hb₁, coeff_smul, coeff_monomial,
      if_neg, smul_zero]
    intro heq
    refine hne (Finsupp.ext fun i => ?_)
    have hi : ∀ i, i ≠ μ → a' i = a i := fun i hi => by
      rw [← hb₁' ⟨i, by simpa using hi⟩, ← hb' ⟨i, by simpa using hi⟩, heq]
    rcases eq_or_ne i μ with rfl | h
    · have h1 := G.mem_maslovPiece_iff.1 hc x a ha
      have h2 := G.mem_maslovPiece_iff.1 hc x a' ha'
      rw [Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ i)] at h1 h2
      rw [Finset.sum_congr rfl fun j hj => congrArg Nat.cast
        (hi j (by simpa using (Finset.mem_sdiff.1 hj).2))] at h2
      omega
    · exact hi i h
  · exact fun h => absurd ha h

/-- Setting `U_μ` to one is injective on the chains of one grading. -/
private theorem eq_zero_of_toUnit_eq_zero (G : Diagram n) {μ : Fin n} {D : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) D) (h : toUnit μ c = 0) : c = 0 := by
  refine Finsupp.ext fun x => ?_
  rw [Finsupp.zero_apply, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, -⟩ := G.exists_mem_support (μ := μ) hc ha
  simp [h] at hb

/-- The weight of a monomial of the grading `D` is the weight with `U_μ` equal to one. -/
private theorem weight_eq (G : Diagram n) {t : ℝ} {μ : Fin n} {D : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) D) {x : Equiv.Perm (Fin n)} {a : Fin n →₀ ℕ}
    (ha : a ∈ (c x).support) {b : {i : Fin n // i ∉ ({μ} : Finset (Fin n))} →₀ ℕ}
    (hb : ∀ i, b i = a i.1) :
    G.unitWeight t x b = t / 2 * ((G.totalAlexander x - ∑ i, (a i : ℤ) : ℤ) : ℝ) - (D : ℝ) / 2
      - (1 - t / 2) * a μ := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (G.mem_maslovPiece_iff.1 hc x a ha)
  rw [unitWeight, sum_restrict μ hb]
  push_cast at h ⊢
  linarith

/-- **The parts of a chain.**  A chain with `U_μ` equal to one whose states have the parity of `D`
is, for `D` low, the image of a sum of powers of `U_μ` times chains of gradings `D + 2 j` without
`U_μ`. -/
private theorem exists_parts (G : Diagram n) (μ : Fin n) (D : ℤ) (v : UnitChains n {μ})
    (hpar : ∀ x, v x ≠ 0 → 2 ∣ G.maslov x - D)
    (hlow : ∀ x, ∀ b ∈ (v x).support, D ≤ G.maslov x - 2 * ∑ i, (b i : ℤ)) :
    ∃ (N : ℕ) (y : ℕ → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      (∀ j : ℕ, y j ∈ G.maslovPiece (ZMod 2) (D + 2 * j)) ∧ (∀ j, N ≤ j → y j = 0) ∧
      (∀ j x, ∀ a ∈ (y j x).support, a μ = 0 ∧ ∃ b ∈ (v x).support, ∀ i, b i = a i.1) ∧
      toUnit μ (staircaseTotal (MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) N y) = v := by
  classical
  let ι : {i : Fin n // i ∉ ({μ} : Finset (Fin n))} → Fin n := Subtype.val
  let J : Equiv.Perm (Fin n) → ({i : Fin n // i ∉ ({μ} : Finset (Fin n))} →₀ ℕ) → ℕ := fun x b =>
    ((G.maslov x - 2 * ∑ i, (b i : ℤ) - D) / 2).toNat
  let y : ℕ → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) := fun j =>
    Finsupp.onFinset v.support
      (fun x => ∑ b ∈ (v x).support.filter (fun b => J x b = j), monomial (b.mapDomain ι) 1)
      fun x hx => Finsupp.mem_support_iff.2 fun h0 => hx (by simp [h0])
  have hval : ∀ (b : {i : Fin n // i ∉ ({μ} : Finset (Fin n))} →₀ ℕ) i,
      b.mapDomain ι i.1 = b i :=
    fun b i => Finsupp.mapDomain_apply Subtype.val_injective b i
  have hμ : ∀ b : {i : Fin n // i ∉ ({μ} : Finset (Fin n))} →₀ ℕ, b.mapDomain ι μ = 0 :=
    fun b => Finsupp.mapDomain_of_notMem_range _ _ (by simp [ι])
  have hsupp : ∀ j x, ∀ a ∈ (y j x).support, ∃ b ∈ (v x).support, J x b = j ∧
      a = b.mapDomain ι := by
    intro j x a ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 (support_sum ha)
    obtain ⟨hb, hJ⟩ := Finset.mem_filter.1 hb
    exact ⟨b, hb, hJ, Finset.mem_singleton.1 (support_monomial_subset hab)⟩
  refine ⟨(v.support.sup fun x => (v x).support.sup (J x)) + 1, y, fun j => ?_, fun j hj => ?_,
    fun j x a ha => ?_, ?_⟩
  · refine G.mem_maslovPiece_iff.2 fun x a ha => ?_
    obtain ⟨b, hb, hJ, rfl⟩ := hsupp j x a ha
    have hsum : ∑ i, ((b.mapDomain ι i : ℕ) : ℤ) = ∑ i, (b i : ℤ) := by
      have h := Finsupp.sum_mapDomain_index (f := ι) (s := b) (h := fun _ k => (k : ℤ))
        (fun _ => Nat.cast_zero) fun _ => Nat.cast_add
      simpa [Finsupp.sum_fintype] using h
    have h1 := hlow x b hb
    have h2 := hpar x fun h0 => by simp [h0] at hb
    simp only [J] at hJ
    rw [hsum]
    omega
  · refine Finsupp.ext fun x => ?_
    show ∑ b ∈ _, _ = (0 : MvPolynomial (Fin n) (ZMod 2))
    refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨hb, hJ⟩ := Finset.mem_filter.1 hb
    have hx : x ∈ v.support := Finsupp.mem_support_iff.2 fun h0 => by simp [h0] at hb
    have := (Finset.le_sup (f := J x) hb).trans
      (Finset.le_sup (f := fun x => (v x).support.sup (J x)) hx)
    omega
  · obtain ⟨b, hb, -, rfl⟩ := hsupp j x a ha
    exact ⟨hμ b, b, hb, fun i => (hval b i).symm⟩
  · refine Finsupp.ext fun x => ?_
    rw [toUnit_apply, staircaseTotal, Finsupp.finsetSum_apply, map_sum]
    simp only [Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow]
    have hone : setOne ({μ} : Finset (Fin n)) (MvPolynomial.X μ) = 1 := by simp [setOne]
    simp only [hone, one_pow, one_mul]
    have himg : ∀ b, setOne ({μ} : Finset (Fin n)) (monomial (b.mapDomain ι) 1) = monomial b 1 :=
      fun b => by
        obtain ⟨b', hb', hb''⟩ := exists_setOne_monomial {μ} (b.mapDomain ι)
        rw [hb', show b' = b from Finsupp.ext fun i => by rw [hb'', hval]]
    simp only [y, Finsupp.onFinset_apply, map_sum, himg]
    rw [Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      fun b => monomial b (1 : ZMod 2)]
    · conv_rhs => rw [← support_sum_monomial_coeff (v x)]
      exact Finset.sum_congr rfl fun b hb => by
        rw [(zmod_two_eq_zero_or_one _).resolve_left (mem_support_iff.1 hb)]
    · exact (Finset.le_sup (f := J x) hb).trans
        (Finset.le_sup (f := fun x => (v x).support.sup (J x))
          (Finsupp.mem_support_iff.2 fun h0 => by simp [h0] at hb))

/-- Some even grading is below a chain with `U_μ` equal to one. -/
private theorem exists_low (G : Diagram n) {μ : Fin n} (v : UnitChains n {μ}) :
    ∃ p : ℕ, ∀ x, ∀ b ∈ (v x).support, ∀ q : ℕ, p ≤ q →
      -2 * (q : ℤ) + 1 ≤ G.maslov x - 2 * ∑ i, (b i : ℤ) := by
  refine ⟨∑ x, ∑ b ∈ (v x).support, ((G.maslov x).natAbs + 1 + ∑ i, b i),
    fun x b hb q hq => ?_⟩
  have h1 := (Finset.single_le_sum (f := fun b => (G.maslov x).natAbs + 1 + ∑ i, b i)
    (fun b _ => Nat.zero_le _) hb).trans (Finset.single_le_sum
      (f := fun x => ∑ b ∈ (v x).support, ((G.maslov x).natAbs + 1 + ∑ i, b i))
      (fun x _ => Nat.zero_le _) (Finset.mem_univ x))
  have h2 : (∑ i, (b i : ℤ)) = ((∑ i, b i : ℕ) : ℤ) := by push_cast; rfl
  omega

/-- A lift of one grading. -/
private theorem exists_lift (G : Diagram n) (μ : Fin n) (D : ℤ) (v : UnitChains n {μ})
    (hpar : ∀ x, v x ≠ 0 → 2 ∣ G.maslov x - D)
    (hlow : ∀ x, ∀ b ∈ (v x).support, D ≤ G.maslov x - 2 * ∑ i, (b i : ℤ)) :
    ∃ c ∈ G.maslovPiece (ZMod 2) D, toUnit μ c = v := by
  obtain ⟨N, y, hy, -, -, h⟩ := G.exists_parts μ D v hpar hlow
  refine ⟨_, Submodule.sum_mem _ fun j _ => ?_, h⟩
  convert (X_pow_smul_mem μ j (G.mem_totalLevel_sum_abs (y j)) (hy j)).2 using 2
  ring

/-- The states of the image of a chain of one grading have its parity. -/
private theorem parity_toUnit (G : Diagram n) {μ : Fin n} {D : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) D) (x : Equiv.Perm (Fin n)) (hx : toUnit μ c x ≠ 0) :
    2 ∣ G.maslov x - D := by
  obtain ⟨b, hb⟩ := support_nonempty.2 hx
  obtain ⟨a, ha, -⟩ := exists_of_mem_support hb
  exact ⟨∑ i, (a i : ℤ), by linarith [G.mem_maslovPiece_iff.1 hc x a ha]⟩

/-- The differential reverses the parity. -/
private theorem parity_unitDiff (G : Diagram n) {μ : Fin n} {D : ℤ} {v : UnitChains n {μ}}
    (hv : ∀ x, v x ≠ 0 → 2 ∣ G.maslov x - D) (x : Equiv.Perm (Fin n))
    (hx : G.unitDiff {μ} v x ≠ 0) : 2 ∣ G.maslov x - (D + 1) := by
  obtain ⟨p, hp⟩ := G.exists_low v
  have hD : ∀ y, ∀ b ∈ (v y).support,
      D - 2 * ((p + D.natAbs : ℕ) : ℤ) ≤ G.maslov y - 2 * ∑ i, (b i : ℤ) := fun y b hb => by
    have := hp y b hb p le_rfl
    omega
  obtain ⟨c, hc, rfl⟩ := G.exists_lift μ _ v (fun y hy => by
    obtain ⟨k, hk⟩ := hv y hy
    exact ⟨k + ((p + D.natAbs : ℕ) : ℤ), by omega⟩) hD
  rw [unitDiff_toUnit] at hx
  obtain ⟨k, hk⟩ := G.parity_toUnit (G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hc) x hx
  exact ⟨k - ((p + D.natAbs : ℕ) : ℤ) - 1, by omega⟩

/-- The part of the states of a parity. -/
private noncomputable def parityPart (G : Diagram n) {μ : Fin n} (D : ℤ) (v : UnitChains n {μ}) :
    UnitChains n {μ} :=
  v.filter fun x => 2 ∣ G.maslov x - D

/-- The parts have their parities. -/
private theorem parity_parityPart (G : Diagram n) {μ : Fin n} (D : ℤ) (v : UnitChains n {μ})
    (x : Equiv.Perm (Fin n)) (hx : G.parityPart D v x ≠ 0) : 2 ∣ G.maslov x - D := by
  by_contra h
  exact hx (by rw [parityPart, Finsupp.filter_apply_neg (fun x => 2 ∣ G.maslov x - D) v h])

/-- A chain is the sum of its parts. -/
private theorem parityPart_add (G : Diagram n) {μ : Fin n} (D : ℤ) (v : UnitChains n {μ}) :
    G.parityPart D v + G.parityPart (D + 1) v = v := by
  refine Finsupp.ext fun x => ?_
  by_cases h : 2 ∣ G.maslov x - D
  · simp [parityPart, h, show ¬ 2 ∣ G.maslov x - (D + 1) by omega]
  · simp [parityPart, h, show 2 ∣ G.maslov x - (D + 1) by omega]

/-- The boundary of a part is a part of the boundary. -/
private theorem unitDiff_parityPart (G : Diagram n) {μ : Fin n} (D : ℤ) (v : UnitChains n {μ}) :
    G.unitDiff {μ} (G.parityPart (D + 1) v) = G.parityPart D (G.unitDiff {μ} v) := by
  refine Finsupp.ext fun x => ?_
  have h1 := G.parity_unitDiff (G.parity_parityPart D v) x
  have h2 := G.parity_unitDiff (G.parity_parityPart (D + 1) v) x
  conv_rhs => rw [← G.parityPart_add D v, map_add]
  by_cases h : 2 ∣ G.maslov x - D
  · conv_rhs => rw [parityPart, Finsupp.filter_apply, if_pos h, Finsupp.add_apply,
      show G.unitDiff {μ} (G.parityPart D v) x = 0 from by_contra fun hne => by
        have := h1 hne
        omega, zero_add]
  · rw [parityPart, parityPart, Finsupp.filter_apply, if_neg h]
    by_contra hne
    have := h2 hne
    omega

variable {m : ℕ} (G : Diagram (m + 2)) (μ : Fin (m + 2))

/-- A cycle of one grading whose image bounds is a boundary. -/
private theorem mem_range_of_toUnit {D : ℤ}
    {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) D) (hdc : G.differential (ZMod 2) (fun _ => 1) c = 0)
    (h : toUnit μ c ∈ LinearMap.range (G.unitDiff {μ})) :
    c ∈ LinearMap.range (G.differential (ZMod 2) fun _ => 1) := by
  obtain ⟨v, hv⟩ := h
  set w := G.parityPart (D + 1) v with hw
  obtain ⟨p, hp⟩ := G.exists_low w
  set k := p + D.natAbs with hk
  obtain ⟨e, he, hew⟩ := G.exists_lift μ (D + 1 - 2 * (k : ℤ)) w (fun x hx => by
    obtain ⟨l, hl⟩ := G.parity_parityPart (D + 1) v x hx
    exact ⟨l + k, by omega⟩) fun x b hb => by
    have := hp x b hb p le_rfl
    omega
  refine G.mem_range_differential_of_X_pow_smul μ k hdc ⟨e, sub_eq_zero.1 ?_⟩
  refine G.eq_zero_of_toUnit_eq_zero (μ := μ) (D := D - 2 * (k : ℤ)) (sub_mem ?_ ?_) ?_
  · convert G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) he using 2
    ring
  · exact (X_pow_smul_mem μ k (G.mem_totalLevel_sum_abs c) hc).2
  · rw [toUnit_sub, toUnit_X_pow_smul, ← unitDiff_toUnit, hew, hw, unitDiff_parityPart, hv,
      parityPart, (Finsupp.filter_eq_self_iff _ _).2 (G.parity_toUnit hc), sub_self]

/-- The parts of a cycle are cycles. -/
private theorem unitDiff_parityPart_eq_zero {v : UnitChains (m + 2) {μ}}
    (hv : G.unitDiff {μ} v = 0) (D : ℤ) : G.unitDiff {μ} (G.parityPart D v) = 0 := by
  rw [← sub_add_cancel D 1, unitDiff_parityPart, hv, parityPart, Finsupp.filter_zero]

/-- A lift of a cycle of one parity, of some low grading, is a cycle. -/
private theorem exists_cycle_lift {v : UnitChains (m + 2) {μ}} {r : ℤ}
    (hpar : ∀ x, v x ≠ 0 → 2 ∣ G.maslov x - r) (hv : G.unitDiff {μ} v = 0) :
    ∃ p : ℕ, ∃ c ∈ G.maslovPiece (ZMod 2) (r - 2 * (p : ℤ)),
      G.differential (ZMod 2) (fun _ => 1) c = 0 ∧ toUnit μ c = v := by
  obtain ⟨p, hp⟩ := G.exists_low v
  obtain ⟨c, hc, rfl⟩ := G.exists_lift μ (r - 2 * ((p + r.natAbs : ℕ) : ℤ)) v (fun x hx => by
    obtain ⟨l, hl⟩ := hpar x hx
    exact ⟨l + ((p + r.natAbs : ℕ) : ℤ), by omega⟩) fun x b hb => by
    have := hp x b hb p le_rfl
    omega
  exact ⟨p + r.natAbs, c, hc, G.eq_zero_of_toUnit_eq_zero (μ := μ)
    (G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hc)
    (by rw [← unitDiff_toUnit, hv]), rfl⟩

/-- The parts of odd parity of the cycles bound. -/
private theorem parityPart_odd_mem_range {v : UnitChains (m + 2) {μ}}
    (hv : G.unitDiff {μ} v = 0) : G.parityPart 1 v ∈ LinearMap.range (G.unitDiff {μ}) := by
  obtain ⟨p, c, hc, hdc, hcv⟩ := G.exists_cycle_lift μ (G.parity_parityPart 1 v)
    (G.unitDiff_parityPart_eq_zero μ hv 1)
  have h : c ∈ LinearMap.range (G.differential (ZMod 2) fun _ => 1) := by_contra fun h => by
    obtain ⟨⟨k, hk⟩, -⟩ := G.sub_mem_range_differential hc hc hdc hdc h h
    omega
  obtain ⟨b, hb⟩ := h
  exact ⟨toUnit μ b, by rw [unitDiff_toUnit, hb, hcv]⟩

/-- The part of even parity of a cycle that does not bound does not bound. -/
private theorem parityPart_notMem_range {v : UnitChains (m + 2) {μ}}
    (hv : G.unitDiff {μ} v = 0) (hn : v ∉ LinearMap.range (G.unitDiff {μ})) :
    G.parityPart 0 v ∉ LinearMap.range (G.unitDiff {μ}) := fun h => hn (by
  rw [← G.parityPart_add 0 v]
  exact add_mem h (by simpa using G.parityPart_odd_mem_range μ hv))

/-- The cycles of grading zero with coefficient one at the top state do not bound. -/
private theorem topCycle_notMem_range
    {z₀ : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (h1 : G.topCoeff z₀ = 1) : z₀ ∉ LinearMap.range (G.differential (ZMod 2) fun _ => 1) :=
  fun ⟨b, hb⟩ => zero_ne_one (α := ZMod 2) (by rw [← h1, ← hb, topCoeff_differential])

/-- **One class.**  A cycle with `U_μ` equal to one that does not bound is homologous to the
image of every top cycle. -/
private theorem sub_mem_range_unit {v : UnitChains (m + 2) {μ}} (hv : G.unitDiff {μ} v = 0)
    (hn : v ∉ LinearMap.range (G.unitDiff {μ}))
    {z₀ : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hz : G.differential (ZMod 2) (fun _ => 1) z₀ = 0) (hM : z₀ ∈ G.maslovPiece (ZMod 2) 0)
    (h1 : G.topCoeff z₀ = 1) :
    v - toUnit μ z₀ ∈ LinearMap.range (G.unitDiff {μ}) := by
  obtain ⟨p, c, hc, hdc, hcv⟩ := G.exists_cycle_lift μ (G.parity_parityPart 0 v)
    (G.unitDiff_parityPart_eq_zero μ hv 0)
  have hn' := G.parityPart_notMem_range μ hv hn
  rw [zero_sub] at hc
  have hz' : (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z₀ ∈
      G.maslovPiece (ZMod 2) (-(2 * (p : ℤ))) := by
    simpa using (X_pow_smul_mem μ p (G.mem_totalLevel_sum_abs z₀) hM).2
  obtain ⟨-, b, hb⟩ := G.sub_mem_range_differential hc hz' hdc (by rw [map_smul, hz, smul_zero])
    (fun ⟨b, hb⟩ => hn' ⟨toUnit μ b, by rw [unitDiff_toUnit, hb, hcv]⟩)
    fun h => G.topCycle_notMem_range h1 (G.mem_range_differential_of_X_pow_smul μ p hz h)
  rw [← G.parityPart_add 0 v, add_sub_right_comm]
  refine add_mem ⟨toUnit μ b, ?_⟩ (by simpa using G.parityPart_odd_mem_range μ hv)
  rw [unitDiff_toUnit, hb, toUnit_sub, toUnit_X_pow_smul, hcv]

/-- **The homology with `U_μ` equal to one is one-dimensional**: every class has a cycle in a
level exactly if some class has. -/
theorem spannedBelowLevel_singleton_iff (t s : ℝ) :
    SpannedBelowLevel (G.unitDiff {μ}) (G.weightLevel t {μ}) s ↔
      HasClassBelowLevel (G.unitDiff {μ}) (G.weightLevel t {μ}) s := by
  obtain ⟨z₀, hM, hz, h1⟩ := G.exists_cycle_topCoeff_eq_one
  constructor
  · intro h
    obtain ⟨w, hw, hdw, hsub⟩ := h (toUnit μ z₀) (by rw [unitDiff_toUnit, hz, toUnit,
      Finsupp.mapRange_zero])
    refine ⟨w, hw, hdw, fun hwr => G.topCycle_notMem_range h1
      (G.mem_range_of_toUnit μ hM hz ?_)⟩
    simpa using add_mem hsub hwr
  · rintro ⟨w, hw, hdw, hwn⟩ v hv
    by_cases hvr : v ∈ LinearMap.range (G.unitDiff {μ})
    · exact ⟨0, zero_mem _, map_zero _, by rwa [sub_zero]⟩
    · refine ⟨w, hw, hdw, ?_⟩
      simpa using sub_mem (G.sub_mem_range_unit μ hv hvr hz hM h1)
        (G.sub_mem_range_unit μ hdw hwn hz hM h1)

/-- The part of a parity of a chain of a level is in the level. -/
private theorem parityPart_mem_weightLevel {t s : ℝ} {v : UnitChains (m + 2) {μ}}
    (hv : v ∈ G.weightLevel t {μ} s) (D : ℤ) : G.parityPart D v ∈ G.weightLevel t {μ} s :=
  fun x a ha => by
    by_cases h : 2 ∣ G.maslov x - D
    · rw [parityPart, Finsupp.filter_apply_pos (fun x => 2 ∣ G.maslov x - D) v h] at ha
      exact hv x a ha
    · rw [parityPart, Finsupp.filter_apply_neg (fun x => 2 ∣ G.maslov x - D) v h] at ha
      simp at ha

/-- **Level classes are the classes with `U_μ` equal to one.** -/
theorem hasLevelClass_iff_hasClassBelowLevel (t s : ℝ) :
    G.HasLevelClass μ t s ↔ HasClassBelowLevel (G.unitDiff {μ}) (G.weightLevel t {μ}) s := by
  constructor
  · rintro ⟨p, z₀, b, hz, hM, h1, hb, hbound⟩
    set z := (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z₀ +
      G.differential (ZMod 2) (fun _ => 1) b with hzdef
    have hzM : z ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := by
      refine add_mem ?_ ?_
      · convert (X_pow_smul_mem μ p (G.mem_totalLevel_sum_abs z₀) hM).2 using 2
        ring
      · convert G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hb using 2
        ring
    have hdz : G.differential (ZMod 2) (fun _ => 1) z = 0 := by
      rw [hzdef, map_add, map_smul, hz, smul_zero, zero_add, differential_differential_two]
    refine ⟨toUnit μ z, fun x a ha => ?_, by rw [unitDiff_toUnit, hdz, toUnit,
      Finsupp.mapRange_zero], fun h => G.topCycle_notMem_range h1
        (G.mem_range_differential_of_X_pow_smul μ p hz ?_)⟩
    · obtain ⟨a', ha', haa⟩ := exists_of_mem_support ha
      rw [G.weight_eq hzM ha' haa]
      have := hbound x a' ha'
      push_cast at this ⊢
      linarith
    · have h2 := G.mem_range_of_toUnit μ hzM hdz h
      rw [hzdef] at h2
      simpa using sub_mem h2 (LinearMap.mem_range_self _ b)
  · rintro ⟨v, hv, hdv, hvn⟩
    obtain ⟨z₀, hM, hz, h1⟩ := G.exists_cycle_topCoeff_eq_one
    obtain ⟨p, c, hc, hdc, hcv⟩ := G.exists_cycle_lift μ (G.parity_parityPart 0 v)
      (G.unitDiff_parityPart_eq_zero μ hdv 0)
    rw [zero_sub] at hc
    have hz' : (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z₀ ∈
        G.maslovPiece (ZMod 2) (-(2 * (p : ℤ))) := by
      simpa using (X_pow_smul_mem μ p (G.mem_totalLevel_sum_abs z₀) hM).2
    obtain ⟨-, hsub⟩ := G.sub_mem_range_differential hc hz' hdc (by rw [map_smul, hz, smul_zero])
      (fun ⟨b, hb⟩ => G.parityPart_notMem_range μ hdv hvn
        ⟨toUnit μ b, by rw [unitDiff_toUnit, hb, hcv]⟩)
      fun h => G.topCycle_notMem_range h1 (G.mem_range_differential_of_X_pow_smul μ p hz h)
    obtain ⟨b, hb, hdb⟩ := G.exists_mem_maslovPiece_differential_eq (sub_mem hc hz') hsub
    refine ⟨p, z₀, b, hz, hM, h1, by convert hb using 2; ring, fun x a ha => ?_⟩
    rw [hdb, add_sub_cancel] at ha
    obtain ⟨b', hb', hbb⟩ := G.exists_mem_support (μ := μ) hc ha
    rw [hcv] at hb'
    have h2 := G.parityPart_mem_weightLevel μ hv 0 x b' hb'
    rw [G.weight_eq hc ha hbb] at h2
    push_cast at h2 ⊢
    linarith

/-- A monomial of the boundary of a chain is in no higher level than one of the chain. -/
private theorem exists_le_of_mem_support_differential
    {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    {x : Equiv.Perm (Fin (m + 2))} {a : Fin (m + 2) →₀ ℕ}
    (ha : a ∈ ((G.differential (ZMod 2) (fun _ => 1) c) x).support) :
    ∃ y, ∃ a' ∈ (c y).support,
      G.totalAlexander x - ∑ i, (a i : ℤ) ≤ G.totalAlexander y - ∑ i, (a' i : ℤ) := by
  by_contra! h
  have h1 : c ∈ G.totalLevel (G.totalAlexander x - ∑ i, (a i : ℤ) - 1) :=
    G.mem_totalLevel_iff.2 fun y a' ha' => by have := h y a' ha'; omega
  have h2 := G.mem_totalLevel_iff.1 (differential_mem_totalLevel h1) x a ha
  omega

/-- The bounds on the two sequences of a staircase. -/
private theorem staircase_bound {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) {N : ℤ} {c : ℕ}
    {y x : ℕ → Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hst : IsStaircaseCycle (G.differential (ZMod 2) fun _ => 1)
      (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) (fun _ => ⊤) (fun _ => ⊤) c y x)
    (hyM : ∀ j : ℕ, y j ∈ G.maslovPiece (ZMod 2) (-2 * N + 2 * j))
    (hy : ∀ (j : ℕ) z, ∀ a ∈ (y j z).support,
      t / 2 * (((G.totalAlexander z - ∑ i, (a i : ℤ) : ℤ) : ℝ)) - j ≤ s - N) (j : ℕ) :
    x j ∈ G.maslovPiece (ZMod 2) (-2 * N + 2 * j + 1) ∧ ∀ z, ∀ a ∈ (x j z).support,
      t / 2 * (((G.totalAlexander z - ∑ i, (a i : ℤ) - 1 : ℤ) : ℝ)) - j ≤ s - N := by
  classical
  have hmul : ∀ (w : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) z,
      ∀ a ∈ (w z).support, Finsupp.single μ 1 + a ∈
        (((MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) • w) z).support :=
    fun w z a ha => by
      rw [Finsupp.smul_apply, smul_eq_mul, mem_support_iff, coeff_X_mul]
      exact mem_support_iff.1 ha
  have hsum : ∀ a : Fin (m + 2) →₀ ℕ,
      ∑ i, (((Finsupp.single μ 1 + a : Fin (m + 2) →₀ ℕ) i : ℕ) : ℤ) = 1 + ∑ i, (a i : ℤ) :=
    fun a => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  -- a monomial of a boundary of a member of the staircase
  have hd : ∀ (j : ℕ) z, ∀ a ∈ ((G.differential (ZMod 2) (fun _ => 1) (y j)) z).support,
      G.maslov z - 2 * ∑ i, (a i : ℤ) = -2 * N + 2 * j - 1 ∧
        t / 2 * ((G.totalAlexander z : ℝ) - ∑ i, (a i : ℝ)) ≤ s - N + j := fun j z a ha => by
    refine ⟨G.mem_maslovPiece_iff.1
      (G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) (hyM j)) z a ha, ?_⟩
    obtain ⟨z', a', ha', hle⟩ := G.exists_le_of_mem_support_differential ha
    have h1 := hy j z' a' ha'
    have h2 : ((G.totalAlexander z - ∑ i, (a i : ℤ) : ℤ) : ℝ) ≤
        ((G.totalAlexander z' - ∑ i, (a' i : ℤ) : ℤ) : ℝ) := Int.cast_le.2 hle
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg ht.1 zero_le_two)
    push_cast at h1 h3
    linarith
  induction j with
  | zero =>
    have h : ∀ z, ∀ a ∈ (x 0 z).support, Finsupp.single μ 1 + a ∈
        ((G.differential (ZMod 2) (fun _ => 1) (y 0)) z).support := fun z a ha => by
      rw [hst.zero]; exact hmul _ z a ha
    refine ⟨G.mem_maslovPiece_iff.2 fun z a ha => ?_, fun z a ha => ?_⟩
    · have h1 := (hd 0 z _ (h z a ha)).1
      rw [hsum] at h1
      omega
    · have h1 := (hd 0 z _ (h z a ha)).2
      have h2 := congrArg (fun k : ℤ => (k : ℝ)) (hsum a)
      push_cast at h1 h2 ⊢
      rw [h2] at h1
      linarith
  | succ j ih =>
    have h : ∀ z, ∀ a ∈ (x (j + 1) z).support, Finsupp.single μ 1 + a ∈
        ((G.differential (ZMod 2) (fun _ => 1) (y (j + 1))) z).support ∨
        Finsupp.single μ 1 + a ∈ (x j z).support := fun z a ha => by
      have h0 := hmul _ z a ha
      rw [show (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) • x (j + 1) =
        G.differential (ZMod 2) (fun _ => 1) (y (j + 1)) + x j by rw [hst.succ]; abel,
        Finsupp.add_apply] at h0
      exact Finset.mem_union.1 (support_add h0)
    refine ⟨G.mem_maslovPiece_iff.2 fun z a ha => ?_, fun z a ha => ?_⟩
    · rcases h z a ha with h1 | h1
      · have h2 := (hd (j + 1) z _ h1).1
        rw [hsum] at h2
        push_cast at h2 ⊢
        omega
      · have h2 := G.mem_maslovPiece_iff.1 ih.1 z _ h1
        rw [hsum] at h2
        push_cast
        omega
    · have h3 := congrArg (fun k : ℤ => (k : ℝ)) (hsum a)
      rcases h z a ha with h1 | h1
      · have h2 := (hd (j + 1) z _ h1).2
        push_cast at h2 h3 ⊢
        rw [h3] at h2
        linarith
      · have h2 := ih.2 z _ h1
        push_cast at h2 h3 ⊢
        rw [h3] at h2
        linarith [ht.2]

/-- **The classes of a weight level are the classes with `U_μ` equal to one.** -/
theorem hasWeightClass_iff_hasClassBelowLevel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) (s : ℝ) :
    G.HasWeightClass μ t s ↔ HasClassBelowLevel (G.unitDiff {μ}) (G.weightLevel t {μ}) s := by
  constructor
  · rintro ⟨N, c, y, x, hst, hyM, -, hy, -, hnt⟩
    have htot : staircaseTotal (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) c y ∈
        G.maslovPiece (ZMod 2) (-2 * N) := Submodule.sum_mem _ fun j _ => by
      convert (X_pow_smul_mem μ j (G.mem_totalLevel_sum_abs (y j)) (hyM j)).2 using 2
      ring
    refine ⟨toUnit μ (staircaseTotal _ c y), ?_, by rw [unitDiff_toUnit, hst.differential_total,
      toUnit, Finsupp.mapRange_zero], fun h => hnt 0 (by
        rw [pow_zero, one_smul]
        exact G.mem_range_of_toUnit μ htot hst.differential_total h)⟩
    have hsum : ∀ k, toUnit μ (staircaseTotal
        (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) k y) =
        ∑ j ∈ range k, toUnit μ (y j) := fun k => by
      induction k with
      | zero => simp [staircaseTotal, toUnit]
      | succ k ih =>
        rw [staircaseTotal, Finset.sum_range_succ, toUnit_add, toUnit_X_pow_smul,
          Finset.sum_range_succ, ← ih, staircaseTotal]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ z b hb => ?_
    obtain ⟨a, ha, hab⟩ := exists_of_mem_support hb
    have h1 := hy j z a ha
    rw [G.weight_eq (hyM j) ha hab]
    have h2 := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t / 2)
      (Nat.cast_nonneg' (a μ) : (0 : ℝ) ≤ a μ)
    push_cast at h1 ⊢
    linarith
  · rintro ⟨v, hv, hdv, hvn⟩
    set v₀ := G.parityPart 0 v
    obtain ⟨p, hp⟩ := G.exists_low v₀
    obtain ⟨c, y, hyM, hy0, hysupp, htot⟩ := G.exists_parts μ (-2 * (p : ℤ)) v₀
      (fun x hx => by
        obtain ⟨l, hl⟩ := G.parity_parityPart 0 v x hx
        exact ⟨l + p, by omega⟩)
      fun x b hb => by have := hp x b hb p le_rfl; omega
    set z := staircaseTotal (MvPolynomial.X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) c y
    have hzM : z ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := Submodule.sum_mem _ fun j _ => by
      convert (X_pow_smul_mem μ j (G.mem_totalLevel_sum_abs (y j)) (hyM j)).2 using 2
      ring
    have hdz : G.differential (ZMod 2) (fun _ => 1) z = 0 :=
      G.eq_zero_of_toUnit_eq_zero (μ := μ)
        (G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hzM)
        (by rw [← unitDiff_toUnit, htot, G.unitDiff_parityPart_eq_zero μ hdv])
    obtain ⟨x, hst⟩ := exists_isStaircaseCycle (L := fun _ => ⊤) (L' := fun _ => ⊤)
      (fun a ha => (smul_eq_zero.1 ha).resolve_left (MvPolynomial.X_ne_zero μ))
      (fun _ _ _ => trivial) (fun _ => le_rfl) (fun _ _ _ => trivial)
      (fun k => G.differential_differential_two (y k)) (fun _ => trivial) hy0 hdz
    have hyb : ∀ (j : ℕ) z, ∀ a ∈ (y j z).support,
        t / 2 * (((G.totalAlexander z - ∑ i, (a i : ℤ) : ℤ) : ℝ)) - j ≤ s - (p : ℤ) := by
      intro j z a ha
      obtain ⟨h0, b, hb, hab⟩ := hysupp j z a ha
      have h1 := G.parityPart_mem_weightLevel μ hv 0 z b hb
      rw [G.weight_eq (hyM j) ha hab, h0] at h1
      push_cast at h1 ⊢
      linarith
    have hx := G.staircase_bound μ ht hst hyM hyb
    refine ⟨p, c, y, x, hst, hyM, fun j => (hx j).1, hyb, fun j => (hx j).2, fun k h => ?_⟩
    obtain ⟨b, hb⟩ := h
    exact G.parityPart_notMem_range μ hdv hvn
      ⟨toUnit μ b, by rw [unitDiff_toUnit, hb, toUnit_X_pow_smul, htot]⟩

/-- **The classes of a weight level are the level classes.** -/
theorem hasWeightClass_iff_hasLevelClass {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) (s : ℝ) :
    G.HasWeightClass μ t s ↔ G.HasLevelClass μ t s :=
  (G.hasWeightClass_iff_hasClassBelowLevel μ ht s).trans
    (G.hasLevelClass_iff_hasClassBelowLevel μ t s).symm

end Grid.Diagram

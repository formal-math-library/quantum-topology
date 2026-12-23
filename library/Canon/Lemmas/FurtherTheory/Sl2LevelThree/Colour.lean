/-
The coloured invariants of quantum sl₂ at the twelfth roots of unity.
-/
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Expansion
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.VectorSummands
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Specialisation
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.VectorValue
import Canon.Lemmas.QuantumInvariant.TypeACabling.ColouredValue
import Canon.Lemmas.QuantumInvariant.Sl2QuantumDim
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.LMOV.Cable.LinkWord
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Coloured invariants of quantum `sl₂` at twelfth roots of unity

Let `t ^ 12 = 1` and `t ^ 4 ≠ 1`. A closed braid with linking matrix `B` whose components carry
the modules of highest weights `m c` has at `t` the invariant
`∏ [m c + 1] * (t ^ 3) ^ (∑ p c p d B c d)`, where `p c` is the parity of `m c`: the cable with
`m c` strands on the component `c`, all of them coloured by the vector module, is the sum over
the simple summands of the tensor powers, so the formula follows from that of the vector module
by induction on the colours.

## Main results

* `FurtherTheory.Sl2LevelThree.hasValue_braidValue`: the formula.
-/

noncomputable section

namespace FurtherTheory.Sl2LevelThree

open QuantumGroup QuantumInvariant IsLinkValue CartanDatum ReshetikhinTuraev

/-- The value at `t` of the quantum dimension `[k + 1]`. -/
def qdim (t : ℂˣ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), (t : ℂ) ^ (2 * (2 * (j : ℤ) - k))

variable {n : ℕ}

/-- The quadratic form of the linking matrix of a braid word. -/
def linkForm (w : List (Fin (n - 1) × Bool)) (e : Component w → ℤ) : ℤ :=
  ∑ c, ∑ d, e c * e d * linkingMatrix w c d

/-- The invariant at `t` of the closure coloured by `m`. -/
def predicted (t : ℂˣ) (w : List (Fin (n - 1) × Bool)) (m : Component w → ℕ) : ℂ :=
  (∏ c, qdim t (m c)) * ((t : ℂ) ^ 3) ^ linkForm w fun c => ((m c % 2 : ℕ) : ℤ)

/-- The colour of `m` on every component. -/
def colours {w : List (Fin (n - 1) × Bool)} (m : Component w → ℕ) (c : Component w)
    (μ : Fin 1 → ℤ) : RatFunc ℂ :=
  if (fun _ => (m c : ℤ)) = μ then 1 else 0

/-- A symmetric double sum is the sum of the diagonal in characteristic two. -/
theorem sum_sum_symm_two {ι : Type*} (s : Finset ι) (f : ι → ι → ZMod 2)
    (hf : ∀ a b, f a b = f b a) : ∑ a ∈ s, ∑ b ∈ s, f a b = ∑ a ∈ s, f a a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, ih]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [Finset.sum_congr rfl fun b _ => hf b a]
    linear_combination h2 (∑ b ∈ s, f a b)

/-- The form at two tuples of the same parities differs by a multiple of four. -/
theorem four_dvd_linkForm_sub (w : List (Fin (n - 1) × Bool)) (m : Component w → ℕ) :
    4 ∣ linkForm w (fun c => (m c : ℤ)) - linkForm w fun c => ((m c % 2 : ℕ) : ℤ) := by
  set q : Component w → ℤ := fun c => ((m c / 2 : ℕ) : ℤ) with hq
  set p : Component w → ℤ := fun c => ((m c % 2 : ℕ) : ℤ) with hp
  have hm : ∀ c, (m c : ℤ) = p c + 2 * q c := fun c => by
    simp only [hp, hq]
    exact_mod_cast (Nat.mod_add_div (m c) 2).symm
  refine ⟨(∑ c, ∑ d, p c * q d * linkingMatrix w c d) + linkForm w q, ?_⟩
  have hsymm : ∑ c, ∑ d, q c * p d * linkingMatrix w c d =
      ∑ c, ∑ d, p c * q d * linkingMatrix w c d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [(linkingMatrix_isSymm w).apply c d]
    ring
  have key : linkForm w (fun c => (m c : ℤ)) = linkForm w p +
      2 * (∑ c, ∑ d, p c * q d * linkingMatrix w c d) +
      2 * (∑ c, ∑ d, q c * p d * linkingMatrix w c d) + 4 * linkForm w q := by
    simp only [linkForm, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [key, hsymm]
  ring

/-- The number of strands of the cable and its form have the parity of the number of cables when
the number of slots and the framing of every component have different parities. -/
theorem two_dvd_add_linkForm_sub (w : List (Fin (n - 1) × Bool)) (m : Component w → ℕ)
    (hpar : ∀ c, Odd (((Finset.univ.filter fun a => Component.mk w a = c).card : ℤ) +
      linkingMatrix w c c)) :
    2 ∣ ((∑ a, m (Component.mk w a) : ℕ) : ℤ) + linkForm w (fun c => (m c : ℤ)) -
      ((∑ c, m c : ℕ) : ℤ) := by
  classical
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  have h2 : ∀ x : ZMod 2, x * x = x := by decide
  have hN : (∑ a, m (Component.mk w a)) =
      ∑ c, (Finset.univ.filter fun a => Component.mk w a = c).card * m c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Component.mk w) (t := Finset.univ)
      fun a _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun a ha => congrArg m (Finset.mem_filter.1 ha).2, Finset.sum_const,
      smul_eq_mul]
  rw [hN]
  simp only [linkForm]
  push_cast
  rw [sum_sum_symm_two Finset.univ _ (fun c d => by rw [(linkingMatrix_isSymm w).apply c d]; ring),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨r, hr⟩ := hpar c
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) hr
  push_cast at hc
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add] at hc
  linear_combination (m c : ZMod 2) * hc + (linkingMatrix w c c : ZMod 2) * h2 (m c : ZMod 2)

/-- The exponent sum of the cable with `m c` strands on the component `c`. -/
theorem braidExp_cableBraid (w : List (Fin (n - 1) × Bool)) (m : Component w → ℕ) {M : ℕ}
    (hM : ∑ a, m (Component.mk w a) = M) :
    Homfly.SymColour.braidExp
      (Braid.cableBraid (fun a => m (Component.mk w a)) hM w (Equiv.refl _)) =
      linkForm w fun c => (m c : ℤ) := by
  set sz : ℕ → ℕ := fun p => if h : p < n then m (Component.mk w ⟨p, h⟩) else 0 with hsz
  have hval : ∀ p : Fin n, sz p = m (Component.mk w p) := fun p => dif_pos p.isLt
  rw [LMOV.Cable.cableBraid_eq_wordBraid _ hM w (Equiv.refl _) sz fun p => hval p]
  refine (LMOV.Cable.braidExp_wordBraid w sz ?_).trans ?_
  · rw [LMOV.Cable.offset, ← Fin.sum_univ_eq_sum_range, ← hM]
    exact (Finset.sum_congr rfl fun p _ => hval p).le
  · rw [show (fun a : Fin n => (sz a : ℤ)) = (fun c => (m c : ℤ)) ∘ Component.mk w from
      funext fun a => congrArg (Nat.cast : ℕ → ℤ) (hval a)]
    exact LMOV.Cable.weightedExponent_mul_eq_sum (fun x : ℤ => x) w fun c => (m c : ℤ)

/-- The variable is not a root of unity. -/
theorem not_isOfFinOrder_varUnit : ¬ IsOfFinOrder varUnit :=
  not_isOfFinOrder_ratFuncX

/-- The weight of the trace of `K_{-2ρ}` in the vector module. -/
theorem hasValue_vector_K {t : ℂˣ}
    {ρv : Uq (RatFunc ℂ) (varUnit ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (hK : ∀ i, ρv (Uq.K (RatFunc ℂ) _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((varUnit ^ (typeA 1).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) :
          (RatFunc ℂ)ˣ) : RatFunc ℂ))
    (a b : Fin 2) :
    HasValue t (ρv (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho)) a b)
      (Matrix.diagonal ![((t : ℂ) ^ 2)⁻¹, (t : ℂ) ^ 2] a b) := by
  have h : (typeA 1).twoRho = Finsupp.single 0 1 := Finsupp.ext fun i => by
    fin_cases i
    simp [twoRho_typeA_one]
  rw [h, rho_K_neg_single varUnit ρv hK 0]
  fin_cases a <;> fin_cases b <;> simp [HasValue.zero]
  · exact HasValue.inv_pow t 2
  · exact HasValue.pow t 2

/-- The quantum dimension of a block has the value `qdim`. -/
theorem hasValue_block {t : ℂˣ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ρ' : Uq (RatFunc ℂ) (varUnit ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix σ σ (RatFunc ℂ)}
    {col' : σ → Fin 1 → ℤ} (hρ' : IsHighestWeightSum (typeA 1) varUnit ρ' col') {k : ℕ}
    (hk : (fun _ : Fin 1 => (k : ℤ)) ∈ Set.range col') :
    HasValue t (ρ' (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho)) *
      Matrix.diagonal fun q => if col' q = (fun _ => (k : ℤ)) then 1 else 0).trace (qdim t k) := by
  obtain ⟨a, ha⟩ := hk
  have h := hρ'.sum_K_neg_twoRho_sl2 not_isOfFinOrder_varUnit a
  have hlhs : (ρ' (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho)) *
      Matrix.diagonal fun q => if col' q = (fun _ => (k : ℤ)) then 1 else 0).trace =
      ∑ b, if col' a = col' b then ρ' (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho)) b b else 0 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, ha]
    simp only [eq_comm, mul_ite, mul_one, mul_zero]
  rw [hlhs, h, ha, qdim, Int.toNat_natCast]
  refine HasValue.sum _ fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  exact HasValue.zpow t _

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (varUnit ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ}

/-- The formula in a sum that contains all the modules up to the total size of the colours. -/
theorem hasValue_braidValue_of_range {t : ℂˣ} (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    (hρ : IsHighestWeightSum (typeA 1) varUnit ρ col) {w₀ : List (Fin 1)}
    (hw₀ : (typeA 1).IsLongestWord w₀) {M₀ : ℕ}
    (hcol : ∀ k : ℕ, k ≤ M₀ → (fun _ : Fin 1 => (k : ℤ)) ∈ Set.range col)
    (w : List (Fin (n - 1) × Bool))
    (hpar : ∀ c, Odd (((Finset.univ.filter fun a => Component.mk w a = c).card : ℤ) +
      linkingMatrix w c c))
    (S : ℕ) : ∀ m : Component w → ℕ, ∑ c, m c = S → S ≤ M₀ →
      HasValue t (braidValue (typeA 1) varUnit ρ col (braiding (typeA 1) varUnit ρ ρ w₀) w
        (colours m)) (predicted t w m) := by
  classical
  induction S using Nat.strong_induction_on with
  | _ S ih =>
  intro m hmS hSM
  have hC := isFiniteType_typeA 1
  have hs := not_isOfFinOrder_varUnit
  have hq : ∀ k : ℕ, k ≠ 0 → (varUnit ^ (typeA 1).index) ^ k ≠ 1 := fun k hk =>
    pow_index_pow_ne_one (typeA 1) varUnit hC hs k hk
  obtain ⟨ρv, hE, hF, hK⟩ := exists_chain_generators (n := 1) (varUnit ^ (typeA 1).index)
    (pow_index_sub_inv_ne_zero (typeA 1) varUnit hC hs)
  have hv := isHighestWeightSum_of_chain_generators varUnit ρv hE hF hK
  -- the summands of the tensor powers
  choose p₀ μ d ρj A₀ B₀ hd hhw hBA₀ horth hsum hint hμ htop using
    fun k : ℕ => exists_vectorSummands (ρ := ρv) two_ne_zero hs hK k
  have hμr : ∀ c j, (fun _ : Fin 1 => (μ (m c) j : ℤ)) ∈ Set.range col := fun c j =>
    hcol _ (((hμ (m c) j).1.trans (Finset.single_le_sum (fun d _ => Nat.zero_le (m d))
      (Finset.mem_univ c))).trans (hmS.trans_le hSM))
  choose P Q hP _ hQP hPQ hPint using fun ℓ : Σ c, Fin (p₀ (m c)) =>
    exists_colourIntertwiner (typeA 1) varUnit ρ (ρj (m ℓ.1) ℓ.2) hC hq hρ (hhw (m ℓ.1) ℓ.2)
      (fun _ => (μ (m ℓ.1) ℓ.2 : ℤ))
      ⟨fun _ => ⟨⟨0, hd _ _⟩, rfl⟩, fun _ => hμr _ _⟩
  let A : ∀ ℓ : Σ c, Fin (p₀ (m c)), Matrix (Fin (m ℓ.1) → Fin 2) (Fin N) (RatFunc ℂ) :=
    fun ℓ => A₀ (m ℓ.1) ℓ.2 * P ℓ
  let B : ∀ ℓ : Σ c, Fin (p₀ (m c)), Matrix (Fin N) (Fin (m ℓ.1) → Fin 2) (RatFunc ℂ) :=
    fun ℓ => Q ℓ * B₀ (m ℓ.1) ℓ.2
  have hA : ∀ ℓ u, tensorPowRep (typeA 1) varUnit ρv (m ℓ.1) u * A ℓ = A ℓ * ρ u := fun ℓ u => by
    rw [← Matrix.mul_assoc, hint, Matrix.mul_assoc, ← hPint, ← Matrix.mul_assoc]
  have hAwt : ∀ ℓ f q, col q ≠ (fun _ => (μ (m ℓ.1) ℓ.2 : ℤ)) → A ℓ f q = 0 := fun ℓ f q hfq => by
    show (A₀ (m ℓ.1) ℓ.2 * P ℓ) f q = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [by_contra fun h => hfq (hP ℓ b q h).2, mul_zero]
  have hBA : ∀ ℓ, B ℓ * A ℓ =
      Matrix.diagonal fun q => if col q = (fun _ => (μ (m ℓ.1) ℓ.2 : ℤ)) then 1 else 0 :=
      fun ℓ => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B₀ _ _), hBA₀, Matrix.one_mul, hQP]
  have hAB : ∀ ℓ, A ℓ * B ℓ = A₀ (m ℓ.1) ℓ.2 * B₀ (m ℓ.1) ℓ.2 := fun ℓ => by
    have h1 : P ℓ * Q ℓ = 1 := by
      rw [hPQ]
      simp
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P ℓ), h1, Matrix.one_mul]
  have horth' : ∀ c i j, i ≠ j → B ⟨c, i⟩ * A ⟨c, j⟩ = 0 := fun c i j hij => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B₀ _ _), horth (m c) i j hij, Matrix.zero_mul,
      Matrix.mul_zero]
  have hsum' : ∀ c, ∑ j : Fin (p₀ (m c)), A ⟨c, j⟩ * B ⟨c, j⟩ =
      (1 : Matrix (Fin (m c) → Fin 2) (Fin (m c) → Fin 2) (RatFunc ℂ)) := fun c => by
    rw [← hsum (m c)]
    exact Finset.sum_congr rfl fun j _ => hAB ⟨c, j⟩
  -- the cable
  set c₀ := vectorCrossing (n := 1) varUnit with hc₀
  have hybe := vectorCrossing_yangBaxter varUnit ρv hs hE hF hK
  have hexpand := trace_cableBraid_eq_sum (sz := m) (p := fun c => p₀ (m c))
    (wt := fun ℓ => fun _ => (μ (m ℓ.1) ℓ.2 : ℤ)) (A := A) (B := B) (w := w) hq hv
    (isUnit_det_vectorCrossing varUnit) (isBraiding_vectorCrossing varUnit ρv hs hE hF hK) hybe
    hρ hw₀ hA hAwt hBA horth' hsum' (M := ∑ a, m (Component.mk w a)) rfl
  -- the value of the cable
  set β := Braid.cableBraid (fun a => m (Component.mk w a)) rfl w (Equiv.refl _) with hβ
  obtain ⟨u, hu⟩ := Braid.BraidGroup.mk_surjective (∑ a, m (Component.mk w a)) β
  obtain ⟨v, hv'⟩ := Quot.exists_rep u
  have hv'' : FreeGroup.mk v = u := hv'
  have hop : (braidOp c₀ (isUnit_det_vectorCrossing varUnit) hybe _ β).unop = wordOp c₀ v := by
    rw [← hu, ← hv'']
    exact congrArg MulOpposite.unop (braidOp_mk c₀ _ hybe v)
  rw [hop] at hexpand
  set σ : ℂ := (t : ℂ) ^ 2 + ((t : ℂ) ^ 2)⁻¹ with hσ
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  have h8 : (t : ℂ) ^ 8 + (t : ℂ) ^ 4 + 1 = 0 := pow_eight_add_pow_four_add_one h12 h4
  have hσ6 : σ = -(t : ℂ) ^ 6 := by
    rw [hσ]
    field_simp
    linear_combination h8
  have hσσ : σ * σ = 1 := by rw [hσ6]; linear_combination h12
  have hcable : HasValue t
      ((powOp (ρv (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho))) * wordOp c₀ v :
        Matrix (Fin (∑ a, m (Component.mk w a)) → Fin 2) _ (RatFunc ℂ)).trace)
      (σ ^ (∑ c, m c) * ((t : ℂ) ^ 3) ^ linkForm w fun c => (m c : ℤ)) := by
    have h := hasValue_trace_vectorCrossing t v (hasValue_vector_K (t := t) hK)
    rw [trace_powOp_mul_wordOp_vectorCrossing h12 h4 v] at h
    rw [show Multiplicative.toAdd (Braid.BraidGroup.exponentSum _
        (Braid.BraidGroup.mk _ (FreeGroup.mk v))) = linkForm w fun c => (m c : ℤ) by
      rw [hv'', hu]; exact braidExp_cableBraid w m rfl] at h
    have hb : -((t : ℂ) ^ 3)⁻¹ = σ * (t : ℂ) ^ 3 := by
      rw [hσ6]
      field_simp
      linear_combination h12
    have hσe : σ ^ ((∑ a, m (Component.mk w a) : ℕ) : ℤ) * σ ^ (linkForm w fun c => (m c : ℤ)) =
        σ ^ ((∑ c, m c : ℕ) : ℤ) := by
      have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσσ
      obtain ⟨r, hr⟩ := two_dvd_add_linkForm_sub w m hpar
      rw [← zpow_add₀ hσ0, show ((∑ a, m (Component.mk w a) : ℕ) : ℤ) +
        (linkForm w fun c => (m c : ℤ)) = ((∑ c, m c : ℕ) : ℤ) + 2 * r by omega, zpow_add₀ hσ0,
        zpow_mul, zpow_two, hσσ, one_zpow, mul_one]
    rw [zpow_natCast, zpow_natCast] at hσe
    rwa [← hσ, hb, mul_zpow, ← mul_assoc, hσe] at h
  rw [hexpand] at hcable
  -- the quantum dimensions of the summands add up
  have hdim : ∀ c, ∑ j : Fin (p₀ (m c)), qdim t (μ (m c) j) = σ ^ m c := by
    intro c
    have hG : ∀ ℓ : Σ c, Fin (p₀ (m c)),
        (powOp (ρv (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho))) * (A ℓ * B ℓ)).trace =
          (ρ (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho)) * (B ℓ * A ℓ)).trace := fun ℓ => by
      have h1 := hA ℓ (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho))
      rw [tensorPowRep_K] at h1
      rw [← Matrix.mul_assoc, h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
    have h2 : HasValue t (powOp (ρv (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho))) :
        Matrix (Fin (m c) → Fin 2) (Fin (m c) → Fin 2) (RatFunc ℂ)).trace
        (∑ j : Fin (p₀ (m c)), qdim t (μ (m c) j)) := by
      rw [← Matrix.mul_one (powOp _), ← hsum (m c), Matrix.mul_sum, Matrix.trace_sum]
      refine HasValue.sum _ fun j _ => ?_
      have hb := hasValue_block (t := t) hρ (hμr c j)
      rw [← hBA ⟨c, j⟩, ← hG ⟨c, j⟩, hAB] at hb
      exact hb
    have h3 : HasValue t (powOp (ρv (Uq.K (RatFunc ℂ) _ _ (-(typeA 1).twoRho))) :
        Matrix (Fin (m c) → Fin 2) (Fin (m c) → Fin 2) (RatFunc ℂ)).trace (σ ^ m c) := by
      have hpow : ∀ {R : Type} [Field R] (G : Matrix (Fin 2) (Fin 2) R),
          (powOp G : Matrix (Fin (m c) → Fin 2) (Fin (m c) → Fin 2) R).trace = G.trace ^ m c := by
        intro R _ G
        simp only [Matrix.trace, Matrix.diag_apply, powOp, Matrix.of_apply]
        exact (Fintype.sum_pow (fun a => G a a) (m c)).symm
      rw [hpow, ← Fin.prod_const (m c), ← Fin.prod_const (m c)]
      refine HasValue.prod _ fun _ _ => ?_
      have h := HasValue.sum Finset.univ (t := t) fun a (_ : a ∈ Finset.univ) =>
        hasValue_vector_K (t := t) hK a a
      rw [show σ = ∑ a, Matrix.diagonal ![((t : ℂ) ^ 2)⁻¹, (t : ℂ) ^ 2] a a by
        simp [Fin.sum_univ_two, hσ, add_comm]]
      exact h
    exact h2.2.symm.trans h3.2
  -- the predicted values add up to the value of the cable
  have hgpar : ∀ g : ∀ c, Fin (p₀ (m c)),
      (fun c => ((μ (m c) (g c) % 2 : ℕ) : ℤ)) = fun c => ((m c % 2 : ℕ) : ℤ) := fun g =>
    funext fun c => by rw [(hμ (m c) (g c)).2]
  have hJ4 : ((t : ℂ) ^ 3) ^ (linkForm w fun c => (m c : ℤ)) =
      ((t : ℂ) ^ 3) ^ (linkForm w fun c => ((m c % 2 : ℕ) : ℤ)) := by
    obtain ⟨r, hr⟩ := four_dvd_linkForm_sub w m
    rw [show (linkForm w fun c => (m c : ℤ)) =
      (linkForm w fun c => ((m c % 2 : ℕ) : ℤ)) + 4 * r by omega,
      zpow_add₀ (pow_ne_zero _ ht), zpow_mul, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl,
      zpow_natCast ((t : ℂ) ^ 3) 4, ← pow_mul, h12, one_zpow, mul_one]
  have hpred : ∑ g : ∀ c, Fin (p₀ (m c)), predicted t w (fun c => μ (m c) (g c)) =
      σ ^ (∑ c, m c) * ((t : ℂ) ^ 3) ^ linkForm w fun c => (m c : ℤ) := by
    simp only [predicted, hgpar, ← Finset.sum_mul]
    rw [hJ4]
    congr 1
    rw [← Fintype.prod_sum (fun c j => qdim t (μ (m c) j)), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun c _ => hdim c
  -- the smaller colours are known, the others are all `m`
  obtain ⟨jt, hjt⟩ : ∃ g : ∀ c, Fin (p₀ (m c)), (fun c => μ (m c) (g c)) = m :=
    ⟨fun c => (htop (m c)).choose, funext fun c => (htop (m c)).choose_spec⟩
  set T := Finset.univ.filter fun g : ∀ c, Fin (p₀ (m c)) => (fun c => μ (m c) (g c)) = m with hT
  set J := braidValue (typeA 1) varUnit ρ col (braiding (typeA 1) varUnit ρ ρ w₀) w with hJ
  have hrest : HasValue t (∑ g ∈ Tᶜ, J (colours fun c => μ (m c) (g c)))
      (∑ g ∈ Tᶜ, predicted t w fun c => μ (m c) (g c)) := by
    refine HasValue.sum _ fun g hg => ?_
    have hne : (fun c => μ (m c) (g c)) ≠ m := by simpa [hT] using hg
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
    have hlt : ∑ c, μ (m c) (g c) < S := hmS ▸ Finset.sum_lt_sum
      (fun d _ => (hμ (m d) (g d)).1) ⟨c, Finset.mem_univ c, lt_of_le_of_ne (hμ (m c) (g c)).1 hc⟩
    exact ih _ hlt _ rfl (hlt.le.trans hSM)
  have hall : HasValue t (∑ g : ∀ c, Fin (p₀ (m c)), J (colours fun c => μ (m c) (g c)))
      (∑ g : ∀ c, Fin (p₀ (m c)), predicted t w fun c => μ (m c) (g c)) := by
    rw [hpred]
    exact hcable
  have hTsum : HasValue t (∑ g ∈ T, J (colours fun c => μ (m c) (g c)))
      (∑ g ∈ T, predicted t w fun c => μ (m c) (g c)) := by
    have h := hall.sub hrest
    rwa [← Finset.sum_add_sum_compl T, ← Finset.sum_add_sum_compl T, add_sub_cancel_right,
      add_sub_cancel_right] at h
  have hcongr : ∀ g ∈ T, (fun c => μ (m c) (g c)) = m := fun g hg => (Finset.mem_filter.1 hg).2
  rw [Finset.sum_congr rfl fun g hg => congrArg (fun x => J (colours x)) (hcongr g hg),
    Finset.sum_congr rfl fun g hg => congrArg (predicted t w) (hcongr g hg), Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hTsum
  have hcard : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨jt, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjt⟩⟩)
  have hmem : J (colours m) ∈ laurentRing ℂ :=
    QuantumInvariant.braidValue_mem_laurentRing hρ hw₀ w _ fun c ν => by
      unfold colours
      split_ifs
      exacts [Subring.one_mem _, Subring.zero_mem _]
  refine ⟨hmem, mul_left_cancel₀ hcard (Eq.trans ?_ hTsum.2)⟩
  refine (((?_ : HasValue t (T.card : RatFunc ℂ) (T.card : ℂ)).mul ⟨hmem, rfl⟩).2).symm
  have h := HasValue.sum T (t := t) fun g (_ : g ∈ T) => HasValue.one
  simpa using h

/-- **The coloured invariants of quantum `sl₂` at a twelfth root of unity.** -/
theorem hasValue_braidValue {t : ℂˣ} (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)
    (hρ : IsHighestWeightSum (typeA 1) varUnit ρ col) {w₀ : List (Fin 1)}
    (hw₀ : (typeA 1).IsLongestWord w₀) (w : List (Fin (n - 1) × Bool))
    (hpar : ∀ c, Odd (((Finset.univ.filter fun a => Component.mk w a = c).card : ℤ) +
      linkingMatrix w c c))
    (m : Component w → ℕ) (hm : ∀ c, (fun _ : Fin 1 => (m c : ℤ)) ∈ Set.range col) :
    HasValue t (braidValue (typeA 1) varUnit ρ col (braiding (typeA 1) varUnit ρ ρ w₀) w
      (colours m)) (predicted t w m) := by
  obtain ⟨N', ρ', col', hρ', hrange, -⟩ :=
    exists_isHighestWeightSum_sl2_range varUnit not_isOfFinOrder_varUnit (∑ c, m c + 1)
  have hmem : ∀ k : ℕ, k ≤ ∑ c, m c → (fun _ : Fin 1 => (k : ℤ)) ∈ Set.range col' := fun k hk => by
    rw [hrange, Set.mem_ofPred_eq]
    exact ⟨Int.natCast_nonneg k, Int.ofNat_lt.2 (Nat.lt_succ_of_le hk)⟩
  have h := hasValue_braidValue_of_range h12 h4 hρ' hw₀ hmem w hpar _ m rfl le_rfl
  rwa [braidValue_eq_of_isHighestWeightSum (typeA 1) varUnit ρ' ρ (fun k hk =>
    pow_index_pow_ne_one (typeA 1) varUnit (isFiniteType_typeA 1) not_isOfFinOrder_varUnit k hk)
    hρ' hρ hw₀ hw₀ w (colours m) fun c ν hν => ?_] at h
  obtain rfl : (fun _ => (m c : ℤ)) = ν := by
    by_contra hne
    exact hν (if_neg hne)
  exact ⟨hmem _ (Finset.single_le_sum (fun d _ => Nat.zero_le (m d)) (Finset.mem_univ c)), hm c⟩

end FurtherTheory.Sl2LevelThree

end

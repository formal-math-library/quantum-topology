/-
Invariant holomorphic vector fields at the Heisenberg points of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HandleTwist
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HandleRep
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPoint
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Proofs.FlatVelocity
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusTangent

/-!
# Invariant vector fields at Heisenberg points

At a representation that is central on all handles but one, the leading terms of the holomorphic
vector fields that are invariant under the twists vanish in all directions as soon as they vanish
in the directions that commute with one generator of the handle: the Dehn twists of the handle and
the twists carry these directions to all others.  The torus through a Heisenberg representation has
exactly these directions.

## Main results

* `FurtherTheory.Faithful.IsHandleRep.field_eq_zero`: the invariant fields vanish at such points;
* `FurtherTheory.Faithful.IsHandleRep.isFlatDirection`: the leading terms of higher order;
* `FurtherTheory.Faithful.IsHeisenberg.leadingTerm_eq_zero`: the case of a torus of zeros.
-/

open FlatConnection LowDimensionalTopology.TwistedHodge Matrix QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {l : ℕ} {i : Fin g}
  {ρ ρ₀ : IrreducibleRep g n d}

/-- A representation that is determined up to conjugation and twist. -/
theorem IsHandleRep.exists_twistRep_conjugate (hd : d.val.Coprime n) (hρ : IsHandleRep i ρ)
    (hρ₀ : IsHandleRep i ρ₀) : ∃ χ k, twistRep χ (conjugate k ρ₀) = ρ ∧
      k * tuple ρ₀ (i, 0) * k⁻¹ = tuple ρ (i, 0) := by
  have : NeZero n := ⟨ρ.2.1.ne'⟩
  obtain ⟨k, hk0, hk1⟩ := (hρ.isHeisenbergPair hd).exists_conj (hρ₀.isHeisenbergPair hd)
  have h0 : (specialUnitaryCentre n 0).1 = 1 := Subtype.ext (by
    show Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    simp)
  have h1 : ∀ x : Fin g × Fin 2, ∃ j : ZMod n,
      (specialUnitaryCentre n j).1 * (k * tuple ρ₀ x * k⁻¹) = tuple ρ x := fun x => by
    by_cases hx : x.1 = i
    · obtain ⟨i', b⟩ := x
      obtain rfl : i' = i := hx
      refine ⟨0, ?_⟩
      rw [h0, one_mul]
      fin_cases b
      · exact hk0
      · exact hk1
    · obtain ⟨a, ha⟩ := hρ x hx
      obtain ⟨b, hb⟩ := hρ₀ x hx
      refine ⟨a - b, ?_⟩
      rw [ha, hb, Subgroup.mem_center_iff.1 (specialUnitaryCentre n b).2 k, mul_inv_cancel_right,
        ← Subgroup.coe_mul, ← specialUnitaryCentre_add, sub_add_cancel]
  choose χ hχ using h1
  refine ⟨χ, k, injective_tuple (funext fun x => ?_), hk0⟩
  rw [tuple_twistRep]
  exact hχ x

/-- The directions that commute with one generator of the handle at one point determine those at
all points. -/
theorem IsHandleRep.isFlatVelocity_of_commute (hd : d.val.Coprime n) (hρ₀ : IsHandleRep i ρ₀)
    (h : ∀ c ∈ sideCocycles i ρ₀, (∀ x, (tuple ρ₀ (i, 0)).1 * c.1 (FreeGroup.of x) =
      c.1 (FreeGroup.of x) * (tuple ρ₀ (i, 0)).1) → IsFlatVelocity Q l ρ₀ c.1)
    (hρ : IsHandleRep i ρ) {c : ρ.tangentCocycles} (hc : c ∈ sideCocycles i ρ)
    (hcA : ∀ x, (tuple ρ (i, 0)).1 * c.1 (FreeGroup.of x) =
      c.1 (FreeGroup.of x) * (tuple ρ (i, 0)).1) : IsFlatVelocity Q l ρ c.1 := by
  obtain ⟨χ, k, rfl, hk⟩ := hρ.exists_twistRep_conjugate hd hρ₀
  have hkk : k.1 * star k.1 = 1 := congrArg Subtype.val (mul_inv_cancel k)
  have hkk' : star k.1 * k.1 = 1 := congrArg Subtype.val (inv_mul_cancel k)
  have hV : ∀ x, (cocycleValue (conjugateCocycle k⁻¹ c) (FreeGroup.of x)).1 =
      star k.1 * c.1 (FreeGroup.of x) * k.1 := fun x => by
    show star k.1 * _ * star (star k.1) = _
    rw [star_star]
  obtain ⟨c₀, hc₀⟩ := hρ₀.exists_cocycle
    (V := fun x => cocycleValue (conjugateCocycle k⁻¹ c) (FreeGroup.of x)) fun b =>
      Subtype.ext (by rw [hV, hc b, mul_zero, zero_mul]; rfl)
  have hc₀' : ∀ x, c₀.1 (FreeGroup.of x) = star k.1 * c.1 (FreeGroup.of x) * k.1 := fun x =>
    (congrArg Subtype.val (hc₀ x)).trans (hV x)
  have hA : k.1 * (tuple ρ₀ (i, 0)).1 = (tuple (twistRep χ (conjugate k ρ₀)) (i, 0)).1 * k.1 :=
    congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 hk)
  refine ((h c₀ (fun b => by rw [hc₀', hc b, mul_zero, zero_mul]) fun x => ?_).conjugate k
    |>.twist χ).of_eq fun x => ?_
  · set A := (tuple (twistRep χ (conjugate k ρ₀)) (i, 0)).1
    have h1 : (tuple ρ₀ (i, 0)).1 = star k.1 * A * k.1 := by
      rw [mul_assoc, ← hA, ← mul_assoc, hkk', one_mul]
    rw [hc₀', h1]
    calc star k.1 * A * k.1 * (star k.1 * c.1 (FreeGroup.of x) * k.1) =
        star k.1 * A * (k.1 * star k.1) * c.1 (FreeGroup.of x) * k.1 := by
          simp only [mul_assoc]
      _ = star k.1 * c.1 (FreeGroup.of x) * (k.1 * star k.1) * A * k.1 := by
        rw [hkk, mul_one, mul_one, mul_assoc (star k.1), hcA, ← mul_assoc]
      _ = _ := by simp only [mul_assoc]
  · rw [hc₀']
    calc k.1 * (star k.1 * c.1 (FreeGroup.of x) * k.1) * star k.1 =
        k.1 * star k.1 * c.1 (FreeGroup.of x) * (k.1 * star k.1) := by simp only [mul_assoc]
      _ = _ := by rw [hkk, one_mul, mul_one]

/-- A cocycle that vanishes on the handle vanishes at the quotients of its generators. -/
theorem apply_mul_inv_of_mem_sideCocycles {c : ρ.tangentCocycles} (hc : c ∈ sideCocycles i ρ)
    (b b' : Fin 2) : c.1 (FreeGroup.of (i, b) * (FreeGroup.of (i, b'))⁻¹) = 0 := by
  have h0 : ∀ b, cocycleValue c (FreeGroup.of (i, b)) = 0 := fun b => Subtype.ext (hc b)
  have h1 := cocycleValue_mul c (FreeGroup.of (i, b)) (FreeGroup.of (i, b'))⁻¹
  rw [Goldman.cocycle_inv (cocycleValue_mul c), h0, h0, map_zero, neg_zero, map_zero,
    add_zero] at h1
  exact congrArg Subtype.val h1

/-- **A Dehn twist of the handle** changes the values on the handle, and no velocity. -/
theorem IsHandleRep.exists_handleTwist (hρ : IsHandleRep i ρ) (b : Fin 2)
    {c : ρ.tangentCocycles} (hc : c ∈ sideCocycles i ρ) : ∃ ρ' : IrreducibleRep g n d,
      IsHandleRep i ρ' ∧ tuple ρ' (i, b) = tuple ρ (i, b) * tuple ρ (i, b + 1) ∧
      tuple ρ' (i, b + 1) = tuple ρ (i, b + 1) ∧ ∃ c' ∈ sideCocycles i ρ',
        (∀ x, c'.1 (FreeGroup.of x) = c.1 (FreeGroup.of x)) ∧
          (IsFlatVelocity Q l ρ' c'.1 → IsFlatVelocity Q l ρ c.1) := by
  obtain ⟨α, hα, hα'⟩ := Faithful.exists_handleTwist i b
  have hb : (i, b + 1) ≠ (i, b) := fun h => by
    have := congrArg Prod.snd h
    fin_cases b <;> simp at this
  have h1 : ∀ x, (tuple (precompRep α ρ) x).1 = ρ.holonomy (Function.update FreeGroup.of (i, b)
      (FreeGroup.of (i, b) * FreeGroup.of (i, b + 1)) x) := fun x =>
    (values_tuple (precompRep α ρ) x).trans (holonomy_precompRep (hα x).symm ρ)
  have h2 : ∀ x, x ≠ (i, b) → tuple (precompRep α ρ) x = tuple ρ x := fun x hx =>
    Subtype.ext (by rw [h1, Function.update_of_ne hx, ← values_tuple]; rfl)
  have hρ' : IsHandleRep i (precompRep α ρ) := fun x hx => by
    rw [h2 x fun h => hx (congrArg Prod.fst h)]
    exact hρ x hx
  obtain ⟨c', hc'⟩ := hρ'.exists_cocycle (V := fun x => cocycleValue c (FreeGroup.of x))
    fun b => Subtype.ext (hc b)
  have hc'' : ∀ x, c'.1 (FreeGroup.of x) = c.1 (FreeGroup.of x) := fun x =>
    congrArg Subtype.val (hc' x)
  have hs : c' ∈ sideCocycles i (precompRep α ρ) := fun b => (hc'' _).trans (hc b)
  refine ⟨precompRep α ρ, hρ', Subtype.ext ?_, h2 _ hb, c', hs, hc'', fun h => ?_⟩
  · rw [h1, Function.update_self, ρ.holonomy_mul, ← values_tuple, ← values_tuple]
    rfl
  · obtain ⟨c₂, h3, h4⟩ := h.precomp α⁻¹
    have e : precompRep α⁻¹ (precompRep α ρ) = ρ := Subtype.ext (by
      show (α⁻¹)⁻¹ • α⁻¹ • ρ.1 = ρ.1
      rw [inv_smul_smul])
    rw [e] at h3
    refine h3.of_eq fun x => ?_
    rw [h4 _ _ (hα' x).symm]
    by_cases hx : x = (i, b)
    · subst hx
      rw [Function.update_self, apply_mul_inv_of_mem_sideCocycles hs, hc b]
    · rw [Function.update_of_ne hx, hc'']

/-- The subtractive algorithm of Euclid. -/
theorem euclid_induction {E : ℕ → ℕ → Prop} {n : ℕ} (h0 : ∀ j, E j 0)
    (h1 : ∀ j k, E j k → E (j + k) k) (h2 : ∀ j k, E j k → E j (j + k))
    (hn : ∀ k, E (n * k) k → E 0 k) (hn0 : 0 < n) (j k : ℕ) : E j k := by
  induction hN : j + k using Nat.strong_induction_on generalizing j k with
  | _ N ih =>
    subst hN
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h0 j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hn k ?_
      have h3 : ∀ m, E ((m + 1) * k) k := fun m => by
        induction m with
        | zero => simpa using h2 k 0 (h0 k)
        | succ m ihm =>
          rw [add_mul, one_mul]
          exact h1 _ _ ihm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      exact h3 m
    rcases le_total k j with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact h1 j k (ih _ (by omega) j k rfl)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact h2 j k (ih _ (by omega) j k rfl)

/-- The leading terms vanish in all directions that have a velocity in one line of the adjoint
representation of the handle. -/
theorem IsHandleRep.isFlatVelocity_of_isSkewMultiple (hd : d.val.Coprime n)
    (hρ₀ : IsHandleRep i ρ₀)
    (h : ∀ c ∈ sideCocycles i ρ₀, (∀ x, (tuple ρ₀ (i, 0)).1 * c.1 (FreeGroup.of x) =
      c.1 (FreeGroup.of x) * (tuple ρ₀ (i, 0)).1) → IsFlatVelocity Q l ρ₀ c.1)
    (hρ : IsHandleRep i ρ) {c : ρ.tangentCocycles} (hc : c ∈ sideCocycles i ρ) (j k : ℕ)
    (hcA : ∀ x, IsSkewMultiple ((tuple ρ (i, 0)).1 ^ j * (tuple ρ (i, 1)).1 ^ k)
      (c.1 (FreeGroup.of x))) : IsFlatVelocity Q l ρ c.1 := by
  refine euclid_induction (E := fun j k => ∀ ρ : IrreducibleRep g n d, IsHandleRep i ρ →
    ∀ c ∈ sideCocycles i ρ, (∀ x, IsSkewMultiple ((tuple ρ (i, 0)).1 ^ j * (tuple ρ (i, 1)).1 ^ k)
      (c.1 (FreeGroup.of x))) → IsFlatVelocity Q l ρ c.1) (n := n) (fun j ρ hρ c hc hcA => ?_)
    (fun j k ih ρ hρ c hc hcA => ?_) (fun j k ih ρ hρ c hc hcA => ?_)
    (fun k ih ρ hρ c hc hcA => ih ρ hρ c hc fun x => ?_) ρ.2.1 j k ρ hρ c hc hcA
  · refine IsHandleRep.isFlatVelocity_of_commute hd hρ₀ h hρ hc fun x => ?_
    obtain ⟨a, ha⟩ := hcA x
    have h1 : Commute (tuple ρ (i, 0)).1 (star (tuple ρ (i, 0)).1) :=
      (su_mul_star _).trans (su_star_mul _).symm
    rw [ha, pow_zero, mul_one, star_smul, star_pow]
    exact (((Commute.refl _).pow_right j).smul_right a).sub_right ((h1.pow_right j).smul_right _)
  · obtain ⟨ρ', hρ', h0, h1, c', hc', he, hi⟩ := hρ.exists_handleTwist (Q := Q) (l := l) 1 hc
    obtain ⟨u, hu⟩ := (hρ.isHeisenbergPair hd).exists_pow_mul_pow_eq_swap k
    refine hi (ih ρ' hρ' c' hc' fun x => IsSkewMultiple.of_smul (u := u) ?_)
    have h2 := hcA x
    rw [pow_add, mul_assoc, hu, mul_smul_comm] at h2
    rw [he, show tuple ρ' (i, 0) = tuple ρ (i, 0) from h1, h0]
    exact h2
  · obtain ⟨ρ', hρ', h0, h1, c', hc', he, hi⟩ := hρ.exists_handleTwist (Q := Q) (l := l) 0 hc
    obtain ⟨u, hu⟩ := (hρ.isHeisenbergPair hd).exists_pow_mul_pow_eq j
    refine hi (ih ρ' hρ' c' hc' fun x => IsSkewMultiple.of_smul (u := u) ?_)
    have h2 := hcA x
    rw [pow_add, ← mul_assoc, hu, smul_mul_assoc] at h2
    rw [he, show tuple ρ' (i, 1) = tuple ρ (i, 1) from h1, h0]
    exact h2
  · refine IsSkewMultiple.of_smul (u := ((-(-1) ^ n : ℂ) ^ k)⁻¹) ?_
    rw [pow_mul, (hρ.isHeisenbergPair hd).pow_eq, _root_.smul_pow, one_pow, smul_mul_assoc,
      smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (by simp)))),
      one_smul, ← pow_zero (tuple ρ (i, 0)).1]
    exact hcA x

/-- **The leading terms at a Heisenberg point vanish** as soon as they vanish in the directions that
commute with one generator of the handle. -/
theorem IsHandleRep.isFlatDirection (hd : d.val.Coprime n) (hρ : IsHandleRep i ρ)
    (h : ∀ c ∈ sideCocycles i ρ, (∀ x, (tuple ρ (i, 0)).1 * c.1 (FreeGroup.of x) =
      c.1 (FreeGroup.of x) * (tuple ρ (i, 0)).1) → IsFlatVelocity Q l ρ c.1)
    (w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    letI := Q.charted
    IsFlatDirection (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli l ρ.toModuli w := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) ρ
  have hflat : ∀ c : ρ.tangentCocycles, IsFlatVelocity Q l ρ c.1 →
      IsFlatDirection (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli l ρ.toModuli
        (L c) := by
    rintro c ⟨γ, hγ, h0, hv, h⟩
    rwa [hL.mfderiv_eq γ hγ h0, show hγ.velocityCocycle h0 = c from Subtype.ext hv] at h
  obtain ⟨c, hc, rfl⟩ := hρ.exists_eq hL w
  choose N hN hN0 hNs using fun x => (hρ.isHeisenbergPair hd).exists_skew_sum
    (cocycleValue c (FreeGroup.of x)).2.1 (cocycleValue c (FreeGroup.of x)).2.2
  choose C hC using fun p => hρ.exists_cocycle (V := fun x => if x.1 = i then 0 else
    ⟨N x p, (hN x p).star_eq, hN0 x p⟩) fun b => by simp
  have hC' : ∀ p x, x.1 ≠ i → (C p).1 (FreeGroup.of x) = N x p := fun p x hx =>
    (congrArg Subtype.val (hC p x)).trans (by simp [hx])
  have hCi : ∀ p, C p ∈ sideCocycles i ρ := fun p b =>
    (congrArg Subtype.val (hC p (i, b))).trans (by simp)
  have e : ∑ p, C p = c := tangentCocycles_ext fun x => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    by_cases hx : x.1 = i
    · obtain ⟨i', b⟩ := x
      obtain rfl : i' = i := hx
      exact (Finset.sum_eq_zero fun p _ => hCi p b).trans (hc b).symm
    · exact (Finset.sum_congr rfl fun p _ => hC' p x hx).trans (hNs x)
  rw [← e, map_sum]
  refine Finset.sum_induction _ _ (fun a b ha hb => ?_) ?_ fun p _ => hflat _
    (hρ.isFlatVelocity_of_isSkewMultiple hd h hρ (hCi p) p.1 p.2 fun x => ?_)
  · simpa using ha.smul_add hb 1
  · simpa using hflat 0 (h 0 (zero_mem _) fun x => by simp)
  · by_cases hx : x.1 = i
    · obtain ⟨i', b⟩ := x
      obtain rfl : i' = i := hx
      exact ⟨0, by rw [hCi p b]; simp⟩
    · rw [hC' p x hx]
      exact hN x p

/-- Conjugation with a value on the handle is a twist. -/
theorem IsHandleRep.exists_twistRep_eq (hρ : IsHandleRep i ρ) (b : Fin 2) :
    ∃ χ, twistRep χ ρ = conjugate (tuple ρ (i, b)) ρ := by
  have : NeZero n := ⟨ρ.2.1.ne'⟩
  have hz := fun j => Subgroup.mem_center_iff.1 (specialUnitaryCentre n j).2
  have h0 : (specialUnitaryCentre n 0).1 = 1 := Subtype.ext (by
    show Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    simp)
  have hinv : ((specialUnitaryCentre n d).1)⁻¹ = (specialUnitaryCentre n (-d)).1 := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← Subgroup.coe_mul, ← specialUnitaryCentre_add, neg_add_cancel, h0]
  have h1 : ∀ x : Fin g × Fin 2, ∃ j : ZMod n, (specialUnitaryCentre n j).1 * tuple ρ x =
      tuple ρ (i, b) * tuple ρ x * (tuple ρ (i, b))⁻¹ := fun x => by
    by_cases hx : x.1 = i
    · obtain ⟨i', b'⟩ := x
      obtain rfl : i' = i := hx
      by_cases hb : b' = b
      · subst hb
        exact ⟨0, by rw [h0, one_mul, mul_inv_cancel_right]⟩
      · have h2 := hρ.commutator_eq
        fin_cases b <;> fin_cases b' <;> first | exact absurd rfl hb | skip
        · exact ⟨d, by rw [← h2]; exact inv_mul_cancel_right _ _⟩
        · exact ⟨-d, by rw [← hinv, ← h2, commutatorElement_inv]; exact inv_mul_cancel_right _ _⟩
    · obtain ⟨j, hj⟩ := hρ x hx
      exact ⟨0, by rw [h0, one_mul, hj, hz j, mul_inv_cancel_right]⟩
  choose χ hχ using h1
  refine ⟨χ, injective_tuple (funext fun x => ?_)⟩
  rw [tuple_twistRep]
  exact hχ x

/-- **Invariant vector fields vanish at the Heisenberg points.** -/
theorem IsHandleRep.field_eq_zero (hρ : IsHandleRep i ρ)
    {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : letI := Q.charted
      ∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m)) :
    X ρ.toModuli = 0 := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg ρ
  obtain ⟨c, hc, hcX⟩ := hρ.exists_eq hL (X ρ.toModuli)
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  have hd : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 := fun γ hγ =>
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
  have hX0 : (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = X (γ 0).toModuli := by
    rw [← hcX, hL.mfderiv_eq γ hγ rfl]
    exact congrArg L (Subtype.ext hv)
  -- the twisted and the conjugate curve have the same tangent vector
  have key : ∀ b x, (tuple (γ 0) (i, b)).1 * c.1 (FreeGroup.of x) * star (tuple (γ 0) (i, b)).1 =
      c.1 (FreeGroup.of x) := fun b x => by
    obtain ⟨χ, hχ⟩ := hρ.exists_twistRep_eq b
    set k := tuple (γ 0) (i, b)
    obtain ⟨L₁, hL₁⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (conjugate k (γ 0))
    have h1 := hL₁.mfderiv_eq _ (isSmoothRepCurve_conjugate hγ k) rfl
    have h2 := hL₁.mfderiv_eq _ (isSmoothRepCurve_twistRep χ hγ) hχ
    have hρ₁ : IsHandleRep i (conjugate k (γ 0)) := fun x hx => by
      obtain ⟨j, hj⟩ := hρ x hx
      refine ⟨j, ?_⟩
      show k * tuple (γ 0) x * k⁻¹ = _
      rw [hj, Subgroup.mem_center_iff.1 (specialUnitaryCentre n j).2 k, mul_inv_cancel_right]
    have h3 : L₁ ((isSmoothRepCurve_conjugate hγ k).velocityCocycle rfl) =
        L₁ ((isSmoothRepCurve_twistRep χ hγ).velocityCocycle hχ) := by
      have h4 := mfderiv_twistModuli χ rfl ((IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff
        hg (γ 0).toModuli).mdifferentiableAt (by simp)) (hd γ hγ)
      rw [hX0] at h4
      have h5 : X (twistModuli χ (γ 0).toModuli) = X (γ 0).toModuli := by
        rw [← toModuli_twistRep, hχ, toModuli_conjugate]
      rw [← h1, ← h2]
      refine Eq.trans ?_ (((hX χ _).trans h5).symm.trans h4)
      exact (congrArg (fun F : ℝ → irreducibleModuli g n d => (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0
        (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))))
          (funext fun t => toModuli_conjugate k (γ t))).trans hX0
    have h4 : ∀ x, velocity (fun t => conjugate k (γ t)) x = k.1 * c.1 x * star k.1 := fun x => by
      rw [velocity_conjugate hγ, hv]
    have h5 : velocity (fun t => twistRep χ (γ t)) = c.1 := (velocity_twistRep_eq χ γ).trans hv
    have h6 := hρ₁.injective_domRestrict hL₁
      (a₁ := ⟨_, fun b => (h4 _).trans (by rw [hc b, mul_zero, zero_mul])⟩)
      (a₂ := ⟨_, fun b => (congrFun h5 _).trans (hc b)⟩) h3
    have h7 := congrFun (congrArg (fun c => c.1.1) h6) (FreeGroup.of x)
    exact (h4 _).symm.trans (h7.trans (congrFun h5 _))
  suffices h : c = 0 by rw [← hcX, h, map_zero]
  refine tangentCocycles_ext fun x => congrArg Subtype.val (hρ.eq_zero_of_fixed
    (X := cocycleValue c (FreeGroup.of x)) fun b => Subtype.ext ?_)
  show (γ 0).holonomy _ * _ * star ((γ 0).holonomy _) = _
  rw [← values_tuple]
  exact key b x

section Heisenberg

variable [NeZero n] {k : Fin g}

/-- A Heisenberg representation is central on all handles but one. -/
theorem IsHeisenberg.isHandleRep (hρ : IsHeisenberg k ρ) : IsHandleRep k ρ := fun x hx => by
  obtain ⟨c, hc⟩ := hρ.exists_scalar x (fun h => hx (by rw [h])) fun h => hx (by rw [h])
  have h1 : (tuple ρ x).1 = c • 1 := (values_tuple ρ x).trans hc
  have h2 : c ^ n = 1 := by
    have h3 := (mem_specialUnitaryGroup_iff.1 (tuple ρ x).2).2
    rwa [h1, det_smul, det_one, mul_one, Fintype.card_fin] at h3
  obtain ⟨j, hj, rfl⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one h2
  refine ⟨j, Subtype.ext (h1.trans ?_)⟩
  show _ = Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [ZMod.val_natCast_of_lt hj, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- What commutes with the clock matrix is diagonal. -/
theorem IsHeisenberg.eq_diagonal (hd : d.val.Coprime n) (hρ : IsHeisenberg k ρ)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : (tuple ρ (k, 0)).1 * M = M * (tuple ρ (k, 0)).1) :
    M = diagonal fun j => M j j := by
  obtain ⟨c, hc⟩ := hρ.exists_clock
  have h1 : (tuple ρ (k, 0)).1 =
      c • diagonal fun j => (ZMod.toCircle (d * ZMod.finEquiv n j) : ℂ) :=
    (values_tuple ρ _).trans hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 := su_mul_star (tuple ρ (k, 0))
    rw [h1, zero_smul, zero_mul] at h2
    have : Nonempty (Fin n) := ⟨0⟩
    exact zero_ne_one h2
  rw [h1, smul_mul_assoc, mul_smul_comm] at hM
  have h2 := smul_right_injective _ hc0 hM
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ hij]
  have h3 := congrFun (congrFun h2 i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, _root_.mul_comm] at h3
  by_contra h0
  have h4 := ZMod.injective_toCircle (Circle.coe_injective (mul_left_cancel₀ h0 h3))
  have hu : IsUnit d := by
    rw [← ZMod.natCast_zmod_val d]
    exact (ZMod.isUnit_iff_coprime _ _).2 hd
  exact hij ((ZMod.finEquiv n).injective (hu.mul_left_cancel h4))

/-- **Invariant vector fields at a Heisenberg point.** When for every point of Teichmüller space the
invariant holomorphic vector fields vanish to the order `l` along the torus through a Heisenberg
representation, their leading terms at this representation are zero. -/
theorem IsHeisenberg.leadingTerm_eq_zero (hd : d.val.Coprime n) (hρ : IsHeisenberg k ρ)
    {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
    (H : letI := Q.charted
      ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
        ∃ (ι : RelatorGroup g →* SL(2, ℝ)) (_ : IsProperCocompact ι) (T : InducedTorus ι σ ρ),
          ∀ X, IsHolomorphicField (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X →
            (∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m)) →
              ∀ a, HasZeroOfOrder (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X l
                (T.rep a).toModuli)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : letI := Q.charted
      IsHolomorphicField (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X)
    (hXχ : letI := Q.charted
      ∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m))
    (v : Fin l → EuclideanSpace ℝ (Fin (moduliDim g n))) :
    letI := Q.charted
    leadingTerm (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X l ρ.toModuli v = 0 := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  cases l with
  | zero =>
    obtain ⟨ι, -, T, hT⟩ := H h hh
    have h0 := hT X hX hXχ 0
    rw [T.rep_zero] at h0
    rw [leadingTerm_zero hX h0, hρ.isHandleRep.field_eq_zero hXχ]
  | succ l =>
    refine (hρ.isHandleRep.isFlatDirection (Q := Q) (l := l) hd (fun c hc hcA => ?_) (v 0) ⟨h, hh⟩ X
      ⟨hX, hXχ⟩).2 v rfl
    obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg ρ
    obtain ⟨γ, hγ, h0, hv⟩ := exists_curve ρ c
    refine ⟨γ, hγ, h0, hv, fun h X hX => ?_⟩
    obtain ⟨ι, hι, T, hT⟩ := H h.1 h.2
    have h1 := hT X hX.1 hX.2
    refine ⟨T.rep_zero ▸ h1 0, fun v hv0 => ?_⟩
    obtain ⟨a, ha⟩ := T.exists_mfderiv_eq hι Q.smooth_iff hg hL
      fun x => ⟨_, hρ.eq_diagonal hd (hcA x)⟩
    have h2 : v 0 = L c := hv0.trans ((hL.mfderiv_eq γ hγ h0).trans (congrArg L (Subtype.ext hv)))
    have h3 := leadingTerm_eq_zero_of_family hX.1
      ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
        (T.isSmoothFamilyAt 0)).mdifferentiableAt (by simp)) (.of_forall h1) (h2.trans ha.symm)
    rwa [T.rep_zero] at h3

end Heisenberg

end FurtherTheory.Faithful

end

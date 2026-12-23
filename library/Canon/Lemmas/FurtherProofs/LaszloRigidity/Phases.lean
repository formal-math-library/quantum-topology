/-
The phases of the permuted forms of a surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPoint
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.IntegralForms

/-!
# The phases of permuted forms

The surface group permutes the components of forms by rotations.  Two components are equal when
their phases agree on the kernel of the rotations.  The phases at the generators of all handles but
one are arbitrary, so the forms with two equal components have codimension at least two, unless the
surface has genus two and there are two components.

## Main definition

* `LaszloRigidity.equalForms`: the forms with two equal components.

## Main results

* `LaszloRigidity.eq_of_formPhase_eq`: the phases determine the components.
* `LaszloRigidity.exists_cocycle`: cocycles with prescribed values.
* `LaszloRigidity.exists_form_sub_eq`: forms with prescribed phases.
* `LaszloRigidity.exists_surjective_phaseDifference`: independent differences of phases.
* `LaszloRigidity.finrank_equalForms`: the codimension.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups commutatorElement

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {i j : Fin n}

/-- Two components of a permuted form are equal when they have the same phases on the kernel of the
permutations. -/
theorem eq_of_formPhase_eq (h : IsProperCocompact ι) {q : permutedForms ι σ}
    (hq : ∀ γ, σ γ = 1 → formPhase q γ i = formPhase q γ j) (z : ℂ) : q.1 z i = q.1 z j := by
  obtain ⟨r, γ, θ, -, hθ⟩ := exists_integral_differentials (isProperCocompact_comp_subtype h σ.ker)
  let φ : differentials (ι.comp σ.ker.subtype) := ⟨fun z => -I * (q.1 z i - q.1 z j),
    ((differentiableOn_component q i).sub (differentiableOn_component q j)).const_mul _,
    fun γ z hz => by
      have h1 := q.2.2.2.1 γ z hz
      rw [MonoidHom.mem_ker.1 γ.2] at h1
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, Equiv.Perm.one_apply] at h1 ⊢
      rw [h1, h1]
      ring, fun z hz => by simp only [q.2.2.2.2 z hz, Pi.zero_apply, sub_self, mul_zero]⟩
  have hφ : ∀ z ∈ upperHalfPlaneSet, primitive φ z = -I * (potential q z i - potential q z j) :=
    fun z hz => eqOn_of_hasDerivAt (fun z hz => hasDerivAt_primitive φ hz)
      (fun z hz => ((hasDerivAt_potential q hz i).sub (hasDerivAt_potential q hz j)).const_mul _)
      (by simp [primitive_I, potential_I]) hz
  have h0 : φ = 0 := by
    rw [hθ φ]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := hq (γ k) (γ k).2
    rw [formPhase, formPhase] at h1
    have h2 : (primitive φ (moebius (ι.comp σ.ker.subtype (γ k)) I)).re = 0 := by
      rw [hφ _ (moebius_mem _ (by simp [upperHalfPlaneSet]))]
      simp only [neg_mul, neg_re, I_mul_re, neg_neg, sub_im]
      exact sub_eq_zero.2 (mul_left_cancel₀ two_ne_zero h1)
    rw [h2, ofReal_zero, zero_smul]
  have h1 := congrFun (congrArg Subtype.val h0) z
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 I_ne_zero))

/-- Permutations act on real vectors. -/
def permuteVector (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Multiplicative (Fin n → ℝ)) where
  toFun s :=
    { toFun := fun f => .ofAdd fun j => f.toAdd (s⁻¹ j)
      invFun := fun f => .ofAdd fun j => f.toAdd (s j)
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun s t => by ext; simp

/-- A homomorphism is trivial on the relator if the values on the two generators of each handle
commute. -/
theorem map_surfaceWord_eq_one_of_commute {A : Type*} [Group A]
    (F : FreeGroup (Fin g × Fin 2) →* A)
    (hF : ∀ i, Commute (F (FreeGroup.of (i, 0))) (F (FreeGroup.of (i, 1)))) :
    F (FreeGroup.mk (surfaceWord g)) = 1 := by
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  rw [Function.comp_apply, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.2 (hF i)

/-- When the values on the two generators of each other handle commute, the value at the relator is
the commutator of the values on the generators of the handle `k`. -/
theorem map_surfaceWord_eq_commutator {A : Type*} [Group A] (F : FreeGroup (Fin g × Fin 2) →* A)
    (k : Fin g)
    (hF : ∀ i, i ≠ k → Commute (F (FreeGroup.of (i, 0))) (F (FreeGroup.of (i, 1)))) :
    F (FreeGroup.mk (surfaceWord g)) = ⁅F (FreeGroup.of (k, 0)), F (FreeGroup.of (k, 1))⁆ := by
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn,
    List.ofFn_eq_map, List.prod_map_eq_pow_single k _ fun i hi _ => ?_,
    List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange k), pow_one,
    Function.comp_apply, map_commutatorElement]
  rw [Function.comp_apply, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.2 (hF i hi)

/-- **Cocycles with prescribed values** at the generators exist when the values are compatible with
the commutators of the handles. -/
theorem exists_cocycle (σ : RelatorGroup g →* Equiv.Perm (Fin n)) (u : Fin g × Fin 2 → Fin n → ℝ)
    (hu : ∀ i, Commute
      (⟨.ofAdd (u (i, 0)), σ (PresentedGroup.of (i, 0))⟩ :
        Multiplicative (Fin n → ℝ) ⋊[permuteVector n] Equiv.Perm (Fin n))
      ⟨.ofAdd (u (i, 1)), σ (PresentedGroup.of (i, 1))⟩) :
    ∃ θ : RelatorGroup g → Fin n → ℝ, (∀ y, θ (PresentedGroup.of y) = u y) ∧
      ∀ γ δ j, θ (γ * δ) (σ γ j) = θ γ (σ γ j) + θ δ j := by
  let F : RelatorGroup g →* Multiplicative (Fin n → ℝ) ⋊[permuteVector n] Equiv.Perm (Fin n) :=
    PresentedGroup.toGroup (f := fun y => ⟨.ofAdd (u y), σ (PresentedGroup.of y)⟩) (by
      rintro _ rfl
      refine map_surfaceWord_eq_one_of_commute _ fun i => ?_
      simpa only [FreeGroup.lift_apply_of] using hu i)
  have hF : ∀ γ, (F γ).right = σ γ := DFunLike.congr_fun (PresentedGroup.ext
    (φ := SemidirectProduct.rightHom.comp F) fun y => by simp [F, PresentedGroup.toGroup.of])
  refine ⟨fun γ => (F γ).left.toAdd, fun y => ?_, fun γ δ j => ?_⟩
  · simp only [F, PresentedGroup.toGroup.of, toAdd_ofAdd]
  simp only [map_mul, SemidirectProduct.mul_left, hF]
  exact congrArg ((F γ).left.toAdd (σ γ j) + (F δ).left.toAdd ·) (Equiv.symm_apply_apply _ _)

/-- The sums of the values of a cocycle vanish when those at the generators do. -/
theorem sum_cocycle_eq_zero {θ : RelatorGroup g → Fin n → ℝ}
    (hθ : ∀ γ δ j, θ (γ * δ) (σ γ j) = θ γ (σ γ j) + θ δ j)
    (h0 : ∀ y, ∑ j, θ (PresentedGroup.of y) j = 0) (γ : RelatorGroup g) : ∑ j, θ γ j = 0 := by
  let f : RelatorGroup g →* Multiplicative ℝ := MonoidHom.mk' (fun γ => .ofAdd (∑ j, θ γ j))
    fun γ δ => by
      rw [← Equiv.sum_comp (σ γ), ← Equiv.sum_comp (σ γ) (θ γ), ← ofAdd_add,
        ← Finset.sum_add_distrib]
      exact congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun j _ => hθ γ δ j)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (PresentedGroup.ext (φ := f) (ψ := 1)
    fun y => congrArg Multiplicative.ofAdd (h0 y)) γ)

/-- **Permuted forms with prescribed phases**: the differences of the phases at the generators that
do not move the components are arbitrary on all handles but one. -/
theorem exists_form_sub_eq (h : IsProperCocompact ι) (k : Fin g)
    (hσ : ∀ i x, i ≠ k → σ (PresentedGroup.of (i, x)) = 1)
    (hk : Commute (σ (PresentedGroup.of (k, 0))) (σ (PresentedGroup.of (k, 1))))
    (u : Fin g × Fin 2 → Fin n → ℝ) :
    ∃ q : permutedForms ι σ, ∀ i x, i ≠ k → ∀ a b,
      formPhase q (PresentedGroup.of (i, x)) a - formPhase q (PresentedGroup.of (i, x)) b =
        u (i, x) a - u (i, x) b := by
  obtain ⟨θ, hθ, hθm⟩ := exists_cocycle σ
    (fun y => if y.1 = k then 0 else fun j => u y j - (∑ l, u y l) / n) fun i => by
      by_cases hi : i = k
      · subst hi
        simp only [if_true]
        exact SemidirectProduct.ext (by simp) hk
      · simp only [if_neg hi, hσ i _ hi]
        exact SemidirectProduct.ext (by simp [mul_comm]) rfl
  obtain ⟨q, δ, hq⟩ := exists_formPhase_eq (σ := σ) h (θ := θ) (sum_cocycle_eq_zero hθm fun y => by
    rw [hθ]
    split_ifs
    · simp
    · rcases n.eq_zero_or_pos with rfl | hn
      · exact Fintype.sum_empty _
      · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self]) hθm
  refine ⟨q, fun i x hi a b => ?_⟩
  have h2 := hq (PresentedGroup.of (i, x))
  simp only [hσ i x hi, Equiv.Perm.one_apply, sub_self, add_zero, hθ, if_neg hi] at h2
  rw [h2, h2]
  ring

/-- A complex subspace on which three independent real functionals vanish has codimension at least
two. -/
theorem finrank_add_two_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {W : Submodule ℂ V} {Φ : V →ₗ[ℝ] Fin 3 → ℝ} (hΦ : Surjective Φ) (hW : ∀ v ∈ W, Φ v = 0) :
    Module.finrank ℂ W + 2 ≤ Module.finrank ℂ V := by
  have := FiniteDimensional.complexToReal V
  have h1 := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hΦ, finrank_top, Module.finrank_fin_fun,
    finrank_real_of_complex] at h1
  have h2 : Module.finrank ℝ W ≤ Module.finrank ℝ Φ.ker :=
    Submodule.finrank_mono (s := W.restrictScalars ℝ) (t := Φ.ker) fun v hv => hW v hv
  rw [finrank_real_of_complex] at h2
  omega

/-- A vector with two given differences of coordinates. -/
theorem exists_sub_eq {i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j') (hi : i' ≠ i)
    (h : i' ≠ j ∨ j' ≠ i ∧ j' ≠ j) (s t : ℝ) :
    ∃ w : Fin n → ℝ, w i - w j = s ∧ w i' - w j' = t := by
  rcases h with h | ⟨h, h'⟩
  · refine ⟨update (Pi.single i s) i' (t + Pi.single (M := fun _ => ℝ) i s j'), ?_, ?_⟩
    · simp [hi.symm, h.symm, hij.symm]
    · simp [hij'.symm]
  · refine ⟨update (Pi.single i s) j' (-t), ?_, ?_⟩
    · simp [h.symm, h'.symm, hij.symm]
    · simp [hij', hi]

/-! ### Forms with two equal components -/

variable (ι σ) in
/-- The forms whose components `i` and `j` are equal. -/
def equalForms (i j : Fin n) : Submodule ℂ (permutedForms ι σ) where
  carrier := {q | ∀ z, q.1 z i = q.1 z j}
  add_mem' := fun hp hq z => congrArg₂ (· + ·) (hp z) (hq z)
  zero_mem' := fun _ => rfl
  smul_mem' := fun c _ hq z => congrArg (c * ·) (hq z)

/-- Equal components have equal phases. -/
theorem formPhase_eq_of_mem {q : permutedForms ι σ} (hq : q ∈ equalForms ι σ i j)
    (γ : RelatorGroup g) : formPhase q γ i = formPhase q γ j :=
  congrArg (fun c : ℂ => 2 * c.im) (eqOn_of_hasDerivAt (F := fun z => potential q z i)
    (fun _ hz => hasDerivAt_potential q hz i)
    (fun z hz => by rw [hq z]; exact hasDerivAt_potential q hz j)
    ((potential_I q i).trans (potential_I q j).symm)
    (moebius_mem (ι γ) (by simp [upperHalfPlaneSet])))

/-- The difference of two phases as a real functional. -/
def phaseDifference (γ : RelatorGroup g) (i j : Fin n) : permutedForms ι σ →ₗ[ℝ] ℝ where
  toFun q := formPhase q γ i - formPhase q γ j
  map_add' p q := by
    have h := fun k => formPhase_add_smul 1 p q γ k
    simp only [one_smul, one_mul] at h
    rw [h, h]
    ring
  map_smul' a q := by
    have h := fun k => formPhase_add_smul a q 0 γ k
    simp only [add_zero, formPhase_zero] at h
    rw [h, h, RingHom.id_apply, smul_eq_mul, mul_sub]

/-- Only the generator `x` rotates the coordinate lines. -/
theorem rotationHom_of_ne [NeZero n] {x y : Fin g × Fin 2} (hy : y ≠ x) :
    rotationHom n x (PresentedGroup.of y) = 1 :=
  Equiv.ext fun m => (ZMod.finEquiv n).injective (by
    rw [finEquiv_rotationHom, exponentSum_of, if_neg hy, toAdd_one, add_zero, Equiv.Perm.one_apply])

/-- The phases of a conjugate of an element of the kernel of the permutations. -/
theorem formPhase_conj (q : permutedForms ι σ) {γ : RelatorGroup g} (hγ : σ γ = 1)
    (δ : RelatorGroup g) (j : Fin n) : formPhase q (δ⁻¹ * γ * δ) j = formPhase q γ (σ δ j) := by
  have h0 : σ δ⁻¹ (σ δ j) = j := by simp
  have h1 := formPhase_mul q δ⁻¹ (γ * δ) (σ δ j)
  have h2 := formPhase_mul q γ δ (σ δ j)
  have h3 := formPhase_mul q δ⁻¹ δ (σ δ j)
  rw [h0, ← mul_assoc] at h1
  rw [hγ, Equiv.Perm.one_apply] at h2
  rw [h0, inv_mul_cancel, formPhase_one, Pi.zero_apply] at h3
  linarith

/-- **Three elements of the kernel of the rotations** for which the differences of the phases of two
components are independent, unless the genus and the number of components are two. -/
theorem exists_surjective_phaseDifference [NeZero n] (h : IsProperCocompact ι) (hg : 2 ≤ g)
    (hgn : ¬(g = 2 ∧ n = 2)) (x : Fin g × Fin 2) (hij : i ≠ j) :
    ∃ γ : Fin 3 → RelatorGroup g, (∀ l, rotationHom n x (γ l) = 1) ∧
      Surjective (LinearMap.pi fun l => phaseDifference (γ l) i j :
        permutedForms ι (rotationHom n x) →ₗ[ℝ] Fin 3 → ℝ) := by
  have hσ : ∀ i y, i ≠ x.1 → rotationHom n x (PresentedGroup.of (i, y)) = 1 := fun i y hi =>
    rotationHom_of_ne fun h => hi (congrArg Prod.fst h)
  have hex := exists_form_sub_eq (σ := rotationHom n x) h x.1 hσ (Equiv.ext fun m =>
      (ZMod.finEquiv n).injective (by
        simp only [Equiv.Perm.mul_apply, finEquiv_rotationHom]
        ring))
  have hn : 2 ≤ n := by
    have := i.2
    have := j.2
    have := Fin.val_ne_of_ne hij
    omega
  obtain ⟨l, hl⟩ : ∃ l : Fin g, l ≠ x.1 := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne x.1
  -- three functionals with prescribed values
  suffices H : ∃ γ : RelatorGroup g, rotationHom n x γ = 1 ∧
      ∀ t : Fin 3 → ℝ, ∃ q : permutedForms ι (rotationHom n x),
        phaseDifference (PresentedGroup.of (l, 0)) i j q = t 0 ∧
        phaseDifference (PresentedGroup.of (l, 1)) i j q = t 1 ∧ phaseDifference γ i j q = t 2 by
    obtain ⟨γ, h0, hs⟩ := H
    refine ⟨![PresentedGroup.of (l, 0), PresentedGroup.of (l, 1), γ], fun m => ?_, fun t => ?_⟩
    · fin_cases m
      exacts [hσ l 0 hl, hσ l 1 hl, h0]
    · obtain ⟨q, h1, h2, h3⟩ := hs t
      refine ⟨q, funext fun m => ?_⟩
      fin_cases m
      exacts [h1, h2, h3]
  by_cases hn3 : 3 ≤ n
  · set τ := rotationHom n x (PresentedGroup.of x) with hτ
    have hτe : ∀ m, ZMod.finEquiv n (τ m) = ZMod.finEquiv n m + 1 := fun m => by
      rw [hτ, finEquiv_rotationHom, exponentSum_of, if_pos rfl, toAdd_ofAdd]
    have : Fact (1 < n) := ⟨hn⟩
    have h2 : (2 : ZMod n) ≠ 0 := fun h2 => by
      have h3 := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast h2)
      exact absurd (Nat.le_of_dvd two_pos h3) (by omega)
    have hne : ∀ m, τ m ≠ m := fun m hm => by simpa [hm] using hτe m
    refine ⟨(PresentedGroup.of x)⁻¹ * PresentedGroup.of (l, 0) * PresentedGroup.of x, by
      rw [map_mul, map_mul, hσ l 0 hl, mul_one, map_inv, inv_mul_cancel], fun t => ?_⟩
    obtain ⟨w, hw, hw'⟩ := exists_sub_eq hij (τ.injective.ne hij) (hne i) (by
      by_contra! h3
      obtain ⟨h3, h4⟩ := h3
      by_cases h5 : τ j = i
      · have h6 := hτe i
        have h7 := hτe j
        rw [h3] at h6
        rw [h5] at h7
        exact h2 (by linear_combination -h6 - h7)
      · exact hne j (h4 h5)) (t 0) (t 2)
    obtain ⟨q, hq⟩ := hex fun y => if y = (l, 0) then w else Pi.single i (t 1)
    refine ⟨q, ?_, ?_, ?_⟩
    · exact (hq l 0 hl i j).trans (by simpa using hw)
    · exact (hq l 1 hl i j).trans (by simp [hij.symm])
    · refine (congrArg₂ (· - ·) (formPhase_conj q (hσ l 0 hl) _ i)
        (formPhase_conj q (hσ l 0 hl) _ j)).trans ((hq l 0 hl _ _).trans (by simpa using hw'))
  · obtain ⟨l', hl', hll'⟩ : ∃ l' : Fin g, l' ≠ x.1 ∧ l' ≠ l := by
      have h3 : 2 < Fintype.card (Fin g) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨l', hl'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x.1, l})
        (t := Finset.univ) (lt_of_le_of_lt Finset.card_le_two h3)
      exact ⟨l', fun h => hl'.2 (by simp [h]), fun h => hl'.2 (by simp [h])⟩
    refine ⟨PresentedGroup.of (l', 0), hσ l' 0 hl', fun t => ?_⟩
    obtain ⟨q, hq⟩ := hex fun y => Pi.single i (if y = (l, 0) then t 0 else if y = (l, 1) then t 1
      else t 2)
    refine ⟨q, ?_, ?_, ?_⟩
    · exact (hq l 0 hl i j).trans (by simp [hij.symm])
    · exact (hq l 1 hl i j).trans (by simp [hij.symm])
    · exact (hq l' 0 hl' i j).trans (by simp [hij.symm, hll'])

/-- **The forms with two equal components have codimension at least two**, unless the genus and the
number of components are two. -/
theorem finrank_equalForms [NeZero n] (h : IsProperCocompact ι) (hg : 2 ≤ g)
    (hgn : ¬(g = 2 ∧ n = 2)) (x : Fin g × Fin 2) (hij : i ≠ j) :
    Module.finrank ℂ (equalForms ι (rotationHom n x) i j) + 2 ≤
      Module.finrank ℂ (permutedForms ι (rotationHom n x)) := by
  have := finiteDimensional_permutedForms (σ := rotationHom n x) h
  obtain ⟨γ, -, hγ⟩ := exists_surjective_phaseDifference h hg hgn x hij
  exact finrank_add_two_le hγ fun q hq =>
    funext fun l => sub_eq_zero.2 (formPhase_eq_of_mem hq (γ l))

end LaszloRigidity

end

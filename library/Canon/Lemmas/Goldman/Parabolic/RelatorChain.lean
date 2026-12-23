/-
The chain of the relation of a surface group with punctures.
-/
import Canon.Goldman.ParabolicPairing
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ParabolicPairing
import Canon.Lemmas.Goldman.Symplectic.RelatorPrimitive
import Canon.Surface.StandardGenerators

/-!
# The chain of the relation of a surface group

For elements with `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1` the chain of the relation has boundary `∑ⱼ [cⱼ]`, and
the cup product of two cocycles on it is the sum over the handles and along the word. When the
elements present the group and there is a puncture, every two-cocycle is a coboundary, so its
value on a chain only depends on the boundary of the chain.

## Main results

* `Goldman.d₂₁_relatorChain`: the boundary.
* `Goldman.linearCombination_cup_relatorChain`, `Goldman.parabolicCupPairing_relatorChain`: the
  cup product on the chain of the relation.
* `Surface.IsPresentedBySurfaceRelation.exists_primitive`: two-cocycles split when there is a
  puncture.
* `Surface.IsPresentedBySurfaceRelation.linearCombination_eq`: values on chains with the same
  boundary.
* `Surface.IsPresentedBySurfaceRelation.rev`: the presentation read backwards.
-/

open scoped commutatorElement Manifold ContDiff
open QuasiHamiltonian

noncomputable section

namespace Goldman

/-- The chain of the relation through the letters of the handles. -/
theorem relatorChain_eq {π : Type*} [Group π] {g r : ℕ} (a b : Fin g → π) (c : Fin r → π) :
    relatorChain a b c = fanChain (handleLetters a b ++ List.ofFn c) -
      ∑ i, (Finsupp.single (a i, (a i)⁻¹) 1 + Finsupp.single (b i, (b i)⁻¹) 1 +
        Finsupp.single (1, 1) 2) :=
  rfl

section Chain

variable {π : Type} [Group π] {g r : ℕ}

/-- The boundary with trivial coefficients sends `(x, y)` to `y - x y + x`. -/
theorem d₂₁_trivial_apply (z : π × π →₀ ℤ) :
    ((groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z : π →₀ ℤ) =
      Finsupp.linearCombination ℤ (fun xy : π × π =>
        Finsupp.single xy.2 (1 : ℤ) - Finsupp.single (xy.1 * xy.2) 1 + Finsupp.single xy.1 1) z := by
  induction z using Finsupp.induction_linear with
  | zero =>
    refine (map_zero (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom).trans ?_
    exact (map_zero _).symm
  | add z z' hz hz' =>
    refine (map_add (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z z').trans ?_
    rw [map_add]
    exact congrArg₂ (· + ·) hz hz'
  | single t n =>
    refine (groupHomology.d₂₁_single (A := Rep.trivial ℤ π ℤ) t n).trans ?_
    simp [Finsupp.linearCombination_single, smul_add, smul_sub]

/-- The boundary of the fan of a word from a starting point. -/
theorem linearCombination_boundary_fan (L : List π) (y : π) :
    Finsupp.linearCombination ℤ (fun xy : π × π =>
        Finsupp.single xy.2 (1 : ℤ) - Finsupp.single (xy.1 * xy.2) 1 + Finsupp.single xy.1 1)
        (∑ i : Fin L.length, Finsupp.single (y * (L.take i).prod, L[i]) 1) =
      (L.map fun x => Finsupp.single x (1 : ℤ)).sum + Finsupp.single y 1 -
        Finsupp.single (y * L.prod) 1 := by
  induction L generalizing y with
  | nil => simp
  | cons x L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.take_zero, List.prod_nil, mul_one,
      List.take_succ_cons, List.prod_cons, Fin.val_zero, Fin.val_succ, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, map_add, Finsupp.linearCombination_single,
      one_smul, ← mul_assoc, List.map_cons, List.sum_cons]
    have h := ih (y * x)
    simp only [Fin.getElem_fin] at h
    rw [h]
    abel

/-- **The boundary of the chain of the relation** is the sum of the punctures. -/
theorem d₂₁_relatorChain {a b : Fin g → π} {c : Fin r → π}
    (h : commutatorPrefix a b g * (List.ofFn c).prod = 1) :
    (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom (relatorChain a b c) =
      ∑ j, Finsupp.single (c j) 1 := by
  have hL : (handleLetters a b ++ List.ofFn c).prod = 1 := by
    rw [List.prod_append, prod_handleLetters, h]
  have hf := linearCombination_boundary_fan (handleLetters a b ++ List.ofFn c) 1
  simp only [one_mul, hL, add_sub_cancel_right] at hf
  refine (d₂₁_trivial_apply _).trans ?_
  rw [relatorChain_eq, fanChain, map_sub, hf, map_sum, List.map_append, List.sum_append,
    handleLetters, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn,
    List.sum_ofFn, List.sum_ofFn]
  simp only [map_add, Finsupp.linearCombination_single, one_smul, mul_one, mul_inv_cancel,
    Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, add_eq_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [two_smul]
  abel

end Chain

section Cup

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {Γ : Type*} [Group Γ]
  {ρ : Representation k Γ V} {B : LinearMap.BilinForm k V} {U W : Γ → V} {g r : ℕ}

/-- The cup product of two cocycles is a two-cocycle. -/
theorem cupProduct_cocycle (hB : ∀ (w : Γ) x y, B (ρ w x) (ρ w y) = B x y)
    (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (hW : ∀ x y, W (x * y) = W x + ρ x (W y))
    (x y z : Γ) :
    B (U y) (ρ y (W z)) + B (U x) (ρ x (W (y * z))) =
      B (U (x * y)) (ρ (x * y) (W z)) + B (U x) (ρ x (W y)) := by
  simp only [hU, hW, map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, hB]
  ring

/-- The cup product on the fan of a word from a starting point. -/
theorem sum_cup_prefix (hB : ∀ (w : Γ) x y, B (ρ w x) (ρ w y) = B x y)
    (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (hW : ∀ x y, W (x * y) = W x + ρ x (W y))
    (L : List Γ) (y : Γ) :
    ∑ i : Fin L.length, B (U (y * (L.take i).prod)) (ρ (y * (L.take i).prod) (W L[i])) =
      B (U y) (ρ y (W L.prod)) + wordCup ρ B id U W L := by
  induction L generalizing y with
  | nil => simp [cocycle_one hW]
  | cons x L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.take_zero, List.prod_nil, mul_one,
      List.take_succ_cons, List.prod_cons, Fin.val_zero, Fin.val_succ, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, ← mul_assoc, wordCup_cons,
      wordCocycle_id hW, id]
    have h := ih (y * x)
    simp only [Fin.getElem_fin] at h
    rw [h]
    simp only [hU, hW, map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, hB]
    ring

/-- **The cup product on the chain of the relation.** -/
theorem linearCombination_cup_relatorChain (hB : ∀ (w : Γ) x y, B (ρ w x) (ρ w y) = B x y)
    (hU : ∀ x y, U (x * y) = U x + ρ x (U y)) (hW : ∀ x y, W (x * y) = W x + ρ x (W y))
    (a b : Fin g → Γ) (c : Fin r → Γ) :
    Finsupp.linearCombination ℤ (fun xy => B (U xy.1) (ρ xy.1 (W xy.2))) (relatorChain a b c) =
      handleSum a b (fun x y => B (U x) (ρ x (W y))) +
        wordCup ρ B id U W (commutatorPrefix a b g :: List.ofFn c) := by
  have hfan := sum_cup_prefix hB hU hW (handleLetters a b ++ List.ofFn c) 1
  simp only [one_mul, cocycle_one hU, map_zero, LinearMap.zero_apply, zero_add] at hfan
  have hh : ∀ x : Γ, B (U x) (ρ x (W x⁻¹)) = -B (U x) (W x) := fun x => by
    rw [cocycle_inv hW, map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply, map_neg]
  rw [relatorChain_eq, fanChain]
  simp only [map_sub, map_sum, map_add, Finsupp.linearCombination_single, one_smul,
    cocycle_one hU, map_zero, LinearMap.zero_apply, smul_zero, add_zero, hh]
  rw [hfan, wordCup_id_append hB hU, prod_handleLetters, ← wordCup_handleLetters hB hU hW a b]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end Cup

section Pairing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G))

/-- The cup pairing as evaluation on the chain. -/
theorem cupPairing_eq_linearCombination_comp {π : Type*} [Group π] (φ : π →* G)
    (z : π × π →₀ ℤ) (u v : π → GroupLieAlgebra I G) :
    cupPairing I B φ z u v = Finsupp.linearCombination ℤ
      (fun xy => B (u xy.1) (((LieGroup.adRepresentation I G).comp φ) xy.1 (v xy.2))) z := by
  rw [cupPairing, Finsupp.linearCombination_apply]
  rfl

/-- **The pairing of parabolic cocycles on the chain of the relation.** -/
theorem parabolicCupPairing_relatorChain {π : Type*} [Group π] (φ : π →* G)
    (hB : ∀ (w : G) x y, B (LieGroup.adRepresentation I G w x)
      (LieGroup.adRepresentation I G w y) = B x y)
    {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y))
    {g r : ℕ} (a b : Fin g → π) (c : Fin r → π) (ξ : Fin r → GroupLieAlgebra I G) :
    parabolicCupPairing I B φ (relatorChain a b c) c ξ u v =
      parabolicPairing ((LieGroup.adRepresentation I G).comp φ) B a b c u v ξ := by
  rw [parabolicCupPairing, cupPairing_eq_linearCombination_comp,
    linearCombination_cup_relatorChain (fun w => hB (φ w)) hu hv, parabolicPairing]

end Pairing

section Homomorphisms

variable {π : Type*} [Group π] {g : ℕ}

/-- The product of two homomorphisms to the integers on the chain of the relation of a closed
surface is their intersection number on the generators. -/
theorem linearCombination_mul_relatorChain (A B : π →* Multiplicative ℤ) (a b : Fin g → π)
    (c : Fin 0 → π) :
    Finsupp.linearCombination ℤ
        (fun xy => Multiplicative.toAdd (A xy.1) * Multiplicative.toAdd (B xy.2))
        (relatorChain a b c) =
      ∑ i, (Multiplicative.toAdd (A (a i)) * Multiplicative.toAdd (B (b i)) -
        Multiplicative.toAdd (A (b i)) * Multiplicative.toAdd (B (a i))) := by
  let M : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
  have hm : ∀ (C : π →* Multiplicative ℤ) (x y : π), ((Multiplicative.toAdd (C (x * y)) : ℤ) : ℚ) =
      (Multiplicative.toAdd (C x) : ℤ) + (1 : Representation ℚ π ℚ) x
        ((Multiplicative.toAdd (C y) : ℤ) : ℚ) := fun C x y => by simp
  have h := linearCombination_cup_relatorChain (B := M) (ρ := (1 : Representation ℚ π ℚ))
    (U := fun x => ((Multiplicative.toAdd (A x) : ℤ) : ℚ))
    (W := fun x => ((Multiplicative.toAdd (B x) : ℤ) : ℚ))
    (fun w x y => rfl) (hm A) (hm B) a b c
  have hc : ∀ z : π × π →₀ ℤ, Finsupp.linearCombination ℤ
      (fun xy => M (Multiplicative.toAdd (A xy.1) : ℤ)
        ((1 : Representation ℚ π ℚ) xy.1 ((Multiplicative.toAdd (B xy.2) : ℤ) : ℚ))) z =
      ((Finsupp.linearCombination ℤ
        (fun xy => Multiplicative.toAdd (A xy.1) * Multiplicative.toAdd (B xy.2)) z : ℤ) : ℚ) :=
    fun z => by simp [M, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hc] at h
  have h0 : wordCup (1 : Representation ℚ π ℚ) M id
      (fun x => ((Multiplicative.toAdd (A x) : ℤ) : ℚ))
      (fun x => ((Multiplicative.toAdd (B x) : ℤ) : ℚ))
      (commutatorPrefix a b g :: List.ofFn c) = 0 := by simp [M]
  have hs : handleSum a b (fun x y => M (Multiplicative.toAdd (A x) : ℤ)
      ((1 : Representation ℚ π ℚ) x ((Multiplicative.toAdd (B y) : ℤ) : ℚ))) =
      ((∑ i, (Multiplicative.toAdd (A (a i)) * Multiplicative.toAdd (B (b i)) -
        Multiplicative.toAdd (A (b i)) * Multiplicative.toAdd (B (a i))) : ℤ) : ℚ) := by
    rw [Int.cast_sum, handleSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M]
    ring
  rw [h0, add_zero, hs] at h
  exact_mod_cast h

end Homomorphisms

end Goldman

namespace Surface.IsPresentedBySurfaceRelation

open Goldman

variable {π : Type*} [Group π] {g r : ℕ} {a b : Fin g → π}

/-- The generators satisfy the relation. -/
theorem relation {c : Fin r → π} (h : IsPresentedBySurfaceRelation a b c) :
    commutatorPrefix a b g * (List.ofFn c).prod = 1 := by
  have hmem := h.2.ge (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [MonoidHom.mem_ker] at hmem
  simpa [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
    commutatorPrefix_self] using hmem

variable {M : Type*} [AddCommGroup M] {f : π → π → M}

/-- **Two-cocycles split when there is a puncture**: the group is free. -/
theorem exists_primitive {c : Fin r → π} (h : IsPresentedBySurfaceRelation a b c) (hr : 0 < r)
    (hf : ∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y) (h1 : f 1 1 = 0) :
    ∃ p : π → M, ∀ x y, f x y = p x + p y - p (x * y) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hprod : ∀ L : List π, ∃ t, (L.map (cocycleLift f 0)).prod = cocycleLift f t L.prod := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp [cocycleLift_one hf h1]⟩
    | cons x L ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨0 + t + f x L.prod, by simp [ht, cocycleLift_mul hf]⟩
  obtain ⟨t, ht⟩ := hprod (List.ofFn (c ∘ Fin.castSucc))
  have hP : (commutatorPrefix a b g * (List.ofFn (c ∘ Fin.castSucc)).prod) * c (Fin.last s) =
      1 := by
    rw [mul_assoc, ← h.relation, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    rfl
  -- the lifts of all generators but the last, whose lift is fixed by the relation
  let Q := commutatorPrefix (fun i => cocycleLift f 0 (a i)) (fun i => cocycleLift f 0 (b i)) g *
    ((List.ofFn (c ∘ Fin.castSucc)).map (cocycleLift f 0)).prod
  obtain ⟨u, hu⟩ : ∃ u, Q⁻¹ = cocycleLift f u (c (Fin.last s)) :=
    ⟨_, by
      simp only [Q]
      rw [commutatorPrefix_cocycleLift hf h1, ht, cocycleLift_mul hf, cocycleLift_inv hf h1,
        ← eq_inv_of_mul_eq_one_right hP]⟩
  let L : (Fin g ⊕ Fin g) ⊕ Fin (s + 1) → Equiv.Perm (M × π) :=
    Sum.elim (Sum.elim (fun i => cocycleLift f 0 (a i)) fun i => cocycleLift f 0 (b i))
      (Fin.snoc (fun j => cocycleLift f 0 (c j.castSucc)) Q⁻¹)
  have hL : ∀ i, ∃ v, L i = cocycleLift f v (Sum.elim (Sum.elim a b) c i) := by
    rintro ((i | i) | j)
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · induction j using Fin.lastCases with
      | last => exact ⟨u, by simp [L, hu]⟩
      | cast j => exact ⟨0, by simp [L]⟩
  have hker : (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).ker ≤ (FreeGroup.lift L).ker := by
    rw [h.2]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn, List.ofFn_succ' (f := _ ∘ fun j => FreeGroup.of (Sum.inr j)),
      List.concat_eq_append, List.prod_append, List.prod_singleton, ← mul_assoc]
    simp [L, Q, Function.comp_def, map_commutatorElement, commutatorPrefix_self, List.map_ofFn]
  let Φ : π →* Equiv.Perm (M × π) :=
    (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).liftOfSurjective h.1 ⟨FreeGroup.lift L, hker⟩
  have hΦ : ∀ x, ∃ v, Φ x = cocycleLift f v x := by
    intro x
    obtain ⟨w, rfl⟩ := h.1 x
    rw [show Φ (FreeGroup.lift (Sum.elim (Sum.elim a b) c) w) = FreeGroup.lift L w from
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨FreeGroup.lift L, hker⟩ w]
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp [cocycleLift_one hf h1]⟩
    | of i =>
      obtain ⟨v, hv⟩ := hL i
      exact ⟨v, by simp [hv]⟩
    | inv_of i ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨_, by rw [map_inv, map_inv, hv, cocycleLift_inv hf h1]⟩
    | mul x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨v', hv'⟩ := hy
      exact ⟨_, by rw [map_mul, map_mul, hv, hv', cocycleLift_mul hf]⟩
  choose σ hσ using hΦ
  have hval : ∀ (v : M) x, (cocycleLift f v x (0, 1)).1 = v := fun v x => by
    show v + 0 + f x 1 = v
    rw [cocycle_one_right hf h1, add_zero, add_zero]
  refine ⟨fun x => -σ x, fun x y => ?_⟩
  have hxy : σ (x * y) = σ x + σ y + f x y := by
    rw [← hval (σ (x * y)) (x * y), ← hσ, map_mul, hσ, hσ, cocycleLift_mul hf, hval]
  simp only [hxy]
  abel

/-- **Values on chains with the same boundary**: with a puncture, a two-cocycle cannot tell apart
two chains with the same boundary. -/
theorem linearCombination_eq {π : Type} [Group π] {a b : Fin g → π} {c : Fin r → π}
    (h : IsPresentedBySurfaceRelation a b c) (hr : 0 < r) {f : π → π → M}
    (hf : ∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y) (h1 : f 1 1 = 0)
    {z z' : π × π →₀ ℤ} (hz : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z =
      (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom z') :
    Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) z =
      Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) z' := by
  obtain ⟨p, hp⟩ := h.exists_primitive hr hf h1
  have key : ∀ w : π × π →₀ ℤ, Finsupp.linearCombination ℤ (fun xy => f xy.1 xy.2) w =
      Finsupp.linearCombination ℤ p (Finsupp.linearCombination ℤ (fun xy : π × π =>
        Finsupp.single xy.2 (1 : ℤ) - Finsupp.single (xy.1 * xy.2) 1 + Finsupp.single xy.1 1) w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp [map_add, hw, hw']
    | single t n =>
      simp only [map_add, map_sub, Finsupp.linearCombination_single, hp, smul_add, smul_sub,
        map_smul, one_smul]
      abel
  rw [key, key]
  exact congrArg _ ((d₂₁_trivial_apply z).symm.trans (hz.trans (d₂₁_trivial_apply z')))

/-- A homomorphism to a commutative group with prescribed values on the generators of a closed
surface. -/
theorem exists_monoidHom {A : Type*} [CommGroup A] {c : Fin 0 → π}
    (h : IsPresentedBySurfaceRelation a b c) (α β : Fin g → A) :
    ∃ F : π →* A, (∀ i, F (a i) = α i) ∧ ∀ i, F (b i) = β i := by
  have hker : (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).ker ≤
      (FreeGroup.lift (Sum.elim (Sum.elim α β) Fin.elim0)).ker := by
    rw [h.2]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    simp [map_list_prod, List.map_ofFn, Function.comp_def, commutatorElement_def,
      mul_right_comm _ (_ : A) (_ : A)⁻¹]
  let F := (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).liftOfSurjective h.1
    ⟨FreeGroup.lift (Sum.elim (Sum.elim α β) Fin.elim0), hker⟩
  have hF : ∀ i, F (Sum.elim (Sum.elim a b) c i) = Sum.elim (Sum.elim α β) Fin.elim0 i :=
    fun i => by
      have h' := MonoidHom.liftOfRightInverse_comp_apply (FreeGroup.lift (Sum.elim (Sum.elim a b) c))
        _ (Function.rightInverse_surjInv h.1)
        ⟨FreeGroup.lift (Sum.elim (Sum.elim α β) Fin.elim0), hker⟩ (FreeGroup.of i)
      simpa [F] using h'
  exact ⟨F, fun i => hF (Sum.inl (Sum.inl i)), fun i => hF (Sum.inl (Sum.inr i))⟩

/-- **The presentation read backwards**, with the generators of every handle exchanged. -/
theorem rev {c : Fin 0 → π} (h : IsPresentedBySurfaceRelation a b c) :
    IsPresentedBySurfaceRelation (fun i => b i.rev) (fun i => a i.rev) c := by
  let σ : (Fin g ⊕ Fin g) ⊕ Fin 0 ≃ (Fin g ⊕ Fin g) ⊕ Fin 0 :=
    Equiv.sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm))
      (Equiv.refl _)
  let e := FreeGroup.freeGroupCongr σ
  have hlift : FreeGroup.lift (Sum.elim (Sum.elim (fun i => b i.rev) fun i => a i.rev) c) =
      (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).comp e.toMonoidHom := by
    ext x
    rcases x with (i | i) | i
    · simp [e, σ]
    · simp [e, σ]
    · exact i.elim0
  refine ⟨?_, ?_⟩
  · rw [hlift, MonoidHom.coe_comp]
    exact h.1.comp e.surjective
  · rw [hlift, ← MonoidHom.comap_ker, h.2]
    set R : Fin g → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0) := fun i =>
      ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0)),
        (FreeGroup.of (Sum.inl (Sum.inr i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0))⁆ with hR
    have hrev : e ((List.ofFn R).prod *
        (List.ofFn fun j : Fin 0 => FreeGroup.of (Sum.inr j)).prod) =
        ((List.ofFn R).prod *
          (List.ofFn fun j : Fin 0 => FreeGroup.of (Sum.inr j)).prod)⁻¹ := by
      simp only [List.ofFn_zero, List.prod_nil, mul_one, map_list_prod, List.map_ofFn,
        List.prod_inv_reverse]
      congr 1
      refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
      simp [R, e, σ, map_commutatorElement, commutatorElement_inv]
      congr! 4 <;> · rw [Fin.ext_iff, Fin.val_rev]; show g - (n + 1) = g - 1 - n; omega
    rw [MulEquiv.toMonoidHom_eq_coe, Subgroup.comap_equiv_eq_map_symm]
    refine (Subgroup.map_normalClosure _
      (e.symm : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0) →* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0))
      (fun y => e.symm.surjective y)).trans ?_
    rw [Set.image_singleton]
    generalize (List.ofFn R).prod *
      (List.ofFn fun j : Fin 0 => FreeGroup.of (Sum.inr j)).prod = w at hrev ⊢
    have hw : e.symm w = w⁻¹ := by
      rw [← e.symm_apply_apply w⁻¹, map_inv e, hrev, inv_inv]
    refine le_antisymm ?_ ?_ <;>
      refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    · show e.symm w ∈ _
      rw [hw]
      exact inv_mem (Subgroup.subset_normalClosure rfl)
    · show w ∈ Subgroup.normalClosure {e.symm w}
      have := inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton (e.symm w)))
      rw [hw, inv_inv] at this
      rwa [hw]

end Surface.IsPresentedBySurfaceRelation

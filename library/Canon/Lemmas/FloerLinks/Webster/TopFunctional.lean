/-
The functionals of the highest weight vectors of the ends exist.
-/
import Canon.Lemmas.FloerLinks.Webster.ColouringCompare
import Canon.Lemmas.FloerLinks.Webster.CrossingRows
import Canon.Lemmas.FloerLinks.Webster.WeightLines

/-!
# The functionals of the highest weight vectors exist

In every colouring for data of the ribbon element the highest weight space of a colour and its
lowest weight space are spanned by a vector of a weight basis, and nothing lies below the lowest
weight. So the highest weight vector at every end is killed by the divided powers of the `E_i`
and has a functional that is its coefficient.

## Main results

* `FloerLinks.Webster.eq_zero_of_weightWord_sub`: nothing lies below the lowest weight.
* `FloerLinks.Webster.exists_isTopFunctional`: the functionals exist.
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup RibbonDiagramB Module

open scoped LaurentPolynomial

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The weight of the zero of the root lattice is zero. -/
theorem toWeight_zero : C.toWeight (0 : I → ℤ) = 0 := by
  simp [CartanDatum.toWeight]

/-- Nothing lies below the lowest weight of `V(λ)` in the direction of a simple root. -/
theorem eq_zero_of_weightWord_sub (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (μ : I → ℕ) {i : I} {n : ℕ} (hn : n ≠ 0) {ν : I →₀ ℕ}
    (hν : weightCoords C μ ν =
      C.weightWord w.reverse (fun j => (μ j : ℤ)) - (n : ℤ) • C.simpleRoot i)
    {y : IntegrableModule.RootForm C μ}
    (hy : y ∈ IntegrableModule.RootForm.weightSpace C μ ν) : y = 0 := by
  have hroot : C.toWeight (Pi.single i (n : ℤ)) = (n : ℤ) • C.simpleRoot i := by
    rw [← CartanDatum.toWeight_single, ← CartanDatum.toWeight_smul, ← Pi.single_smul,
      smul_eq_mul, mul_one]
  obtain ⟨γ, hγ, hγe⟩ := CartanDatum.IsLongestWord.exists_weightWord_toWeight C hw
    (β := Pi.single i (n : ℤ)) (Pi.single_nonneg.2 (Int.natCast_nonneg n))
  have hx : weightCoords C μ ν =
      C.weightWord w.reverse ((fun j => (μ j : ℤ)) - C.toWeight γ) := by
    rw [CartanDatum.weightWord_sub, ← hγe, C.weightWord_reverse_weightWord, hroot, hν]
  refine IntegrableModule.RootForm.prod_map_braidOp_injective C μ hC w.reverse.reverse ?_
  rw [map_zero]
  refine (Submodule.mem_bot (RatFunc ℚ)).1
    (prod_map_braidOp_mem C μ hC w.reverse hx hy fun ν' hν' => absurd hn (not_not.2 ?_))
  have h1 : (fun j => (ν' j : ℤ)) = γ := hC.toWeight_injective (sub_right_injective hν')
  have hγ0 : γ = 0 := le_antisymm hγ fun j => by
    rw [← h1]
    exact Int.natCast_nonneg _
  have h2 : C.toWeight (Pi.single i (n : ℤ)) = C.toWeight (0 : I → ℤ) := by
    rw [← C.weightWord_reverse_weightWord w (C.toWeight (Pi.single i (n : ℤ))), hγe, hγ0,
      toWeight_zero]
    simpa using C.weightWord_sub w.reverse 0 0
  simpa using congrFun (hC.toWeight_injective h2) i

omit [DecidableEq I] in
/-- The coordinates of a degree are its weight. -/
theorem basisWeight_eq_weightCoords {hC : C.IsFiniteType} {hN : C.IsNormalized} (μ : I → ℕ)
    {N : ℕ} (deg : Fin N → I →₀ ℕ) (t : Fin N) :
    basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg t =
      weightCoords C μ (deg t) := by
  funext j
  rw [weightCoords_apply, basisWeight, Pi.sub_apply, Finsupp.sum, Finset.sum_apply, Finsupp.sum]
  congr 1

omit [DecidableEq I] in
/-- The weight of a word of labels is not zero unless the word is empty. -/
theorem lettersWeight_map_inl_ne_zero (hC : C.IsFiniteType) (L : ℕ → I → ℤ) {b : List I}
    (hb : b ≠ []) : lettersWeight C L (b.map .inl) ≠ 0 := by
  classical
  have key : ∀ b : List I,
      lettersWeight C L (b.map .inl) = -C.toWeight fun j => (b.count j : ℤ) := by
    intro b
    induction b with
    | nil =>
      funext a
      simp [CartanDatum.toWeight_apply]
    | cons k b ih =>
      funext a
      rw [List.map_cons, lettersWeight_cons, ih]
      simp only [Pi.add_apply, Pi.neg_apply, CartanDatum.toWeight_apply, List.count_cons,
        Nat.cast_add, add_mul, Finset.sum_add_distrib]
      simp [letterWeight]
  intro h
  obtain ⟨k, b, rfl⟩ := List.exists_cons_of_ne_nil hb
  rw [key, neg_eq_zero, ← toWeight_zero (C := C)] at h
  have h1 := congrFun (hC.toWeight_injective h) k
  simp only [List.count_cons_self, Pi.zero_apply] at h1
  omega

variable {hC : C.IsFiniteType} {hN : C.IsNormalized} {w : List I}

/-- The coefficient of the highest weight vector of a colour. -/
theorem exists_topCoefficient (S : STData C hC hN w) (col : Colouring C hC hN S.q w)
    (μ : I → ℕ) :
    ∃ φ : Dual ℤ[T;T⁻¹] (col.obj μ).obj.V, φ (col.vec μ) = 1 ∧
      ∀ x : I → ℤ, (x ≠ fun i => (μ i : ℤ)) → ∀ z ∈ (col.obj μ).obj.weight x, φ z = 0 := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, hfv, -, hfw, -, -⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  refine ⟨(LinearMap.proj top : (Fin N → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) ∘ₗ f.toLinearMap,
    (congrFun hfv top).trans (Pi.single_eq_same _ _), fun x hx z hz => ?_⟩
  refine (hfw x z).1 hz top fun h => ?_
  by_cases hμ : basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg top =
      fun i => (μ i : ℤ)
  · exact hx (h.symm.trans hμ)
  · exact one_ne_zero (((Pi.single_eq_same (M := fun _ : Fin N => ℤ[T;T⁻¹]) top 1).symm.trans
      (congrFun hfv top).symm).trans ((hfw _ _).1 (col.vec_mem μ) top hμ))

/-- The lowest vector has the weight opposite to the dual weight, and nothing lies below it. -/
theorem lowVector_mem_and_eq_zero_below (S : STData C hC hN w) (col : Colouring C hC hN S.q w)
    (μ : I → ℕ) :
    lowVector w (col.obj μ).obj μ (col.vec μ) ∈
        (col.obj μ).obj.weight (fun j => -(dualWeight C w μ j : ℤ)) ∧
      ∀ (i : I) (n : ℕ) (x : I → ℤ), n ≠ 0 →
        (x + n • (ReductiveDatum.simplyConnected C hC hN).root i =
          fun j => -(dualWeight C w μ j : ℤ)) →
        ∀ z ∈ (col.obj μ).obj.weight x, z = 0 := by
  obtain ⟨N, e, deg, top, low, he, hspan, htop, hlow⟩ := exists_weightBasis C μ hC S.longest
  obtain ⟨f, -, -, hfw, hflow, hdual⟩ :=
    exists_linearEquiv_colouring S col μ e deg he hspan htop hlow
  let G := ReductiveDatum.simplyConnected C hC hN
  have hmem : lowVector w (col.obj μ).obj μ (col.vec μ) ∈
      (col.obj μ).obj.weight (basisWeight G (fun i => (μ i : ℤ)) deg low) :=
    (hfw _ _).2 fun t ht => by
      rw [hflow]
      exact Pi.single_eq_of_ne (fun h : t = low => ht (by rw [h])) _
  have hw0 : basisWeight G (fun i => (μ i : ℤ)) deg low =
      fun j => -(dualWeight C w μ j : ℤ) := by
    by_contra h
    exact one_ne_zero ((col.dualVec_lowVector μ).symm.trans
      (col.dualVec_eq_zero μ _ h _ hmem))
  refine ⟨hw0 ▸ hmem, fun i n x hn hx z hz => f.injective ?_⟩
  rw [map_zero]
  funext t
  by_contra ht
  have htx : basisWeight G (fun i => (μ i : ℤ)) deg t = x := by
    by_contra h
    exact ht ((hfw x z).1 hz t h)
  refine e.ne_zero t (eq_zero_of_weightWord_sub hC S.longest μ (i := i) hn ?_ (he t))
  rw [← basisWeight_eq_weightCoords (hC := hC) (hN := hN), htx]
  funext j
  have := congrFun hx j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, natCast_dualWeight C S.longest, neg_neg,
    nsmul_eq_mul, smul_eq_mul] at this ⊢
  rw [← this]
  show x j = x j + (n : ℤ) * C.cartan j i - (n : ℤ) * C.cartan j i
  ring

omit [DecidableEq I] in
/-- A power of a `K_ν` keeps the weight spaces. -/
theorem K_pow_mem {q : ℤ[T;T⁻¹]ˣ}
    (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) (ν : (I → ℤ) →+ ℤ) :
    ∀ (n : ℕ) {x : I → ℤ} {v : X.V}, v ∈ X.weight x →
      X.ρ (RestrictedUq.K (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q ν ^ n) v
        ∈ X.weight x
  | 0, x, v, hv => by rw [pow_zero, map_one]; exact hv
  | n + 1, x, v, hv => by
    rw [pow_succ, map_mul]
    refine K_pow_mem X ν n ?_
    rw [X.K_apply _ x v hv]
    exact Submodule.smul_mem _ _ hv

/-- The divided powers of the `E_i` kill the highest weight vector of the dual. -/
theorem contragredient_E_dualVec (S : STData C hC hN w) (col : Colouring C hC hN S.q w)
    (μ : I → ℕ) (i : I) (n : ℕ) (hn : n ≠ 0) :
    (col.obj μ).obj.dual.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum
      ℤ[T;T⁻¹] S.q i n) (col.dualVec μ) = 0 := by
  refine (col.obj μ).obj.linearMap_ext fun x z hz => ?_
  show RestrictedUq.contragredient (col.obj μ).obj.ρ _ (col.dualVec μ) z = 0
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_E, MulOpposite.unop_op,
    map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, map_smul]
  set z' := (col.obj μ).obj.ρ (RestrictedUq.K _ ℤ[T;T⁻¹] S.q _ ^ n) z
  have hz' : z' ∈ (col.obj μ).obj.weight x := K_pow_mem _ _ n hz
  refine smul_eq_zero_of_right _ ?_
  by_cases hx : x + n • (ReductiveDatum.simplyConnected C hC hN).root i =
      fun j => -(dualWeight C w μ j : ℤ)
  · rw [(lowVector_mem_and_eq_zero_below S col μ).2 i n x hn hx z' hz', map_zero, map_zero]
  · exact col.dualVec_eq_zero μ _ hx _ ((col.obj μ).obj.E_mem i n x z' hz')

/-- **The functionals exist**: at every end the highest weight vector has a functional that is
its coefficient, and the divided powers of the `E_i` kill it. -/
theorem exists_isTopFunctional {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
    (L : ℕ → I → ℤ) :
    ∃ ε : ∀ a, Dual ℤ[T;T⁻¹] (endObj col a).obj.V, IsTopFunctional col ε L ∧
      ∀ a (i : I) (n : ℕ), n ≠ 0 → (endObj col a).obj.ρ
        (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i n)
        (col.signedVec a) = 0 := by
  choose φ hφ1 hφ0 using fun μ => exists_topCoefficient S col μ
  have hkill : ∀ a (i : I) (n : ℕ), n ≠ 0 → (endObj col a).obj.ρ
      (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i n)
      (col.signedVec a) = 0
    | (μ, true), i, n, hn => col.E_vec μ i n hn
    | (μ, false), i, n, hn => contragredient_E_dualVec S col μ i n hn
  let ε : ∀ a, Dual ℤ[T;T⁻¹] (endObj col a).obj.V := fun
    | (μ, true) => φ μ
    | (μ, false) => Dual.eval ℤ[T;T⁻¹] (col.obj μ).obj.V (lowVector w (col.obj μ).obj μ (col.vec μ))
  refine ⟨ε, ⟨?_, fun a j => hkill a j 1 one_ne_zero, ?_, ?_⟩, hkill⟩
  · rintro ⟨μ, _ | _⟩
    · exact fun y hy v hv => col.dualVec_eq_zero μ y (fun e => hy (e.trans rfl)) v hv
    · exact col.vec_mem μ
  · rintro ⟨μ, _ | _⟩
    · exact col.dualVec_lowVector μ
    · exact hφ1 μ
  · rintro ⟨μ, _ | _⟩ b hb x hx
    · refine hx _ (fun e => lettersWeight_map_inl_ne_zero hC L hb ?_) _
        (lowVector_mem_and_eq_zero_below S col μ).1
      funext j
      have h := congrFun e j
      simp [endWeight] at h
      exact h
    · refine hφ0 μ _ (fun e => lettersWeight_map_inl_ne_zero hC L hb ?_) x hx
      funext j
      have h := congrFun e j
      simp [endWeight] at h
      exact h

end FloerLinks.Webster

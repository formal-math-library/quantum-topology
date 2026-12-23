/-
The weight spaces next to an extremal one in an integrable highest weight module.
-/
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.Lemmas.RootSystem.LongestWordWeights

/-!
# The weight spaces next to an extremal one

In finite type the braid operators carry the weight spaces of `V(λ)` to those of the reflected
weights. So a weight space of extremal weight is a line, there is nothing one simple root above
an extremal weight on which the root is positive, and one simple root above the lowest weight
there is at most a line, as one simple root below the highest weight.

## Main results

* `FloerLinks.Webster.exists_smul_eq_of_weightWord`: the weight spaces that reflect to the
  weight `λ`, or to one simple root below it, are at most lines.
* `FloerLinks.Webster.eq_zero_of_add_single`: nothing lies above an extremal weight in the
  direction of a simple root that lengthens the word.
-/

namespace FloerLinks.Webster

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- The coordinates `⟨h_j, λ - ν⟩` of the weight of the index `ν` in `V(λ)`. -/
def weightCoords (ν : I →₀ ℕ) : I → ℤ :=
  (fun j => (n j : ℤ)) - C.toWeight fun j => (ν j : ℤ)

omit [DecidableEq I] in
/-- The coordinates of `λ - ν`, written as a sum over the support. -/
theorem weightCoords_apply (ν : I →₀ ℕ) (j : I) :
    weightCoords C n ν j = (n j : ℤ) - ν.sum fun k m => (m : ℤ) * C.cartan j k := by
  rw [weightCoords, Pi.sub_apply, CartanDatum.toWeight_apply,
    Finsupp.sum_fintype _ _ fun k => by rw [Nat.cast_zero, zero_mul]]

omit [DecidableEq I] in
/-- In finite type the coordinates determine the index of a weight. -/
theorem weightCoords_injective (hC : C.IsFiniteType) : Function.Injective (weightCoords C n) := by
  intro ν ν' h
  by_contra hne
  have h1 : C.toWeight ((fun j => (ν j : ℤ)) - fun j => (ν' j : ℤ)) = 0 := by
    rw [CartanDatum.toWeight_sub]
    exact sub_eq_zero.2 (sub_right_injective h)
  refine (hC ((fun j => (ν j : ℤ)) - fun j => (ν' j : ℤ)) ?_).ne'
    (by simp [CartanDatum.rootNorm, CartanDatum.form, h1])
  intro h0
  refine hne (Finsupp.ext fun j => ?_)
  have := congrFun h0 j
  simpa [sub_eq_zero] using this

omit [DecidableEq I] in
/-- `K_μ` acts on the weight `λ - ν` by the exponent `(μ | λ - ν)`. -/
theorem torusExp_eq_weight (ν : I →₀ ℕ) (μ : I →₀ ℤ) :
    torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν =
      C.weight (weightCoords C n ν) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [torusExp_zero, map_zero]
  | add μ μ' h h' => rw [torusExp_add, map_add, h, h']
  | single i m =>
    have hr : rootWeight C n (Finsupp.single i 1) = (C.d i : ℤ) * n i := by
      simpa [LatticeDatum.rootLattice_root] using rootWeight_root C n i
    have hs : (Finsupp.single i m : I →₀ ℤ) = m • Finsupp.single i 1 := by simp
    rw [hs]
    unfold torusExp
    rw [map_zsmul, map_zsmul, hr, CartanDatum.weight_single, one_mul, weightCoords_apply,
      mul_sub, Finsupp.mul_sum, smul_eq_mul, smul_eq_mul, mul_sub, Finsupp.mul_sum]
    congr 1
    refine Finsupp.sum_congr fun j _ => ?_
    rw [map_zsmul, LatticeDatum.rootLattice_pairing, CartanDatum.weight_single, one_mul,
      CartanDatum.simpleRoot, smul_eq_mul]
    ring

/-- If the weight of `y` is the reflection of the weight `x` along a word, the braid operators
of the word send `y` into every submodule that contains the weight spaces of the weight `x`. -/
theorem prod_map_braidOp_mem (hC : C.IsFiniteType) (l : List I) {ν : I →₀ ℕ} {x : I → ℤ}
    (hν : weightCoords C n ν = C.weightWord l x) {y : IntegrableModule.RootForm C n}
    (hy : y ∈ weightSpace C n ν) {p : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    (hp : ∀ ν', weightCoords C n ν' = x → weightSpace C n ν' ≤ p) :
    (l.reverse.map (braidOp C n)).prod y ∈ p := by
  classical
  set z := (l.reverse.map (braidOp C n)).prod y
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
    (isInternal_weightSpace C n)
  have hz : ∀ j, opTorus C n (RootDatum.rootLattice C) (rootWeight C n)
      (C.wordProd l.reverse (Finsupp.single j 1)) z =
      ((RatFunc.X : RatFunc ℚ) ^ C.weight x (C.wordProd l.reverse (Finsupp.single j 1))) • z := by
    intro j
    have h1 := LinearMap.congr_fun (prod_map_braidOp_mul_opK C n hC l.reverse j) y
    rw [Module.End.mul_apply, Module.End.mul_apply] at h1
    rw [← h1, opK_of_mem_weightSpace C n j hy, map_smul]
    congr 2
    rw [← CartanDatum.d_mul_foldr_simpleReflection, show l.foldr C.simpleReflection x =
      weightCoords C n ν from hν.symm, weightCoords_apply, mul_sub, Finsupp.mul_sum]
    congr 1
    refine Finsupp.sum_congr fun k _ => ?_
    rw [CartanDatum.pairing]
    ring
  clear_value z
  have hd : ∀ ν', weightCoords C n ν' ≠ x → e.symm z ν' = 0 := by
    intro ν' hne
    by_contra hne0
    have hj : ∀ j, C.weight (weightCoords C n ν') (C.wordProd l.reverse (Finsupp.single j 1)) =
        C.weight x (C.wordProd l.reverse (Finsupp.single j 1)) := by
      intro j
      have h2 : DirectSum.lmap (fun ν => ((RatFunc.X : RatFunc ℚ) ^
            torusExp C (RootDatum.rootLattice C) (rootWeight C n)
              (C.wordProd l.reverse (Finsupp.single j 1)) ν) •
          (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) (e.symm z) =
          ((RatFunc.X : RatFunc ℚ) ^ C.weight x (C.wordProd l.reverse (Finsupp.single j 1))) •
            e.symm z := by
        apply e.injective
        rw [map_smul, e.apply_symm_apply, ← hz j]
        conv_rhs => rw [← e.apply_symm_apply z]
        show DirectSum.coeLinearMap (Carrier.weightSpace C n) _ =
          opTorus C n _ _ _ (DirectSum.coeLinearMap (Carrier.weightSpace C n) _)
        induction e.symm z using DirectSum.induction_on with
        | zero => simp only [map_zero]
        | of ν u =>
          rw [DirectSum.coeLinearMap_of, opTorus_of_mem C n _ _ _ u.2, ← DirectSum.lof_eq_of
            (RatFunc ℚ), DirectSum.lmap_lof]
          exact DirectSum.coeLinearMap_of (Carrier.weightSpace C n) ν _
        | add u u' hu hu' => simp only [map_add, hu, hu']
      have h3 := DFunLike.congr_fun h2 ν'
      rw [DirectSum.lmap_apply] at h3
      by_contra hne'
      rw [← torusExp_eq_weight] at hne'
      exact hne0 ((smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.2 h3))).resolve_left
        (sub_ne_zero.mpr fun h => hne' (ratFunc_X_zpow_injective h)))
    refine hne (funext fun i => ?_)
    have hall : ∀ μ, C.weight (weightCoords C n ν') (C.wordProd l.reverse μ) =
        C.weight x (C.wordProd l.reverse μ) := by
      intro μ
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add μ μ' h h' => simp only [map_add, h, h']
      | single j m =>
        rw [show (Finsupp.single j m : I →₀ ℤ) = m • Finsupp.single j 1 by simp, map_zsmul,
          map_zsmul, map_zsmul, hj j]
    have h5 := hall (C.wordProd l (Finsupp.single i 1))
    rw [C.wordProd_reverse_apply, CartanDatum.weight_single, CartanDatum.weight_single, one_mul,
      one_mul] at h5
    exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') h5
  rw [← e.apply_symm_apply z]
  show DirectSum.coeLinearMap (Carrier.weightSpace C n) (e.symm z) ∈ p
  rw [← DirectSum.sum_support_of (e.symm z), map_sum]
  refine sum_mem fun ν' hν' => ?_
  rw [DirectSum.coeLinearMap_of]
  refine hp ν' ?_ (SetLike.coe_mem _)
  by_contra h
  exact DFinsupp.mem_support_iff.1 hν' (hd ν' h)

/-- A weight space is at most a line if its weight reflects to `λ` or to `λ - α_s`. -/
theorem exists_smul_eq_of_weightWord (hC : C.IsFiniteType) (l : List I) {ν μ : I →₀ ℕ}
    {s : I} {k : ℕ} (hμ : μ = Finsupp.single s k)
    (hν : weightCoords C n ν = C.weightWord l (weightCoords C n μ))
    {y y' : IntegrableModule.RootForm C n} (hy : y ∈ weightSpace C n ν)
    (hy' : y' ∈ weightSpace C n ν) (h0 : y ≠ 0) : ∃ c : RatFunc ℚ, y' = c • y := by
  have hp : ∀ ν', weightCoords C n ν' = weightCoords C n μ →
      weightSpace C n ν' ≤ weightSpace C n μ := fun ν' h => by
    rw [weightCoords_injective C n hC h]
  have hz := prod_map_braidOp_mem C n hC l hν hy hp
  have hz' := prod_map_braidOp_mem C n hC l hν hy' hp
  have hs : weightSpace C n μ = Submodule.span (RatFunc ℚ)
      {LusztigAlgebraB.theta C s ^ k • Carrier.vector C n} := by
    rw [hμ]
    exact weightSpace_single C n s k
  rw [hs, Submodule.mem_span_singleton] at hz hz'
  obtain ⟨a, ha⟩ := hz
  obtain ⟨b, hb⟩ := hz'
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact h0 (prod_map_braidOp_injective C n hC l.reverse (ha.symm.trans (map_zero _).symm))
  refine ⟨b * a⁻¹, prod_map_braidOp_injective C n hC l.reverse ?_⟩
  rw [map_smul, ← hb, ← ha, smul_smul, inv_mul_cancel_right₀ ha0]

/-- There is no vector one simple root `α_i` above the extremal weight of a reduced word `l` if
`i :: l` is reduced. -/
theorem eq_zero_of_add_single (hC : C.IsFiniteType) {i : I} {l : List I}
    (hl : C.IsReducedWord (i :: l)) {ν : I →₀ ℕ}
    (hν : weightCoords C n (ν + Finsupp.single i 1) = C.weightWord l fun j => (n j : ℤ))
    {y : IntegrableModule.RootForm C n} (hy : y ∈ weightSpace C n ν) : y = 0 := by
  set β := C.wordProd l.reverse (Finsupp.single i 1)
  have hred : C.IsReducedWord (l.reverse ++ i :: []) := by
    have h := CartanDatum.IsReducedWord.reverse C hl
    rwa [List.reverse_cons] at h
  have hβ : 0 ≤ β := CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C hred
  have hroot : C.toWeight (fun j => (Finsupp.single i (1 : ℕ) j : ℤ)) = C.simpleRoot i := by
    rw [← CartanDatum.toWeight_single]
    congr 1
    funext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hx : weightCoords C n ν = C.weightWord l ((fun j => (n j : ℤ)) + C.toWeight ⇑β) := by
    rw [CartanDatum.weightWord_add, CartanDatum.toWeight_wordProd,
      C.weightWord_weightWord_reverse, ← hν]
    have h1 : C.toWeight ⇑(Finsupp.single i (1 : ℤ)) = C.simpleRoot i := by
      rw [← CartanDatum.toWeight_single, Finsupp.single_eq_pi_single]
    rw [h1, ← hroot, weightCoords, weightCoords]
    funext j
    simp [CartanDatum.toWeight_apply, add_mul, Finset.sum_add_distrib]
    ring
  refine prod_map_braidOp_injective C n hC l.reverse ?_
  rw [map_zero]
  refine (Submodule.mem_bot (RatFunc ℚ)).1
    (prod_map_braidOp_mem C n hC l hx hy fun ν' hν' => absurd ?_ (hC
      ((fun j => (ν' j : ℤ)) + ⇑β) ?_).ne')
  · have h2 : C.toWeight ((fun j => (ν' j : ℤ)) + ⇑β) = 0 := by
      funext j
      have := congrFun hν' j
      simp only [weightCoords, CartanDatum.toWeight_apply, Pi.add_apply, Pi.sub_apply, add_mul,
        Finset.sum_add_distrib, Pi.zero_apply] at this ⊢
      linarith
    simp [CartanDatum.rootNorm, CartanDatum.form, h2]
  · intro h0
    refine C.wordProd_single_ne_zero l.reverse i (Finsupp.ext fun j => ?_)
    have h3 := congrFun h0 j
    have h4 : 0 ≤ β j := Finsupp.le_def.1 hβ j
    show β j = 0
    simp only [Pi.add_apply, Pi.zero_apply] at h3
    omega

end FloerLinks.Webster

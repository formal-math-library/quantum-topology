/-
Traces on instanton homology from the matrices of two bent cylinders.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Duality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Maps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NumbersValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Slant

/-!
# Traces from bent cylinders

A matrix with two outgoing ends and one with two incoming ends give an endomorphism of the instanton
homology of the first end.  The sum of their products over the generators of both ends is its trace,
also if other operators act on this end.

## Main definition

* `FurtherProofs.InstantonKnot.bentOperator`: the endomorphism.

## Main results

* `FurtherProofs.InstantonKnot.value_productEntries`: the endomorphism is the value of the product
  of the matrices at the second end.
* `FurtherProofs.InstantonKnot.sum_mul_eq_trace`: sums over the generators of both ends.
* `FurtherProofs.InstantonKnot.commute_muPoint_bentOperator`: the operator of a point.
-/

open Module Function Finset Matrix InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace TensorPairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  {r : ι → ℕ} {d : ∀ i, S i → ZMod 2} {k : ι} {D : ∀ i, Matrix (S i) (S i) ℂ}

/-- The differential commutes with a map of even degree on one factor. -/
private theorem signedSum_factorMap {T : Matrix (S k) (S k) ℂ} (hT : Commute (D k) T)
    (hd : ∀ s t, T s t ≠ 0 → d k t = d k s) (g : (∀ i, S i) → ℂ) (x : ∀ i, S i) :
    signedSum D (factorMap k T g) x r d = factorMap k T (fun y => signedSum D g y r d) x := by
  have h1 (i : ι) : factorMap i (D i) (factorMap k T g) x =
      factorMap k T (factorMap i (D i) g) x := by
    rcases eq_or_ne i k with rfl | hik
    · rw [factorMap_factorMap, factorMap_factorMap, hT.eq]
    · simp only [factorMap, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [update_of_ne hik.symm, update_of_ne hik, update_comm hik, mul_left_comm]
  have h2 (i : ι) : factorMap k T (fun y => laterSign r d i y * factorMap i (D i) g y) x =
      laterSign r d i x * factorMap k T (factorMap i (D i) g) x := by
    rw [factorMap, factorMap, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : T (x k) s = 0
    · rw [hs, zero_mul, zero_mul, mul_zero]
    · rw [show laterSign r d i (update x k s) = laterSign r d i x from
        congrArg degreeSign (sum_congr rfl fun j _ => ?_)]
      · ring
      · rcases eq_or_ne j k with rfl | hj
        · rw [update_self, hd _ _ hs]
        · rw [update_of_ne hj]
  simp only [signedSum_eq, h1, ← h2]
  simp only [factorMap, mul_sum]
  exact sum_comm

/-- A map of even degree on one factor carries cycles to cycles. -/
private theorem signedSum_factorMap_eq_zero {T : Matrix (S k) (S k) ℂ} (hT : Commute (D k) T)
    (hd : ∀ s t, T s t ≠ 0 → d k t = d k s) {g : (∀ i, S i) → ℂ}
    (hg : ∀ y, signedSum D g y r d = 0) (x : ∀ i, S i) :
    signedSum D (factorMap k T g) x r d = 0 :=
  (signedSum_factorMap hT hd g x).trans (sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hg _))

end TensorPairing

private theorem sum_pi_pair {R : Unit ⊕ Unit → Type*} [∀ k, Fintype (R k)] {M : Type*}
    [AddCommMonoid M] (F : (∀ k, R k) → M) :
    ∑ u, F u = ∑ x : R (.inl ()), ∑ y : R (.inr ()), F (Sum.rec (fun _ => x) fun _ => y) := by
  rw [sum_pi_sum, sum_comm, ← (Equiv.piUnique fun k => R (.inl k)).symm.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Equiv.piUnique fun k => R (.inr k)).symm.sum_comp]
  rfl

variable {N K : FloerSlice}

/-- The matrices of bordisms with two outgoing ends. -/
abbrev OutEntries (N K : FloerSlice) : Type :=
  Entries (Sum.elim noSlice noSlice) (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)

/-- The matrices of bordisms with two incoming ends. -/
abbrev InEntries (N K : FloerSlice) : Type :=
  Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => K) (Sum.elim noSlice noSlice)

variable (ρ : ∀ N : FloerSlice, N.Retraction)

/-- The operator on the homology of `N` given by the values of a matrix with two outgoing ends and
of one with two incoming ends. -/
def bentOperator (a : OutEntries N K) (b : InEntries N K) : End ℂ N.homology :=
  slant (copairingOf (a.value ρ)) (pairingOf (b.value ρ))

variable (D : Numbers) {L : Bordism (Sum.elim noSlice noSlice)
    (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)}
  {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => K) (Sum.elim noSlice noSlice)}
  {a : OutEntries N K} {b : InEntries N K} {r r'}
  (ha : D.IsMatrix L r (sumOrder Unit Unit) a) (hb : D.IsMatrix R (sumOrder Unit Unit) r' b)

private theorem trace_mul_mul_eq_sum {V β : Type*} [AddCommGroup V] [Module ℂ V] [Fintype β]
    (e : Basis β ℂ V) (S U T : End ℂ V) :
    LinearMap.trace ℂ V (S * U * T) = ∑ i, (e.coord i ∘ₗ S) (U (T (e i))) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ e]
  exact sum_congr rfl fun i _ => LinearMap.toMatrix_apply e e _ i i

/-- The product of the matrices of two bordisms which meet at `K`. -/
def productEntries (a : OutEntries N K) (b : InEntries N K) :
    Entries (Sum.elim noSlice fun _ : Unit => N) (Sum.elim (fun _ : Unit => N) noSlice) :=
  fun x y => ∑ s : Unit → K.Generator,
    a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
      b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim)

include ha hb in
/-- The values of the product. -/
theorem value_productEntries {x ξ p q} (hx : FloerSlice.HasDegree x p)
    (hξ : FloerSlice.HasDualDegree ξ q) : (productEntries a b).value ρ x ξ =
      ξ (.inl ()) (bentOperator ρ a b (x (.inr ()))) := by
  let e := finBasis ℂ K.homology
  refine (D.evaluation_composite ρ ha hb hx hξ (fun _ : Unit => e) isEmptyElim isEmptyElim).trans
    (Eq.trans ?_ (apply_slant_eq_sum e (copairingOf (a.value ρ)) (pairingOf (b.value ρ))
      (ξ (.inl ())) (x (.inr ()))).symm)
  rw [← (Equiv.funUnique Unit _).symm.sum_comp]
  exact sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) (copairingOf_apply (a.value ρ) _ _).symm
      (pairingOf_apply (b.value ρ) _ _).symm

open TensorPairing

variable {T T' : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ}

section Closed

variable {η : Type*} [Fintype η] [DecidableEq η] {M : η → FloerSlice} {r : η → ℕ} {k : η}
  {T : ((M k).Generator →₀ ℂ) →ₗ[ℂ] (M k).Generator →₀ ℂ}
  (hT : Commute (M k).differential ((M k).matrix T))
  (hd : ∀ {s t}, (M k).matrix T s t ≠ 0 → (M k).parity t = (M k).parity s)
  {g : (∀ k, (M k).Generator) → ℂ}

include hT hd

private theorem signedSum_matrix
    (hg : ∀ u, signedSum (fun k => (M k).differential) g u r (fun k => (M k).parity) = 0) (u) :
    signedSum (fun k => (M k).differential) (factorMap k ((M k).matrix T) g) u r
      (fun k => (M k).parity) = 0 :=
  signedSum_factorMap_eq_zero (D := fun k => (M k).differential) (d := fun k => (M k).parity) hT
    (fun _ _ => hd) hg u

private theorem signedSum_transpose_matrix
    (hg : ∀ u, signedSum (fun k => (M k).differentialᵀ) g u r (fun k => (M k).parity) = 0) (u) :
    signedSum (fun k => (M k).differentialᵀ) (factorMap k ((M k).matrix T)ᵀ g) u r
      (fun k => (M k).parity) = 0 :=
  signedSum_factorMap_eq_zero (D := fun k => (M k).differentialᵀ) (d := fun k => (M k).parity)
    (T := ((M k).matrix T)ᵀ) (by rw [commute_iff_eq, ← transpose_mul, ← transpose_mul, hT.eq])
    (fun _ _ h => (hd h).symm) hg u

end Closed

include ha hb in
/-- **Sums over the generators of both ends** are traces. -/
theorem sum_mul_eq_trace (hT : Commute N.differential (N.matrix T))
    (hT' : Commute N.differential (N.matrix T'))
    (hd : ∀ {s t}, N.matrix T s t ≠ 0 → N.parity t = N.parity s)
    (hd' : ∀ {s t}, N.matrix T' s t ≠ 0 → N.parity t = N.parity s) (x₀ y₀) :
    ∑ u : ∀ k, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).Generator,
      (∑ s, N.matrix T s (u (.inl ())) * a x₀ (update u (.inl ()) s)) *
        (∑ s, N.matrix T' (u (.inl ())) s * b (update u (.inl ()) s) y₀) =
      LinearMap.trace ℂ N.homology (N.orientation.inducedMap T *
        bentOperator ρ a b * N.orientation.inducedMap T') := by
  obtain ⟨σ, hσ, h⟩ := D.isChainMap ha
  obtain ⟨σ', hσ', h'⟩ := D.isChainMap hb
  let M : Unit ⊕ Unit → FloerSlice := Sum.elim (fun _ => N) fun _ => K
  let k : Unit ⊕ Unit := .inl ()
  let e := finBasis ℂ N.homology
  let e' := finBasis ℂ K.homology
  have h1 := D.sum_mul_eq_sum_basis ρ (K := M) (r := sumOrder Unit Unit) sumOrder_injective
    (signedSum_transpose_matrix (k := k) (T := T) hT hd (g := a x₀) fun u => ?_)
    (signedSum_matrix (k := k) (T := T') hT' hd' (g := fun u => b u y₀) fun u => ?_)
    (β := fun k => Fin (finrank ℂ (M k).homology)) fun k => finBasis ℂ (M k).homology
  · refine h1.trans ((sum_pi_pair _).trans ((sum_congr rfl fun i _ => ?_).trans
      (trace_mul_mul_eq_sum e _ _ _).symm))
    refine Eq.trans (sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ ?_)
      (apply_slant_eq_sum e' (copairingOf (a.value ρ)) (pairingOf (b.value ρ))
        (e.coord i ∘ₗ N.orientation.inducedMap T) (N.orientation.inducedMap T' (e i))).symm
    · let ξ : ∀ k, Dual ℂ (M k).homology := Sum.rec (fun _ => e.coord i) fun _ => e'.coord j
      refine Eq.trans ?_ ((D.evaluation_update_cochain ρ ha 0 ξ (k := .inl ()) hT).symm.trans
        (toBilinear_update_inl (a.value ρ 0) ξ _).symm)
      rw [evaluation_apply, Fintype.sum_subsingleton _ x₀]
      refine sum_congr rfl fun s _ => congrArg₂ (· * ·) ?_ ?_
      · exact (mul_one _).symm.trans (congrArg (_ * ·) (Fintype.prod_empty _).symm)
      · exact prod_congr rfl fun k _ => by rcases k with _ | _ <;> rfl
    · let x : ∀ k, (M k).homology := Sum.rec (fun _ => e i) fun _ => e' j
      refine Eq.trans ?_ ((D.evaluation_update_chain ρ hb x 0 (i := .inl ()) hT').symm.trans
        (congrArg (MultilinearMap.constLinearEquivOfIsEmpty ℂ ℂ _ ℂ).symm
          (toBilinear_update_inl (b.value ρ) x _)).symm)
      rw [evaluation_apply]
      refine sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_subsingleton _ y₀]
      refine Eq.trans ?_ ((congrArg (HMul.hMul _) (Fintype.prod_empty _)).trans (mul_one _)).symm
      exact congrArg (HMul.hMul _) (prod_congr rfl fun k _ => by rcases k with _ | _ <;> rfl)
  · have h3 := h x₀ u
    rw [signedSum, sum_of_isEmpty] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left (hσ _ _)
  · refine (h' u y₀).trans ?_
    rw [signedSum, sum_of_isEmpty, mul_zero]

private theorem inducedEndomorphism_id {V : Type*} [AddCommGroup V] [Module ℂ V] (D : End ℂ V) :
    inducedEndomorphism D LinearMap.id = LinearMap.id := by
  rw [AdmissibleFloer.inducedEndomorphism_eq (D := D) (T := LinearMap.id) (by simp)]
  exact AdmissibleFloer.homologyMap_id _

include ha hb in
/-- The same with an operator on one side only. -/
theorem sum_mul_eq_trace_mul (hT : Commute N.differential (N.matrix T))
    (hd : ∀ {s t}, N.matrix T s t ≠ 0 → N.parity t = N.parity s) (x₀ y₀) :
    ∑ u : ∀ k, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).Generator,
      (∑ s, N.matrix T s (u (.inl ())) * a x₀ (update u (.inl ()) s)) * b u y₀ =
      LinearMap.trace ℂ N.homology (N.orientation.inducedMap T * bentOperator ρ a b) := by
  have h1 : N.matrix LinearMap.id = 1 := by
    ext s t
    rw [FloerSlice.matrix, LinearMap.id_apply, one_apply, Finsupp.single_apply]
  have h2 : N.orientation.inducedMap LinearMap.id = 1 := inducedEndomorphism_id _
  refine Eq.trans (sum_congr rfl fun u _ => congrArg _ ?_) ((sum_mul_eq_trace ρ D ha hb hT
    (T' := LinearMap.id) (h1 ▸ Commute.one_right _) hd (fun {s t} h => ?_) x₀ y₀).trans ?_)
  · refine ((Fintype.sum_eq_single (u (.inl ())) fun s hs => mul_eq_zero_of_left
      ((congrFun (congrFun h1 _) s).trans (one_apply_ne' hs)) _).trans ?_).symm
    rw [update_eq_self]
    exact (congrArg (· * _) ((congrFun (congrFun h1 _) _).trans (one_apply_eq _))).trans (one_mul _)
  · rw [h1] at h
    exact congrArg _ (not_not.1 fun h' => h (one_apply_ne' h'))
  · rw [h2, mul_one]

omit ha hb in
/-- The operator of a point commutes with that of two bent cylinders. -/
theorem commute_muPoint_bentOperator {e e' : SliceIso K N} {he : e.HasSign false}
    {he' : e'.HasSign false} {r₁ r₂} (ha : D.IsMatrix (e.coevaluation he).toBordism r r₁ a)
    (hb : D.IsMatrix (e'.evaluation he').toBordism r₂ r' b) :
    Commute (N.orientation.muPoint : End ℂ N.homology) (bentOperator ρ a b) := by
  refine commute_slant (Q := K.orientation.muPoint) (fun ξ η => ?_) fun x y => ?_
  · obtain ⟨z, hz, z', hz', h⟩ := e.exists_mem_target_coevaluation he
    have h1 := D.value_muPoint_of_isMatrix ρ ha 0 (Sum.rec (fun _ => ξ) fun _ => η) _ _ z hz z'
      hz' h
    exact (toBilinear_update_inl _ _ _).trans (h1.trans (toBilinear_update_inr _ _ _).symm)
  · obtain ⟨z, hz, z', hz', h⟩ := e'.exists_mem_target_evaluation he'
    have h1 := D.value_muPoint_of_isMatrix ρ hb (Sum.rec (fun _ => x) fun _ => y) 0 _ _ z hz z'
      hz' h
    exact (pairingOf_update_inl _ _ _ 0).trans (h1.trans (pairingOf_update_inr _ _ _ 0).symm)

end FurtherProofs.InstantonKnot

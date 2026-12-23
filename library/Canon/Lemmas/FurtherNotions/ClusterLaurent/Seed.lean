import Canon.Lemmas.FurtherNotions.ClusterLaurent.Regular
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateRun

/-!
# Laurent polynomials in quantum cluster coordinates

Let a quantum torus be embedded in a division ring `D`. The values at its generators are quantum
cluster coordinates `X i`, and the image of the quantum torus is the ring `laurent k X` of Laurent
polynomials in them. An element of this ring is a Laurent polynomial also in the coordinates after a
mutation exactly if the quantum torus keeps it under the inverse conjugation by the quantum
dilogarithm of the mutated generator.

## Main results

* `mem_laurent_iff`: the image of a quantum torus.
* `exists_mutation`: the embedding that belongs to the coordinates after one mutation.
* `mem_laurent_mutation_iff`: Laurent polynomials in the coordinates after one mutation.
-/

open Skein QuasiRFactorisation FractionImage Cluster

namespace FurtherNotions.ClusterLaurent

variable {I : Type*} {k : Type*} [Field k] {t : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]

variable (k) in
/-- The Laurent polynomials in the elements `X i` of a division ring. -/
def laurent (X : I → D) : Subalgebra k D :=
  Algebra.adjoin k (Set.range X ∪ Set.range fun i => (X i)⁻¹)

section Range

variable {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The inverse of the image of a monomial. -/
theorem inv_apply_e (ρ : QuantumTorus k t ω →ₐ[k] D) (a : Λ) :
    (ρ (QuantumTorus.e t ω a))⁻¹ = ((t ^ ω a a : kˣ) : k) • ρ (QuantumTorus.e t ω (-a)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_smul_comm, ← map_mul, QuantumTorus.e_mul_e_neg, map_smul, map_one, smul_smul,
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

/-- The image of the inverse of a monomial. -/
theorem apply_e_neg (ρ : QuantumTorus k t ω →ₐ[k] D) (a : Λ) :
    ρ (QuantumTorus.e t ω (-a)) = ((t ^ (-ω a a) : kˣ) : k) • (ρ (QuantumTorus.e t ω a))⁻¹ := by
  rw [inv_apply_e, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

/-- The image of a monomial of a sum. -/
theorem apply_e_add (ρ : QuantumTorus k t ω →ₐ[k] D) (a b : Λ) :
    ρ (QuantumTorus.e t ω (a + b)) =
      ((t ^ (-ω a b) : kˣ) : k) • (ρ (QuantumTorus.e t ω a) * ρ (QuantumTorus.e t ω b)) := by
  rw [← map_mul, QuantumTorus.e_mul_e, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

end Range

variable [DecidableEq I]

/-- A subalgebra that contains the images of the generators of a quantum torus and their inverses
contains the image of the quantum torus. -/
theorem apply_mem_of_generators [Finite I] {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ}
    (ρ : QuantumTorus k t ω →ₐ[k] D) (S : Subalgebra k D)
    (h : ∀ i, ρ (QuantumTorus.e t ω (Pi.single i 1)) ∈ S ∧
      (ρ (QuantumTorus.e t ω (Pi.single i 1)))⁻¹ ∈ S) (x : QuantumTorus k t ω) : ρ x ∈ S := by
  cases nonempty_fintype I
  let A : AddSubgroup (I → ℤ) :=
    { carrier := {a | ρ (QuantumTorus.e t ω a) ∈ S ∧ ρ (QuantumTorus.e t ω (-a)) ∈ S}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, neg_zero, QuantumTorus.e_zero, map_one]
        exact ⟨one_mem _, one_mem _⟩
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · rw [apply_e_add]
          exact S.smul_mem (mul_mem ha.1 hb.1) _
        · rw [neg_add, apply_e_add]
          exact S.smul_mem (mul_mem ha.2 hb.2) _
      neg_mem' := fun {a} ha => ⟨ha.2, by rw [neg_neg]; exact ha.1⟩ }
  have hA : ∀ a, a ∈ A := by
    intro a
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    have : (Pi.single i (a i) : I → ℤ) = a i • Pi.single i 1 := by
      ext l
      simp [Pi.single_apply]
    rw [this]
    refine zsmul_mem (show Pi.single i 1 ∈ A from ⟨(h i).1, ?_⟩) _
    rw [apply_e_neg]
    exact S.smul_mem (h i).2 _
  have hx : x ∈ Submodule.span k (Set.range (QuantumTorus.e t ω)) := by
    rw [QuantumTorus.span_e]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨a, rfl⟩ := hw; exact (hA a).1
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | smul r v _ hv => rw [map_smul]; exact S.smul_mem hv _

/-- The image of a quantum torus consists of the Laurent polynomials in the generators. -/
theorem mem_laurent_iff [Finite I] {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ}
    (ρ : QuantumTorus k t ω →ₐ[k] D) {X : I → D}
    (hX : ∀ i, ρ (QuantumTorus.e t ω (Pi.single i 1)) = X i) {y : D} :
    y ∈ laurent k X ↔ ∃ x, ρ x = y := by
  constructor
  · intro h
    refine (Algebra.adjoin_le ?_ : laurent k X ≤ ρ.range) h
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, hX i⟩
    · exact ⟨((t ^ ω (Pi.single i 1) (Pi.single i 1) : kˣ) : k) •
        QuantumTorus.e t ω (-Pi.single i 1), by
          show ρ _ = (X i)⁻¹
          rw [map_smul, ← inv_apply_e, hX]⟩
  · rintro ⟨x, rfl⟩
    exact apply_mem_of_generators ρ _ (fun i => by
      rw [hX]
      exact ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩) x

/-- **The embedding after a mutation.** Let the generators of a quantum torus whose form is twice
the transpose of the exchange function `ε` have the values `X i` under an embedding `ρ`, and let the
entries `ε j i` be integers. The coordinates after the mutation at `j` are the values at the
generators of an embedding `g` of the quantum torus of an isometric lattice, and `g x = ρ y` holds
exactly if `y` is conjugate to the monomial image of `x` under the quantum dilogarithm of the
generator of `j`. -/
theorem exists_mutation [Finite I] {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {ρ : QuantumTorus k t ω →ₐ[k] D}
    (hρ : Function.Injective ρ) {ε : I → I → ℚ} {X : I → D}
    (hε : ∀ i i', (ω (Pi.single i 1) (Pi.single i' 1) : ℚ) = 2 * ε i' i)
    (hX : ∀ i, ρ (QuantumTorus.e t ω (Pi.single i 1)) = X i) {j : I}
    (hj : ∀ i, ∃ e : ℤ, ε j i = e) :
    ∃ (M : (I → ℤ) →+ (I → ℤ)) (ω' : (I → ℤ) →+ (I → ℤ) →+ ℤ)
      (hM : ∀ a b, ω (M a) (M b) = ω' a b) (g : QuantumTorus k t ω' →ₐ[k] D),
      (∀ a, M (M a) = a) ∧ (∀ m, m ≠ j → ∀ a, M a m = a m) ∧
      (∀ m, m ≠ j → ε j m ≤ 0 → M (Pi.single m 1) = Pi.single m 1) ∧
      Function.Injective g ∧ (∀ a b, ω' b a = -ω' a b) ∧
      (∀ i i', (ω' (Pi.single i 1) (Pi.single i' 1) : ℚ) =
        2 * CoordinateSeed.mutateExchange ε j i' i) ∧
      (∀ i, g (QuantumTorus.e t ω' (Pi.single i 1)) =
        coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j] i) ∧
      ∀ x y, g x = ρ y ↔ torusToHahn t ω (Pi.evalAddMonoidHom _ j) y *
          hahnDilog t ω (Pi.evalAddMonoidHom _ j) (Pi.single j 1) =
        hahnDilog t ω (Pi.evalAddMonoidHom _ j) (Pi.single j 1) *
          torusToHahn t ω (Pi.evalAddMonoidHom _ j) (QuantumTorus.map M hM x) := by
  cases nonempty_fintype I
  choose e he using hj
  set C : I → I → ℤ := fun i => Pi.single i 1 with hC
  set δ : (I → ℤ) →+ ℤ := Pi.evalAddMonoidHom _ j with hδ
  let w : I → ℤ := fun i => if i = j then -2 else max (e i) 0
  let d : (I → ℤ) →+ ℤ := ∑ i, w i • Pi.evalAddMonoidHom (fun _ => ℤ) i
  have hd : ∀ i, d (C i) = w i := fun i => by
    simp [d, hC, AddMonoidHom.finsetSum_apply, Pi.single_apply]
  let M : (I → ℤ) →+ (I → ℤ) := AddMonoidHom.id _ + (zmultiplesHom (I → ℤ) (C j)).comp d
  have hMa : ∀ a, M a = a + d a • C j := fun a => rfl
  have hMM : ∀ a, M (M a) = a := fun a => by
    have hw : w j = -2 := if_pos rfl
    rw [hMa, hMa, map_add, map_zsmul, hd, hw]
    module
  have hMC : ∀ i, M (C i) = GreenRun.step (-ω) C j i := fun i => by
    rw [hMa, hd]
    by_cases hi : i = j
    · subst hi
      rw [GreenRun.step_self]
      simp only [w, if_true]
      module
    · rw [greenStep_of_ne hω hε hi (he i)]
      simp only [w, if_neg hi]
      rfl
  let ω' : (I → ℤ) →+ (I → ℤ) →+ ℤ := (ω.comp M).compl₂ M
  have hM : ∀ a b, ω (M a) (M b) = ω' a b := fun a b => rfl
  have S := isSetting_torusToHahn δ hρ
  have hpos : 0 < δ (C j) := by simp [hδ, hC]
  obtain ⟨W, hW⟩ := isUnit_hahnDilog (t := t) (ω := ω) (φ := δ) (C j)
  let f : QuantumTorus k t ω' →ₐ[k] HahnSeries ℤ (QuantumTorus k t ω) :=
    (MulSemiringAction.toAlgEquiv k (HahnSeries ℤ (QuantumTorus k t ω))
      (ConjAct.toConjAct W)).toAlgHom.comp ((torusToHahn t ω δ).comp (QuantumTorus.map M hM))
  have hf : ∀ y, f y = W.val * torusToHahn t ω δ (QuantumTorus.map M hM y) * W⁻¹.val :=
    fun y => rfl
  have hXi : ∀ i, IsImage ρ (torusToHahn t ω δ) (X i)
      ((1 : (HahnSeries ℤ (QuantumTorus k t ω))ˣ).val * hahnMono t ω δ (C i) *
        (1 : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)⁻¹.val) := fun i => by
    rw [← hX i]
    simpa using isImage_apply (ι := ρ) (j := torusToHahn t ω δ) (QuantumTorus.e t ω (C i))
  obtain ⟨g, hg, himg⟩ := exists_algHom_isImage hρ f
    (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j]) fun i => by
      rw [hf, QuantumTorus.map_e, torusToHahn_e]
      have h := isImage_mutateCoordinates hρ hω hq (fun i => ⟨e i, he i⟩) hε hpos 1 W hW hXi i
      rw [one_mul] at h
      rw [show M (Pi.single i 1) = GreenRun.step (-ω) C j i from hMC i]
      exact h
  have hiff : ∀ x y, g x = ρ y ↔ torusToHahn t ω δ y * hahnDilog t ω δ (C j) =
      hahnDilog t ω δ (C j) * torusToHahn t ω δ (QuantumTorus.map M hM x) := by
    intro x y
    have hy := isImage_apply (ι := ρ) (j := torusToHahn t ω δ) y
    have hx := himg x
    rw [hf] at hx
    constructor
    · intro h
      rw [h] at hx
      rw [hy.unique S hx, ← hW, Units.inv_mul_cancel_right]
    · intro h
      refine hx.eq_of_eq S ?_
      rw [← hW] at h
      rw [← h, Units.mul_inv_cancel_right]
      exact hy
  refine ⟨M, ω', hM, g, hMM, fun m hm a => ?_, fun m hm hs => ?_, ?_, fun a b => ?_, fun i i' => ?_,
    hg, hiff⟩
  · rw [hMa]
    simp [hC, hm]
  · rw [show M (Pi.single m 1) = _ from hMC m, greenStep_of_ne hω hε hm (he m)]
    rw [he m] at hs
    rw [max_eq_right (by exact_mod_cast hs), zero_smul, add_zero]
  · refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
    have h := (hiff x 0).1 (by rw [hx, map_zero])
    rw [map_zero, zero_mul, ← hW, eq_comm, Units.mul_right_eq_zero,
      map_eq_zero_iff _ torusToHahn_injective] at h
    exact (map_eq_zero_iff _ (QuantumTorus.map_injective M hM
      (Function.LeftInverse.injective hMM))).1 h
  · exact hω _ _
  · rw [← hM, show M (Pi.single i 1) = _ from hMC i, show M (Pi.single i' 1) = _ from hMC i']
    exact form_greenStep hω hε (fun i => ⟨e i, he i⟩) i i'

/-- The map of quantum tori of an involution undoes itself. -/
theorem map_map_of_involutive {Λ : Type*} [AddCommGroup Λ] {ω ω' : Λ →+ Λ →+ ℤ} (M : Λ →+ Λ)
    (hM : ∀ a b, ω (M a) (M b) = ω' a b) (hM' : ∀ a b, ω' (M a) (M b) = ω a b)
    (h : ∀ a, M (M a) = a) (x : QuantumTorus k t ω) :
    QuantumTorus.map M hM (QuantumTorus.map M hM' x) = x := by
  have hcomp : (QuantumTorus.map (q := t) M hM).comp (QuantumTorus.map M hM') = AlgHom.id k _ :=
    QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, QuantumTorus.map_e, QuantumTorus.map_e, h, AlgHom.id_apply]
  exact AlgHom.congr_fun hcomp x

/-- **Laurent polynomials after one mutation.** The image of an element of the quantum torus is a
Laurent polynomial in the coordinates after the mutation at `j` exactly if the element is regular
for the generator of `j`. -/
theorem mem_laurent_mutation_iff [Finite I] {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ}
    (hω : ∀ a b, ω b a = -ω a b) (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1)
    {ρ : QuantumTorus k t ω →ₐ[k] D} (hρ : Function.Injective ρ) {ε : I → I → ℚ} {X : I → D}
    (hε : ∀ i i', (ω (Pi.single i 1) (Pi.single i' 1) : ℚ) = 2 * ε i' i)
    (hX : ∀ i, ρ (QuantumTorus.e t ω (Pi.single i 1)) = X i) {j : I}
    (hj : ∀ i, ∃ e : ℤ, ε j i = e) (y : QuantumTorus k t ω) :
    ρ y ∈ laurent k (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j]) ↔
      y ∈ regular t ω (Pi.evalAddMonoidHom _ j) (Pi.single j 1) := by
  obtain ⟨M, ω', hM, g, hMM, -, -, -, -, -, hg, hiff⟩ := exists_mutation hω hq hρ hε hX hj
  rw [mem_laurent_iff g hg, mem_regular]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (hiff x y).1 hx⟩
  · rintro ⟨z, hz⟩
    have hM' : ∀ a b, ω' (M a) (M b) = ω a b := fun a b => by rw [← hM, hMM, hMM]
    exact ⟨QuantumTorus.map M hM' z, (hiff _ y).2 (by
      rw [map_map_of_involutive M hM hM' hMM]
      exact hz)⟩

end FurtherNotions.ClusterLaurent

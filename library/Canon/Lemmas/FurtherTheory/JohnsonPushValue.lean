/-
The Johnson value of a push in a free group with the boundary word as the relator.
-/
import Canon.Lemmas.GroupTheory.CommutatorWedge
import Canon.Lemmas.LinearAlgebra.ExteriorContraction
import Canon.Lemmas.Surface.JohnsonValue

/-!
# The Johnson value of a push

Let `F` be free on the `aᵢ`, `bᵢ` with classes a basis `c` in which the form `Q` is `k = ± 1` times
the symplectic one. If an endomorphism is the conjugation by `v` modulo the normal closure of
`∏ ⁅aᵢ, bᵢ⁆`, a Johnson value of it can only be `-k • [v] ∧ ∑ c aᵢ ∧ c bᵢ`: the displacement of
`x` is then `[v] ∧ [x]` up to a multiple of `∑ c aᵢ ∧ c bᵢ`, and an element of `⋀³` all of whose
contractions are such multiples is zero.

## Main result

* `FurtherTheory.JohnsonPush.coe_eq_of_push`: the value.
-/

open scoped commutatorElement
open Surface (surfaceRelator symplecticSum IsJohnsonValue)

noncomputable section

namespace FurtherTheory.JohnsonPush

variable {A : Type*} [AddCommGroup A] [Module ℤ A] {g : ℕ}
  {hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A}
  (c : Module.Basis (Fin g ⊕ Fin g) ℤ A) (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x)
  {Q : LinearMap.BilinForm ℤ A} {k : ℤ} (hk : k * k = 1)
  (hQ : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1))

/-- The element `∑ c aᵢ ∧ c bᵢ`. -/
abbrev omega : ExteriorAlgebra ℤ A :=
  ∑ i, ExteriorAlgebra.ι ℤ (c (.inl i)) * ExteriorAlgebra.ι ℤ (c (.inr i))

/-- The element `∑ c aᵢ ∧ c bᵢ` has degree two. -/
theorem omega_mem : omega c ∈ ⋀[ℤ]^2 A := by
  rw [ExteriorAlgebra.exteriorPower, pow_two]
  exact sum_mem fun i _ => Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The product of a vector and `∑ c aᵢ ∧ c bᵢ` has degree three. -/
theorem ι_mul_omega_mem (a : A) : ExteriorAlgebra.ι ℤ a * omega c ∈ ⋀[ℤ]^3 A := by
  rw [ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul ⟨a, rfl⟩ (omega_mem c)

include hQ in
/-- The functional of a generator, on the generators. -/
theorem flip_apply_basis (x y : Fin g ⊕ Fin g) :
    Q.flip (c x) (c y) = k * symplecticSum (Pi.single y 1) (Pi.single x 1) :=
  hQ y x

include hQ in
/-- The contraction of `∑ c aᵢ ∧ c bᵢ` by the functional of a generator. -/
theorem contractLeft_omega (x : Fin g ⊕ Fin g) :
    CliffordAlgebra.contractLeft (Q.flip (c x)) (omega c) = k • ExteriorAlgebra.ι ℤ (c x) := by
  classical
  rw [map_sum]
  simp only [ExteriorAlgebra.contractLeft_ι_mul_ι, flip_apply_basis c hQ]
  rcases x with j | j <;>
    · rw [Finset.sum_eq_single j]
      · simp [symplecticSum, Pi.single_apply, Algebra.smul_def]
      · intro i _ hij
        simp [symplecticSum, Pi.single_apply, hij.symm, Algebra.smul_def]
      · simp

include hk hQ in
/-- An element of degree three all of whose contractions are multiples of `∑ c aᵢ ∧ c bᵢ` is
zero. -/
theorem eq_zero_of_contractLeft_mem_span {d : ExteriorAlgebra ℤ A} (hd : d ∈ ⋀[ℤ]^3 A)
    (h : ∀ x, ∃ m : ℤ, CliffordAlgebra.contractLeft (Q.flip (c x)) d = m • omega c) : d = 0 := by
  classical
  have hflip : ∀ x, Q.flip (c x) =
      Sum.elim (fun i => (-k) • c.coord (.inr i)) (fun i => k • c.coord (.inl i)) x := by
    intro x
    refine c.ext fun y => ?_
    rw [flip_apply_basis c hQ]
    rcases x with i | i <;> rcases y with j | j <;> rcases eq_or_ne j i with rfl | hji <;>
      simp [symplecticSum, Pi.single_apply, *] <;> aesop
  have hcoord : ∀ r, ∃ m : ℤ, CliffordAlgebra.contractLeft (c.coord r) d = m • omega c := by
    rintro (i | i)
    · obtain ⟨m, hm⟩ := h (.inr i)
      refine ⟨k * m, ?_⟩
      rw [mul_smul, ← hm, hflip, Sum.elim_inr, map_zsmul, LinearMap.smul_apply, smul_smul, hk,
        one_zsmul]
    · obtain ⟨m, hm⟩ := h (.inl i)
      refine ⟨-k * m, ?_⟩
      rw [mul_smul, ← hm, hflip, Sum.elim_inl, map_zsmul, LinearMap.smul_apply, smul_smul,
        neg_mul_neg, hk, one_zsmul]
  refine ExteriorAlgebra.eq_of_contractLeft_coord_eq c three_ne_zero hd (zero_mem _) fun r => ?_
  obtain ⟨m, hm⟩ := hcoord r
  -- contract twice with the same coordinate, then with that of the partner
  let s : Fin g ⊕ Fin g := r.swap
  have h0 := congrArg (fun z => ExteriorAlgebra.algebraMapInv
    (CliffordAlgebra.contractLeft (c.coord s) (CliffordAlgebra.contractLeft (c.coord r) z))) hm
  simp only [CliffordAlgebra.contractLeft_contractLeft, map_zero, map_zsmul, map_sum,
    ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft, smul_eq_mul] at h0
  have hm0 : m = 0 := by
    rcases r with j | j <;> simp only [s, Sum.swap_inl, Sum.swap_inr] at h0
    all_goals
      rw [Finset.sum_eq_single j] at h0
      · simpa [Module.Basis.coord_apply, Finsupp.single_apply] using h0.symm
      · intro i _ hij
        simp [Module.Basis.coord_apply, hij]
      · simp
  rw [hm, hm0, zero_zsmul, map_zero]

include hc hk hQ in
/-- **The value of a push** along `v` is `-k • [v] ∧ ∑ c aᵢ ∧ c bᵢ`. -/
theorem coe_eq_of_push {θ : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g)}
    (v : FreeGroup (Fin g ⊕ Fin g))
    (hpush : ∀ a, θ a * (v * a * v⁻¹)⁻¹ ∈ Subgroup.normalClosure {surfaceRelator g})
    {t : ⋀[ℤ]^3 A} (ht : IsJohnsonValue (fun a => (hF a).toAdd) Q θ t) :
    (t : ExteriorAlgebra ℤ A) = (-k) • (ExteriorAlgebra.ι ℤ (hF v).toAdd * omega c) := by
  obtain ⟨w, hwmul, hwcomm, hwzero⟩ := FreeGroup.exists_commutatorWedge c hF
  set L := (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 with hL
  have hcomm : ∀ p q : FreeGroup (Fin g ⊕ Fin g), ⁅p, q⁆ ∈ L := fun p q =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top p) (Subgroup.mem_top q)
  have hone : w 1 = 0 := hwzero 1 (one_mem _)
  have hcls : ∀ u ∈ L, (hF u).toAdd = 0 := fun u hu => congrArg Multiplicative.toAdd
    (Abelianization.commutator_subset_ker hF (by rwa [← Subgroup.top_lowerCentralSeries_one]))
  have hprod : ∀ {n : ℕ} (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)),
      (List.ofFn fun i => ⁅y i, z i⁆).prod ∈ L ∧ w (List.ofFn fun i => ⁅y i, z i⁆).prod =
        ∑ i, ExteriorAlgebra.ι ℤ (hF (y i)).toAdd * ExteriorAlgebra.ι ℤ (hF (z i)).toAdd := by
    intro n
    induction n with
    | zero => exact fun y z => ⟨by simp, by simp [hone]⟩
    | succ n ih =>
      intro y z
      obtain ⟨h1, h2⟩ := ih (fun i => y i.succ) fun i => z i.succ
      rw [List.ofFn_succ, List.prod_cons]
      exact ⟨mul_mem (hcomm _ _) h1, by rw [hwmul _ (hcomm _ _), hwcomm, h2, Fin.sum_univ_succ]⟩
  have hR : surfaceRelator g ∈ L ∧ w (surfaceRelator g) = omega c := by
    have e : surfaceRelator g = (List.ofFn fun i =>
        ⁅FreeGroup.of (.inl i : Fin g ⊕ Fin g), FreeGroup.of (.inr i)⁆).prod := by
      simp [surfaceRelator, commutatorElement_def]
    rw [e]
    obtain ⟨h1, h2⟩ := hprod (fun i => FreeGroup.of (.inl i : Fin g ⊕ Fin g))
      fun i => FreeGroup.of (.inr i)
    exact ⟨h1, by simpa only [hc] using h2⟩
  -- the normal closure of the word
  have hN : ∀ r ∈ Subgroup.normalClosure {surfaceRelator g},
      r ∈ L ∧ ∃ m : ℤ, w r = m • omega c := by
    intro r hr
    induction hr using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨R, hR', hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain rfl := Set.mem_singleton_iff.1 hR'
      obtain ⟨p, rfl⟩ := isConj_iff.1 hconj
      have e : p * surfaceRelator g * p⁻¹ = ⁅p, surfaceRelator g⁆ * surfaceRelator g := by
        simp [commutatorElement_def]
      refine ⟨Subgroup.Normal.conj_mem inferInstance _ hR.1 p, 1, ?_⟩
      rw [e, hwmul _ (hcomm _ _), hwcomm, hcls _ hR.1, map_zero, mul_zero, zero_add, hR.2,
        one_zsmul]
    | one => exact ⟨one_mem _, 0, by rw [hone, zero_zsmul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx, m, hm⟩ := hx
      obtain ⟨hy, m', hm'⟩ := hy
      exact ⟨mul_mem hx hy, m + m', by rw [hwmul x hx, hm, hm', add_zsmul]⟩
    | inv x _ hx =>
      obtain ⟨hx, m, hm⟩ := hx
      refine ⟨inv_mem hx, -m, ?_⟩
      rw [neg_zsmul, eq_neg_iff_add_eq_zero, ← hm, ← hwmul _ (inv_mem hx), inv_mul_cancel, hone]
  -- the displacement of a generator
  have hdisp : ∀ x, ∃ m : ℤ, CliffordAlgebra.contractLeft (Q.flip (c x)) (t : ExteriorAlgebra ℤ A) =
      m • omega c + ExteriorAlgebra.ι ℤ (hF v).toAdd * ExteriorAlgebra.ι ℤ (c x) := by
    intro x
    set a := FreeGroup.of x
    obtain ⟨n, y, z, hm, hs⟩ := ht a
    obtain ⟨hr, m, hm'⟩ := hN _ (hpush a)
    refine ⟨m, ?_⟩
    have h1 : w (θ a * a⁻¹) = w (List.ofFn fun i => ⁅y i, z i⁆).prod := by
      conv_lhs => rw [show θ a * a⁻¹ = θ a * a⁻¹ * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹ *
        (List.ofFn fun i => ⁅y i, z i⁆).prod from (inv_mul_cancel_right _ _).symm]
      rw [hwmul _ (Subgroup.lowerCentralSeries_antitone _ one_le_two hm), hwzero _ hm, zero_add]
    have h2 : θ a * a⁻¹ = θ a * (v * a * v⁻¹)⁻¹ * ⁅v, a⁆ := by
      simp only [commutatorElement_def]; group
    rw [h2, hwmul _ hr, hm', hwcomm, (hprod y z).2, hs] at h1
    simpa only [a, hc] using h1.symm
  have hd : (t : ExteriorAlgebra ℤ A) + k • (ExteriorAlgebra.ι ℤ (hF v).toAdd * omega c) = 0 := by
    refine eq_zero_of_contractLeft_mem_span c hk hQ
      (add_mem t.2 (zsmul_mem (ι_mul_omega_mem c _) k)) fun x => ?_
    obtain ⟨m, hm⟩ := hdisp x
    refine ⟨m + k * Q.flip (c x) (hF v).toAdd, ?_⟩
    rw [map_add, map_zsmul, hm, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul,
      contractLeft_omega c hQ, mul_smul_comm, smul_sub, smul_smul k k, hk, one_zsmul, add_zsmul,
      mul_zsmul, ← ExteriorAlgebra.ι]
    abel
  rw [neg_zsmul]
  exact eq_neg_of_add_eq_zero_left hd

end FurtherTheory.JohnsonPush

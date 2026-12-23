/-
The fixed subalgebra of one automorphism of a pair without common fixed vectors.
-/
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.Lemmas.Lie.FixedPointFreePair.FiniteOrder

/-!
# The fixed subalgebra

Let `A` and `B` be commuting automorphisms of a semisimple complex Lie algebra with no common
nonzero fixed vector, `A` of finite order.  The fixed subalgebra of `A` carries the automorphism
`B` without a fixed vector, so it is solvable.  The Killing form is nondegenerate on it, so by
Lie's theorem it is abelian and consists of semisimple elements.

## Main definitions

* `LieAlgebra.FixedPointFreePair`: such a pair of automorphisms.
* `LieAlgebra.FixedPointFreePair.fixed`: the fixed subalgebra of the first one.
* `LieAlgebra.FixedPointFreePair.degree`: its eigenspaces, indexed by the integers.

## Main results

* `LieAlgebra.isSolvable_of_forall_apply_eq_self`: an algebra with an injective endomorphism that
  fixes no nonzero vector of the derived algebra is solvable.
* `LieAlgebra.maxGenEigenspace_ad_eq_of_fixed`: commuting fixed vectors are semisimple.
* `LieAlgebra.FixedPointFreePair.lie_eq_zero`: the fixed subalgebra is abelian.
* `LieAlgebra.FixedPointFreePair.maxGenEigenspace_ad_eq`: its elements are semisimple.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra

/-- A finite dimensional algebra with an injective endomorphism that fixes no nonzero element of
the derived algebra is solvable. -/
theorem isSolvable_of_forall_apply_eq_self {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (φ : L →ₗ⁅ℂ⁆ L) (hφ : Function.Injective φ)
    (h : ∀ x ∈ derivedSeries ℂ L 1, φ x = x → x = 0) : IsSolvable L := by
  let r : ℕ → ℕ := fun k => finrank ℂ (derivedSeries ℂ L (k + 1)).toSubmodule
  obtain ⟨k, hk⟩ : ∃ k, ∀ l, r k ≤ r l :=
    ⟨Function.argmin r, fun l => Function.argmin_le r l⟩
  set I := derivedSeries ℂ L (k + 1) with hI
  have hII : ⁅I, I⁆ = I := by
    refine le_antisymm (LieSubmodule.lie_le_left I I) ?_
    have h2 : derivedSeries ℂ L (k + 2) = ⁅I, I⁆ := by
      rw [hI, derivedSeries_def, derivedSeries_def]
      exact derivedSeriesOfIdeal_succ ℂ L ⊤ (k + 1)
    refine (LieSubmodule.toSubmodule_le_toSubmodule _ _).1 (Submodule.eq_of_le_of_finrank_le
      ((LieSubmodule.toSubmodule_le_toSubmodule _ _).2 (LieSubmodule.lie_le_left I I)) ?_).ge
    exact (hk (k + 1)).trans
      (congrArg (fun J : LieIdeal ℂ L => finrank ℂ J.toSubmodule) h2).le
  refine IsSolvable.mk (R := ℂ) (k := k + 1) ?_
  by_contra hne
  have : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot ℂ L L).2 hne
  have hperf : ⁅(⊤ : LieIdeal ℂ I), (⊤ : LieIdeal ℂ I)⁆ = ⊤ := by
    have := LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap (R := ℂ) I 1
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero, hII, derivedSeries_def,
      derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at this
    rw [this]
    exact LieIdeal.comap_incl_self I
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx =>
    LieIdeal.derivedSeries_map_le (f := φ) (k + 1) (LieIdeal.mem_map hx)
  let ψ : I →ₗ⁅ℂ⁆ I :=
    { toFun := fun x => ⟨φ x, hmap x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add φ (x : L) y)
      map_smul' := fun c x => Subtype.ext (map_smul φ c (x : L))
      map_lie' := fun {x y} => Subtype.ext (φ.map_lie (x : L) y) }
  obtain ⟨x, hx0, hx⟩ := ψ.exists_apply_eq_self
    (fun x y hxy => Subtype.ext (hφ (congrArg Subtype.val hxy))) hperf
  exact hx0 (Subtype.ext (h x (derivedSeriesOfIdeal_le le_rfl (Nat.le_add_left 1 k) x.2)
    (congrArg Subtype.val hx)))

/-- In a representation of a solvable Lie algebra, the action of an element composed with that of
a bracket is nilpotent. -/
theorem isNilpotent_toEnd_mul_toEnd_lie {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsSolvable L]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] (x y z : L) :
    IsNilpotent (LieModule.toEnd ℂ L M x * LieModule.toEnd ℂ L M ⁅y, z⁆) := by
  induction hd : finrank ℂ M using Nat.strong_induction_on generalizing M with
  | _ d ih =>
    subst hd
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact ⟨1, by ext m; exact Subsingleton.elim _ _⟩
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ L M
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace M χ)
    rw [LieModule.mem_weightSpace] at hv
    let W : LieSubmodule ℂ L M :=
      { toSubmodule := Submodule.span ℂ {v}
        lie_mem := fun {a m} hm => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
          exact Submodule.mem_span_singleton.2 ⟨c * χ a, by rw [lie_smul, hv, smul_smul]⟩ }
    have hW : ∀ m ∈ W, ⁅⁅y, z⁆, m⁆ = 0 := fun m hm => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [lie_smul, lie_lie, hv z, hv y, lie_smul, lie_smul, hv y, hv z, smul_smul, smul_smul,
        mul_comm (χ z), sub_self, smul_zero]
    have hlt : finrank ℂ (M ⧸ W) < finrank ℂ M := by
      have h1 := Submodule.finrank_quotient_add_finrank W.toSubmodule
      have h2 : finrank ℂ W.toSubmodule = 1 :=
        finrank_span_singleton (fun h => hv0 (Subtype.ext h))
      have h3 : finrank ℂ (M ⧸ W) = finrank ℂ (M ⧸ W.toSubmodule) := rfl
      omega
    obtain ⟨k, hk⟩ := ih _ hlt (M := M ⧸ W) rfl
    have hcomp : ∀ (j : ℕ) (m : M), LieSubmodule.Quotient.mk' W
        (((LieModule.toEnd ℂ L M x * LieModule.toEnd ℂ L M ⁅y, z⁆) ^ j) m) =
        ((LieModule.toEnd ℂ L (M ⧸ W) x * LieModule.toEnd ℂ L (M ⧸ W) ⁅y, z⁆) ^ j)
          (LieSubmodule.Quotient.mk' W m) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        intro m
        rw [pow_succ', pow_succ']
        simp only [Module.End.mul_apply, LieModule.toEnd_apply_apply, LieModuleHom.map_lie]
        rw [ihj]
    refine ⟨k + 1, LinearMap.ext fun m => ?_⟩
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LieModule.toEnd_apply_apply, hW _ ((LieSubmodule.Quotient.mk_eq_zero (N := W)).1
        (by rw [hcomp, hk]; rfl)), lie_zero]
    rfl

/-- When the fixed vectors of an automorphism commute and the Killing form is nondegenerate on them,
they are semisimple. -/
theorem maxGenEigenspace_ad_eq_of_fixed {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g] (A : g ≃ₗ⁅ℂ⁆ g)
    (hA : ∀ x y, A x = x → A y = y → ⁅x, y⁆ = 0)
    (hA0 : ∀ x, A x = x → (∀ y, A y = y → killingForm ℂ g x y = 0) → x = 0) {x : g} (hx : A x = x)
    (a : ℂ) : maxGenEigenspace (ad ℂ g x) a = eigenspace (ad ℂ g x) a := by
  set f : End ℂ g := ad ℂ g x with hf
  set E : ℂ → Submodule ℂ g := fun b => f.maxGenEigenspace b with hE
  have hEtop : ⨆ b, E b = ⊤ := iSup_maxGenEigenspace_eq_top f
  obtain ⟨D, hD⟩ := exists_apply_eq_smul f id
  obtain ⟨y, hy⟩ := LieEquiv.exists_eq_ad_of_scalar hEtop D fun b c u hu v hv => by
    have huv : ⁅u, v⁆ ∈ E (b + c) := LieModule.lie_mem_maxGenEigenspace_toEnd hu hv
    rw [hD _ _ huv, hD b u hu, hD c v hv, smul_lie, lie_smul, id, id, id, add_smul]
  have hcomm : ∀ T : End ℂ g, Commute f T → ∀ v, D (T v) = T (D v) := fun T hT v => by
    have hv : v ∈ ⨆ b, E b := hEtop ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem b u hu =>
      rw [hD b u hu, hD b _ (f.mapsTo_maxGenEigenspace_of_comm hT b hu), map_smul]
    | zero => simp
    | add u w _ _ h1 h2 => simp [map_add, h1, h2]
  have hAy : A y = y := LieEquiv.apply_eq_self_of_commute A fun v => by
    rw [← hy, ← hy]
    refine (hcomm (A : End ℂ g) (LinearMap.ext fun w => ?_) v).symm
    simp only [hf, Module.End.mul_apply, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, ad_apply]
    rw [← LieEquiv.coe_toLieHom, LieHom.map_lie, LieEquiv.coe_toLieHom, hx]
  have hpow : ∀ (k : ℕ) (b : ℂ) (u : g), u ∈ E b →
      ((f - D) ^ k) u = ((f - b • 1) ^ k) u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro b u hu
      have h1 : (f - D) u = (f - b • 1) u := by simp [hD b u hu]
      have h2 : (f - b • 1) u ∈ E b := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact sub_mem (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) b hu)
          ((E b).smul_mem b hu)
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h1, ih b _ h2]
  have hnil : IsNilpotent (f - D) := by
    rw [Module.End.isNilpotent_iff_of_finite]
    intro v
    have hv : v ∈ ⨆ b, E b := hEtop ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem b u hu =>
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace f b u).1 hu
      exact ⟨k, (hpow k b u hu).trans hk⟩
    | zero => exact ⟨0, by simp⟩
    | add u w _ _ h1 h2 =>
      obtain ⟨p, hp⟩ := h1
      obtain ⟨q, hq⟩ := h2
      exact ⟨p + q, by rw [map_add, pow_map_zero_of_le (Nat.le_add_right p q) hp,
        pow_map_zero_of_le (Nat.le_add_left q p) hq, add_zero]⟩
  have hxy : x - y = 0 := by
    refine hA0 (x - y) (by rw [map_sub, hx, hAy]) fun z hz => ?_
    have had : ad ℂ g (x - y) = f - D := by
      ext v
      simp [hf, hy v]
    have hc : Commute f (ad ℂ g z) := LinearMap.ext fun w => by
      simp only [hf, Module.End.mul_apply, ad_apply]
      rw [leibniz_lie x z w, hA x z hx hz, zero_lie, zero_add]
    have hcD : Commute D (ad ℂ g z) := LinearMap.ext fun w => hcomm _ hc w
    rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp]
    refine (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero
    change IsNilpotent (ad ℂ g (x - y) * ad ℂ g z)
    rw [had]
    exact (hc.sub_left hcD).isNilpotent_mul_right hnil
  refine le_antisymm (fun v hv => mem_eigenspace_iff.2 ?_) eigenspace_le_maxGenEigenspace
  rw [hf, ad_apply, sub_eq_zero.1 hxy, ← hy, hD a v hv, id]

/-- A pair of commuting automorphisms without a common nonzero fixed vector, the first of finite
order. -/
structure FixedPointFreePair (g : Type*) [LieRing g] [LieAlgebra ℂ g] where
  /-- The automorphism of finite order. -/
  A : g ≃ₗ⁅ℂ⁆ g
  /-- The other automorphism. -/
  B : g ≃ₗ⁅ℂ⁆ g
  /-- A period of the first automorphism. -/
  order : ℕ
  order_pos : 0 < order
  pow_order : (A : End ℂ g) ^ order = 1
  commute : ∀ x, A (B x) = B (A x)
  eq_zero : ∀ x, A x = x → B x = x → x = 0

namespace FixedPointFreePair

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (P : FixedPointFreePair g)

/-- The primitive root of unity of the order of the first automorphism. -/
def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / P.order)

theorem isPrimitiveRoot_root : IsPrimitiveRoot P.root P.order :=
  Complex.isPrimitiveRoot_exp _ P.order_pos.ne'

theorem root_ne_zero : P.root ≠ 0 := Complex.exp_ne_zero _

/-- The elements of degree `j`. -/
def degree (j : ℤ) : Submodule ℂ g := eigenspace (P.A : End ℂ g) (P.root ^ j)

theorem mem_degree {j : ℤ} {v : g} : v ∈ P.degree j ↔ P.A v = P.root ^ j • v :=
  mem_eigenspace_iff

theorem degree_eq_of_dvd {i j : ℤ} (h : (P.order : ℤ) ∣ i - j) : P.degree i = P.degree j := by
  rw [degree, degree, show i = j + (i - j) by ring, zpow_add₀ P.root_ne_zero,
    (P.isPrimitiveRoot_root.zpow_eq_one_iff_dvd _).2 h, mul_one]

theorem lie_mem_degree {i j : ℤ} {u v : g} (hu : u ∈ P.degree i) (hv : v ∈ P.degree j) :
    ⁅u, v⁆ ∈ P.degree (i + j) := by
  rw [mem_degree] at hu hv ⊢
  rw [← LieEquiv.coe_toLieHom, LieHom.map_lie, LieEquiv.coe_toLieHom, hu, hv, smul_lie, lie_smul,
    smul_smul, zpow_add₀ P.root_ne_zero]

/-- The fixed subalgebra of the first automorphism. -/
def fixed : LieSubalgebra ℂ g :=
  { P.degree 0 with
    lie_mem' := fun {u v} hu hv => by simpa using P.lie_mem_degree hu hv }

theorem mem_fixed {x : g} : x ∈ P.fixed ↔ P.A x = x := by
  change x ∈ P.degree 0 ↔ _
  simp [mem_degree]

theorem B_mem_degree {j : ℤ} {v : g} (hv : v ∈ P.degree j) : P.B v ∈ P.degree j := by
  rw [mem_degree] at hv ⊢
  rw [P.commute, hv]
  simp

theorem B_mem_fixed {x : g} (hx : x ∈ P.fixed) : P.B x ∈ P.fixed := P.B_mem_degree hx

variable [FiniteDimensional ℂ g]

/-- The degrees span. -/
theorem iSup_degree : ⨆ j, P.degree j = ⊤ := by
  have hsq : Squarefree (Polynomial.X ^ P.order - Polynomial.C (1 : ℂ)) :=
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.2 P.order_pos.ne')
      one_ne_zero).squarefree
  have hss : Module.End.IsSemisimple (P.A : End ℂ g) :=
    isSemisimple_of_squarefree_aeval_eq_zero hsq
      (by rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, P.pow_order,
        sub_self])
  rw [eq_top_iff, ← hss.iSup_eigenspace_eq_top]
  refine iSup_le fun a => ?_
  by_cases ha : HasEigenvalue (P.A : End ℂ g) a
  · obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have h1 : a ^ P.order = 1 := smul_left_injective ℂ hv.2
      (by simp only [← hv.pow_apply, P.pow_order, Module.End.one_apply, one_smul])
    have : NeZero P.order := ⟨P.order_pos.ne'⟩
    obtain ⟨i, -, rfl⟩ := P.isPrimitiveRoot_root.eq_pow_of_pow_eq_one h1
    exact le_iSup_of_le (i : ℤ) (by rw [degree, zpow_natCast])
  · simp only [hasEigenvalue_iff, not_not] at ha
    simp [ha]

omit [FiniteDimensional ℂ g] in
/-- Degrees pair only with their negatives under the Killing form. -/
theorem killingForm_eq_zero_of_not_dvd {i j : ℤ} {u v : g} (hu : u ∈ P.degree i)
    (hv : v ∈ P.degree j) (h : ¬(P.order : ℤ) ∣ i + j) : killingForm ℂ g u v = 0 := by
  by_contra h2
  have h1 := killingForm_of_equiv_apply P.A u v
  rw [P.mem_degree.1 hu, P.mem_degree.1 hv, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    ← zpow_add₀ P.root_ne_zero, smul_eq_mul, mul_eq_right₀ h2] at h1
  exact h ((P.isPrimitiveRoot_root.zpow_eq_one_iff_dvd _).1 (by simpa [add_comm] using h1))

variable [IsKilling ℂ g]

/-- The Killing form is nondegenerate on the fixed subalgebra. -/
theorem eq_zero_of_forall_killingForm {x : g} (hx : x ∈ P.fixed)
    (h : ∀ y ∈ P.fixed, killingForm ℂ g x y = 0) : x = 0 :=
  (IsKilling.killingForm_nondegenerate ℂ g).1 x fun v => by
    have hv : v ∈ ⨆ j, P.degree j := P.iSup_degree ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem j u hu =>
      by_cases hj : (P.order : ℤ) ∣ j
      · exact h u (by
          change u ∈ P.degree 0
          rwa [← P.degree_eq_of_dvd (i := j) (by simpa using hj)])
      · exact P.killingForm_eq_zero_of_not_dvd hx hu (by simpa using hj)
    | zero => simp
    | add u w _ _ h1 h2 => simp [map_add, h1, h2]

omit [IsKilling ℂ g] in
/-- The second automorphism makes the fixed subalgebra solvable. -/
theorem isSolvable_fixed : IsSolvable P.fixed := by
  let φ : P.fixed →ₗ⁅ℂ⁆ P.fixed :=
    { toFun := fun x => ⟨P.B x, P.B_mem_fixed x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp)
      map_lie' := fun {x y} => Subtype.ext (P.B.toLieHom.map_lie (x : g) y) }
  exact isSolvable_of_forall_apply_eq_self φ
    (fun x y h => Subtype.ext (P.B.injective (congrArg Subtype.val h)))
    fun x _ hx => Subtype.ext (P.eq_zero x (P.mem_fixed.1 x.2) (congrArg Subtype.val hx))

/-- The fixed subalgebra is abelian. -/
theorem lie_eq_zero {x y : g} (hx : x ∈ P.fixed) (hy : y ∈ P.fixed) : ⁅x, y⁆ = 0 := by
  refine P.eq_zero_of_forall_killingForm (P.fixed.lie_mem hx hy) fun z hz => ?_
  have := P.isSolvable_fixed
  rw [LieModule.traceForm_apply_lie_apply, LieModule.traceForm_apply_apply,
    ← Module.End.mul_eq_comp]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero
  exact isNilpotent_toEnd_mul_toEnd_lie (L := P.fixed) (M := g) ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

/-- The elements of the fixed subalgebra are semisimple. -/
theorem maxGenEigenspace_ad_eq {x : g} (hx : x ∈ P.fixed) (a : ℂ) :
    maxGenEigenspace (ad ℂ g x) a = eigenspace (ad ℂ g x) a :=
  maxGenEigenspace_ad_eq_of_fixed P.A
    (fun _ _ hx hy => P.lie_eq_zero (P.mem_fixed.2 hx) (P.mem_fixed.2 hy))
    (fun _ hx h => P.eq_zero_of_forall_killingForm (P.mem_fixed.2 hx)
      fun _ hy => h _ (P.mem_fixed.1 hy)) (P.mem_fixed.1 hx) a

end FixedPointFreePair

end LieAlgebra

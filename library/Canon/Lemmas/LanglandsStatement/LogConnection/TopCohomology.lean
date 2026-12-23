import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionCurve
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRhamDuality

/-!
# Top cohomology of a connection allowed a pole vanishes where it has none

Let a bundle on a curve in characteristic zero carry a connection without poles. If the forms are
allowed poles bounded by a nonzero effective divisor `E`, the top de Rham cohomology vanishes: a
functional killing it is a horizontal functional that is regular and vanishes at a point of `E`,
so it vanishes to every order there. Thus the connections with a pole of order one at a given
point form a stack that is smooth near those without poles, so that local systems are cut out
of a smooth stack by the residue.

## Main results

* `CurveField.eq_zero_of_horizontal_of_vanishing`: a horizontal functional vanishing at a place
  where the connection has no pole is zero.
* `CurveField.surjective_mapH1_twist_formLattice`: the vanishing of the top cohomology.
-/

open scoped TensorProduct
open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {conn : V →ₗ[k] V ⊗[K] Ω[K⁄k]}

/-- An element of positive order at a place whose differential vanishes to the same order
vanishes to one order more. -/
theorem mem_ordGE_succ_of_D_eq {x : Place k K} {π : K} (hπ : ord x π = 1) {n : ℕ} {f g : K}
    (hf : f ∈ ordGE x (n + 1)) (hg : g ∈ ordGE x (n + 1)) (hD : D k K f = g • D k K π) :
    f ∈ ordGE x (n + 2) := by
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have hpow : ∀ m : ℤ, π ^ m ∈ ordGE x m := fun m =>
    Or.inr (by rw [ord_zpow, hπ, mul_one])
  set u := π ^ (-(n + 1 : ℤ)) * f with hu_def
  have hu : u ∈ x.ring := mem_regular.1 (ordGE_zero x ▸
    (neg_add_cancel (n + 1 : ℤ)) ▸ mul_mem_ordGE (hpow _) hf)
  have hfu : f = π ^ (n + 1) * u := by
    rw [hu_def, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hπ0]
    simp
  obtain ⟨h, hh⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one x hπ) (D k K u)
  have hreg : h ∈ x.ring :=
    (smul_D_mem_regularForms_iff x hπ h).1 (hh ▸ D_mem_regularForms hu)
  have hgu : g = π ^ (n + 1) * h + (n + 1 : K) * (π ^ n * u) := by
    refine smul_left_injective K (D_ne_zero_of_ord_eq_one x hπ) ?_
    change g • D k K π = _ • D k K π
    rw [← hD, hfu, Derivation.leibniz, Derivation.leibniz_pow, ← hh, Nat.add_sub_cancel]
    module
  have hnat : (n + 1 : k) • (π ^ n * u) ∈ ordGE x (n + 1) := by
    rw [Algebra.smul_def, map_add, map_natCast, map_one, eq_sub_of_add_eq' hgu.symm]
    refine Submodule.sub_mem _ hg ?_
    have h' := mul_mem_ordGE (hpow (n + 1 : ℕ))
      (ordGE_zero x ▸ mem_regular.2 hreg : h ∈ ordGE x 0)
    rwa [zpow_natCast, add_zero, Nat.cast_succ] at h'
  have h1 := mul_mem_ordGE (hpow 1)
    ((Submodule.smul_mem_iff _ (Nat.cast_add_one_ne_zero n)).1 hnat)
  rw [zpow_one, ← mul_assoc, ← pow_succ', ← hfu] at h1
  convert h1 using 2
  ring

/-- A horizontal functional vanishing at a place where the connection has no pole is zero. -/
theorem eq_zero_of_horizontal_of_vanishing {x : Place k K} (hL : IsLatticeFamily L)
    (hLx : ∀ v ∈ L x, conn v ∈ formLattice L x) {s : V →ₗ[K] K}
    (hs : ∀ v ∈ L x, twistFunctional s (conn v) = D k K (s v))
    (h₁ : ∀ v ∈ L x, s v ∈ ordGE x 1) : s = 0 := by
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
  have key : ∀ n : ℕ, ∀ v ∈ L x, s v ∈ ordGE x (n + 1) := by
    intro n
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      have hform : ∀ w ∈ formLattice L x,
          ∃ g ∈ ordGE x (n + 1), twistFunctional s w = g • D k K π := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨v, hv, ω, hω, rfl⟩ := hw
          obtain ⟨h, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one x hπ) ω
          refine ⟨s v * h, ?_, by rw [twistFunctional_tmul, smul_smul]⟩
          simpa using mul_mem_ordGE (ih v hv) (ordGE_zero x ▸
            mem_regular.2 ((smul_D_mem_regularForms_iff x hπ h).1 hω) : h ∈ ordGE x 0)
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add u w _ _ hu hw =>
          obtain ⟨a, ha, hau⟩ := hu
          obtain ⟨b, hb, hbw⟩ := hw
          exact ⟨a + b, add_mem ha hb, by rw [map_add, hau, hbw, add_smul]⟩
        | smul c w _ hw =>
          obtain ⟨a, ha, haw⟩ := hw
          exact ⟨c • a, Submodule.smul_mem _ c ha,
            by rw [LinearMap.map_smul_of_tower, haw, smul_assoc]⟩
      intro v hv
      obtain ⟨g, hg, hgv⟩ := hform _ (hLx v hv)
      have := mem_ordGE_succ_of_D_eq hπ (ih v hv) hg ((hs v hv).symm.trans hgv)
      simpa [add_assoc, one_add_one_eq_two] using this
  have hzero : ∀ v ∈ L x, s v = 0 := fun v hv => by
    by_contra h0
    have := (key (ord x (s v)).toNat v hv).resolve_left h0
    omega
  obtain ⟨b, hb⟩ := hL.exists_basis x
  exact b.ext fun i => by
    rw [hzero _ (hb ▸ self_mem_basisLattice b x i), LinearMap.zero_apply]

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- A lattice family is contained in its twist by an effective divisor. -/
theorem IsLatticeFamily.le_twist (hL : IsLatticeFamily L) {E : Place k K →₀ ℤ} (hE : 0 ≤ E)
    (x : Place k K) : L x ≤ CurveField.twist L E x := fun v hv f hf => by
  refine hL.smul_mem ?_ hv
  rcases hf with rfl | hf
  · exact zero_mem _
  · exact mem_ring_of_ord_nonneg x ((hE x).trans hf)

/-- **Allowing the forms poles along a nonzero effective divisor kills the top de Rham cohomology
of a connection without poles.** -/
theorem surjective_mapH1_twist_formLattice
    (hconn : ∀ (f : K) (v : V), conn (f • v) = f • conn v + v ⊗ₜ D k K f)
    (hL : IsLatticeFamily L) (hLM : ∀ x, ∀ v ∈ L x, conn v ∈ formLattice L x)
    {E : Place k K →₀ ℤ} (hE : 0 ≤ E) {x : Place k K} (hx : 0 < E x) :
    Function.Surjective (mapH1 (f := conn) (M := twist (formLattice L) E) fun y v hv =>
      (isLatticeFamily_formLattice hL).le_twist hE y (hLM y v hv)) := by
  have hF := isLatticeFamily_formLattice hL
  have hM := hF.twist E
  rw [← LinearMap.dualMap_injective_iff]
  refine (injective_iff_map_eq_zero _).2 fun μ hμ => ?_
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := (bijective_dualityPairing hM).2 μ
  obtain ⟨s, rfl⟩ := exists_twistFunctional_eq φ
  have hor := (dualityPairing_comp_mapH1_eq_zero_iff hconn hL hM
    (fun y v hv => hF.le_twist hE y (hLM y v hv)) s hφ).1 hμ
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h₁ : ∀ v ∈ L x, s v ∈ ordGE x 1 := fun v hv => by
    have hmem : v ⊗ₜ[K] (π⁻¹ • D k K π) ∈ twist (formLattice L) E x := fun f hf => by
      rw [← TensorProduct.tmul_smul, smul_smul]
      refine Submodule.subset_span
        ⟨v, hv, _, (smul_D_mem_regularForms_iff x hπ _).2 (mem_regular.1 ?_), rfl⟩
      rw [← ordGE_zero]
      refine hf.imp (fun h => by simp [h]) fun h => ?_
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · rw [ord_mul x hf0 (inv_ne_zero hπ0), ord_inv, hπ]
        omega
    have h := hφ x _ hmem
    rw [twistFunctional_tmul, smul_smul, smul_D_mem_regularForms_iff x hπ, ← mem_regular,
      ← ordGE_zero] at h
    simpa [hπ0] using mul_mem_ordGE h (Or.inr hπ.ge : π ∈ ordGE x 1)
  have hs := eq_zero_of_horizontal_of_vanishing hL (hLM x) (fun v _ => hor v) h₁
  subst hs
  exact (congrArg (dualityPairing hM) (Subtype.ext (map_zero _))).trans (map_zero _)

end CurveField

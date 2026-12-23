/-
The cohomology of a bundle associated with a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartSpan
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowLattice

/-!
# The cohomology of an associated bundle

The lattices of the bundle that a comatrix associates with a torsor form a lattice family, and its
cohomology is that of the Čech complex.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.isLatticeFamily_lattice`.
* `ClassicalLanglands.BunG.TwoChartTorsor.mem_H0_twist_iff`: the sections of a twist.
* `ClassicalLanglands.BunG.TwoChartTorsor.isFrame_iff_linearIndependent`: their frames.
* `ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_iff`: the first cohomology.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- A vector in the lattices away from the zeros of `t` lies in them after a power of `t`. -/
theorem CurveField.IsLatticeFamily.exists_pow_smul_mem {K F V : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveField K F] [AddCommGroup V] [Module K V] [Module F V]
    [IsScalarTower K F V] {L : Place K F → Submodule K V} (hL : IsLatticeFamily L) {t : F} {v : V}
    (hv : ∀ x : Place K F, t ∈ x.ring → t⁻¹ ∈ x.ring → v ∈ L x) :
    ∃ N : ℕ, ∀ x : Place K F, t ∈ x.ring → t ^ N • v ∈ L x := by
  choose b hb using hL.exists_basis
  obtain ⟨S, hS⟩ := (finite_setOf_notMem (k := K) t⁻¹).exists_finset
  refine ⟨∑ x ∈ S, ∑ i, (ord x ((b x).repr v i)).natAbs, fun x hx ↦ ?_⟩
  rw [hb]
  by_cases hx' : t⁻¹ ∈ x.ring
  · exact smul_mem_basisLattice _ (pow_mem hx _) (hb x ▸ hv x hx hx')
  intro i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  refine mul_mem_ring_of_le x (N := (∑ x ∈ S, ∑ i, (ord x ((b x).repr v i)).natAbs : ℕ)) ?_
    (.inr ?_)
  · have h₁ := Finset.single_le_sum (f := fun i ↦ (ord x ((b x).repr v i)).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := fun x ↦ ∑ i, (ord x ((b x).repr v i)).natAbs)
      (fun _ _ ↦ Nat.zero_le _) ((hS x).2 hx')
    beta_reduce at h₁ h₂
    omega
  · have h := ord_neg_of_notMem x hx'
    rw [ord_inv] at h
    rw [ord_pow]
    exact le_mul_of_one_le_right (by positivity) (by omega)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  (T : TwoChartTorsor H C K) {ψ : K ⊗[k] C.A →ₐ[K] F} {n : ℕ} {c : Fin n → Fin n → H}
  {x : Place K F}

/-- The lattices on the first chart. -/
theorem lattice_eq₀ (hx : ψ (C.coord K) ∈ x.ring) :
    T.lattice ψ c x = generatedLattice (T.toFibre₀ ψ c) x :=
  if_pos hx

omit [Algebra k F] [IsScalarTower k K F] in
/-- The powers of the coordinate. -/
theorem apply_coord_zpow (m : ℤ) :
    ψ (↑(C.coord K ^ m) : K ⊗[k] C.A) = ψ (C.coord K) ^ m :=
  (congrArg Units.val (map_zpow (Units.map (ψ : K ⊗[k] C.A →* F)) (C.coord K) m)).trans
    (Units.val_zpow_eq_zpow_val _ m)

/-- The Čech difference at the generic point. -/
theorem toFibre_cech (m : ℤ) (v : T.P₀.rows c × T.P₁.rows c) : T.toFibre ψ c (T.cech c m v) =
    T.toFibre₀ ψ c v.1 - ψ (C.coord K) ^ m • T.toFibre₁ ψ c v.2 := by
  change T.toFibre ψ c (_ - _) = _
  rw [map_sub, toFibre_smul, apply_coord_zpow]
  rfl

/-- Scaling by the ground field at the generic point. -/
theorem toFibre₀_sum_baseSMul {a : ℕ} (v : Fin a → T.P₀.rows c × T.P₁.rows c) (r : Fin a → K) :
    T.toFibre₀ ψ c (∑ i, T.baseSMul c (r i) (v i)).1 = ∑ i, r i • T.toFibre₀ ψ c (v i).1 := by
  rw [Prod.fst_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (T.toFibre₀_smul ψ _ _).trans ?_
  rw [← algebraMap_smul F (r i) (T.toFibre₀ ψ c (v i).1), ← ψ.commutes]
  congr 2
  exact (C.res₀ K).commutes (r i)

variable (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)

include hψ hc

/-- Restriction from the overlap is injective. -/
theorem toFibre_injective : Function.Injective (T.toFibre ψ c) :=
  (T.genericHom ψ).mapRows_injective hc hψ.injective

/-- Restriction from the first chart is injective. -/
theorem toFibre₀_injective : Function.Injective (T.toFibre₀ ψ c) :=
  (T.genericHom₀ ψ).mapRows_injective hc (hψ.injective.comp (C.res₀_injective K))

/-- Restriction from the second chart is injective. -/
theorem toFibre₁_injective : Function.Injective (T.toFibre₁ ψ c) :=
  (T.genericHom₁ ψ).mapRows_injective hc (hψ.injective.comp (C.res₁_injective K))

/-- The sections of a twist are the pairs that agree at the generic point. -/
theorem mem_sections_iff {m : ℤ} (v : T.P₀.rows c × T.P₁.rows c) : v ∈ T.sections c m ↔
    ψ (C.coord K) ^ m • T.toFibre₁ ψ c v.2 = T.toFibre₀ ψ c v.1 := by
  rw [LinearMap.mem_ker, ← (T.toFibre_injective hψ hc).eq_iff, map_zero, toFibre_cech, sub_eq_zero,
    eq_comm]

/-- A section of a twist is determined by its value at the generic point. -/
theorem eq_of_toFibre₀_eq {m : ℤ} {v w : T.P₀.rows c × T.P₁.rows c} (hv : v ∈ T.sections c m)
    (hw : w ∈ T.sections c m) (h : T.toFibre₀ ψ c v.1 = T.toFibre₀ ψ c w.1) : v = w := by
  refine Prod.ext (T.toFibre₀_injective hψ hc h) (T.toFibre₁_injective hψ hc ?_)
  rw [← (T.mem_sections_iff hψ hc v).1 hv, ← (T.mem_sections_iff hψ hc w).1 hw] at h
  exact smul_right_injective _ (zpow_ne_zero m ((C.coord K).isUnit.map ψ).ne_zero) h

variable [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- The lattices on the overlap. -/
theorem lattice_eq (hx : ψ (C.coord K) ∈ x.ring) (hx' : (ψ (C.coord K))⁻¹ ∈ x.ring) :
    T.lattice ψ c x = generatedLattice (T.toFibre ψ c) x :=
  (T.lattice_eq₀ hx).trans ((T.genericHom ψ).generatedLattice_mapRows_comp hc
    (fun b ↦ (hψ.mem_range_iff _).1 ⟨b, rfl⟩ x hx hx') T.ι₀)

/-- The lattices on the second chart. -/
theorem lattice_eq₁ (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) :
    T.lattice ψ c x = generatedLattice (T.toFibre₁ ψ c) x := by
  by_cases hx' : ψ (C.coord K) ∈ x.ring
  · exact (T.lattice_eq hψ hc hx' hx).trans ((T.genericHom ψ).generatedLattice_mapRows_comp hc
      (fun b ↦ (hψ.mem_range_iff _).1 ⟨b, rfl⟩ x hx' hx) T.ι₁).symm
  · exact if_neg hx'

/-- **The lattices of an associated bundle form a lattice family.** -/
theorem isLatticeFamily_lattice : IsLatticeFamily (T.lattice ψ c) := by
  have := hψ.isCurveField
  obtain ⟨m₀, w₀, hw₀, h₀⟩ := (T.genericHom₀ ψ).exists_generatedLattice_mapRows_eq (K := K) hc
  obtain ⟨m₁, w₁, hw₁, h₁⟩ := (T.genericHom₁ ψ).exists_generatedLattice_mapRows_eq (K := K) hc
  have h₀' (x : Place K F) (hx : ψ (C.coord K) ∈ x.ring) : T.lattice ψ c x =
      generatedLattice (fun i ↦ T.toFibre₀ ψ c (w₀ i)) x :=
    (T.lattice_eq₀ hx).trans (h₀ x fun b ↦ (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx)
  have h₁' (x : Place K F) (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) : T.lattice ψ c x =
      generatedLattice (fun i ↦ T.toFibre₁ ψ c (w₁ i)) x :=
    (T.lattice_eq₁ hψ hc hx).trans (h₁ x fun b ↦ (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx)
  have hL₀ : IsLatticeFamily (generatedLattice (fun i ↦ T.toFibre₀ ψ c (w₀ i)) :
      Place K F → Submodule K (T.Fibre ψ c)) := isLatticeFamily_generatedLattice hw₀
  have hL₁ : IsLatticeFamily (generatedLattice (fun i ↦ T.toFibre₁ ψ c (w₁ i)) :
      Place K F → Submodule K (T.Fibre ψ c)) := isLatticeFamily_generatedLattice hw₁
  refine ⟨fun x ↦ ?_, ?_⟩
  · rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
    · exact h₀' x hx ▸ hL₀.exists_basis x
    · exact h₁' x hx ▸ hL₁.exists_basis x
  · obtain ⟨b, hb⟩ := hL₀.exists_generic
    refine ⟨b, (hb.union (finite_setOf_notMem (k := K) (ψ (C.coord K)))).subset fun x hx ↦ ?_⟩
    by_cases hx' : ψ (C.coord K) ∈ x.ring
    · exact .inl fun h ↦ hx ((h₀' x hx').trans h)
    · exact .inr hx'

/-- **The sections over the first chart** are the vectors in the lattices there. -/
theorem mem_range_toFibre₀_iff (v : T.Fibre ψ c) : v ∈ Set.range (T.toFibre₀ ψ c) ↔
    ∀ x : Place K F, ψ (C.coord K) ∈ x.ring → v ∈ T.lattice ψ c x := by
  have := hψ.isCurveField
  constructor
  · rintro ⟨w, rfl⟩ x hx
    rw [T.lattice_eq₀ hx, ← one_smul F (T.toFibre₀ ψ c w)]
    exact smul_mem_generatedLattice _ (one_mem _) w
  intro hv
  obtain ⟨m, w, -, hw⟩ := (T.genericHom₀ ψ).exists_generatedLattice_mapRows_eq (K := K) hc
  obtain ⟨f, hf, rfl⟩ := exists_sum_smul_eq hψ.transcendental (w := fun i ↦ T.toFibre₀ ψ c (w i))
    (v := v) fun x hx ↦ by
      rw [← show _ = generatedLattice (fun i ↦ T.toFibre₀ ψ c (w i)) x from
        hw x fun b ↦ (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx]
      exact T.lattice_eq₀ hx ▸ hv x hx
  choose b hb using fun i ↦ (hψ.mem_range_iff₀ _).2 (hf i)
  refine ⟨∑ i, b i • w i, ?_⟩
  simp only [map_sum, toFibre₀_smul, hb]

/-- **The sections over the second chart** are the vectors in the lattices there. -/
theorem mem_range_toFibre₁_iff (v : T.Fibre ψ c) : v ∈ Set.range (T.toFibre₁ ψ c) ↔
    ∀ x : Place K F, (ψ (C.coord K))⁻¹ ∈ x.ring → v ∈ T.lattice ψ c x := by
  have := hψ.isCurveField
  constructor
  · rintro ⟨w, rfl⟩ x hx
    rw [T.lattice_eq₁ hψ hc hx, ← one_smul F (T.toFibre₁ ψ c w)]
    exact smul_mem_generatedLattice _ (one_mem _) w
  intro hv
  obtain ⟨m, w, -, hw⟩ := (T.genericHom₁ ψ).exists_generatedLattice_mapRows_eq (K := K) hc
  have ht : Transcendental K (ψ (C.coord K))⁻¹ := fun h ↦
    hψ.transcendental (inv_inv (ψ (C.coord K)) ▸ h.inv)
  obtain ⟨f, hf, rfl⟩ := exists_sum_smul_eq ht (w := fun i ↦ T.toFibre₁ ψ c (w i))
    (v := v) fun x hx ↦ by
      rw [← show _ = generatedLattice (fun i ↦ T.toFibre₁ ψ c (w i)) x from
        hw x fun b ↦ (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx]
      exact T.lattice_eq₁ hψ hc hx ▸ hv x hx
  choose b hb using fun i ↦ (hψ.mem_range_iff₁ _).2 (hf i)
  refine ⟨∑ i, b i • w i, ?_⟩
  simp only [map_sum, toFibre₁_smul, hb]

/-- **The sections over the overlap** are the vectors in the lattices there. -/
theorem mem_range_toFibre_iff (v : T.Fibre ψ c) : v ∈ Set.range (T.toFibre ψ c) ↔
    ∀ x : Place K F, ψ (C.coord K) ∈ x.ring → (ψ (C.coord K))⁻¹ ∈ x.ring → v ∈ T.lattice ψ c x := by
  have := hψ.isCurveField
  constructor
  · rintro ⟨w, rfl⟩ x hx hx'
    rw [T.lattice_eq hψ hc hx hx', ← one_smul F (T.toFibre ψ c w)]
    exact smul_mem_generatedLattice _ (one_mem _) w
  intro hv
  obtain ⟨N, hN⟩ := (T.isLatticeFamily_lattice hψ hc).exists_pow_smul_mem hv
  obtain ⟨w, hw⟩ := (T.mem_range_toFibre₀_iff hψ hc _).2 hN
  refine ⟨(↑((C.coord K)⁻¹ ^ N) : K ⊗[k] C.A) • T.ι₀.mapRows w, ?_⟩
  rw [toFibre_smul, toFibre_mapRows₀, hw, smul_smul, ← map_pow, ← map_mul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one,
    map_one, one_smul]

variable {P : Place K F →₀ ℤ} (hP₀ : ∀ x, ψ (C.coord K) ∈ x.ring → P x = 0)
  (hP₁ : ∀ x, (ψ (C.coord K))⁻¹ ∈ x.ring → P x = -ord x (ψ (C.coord K))) (m : ℤ)

include hP₀ in
/-- The sections of a twist over the first chart. -/
theorem mem_range_toFibre₀_iff_twist (v : T.Fibre ψ c) : v ∈ Set.range (T.toFibre₀ ψ c) ↔
    ∀ x : Place K F, ψ (C.coord K) ∈ x.ring → v ∈ twist (T.lattice ψ c) (m • P) x :=
  (T.mem_range_toFibre₀_iff hψ hc v).trans (forall₂_congr fun x hx ↦ by
    rw [twist_smul_eq (T.isLatticeFamily_lattice hψ hc) (hP₀ x hx)])

include hP₀ in
/-- The sections of a twist over the overlap. -/
theorem mem_range_toFibre_iff_twist (v : T.Fibre ψ c) : v ∈ Set.range (T.toFibre ψ c) ↔
    ∀ x : Place K F, ψ (C.coord K) ∈ x.ring → (ψ (C.coord K))⁻¹ ∈ x.ring →
      v ∈ twist (T.lattice ψ c) (m • P) x :=
  (T.mem_range_toFibre_iff hψ hc v).trans (forall₂_congr fun x hx ↦ by
    rw [twist_smul_eq (T.isLatticeFamily_lattice hψ hc) (hP₀ x hx)])

include hP₁ in
/-- The sections of a twist over the second chart. -/
theorem exists_smul_toFibre₁_eq_iff (v : T.Fibre ψ c) :
    (∃ w, ψ (C.coord K) ^ m • T.toFibre₁ ψ c w = v) ↔
      ∀ x : Place K F, (ψ (C.coord K))⁻¹ ∈ x.ring → v ∈ twist (T.lattice ψ c) (m • P) x := by
  have := hψ.isCurveField
  have ht : ψ (C.coord K) ≠ 0 := ((C.coord K).isUnit.map ψ).ne_zero
  have h : (∃ w, ψ (C.coord K) ^ m • T.toFibre₁ ψ c w = v) ↔
      (ψ (C.coord K) ^ m)⁻¹ • v ∈ Set.range (T.toFibre₁ ψ c) :=
    exists_congr fun w ↦ (eq_inv_smul_iff₀ (zpow_ne_zero m ht)).symm
  exact h.trans ((T.mem_range_toFibre₁_iff hψ hc _).trans (forall₂_congr fun x hx ↦
    (mem_twist_iff_zpow_inv_smul_mem (T.isLatticeFamily_lattice hψ hc) ht (hP₁ x hx) m v).symm))

include hP₀ hP₁

/-- **The sections of a twist** are the vectors in the twisted lattices. -/
theorem mem_H0_twist_iff (v : T.Fibre ψ c) : v ∈ H0 (twist (T.lattice ψ c) (m • P)) ↔
    ∃ w ∈ T.sections c m, T.toFibre₀ ψ c w.1 = v := by
  rw [mem_H0]
  constructor
  · intro hv
    obtain ⟨p, hp⟩ := (T.mem_range_toFibre₀_iff_twist hψ hc hP₀ m v).2 fun x _ ↦ hv x
    obtain ⟨q, hq⟩ := (T.exists_smul_toFibre₁_eq_iff hψ hc hP₁ m v).2 fun x _ ↦ hv x
    exact ⟨(p, q), (T.mem_sections_iff hψ hc _).2 (hq.trans hp.symm), hp⟩
  · rintro ⟨w, hw, rfl⟩ x
    rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
    · exact (T.mem_range_toFibre₀_iff_twist hψ hc hP₀ m _).1 ⟨_, rfl⟩ x hx
    · exact (T.exists_smul_toFibre₁_eq_iff hψ hc hP₁ m _).1
        ⟨_, (T.mem_sections_iff hψ hc w).1 hw⟩ x hx

/-- **Frames of a twist** are bases of the space of sections. -/
theorem isFrame_iff_linearIndependent {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : ∀ i, v i ∈ T.sections c m) : T.IsFrame c m v ↔
      LinearIndependent K (fun i ↦ T.toFibre₀ ψ c (v i).1) ∧
        Submodule.span K (Set.range fun i ↦ T.toFibre₀ ψ c (v i).1) =
          H0 (twist (T.lattice ψ c) (m • P)) := by
  have hsum (r : Fin a → K) : ∑ i, T.baseSMul c (r i) (v i) ∈ T.sections c m :=
    sum_mem fun i _ ↦ by
      rw [LinearMap.mem_ker, cech_baseSMul, LinearMap.mem_ker.1 (hv i), smul_zero]
  constructor
  · intro h
    refine ⟨Fintype.linearIndependent_iff.2 fun g hg ↦ ?_, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
    · have h0 (r : Fin a → K) (hr : ∑ i, r i • T.toFibre₀ ψ c (v i).1 = 0) :
          ∑ i, T.baseSMul c (r i) (v i) = 0 :=
        T.eq_of_toFibre₀_eq hψ hc (hsum r) (zero_mem _) (by
          rw [toFibre₀_sum_baseSMul, hr, Prod.fst_zero, map_zero])
      exact congrFun ((h.existsUnique 0 (zero_mem _)).unique (h0 g hg) (h0 0 (by simp)))
    · rintro _ ⟨i, rfl⟩
      exact (T.mem_H0_twist_iff hψ hc hP₀ hP₁ m _).2 ⟨v i, hv i, rfl⟩
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := (T.mem_H0_twist_iff hψ hc hP₀ hP₁ m u).1 hu
      obtain ⟨r, rfl, -⟩ := h.existsUnique w hw
      rw [toFibre₀_sum_baseSMul]
      exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨hli, hspan⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    have hw' : T.toFibre₀ ψ c w.1 ∈ H0 (twist (T.lattice ψ c) (m • P)) :=
      (T.mem_H0_twist_iff hψ hc hP₀ hP₁ m _).2 ⟨w, hw, rfl⟩
    rw [← hspan] at hw'
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw'
    refine ⟨r, T.eq_of_toFibre₀_eq hψ hc (hsum r) hw ((T.toFibre₀_sum_baseSMul v r).trans hr),
      fun s hs ↦ ?_⟩
    have hs' := (T.toFibre₀_sum_baseSMul (ψ := ψ) v s).symm.trans
      (congrArg (fun z ↦ T.toFibre₀ ψ c z.1) hs)
    exact funext fun i ↦ sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli (fun i ↦ s i - r i)
      (by simp only [sub_smul, Finset.sum_sub_distrib, hs', hr, sub_self]) i)

/-- **The first cohomology of a twist** vanishes if the Čech difference is onto. -/
theorem surjective_cech_iff : Function.Surjective (T.cech c m) ↔
    Subsingleton (H1 (twist (T.lattice ψ c) (m • P))) := by
  have := hψ.isCurveField
  let M := twist (T.lattice ψ c) (m • P)
  let t := ψ (C.coord K)
  let E₀ : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t ∈ x.ring}, M x
  let E₁ : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t⁻¹ ∈ x.ring}, M x
  let E : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t ∈ x.ring ∧ t⁻¹ ∈ x.ring}, M x
  have hE₀ e : e ∈ E₀ ↔ e ∈ Set.range (T.toFibre₀ ψ c) := by
    rw [T.mem_range_toFibre₀_iff_twist hψ hc hP₀ m]
    simp [E₀, M, t]
  have hE₁ e : e ∈ E₁ ↔ ∃ w, t ^ m • T.toFibre₁ ψ c w = e := by
    rw [T.exists_smul_toFibre₁_eq_iff hψ hc hP₁ m]
    simp [E₁, M, t]
  have hE e : e ∈ E ↔ e ∈ Set.range (T.toFibre ψ c) := by
    rw [T.mem_range_toFibre_iff_twist hψ hc hP₀ m]
    simp [E, M, t]
  obtain ⟨e⟩ := nonempty_quotient_equiv_H1 ((T.isLatticeFamily_lattice hψ hc).twist (m • P))
    hψ.transcendental (E := E) (E₀ := E₀) (E₁ := E₁) (by simp [E, M, t]) (by simp [E₀, M, t])
    (by simp [E₁, M, t])
  rw [← e.toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top]
  constructor
  · intro h v hv
    obtain ⟨w, rfl⟩ := (hE v).1 hv
    obtain ⟨p, rfl⟩ := h w
    rw [toFibre_cech]
    exact sub_mem (Submodule.mem_sup_left ((hE₀ _).2 ⟨_, rfl⟩))
      (Submodule.mem_sup_right ((hE₁ _).2 ⟨_, rfl⟩))
  · intro h w
    obtain ⟨_, hp, _, hq, hpq⟩ := Submodule.mem_sup.1 (h ((hE _).2 ⟨w, rfl⟩))
    obtain ⟨p, rfl⟩ := (hE₀ _).1 hp
    obtain ⟨q, rfl⟩ := (hE₁ _).1 hq
    refine ⟨(p, -q), T.toFibre_injective hψ hc ?_⟩
    rw [toFibre_cech, map_neg, smul_neg, sub_neg_eq_add]
    exact hpq

end ClassicalLanglands.BunG.TwoChartTorsor

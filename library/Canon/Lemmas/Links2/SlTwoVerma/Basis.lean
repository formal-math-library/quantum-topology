import Canon.Lemmas.Links2.SlTwoVerma.HighestWeight
import Canon.Published2.SlTwoVerma.Basic

/-!
# The basis of a Verma module of quantum `𝔰𝔩₂`

The vectors `F^j v` form a basis of the Verma module with the highest weight vector `v`. They span
it because their span is stable under `E`, `F` and `K`. They are independent because there is a map
to the module on the sequences with finite support in which `F` is the shift.
-/

namespace Published2.SlTwoVerma

open QuantumGroup

variable {k : Type*} [Field k] (q s : kˣ)

/-- The operator `E` kills the highest weight vector. -/
theorem E_smul_vac : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • vac q s = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  beta_reduce
  rw [smul_eq_mul, mul_one]
  exact Submodule.subset_span (Or.inl rfl)

/-- The operator `K` multiplies the highest weight vector by `s`. -/
theorem K_smul_vac :
    Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • vac q s =
      (s : k) • vac q s := by
  refine (Submodule.Quotient.eq _).2 ?_
  beta_reduce
  rw [smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
  exact Submodule.subset_span (Or.inr rfl)

/-- The universal property: a vector `v` of a module with `E v = 0` and `K v = s v` is the image of
the highest weight vector under a map from the Verma module. -/
theorem exists_hom {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V] {v : V}
    (hE : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • v = 0)
    (hK : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      (s : k) • v) :
    ∃ f : VermaModule q s →ₗ[Uq k q (RootDatum.rootLattice CartanDatum.slTwo)] V,
      f (vac q s) = v := by
  refine ⟨Submodule.liftQ _ (LinearMap.toSpanSingleton _ V v) ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact hE
    · change (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) -
        algebraMap k _ (s : k)) • v = 0
      rw [sub_smul, hK, algebraMap_smul, sub_self]
  · exact one_smul (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) v

/-- The vectors `F^j v` span the Verma module. -/
theorem span_F_pow_smul_vac : Submodule.span k (Set.range fun j : ℕ =>
    Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s) = ⊤ := by
  have hE := E_smul_vac q s
  have hK := K_smul_vac q s
  set S := Submodule.span k (Set.range fun j : ℕ =>
    Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s)
  have hF (j : ℕ) : Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s ∈ S :=
    Submodule.subset_span ⟨j, rfl⟩
  have h (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) : ∀ m ∈ S, u • m ∈ S := by
    have hu : u ∈ Algebra.adjoin k _ :=
      (Uq.adjoin_rootLattice_generators (q := q) (C := CartanDatum.slTwo)).symm ▸ Algebra.mem_top
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      intro m hm
      induction hm using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨j, rfl⟩ := hm
        obtain ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hu <;> fin_cases i
        · change Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
            Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s ∈ _
          cases j with
          | zero =>
            rw [pow_zero, one_smul, hE]
            exact Submodule.zero_mem _
          | succ j =>
            rw [E_smul_F_pow_succ q s hE hK]
            exact Submodule.smul_mem _ _ (hF j)
        · change Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
            Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s ∈ _
          rw [← mul_smul, ← pow_succ']
          exact hF (j + 1)
        · change Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) •
            Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s ∈ _
          rw [K_smul_F_pow q s hK]
          exact Submodule.smul_mem _ _ (hF j)
        · change Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-Finsupp.single 0 1) •
            Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s ∈ _
          rw [K_neg_smul_F_pow q s hK]
          exact Submodule.smul_mem _ _ (hF j)
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add m m' _ _ h h' => rw [smul_add]; exact Submodule.add_mem _ h h'
      | smul c m _ h => rw [smul_algebra_smul_comm]; exact Submodule.smul_mem _ c h
    | algebraMap c =>
      intro m hm
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ c hm
    | add u u' _ _ h h' =>
      intro m hm
      rw [add_smul]
      exact Submodule.add_mem _ (h m hm) (h' m hm)
    | mul u u' _ _ h h' =>
      intro m hm
      rw [mul_smul]
      exact h _ (h' m hm)
  rw [eq_top_iff]
  rintro m -
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hu := h u _ (hF 0)
  rw [pow_zero, one_smul] at hu
  exact mul_one u ▸ hu

/-- The vectors `F^j v` of the Verma module are linearly independent. -/
theorem linearIndependent_F_pow_smul_vac :
    LinearIndependent k fun j : ℕ =>
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s := by
  let _ : Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (ℕ →₀ k) :=
    Module.compHom _ (shiftRep q s).toRingHom
  have hU (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (x : ℕ →₀ k) :
    u • x = shiftRep q s u x := rfl
  have : IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (ℕ →₀ k) :=
    ⟨fun c u x => by rw [hU, hU, map_smul]; rfl⟩
  obtain ⟨f, hf⟩ := exists_hom q s (v := Finsupp.single 0 (1 : k))
    (by rw [hU, shiftRep, Uq.liftRootLattice_E, shiftE_zero])
    (by
      rw [hU, shiftRep, Uq.liftRootLattice_K_single]
      exact (GenericVerma.opDiag_single _ 0).trans (by simp))
  refine LinearIndependent.of_comp (f.restrictScalars k) ?_
  have h (j : ℕ) : f (Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s) =
      Finsupp.single j 1 := by
    induction j with
    | zero => rw [pow_zero, one_smul, hf]
    | succ j ih =>
      rw [pow_succ', mul_smul, map_smul, ih, hU, shiftRep, Uq.liftRootLattice_F, shiftF_single]
  have h' : (f.restrictScalars k ∘ fun j : ℕ =>
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • vac q s) =
      Finsupp.basisSingleOne :=
    (funext h).trans Finsupp.coe_basisSingleOne.symm
  rw [h']
  exact Finsupp.basisSingleOne.linearIndependent

end Published2.SlTwoVerma

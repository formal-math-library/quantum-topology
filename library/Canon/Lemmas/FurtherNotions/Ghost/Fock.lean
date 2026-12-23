/-
The universal property of the Fock space of the ghosts.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Modes

/-!
# The universal property of the Fock space of the ghosts

A tuple of Laurent series is its polar part plus a tuple of power series.  Two families of operators
with the relations of the actions of functions and one-forms, and a vector which power series kill,
receive one map from the Fock space.

## Main definitions

* `FurtherNotions.Ghost.polarPart`: the polar parts of a tuple of series.

## Main results

* `FurtherNotions.Ghost.eq_top_of_modes`: induction on the vectors of the Fock space.
* `FurtherNotions.Ghost.exists_fockMap`: the universal property.
-/

noncomputable section

open FreeFermion HahnSeries LaurentSeries
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum)
open CFT.InsertionData (powerTuples monomialTuples monomialTuples_sup_powerTuples)

namespace FurtherNotions.Ghost

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Induction on the vectors**: a subspace which contains the vacuum and is preserved by the modes
is everything. -/
theorem eq_top_of_modes {p : Submodule ℂ (Fock ι)} (h₀ : vacuum ι ∈ p)
    (hb : ∀ i n, ∀ v ∈ p, bMode i n v ∈ p) (hc : ∀ i n, ∀ v ∈ p, cMode i n v ∈ p) : p = ⊤ := by
  have hι : ∀ m, ∀ v ∈ p, CliffordAlgebra.ι (quadraticForm ℂ ι) m • v ∈ p := fun m v hv => by
    have hy : ∀ y, CliffordAlgebra.ι (quadraticForm ℂ ι) (y, 0) • v ∈ p := fun y => by
      induction y using Finsupp.induction_linear with
      | zero =>
        rw [Prod.mk_zero_zero, map_zero, zero_smul]
        exact p.zero_mem
      | add y y' h h' =>
        rw [← add_zero (0 : ι × ℤ →₀ ℂ), ← Prod.mk_add_mk, map_add, add_smul]
        exact p.add_mem h h'
      | single q a =>
        rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, ← smul_zero a, ← Prod.smul_mk,
          map_smul, smul_assoc]
        exact p.smul_mem a (hc q.1 q.2 v hv)
    have hz : ∀ z, CliffordAlgebra.ι (quadraticForm ℂ ι) (0, z) • v ∈ p := fun z => by
      induction z using Finsupp.induction_linear with
      | zero =>
        rw [Prod.mk_zero_zero, map_zero, zero_smul]
        exact p.zero_mem
      | add y y' h h' =>
        rw [← add_zero (0 : ι × ℤ →₀ ℂ), ← Prod.mk_add_mk, map_add, add_smul]
        exact p.add_mem h h'
      | single q a =>
        rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, ← smul_zero a, ← Prod.smul_mk,
          map_smul, smul_assoc]
        exact p.smul_mem a (hb q.1 q.2 v hv)
    rw [← Prod.fst_add_snd m, map_add, add_smul]
    exact p.add_mem (hy _) (hz _)
  refine (Submodule.eq_top_iff'.2 fun v => ?_)
  obtain ⟨x, rfl⟩ := exists_smul_vacuum v
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [algebraMap_smul]
    exact p.smul_mem r h₀
  | add x y hx hy =>
    rw [add_smul]
    exact p.add_mem hx hy
  | ι_mul x m hx =>
    rw [mul_smul]
    exact hι m _ hx

/-- The polar parts of a tuple of series. -/
def polarPart : (ι → LaurentSeries ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ :=
  LinearMap.pi fun i => truncLTLinearMap ℂ 0 ∘ₗ LinearMap.proj i

theorem coeff_polarPart (f : ι → LaurentSeries ℂ) (i : ι) (n : ℤ) :
    (polarPart f i).coeff n = if n < 0 then (f i).coeff n else 0 := rfl

/-- The rest of a tuple after its polar parts. -/
theorem sub_polarPart_mem (f : ι → LaurentSeries ℂ) : f - polarPart f ∈ powerTuples ι :=
  fun i n hn => by rw [Pi.sub_apply, coeff_sub, coeff_polarPart, if_pos hn, sub_self]

/-- Power series have no polar part. -/
theorem polarPart_eq_zero {f : ι → LaurentSeries ℂ} (hf : f ∈ powerTuples ι) : polarPart f = 0 := by
  funext i
  ext n
  rw [coeff_polarPart, Pi.zero_apply, coeff_zero]
  split_ifs with h
  · exact hf i n h
  · rfl

/-- Monomials of degree at least zero are power series. -/
theorem monomialAt_mem_powerTuples [DecidableEq ι] {i : ι} {n : ℤ} (hn : 0 ≤ n) :
    monomialAt i n ∈ powerTuples ι := fun j k hk => by
  rw [monomialAt]
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, coeff_single_of_ne (by omega)]
  · rw [Pi.single_eq_of_ne hj, coeff_zero]

variable [Fintype ι] [DecidableEq ι]

/-- **The universal property of the Fock space.** -/
theorem exists_fockMap {F G : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V}
    (hFF : ∀ f g, F f * F g + F g * F f = 0) (hGG : ∀ f g, G f * G g + G g * G f = 0)
    (hFG : ∀ f w, F f * G w + G w * F f = residueSum f w • 1) {v₀ : V}
    (hF : ∀ f ∈ powerTuples ι, F f v₀ = 0) (hG : ∀ w ∈ powerTuples ι, G w v₀ = 0) :
    ∃ Ψ : Fock ι →ₗ[ℂ] V, Ψ (vacuum ι) = v₀ ∧ (∀ f v, Ψ (functionMode f v) = F f (Ψ v)) ∧
      ∀ w v, Ψ (formMode w v) = G w (Ψ v) := by
  set uc : (ι × ℤ →₀ ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ :=
    Finsupp.linearCombination ℂ fun p => monomialAt p.1 (p.2 - 1) with huc
  set ub : (ι × ℤ →₀ ℂ) →ₗ[ℂ] ι → LaurentSeries ℂ :=
    Finsupp.linearCombination ℂ fun p => monomialAt p.1 p.2 with hub
  have hres : ∀ x y, residueSum (ub y) (uc x) = residuePairing ℂ ι x y := fun x y => by
    have h : residueSum.compl₁₂ ub uc = (residuePairing ℂ ι).flip := by
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
        LinearMap.ext_ring ?_)
      obtain ⟨i, m⟩ := p
      obtain ⟨j, n⟩ := q
      change residueSum (ub (Finsupp.single (i, m) 1)) (uc (Finsupp.single (j, n) 1)) =
        residuePairing ℂ ι (Finsupp.single (j, n) 1) (Finsupp.single (i, m) 1)
      rw [residuePairing_single_right, hub, huc, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul,
        FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, monomialAt,
        Finsupp.single_apply]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, coeff_single]
        by_cases h : n = -m
        · rw [if_pos (by dsimp only; omega), if_pos (by rw [h])]
        · rw [if_neg (by dsimp only; omega), if_neg fun h' => h (congrArg Prod.snd h')]
      · rw [Pi.single_eq_of_ne hij, coeff_zero, if_neg fun h => hij (congrArg Prod.fst h).symm]
    exact LinearMap.congr_fun (LinearMap.congr_fun h y) x
  have hsq : ∀ {A : (ι → LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ V},
      (∀ f g, A f * A g + A g * A f = 0) → ∀ f, A f * A f = 0 := fun h f => by
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (h f f))).resolve_left two_ne_zero
  set A : ((ι × ℤ →₀ ℂ) × (ι × ℤ →₀ ℂ)) →ₗ[ℂ] Module.End ℂ V :=
    G ∘ₗ uc ∘ₗ LinearMap.fst ℂ _ _ + F ∘ₗ ub ∘ₗ LinearMap.snd ℂ _ _
  have hA : ∀ m, A m * A m = algebraMap ℂ _ (quadraticForm ℂ ι m) := fun m => by
    change (G (uc m.1) + F (ub m.2)) * (G (uc m.1) + F (ub m.2)) =
      algebraMap ℂ _ (residuePairing ℂ ι m.1 m.2)
    rw [← hres, Algebra.algebraMap_eq_smul_one, ← hFG, mul_add, add_mul, add_mul, hsq hGG, hsq hFF]
    abel
  set ρ := CliffordAlgebra.lift (quadraticForm ℂ ι) ⟨A, hA⟩
  have hρ : ∀ m, ρ (CliffordAlgebra.ι _ m) = A m := fun m => CliffordAlgebra.lift_ι_apply A hA m
  have hρb : ∀ i n, ρ (psiStar ℂ ι i n) = F (monomialAt i n) := fun i n => by
    rw [psiStar, hρ]
    change G (uc 0) + F (ub (Finsupp.single (i, n) 1)) = _
    rw [map_zero, map_zero, zero_add, hub, Finsupp.linearCombination_single, one_smul]
  have hρc : ∀ i n, ρ (psi ℂ ι i n) = G (monomialAt i (n - 1)) := fun i n => by
    rw [psi, hρ]
    change G (uc (Finsupp.single (i, n) 1)) + F (ub 0) = _
    rw [map_zero, map_zero, add_zero, huc, Finsupp.linearCombination_single, one_smul]
  set N := Submodule.span (Clifford ℂ ι) (vacuumAnnihilators ℂ ι)
  have hN : N.restrictScalars ℂ ≤ LinearMap.ker (LinearMap.applyₗ v₀ ∘ₗ ρ.toLinearMap) :=
    fun x hx => by
      change x ∈ N at hx
      change ρ x v₀ = 0
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, n, hn, rfl⟩ | ⟨i, n, hn, rfl⟩
        · rw [hρc]
          exact hG _ (monomialAt_mem_powerTuples (by omega))
        · rw [hρb]
          exact hF _ (monomialAt_mem_powerTuples hn)
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  set Ψ : Fock ι →ₗ[ℂ] V := (N.restrictScalars ℂ).liftQ _ hN ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm.toLinearMap
  have hΨ : ∀ x, Ψ (x • vacuum ι) = ρ x v₀ := fun x => by
    have h : x • vacuum ι = (Submodule.Quotient.mk x : FockSpace ℂ ι) := by
      change x • (Submodule.Quotient.mk 1 : FockSpace ℂ ι) = _
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h]
    rfl
  have hvac : Ψ (vacuum ι) = v₀ := by
    have h := hΨ 1
    rwa [one_smul, map_one] at h
  have hb : ∀ i n v, Ψ (bMode i n v) = F (monomialAt i n) (Ψ v) := fun i n v => by
    obtain ⟨x, rfl⟩ := exists_smul_vacuum v
    change Ψ (psiStar ℂ ι i n • x • vacuum ι) = _
    rw [smul_smul, hΨ, hΨ, map_mul, hρb, Module.End.mul_apply]
  have hc : ∀ i n v, Ψ (cMode i n v) = G (monomialAt i (n - 1)) (Ψ v) := fun i n v => by
    obtain ⟨x, rfl⟩ := exists_smul_vacuum v
    change Ψ (psi ℂ ι i n • x • vacuum ι) = _
    rw [smul_smul, hΨ, hΨ, map_mul, hρc, Module.End.mul_apply]
  have key : ∀ (X : Module.End ℂ (Fock ι)) (X' : Module.End ℂ V), X (vacuum ι) = 0 → X' v₀ = 0 →
      (∀ i n, ∃ z : ℂ, X * bMode i n + bMode i n * X = z • 1 ∧
        X' * F (monomialAt i n) + F (monomialAt i n) * X' = z • 1) →
      (∀ i n, ∃ z : ℂ, X * cMode i n + cMode i n * X = z • 1 ∧
        X' * G (monomialAt i (n - 1)) + G (monomialAt i (n - 1)) * X' = z • 1) →
      ∀ v, Ψ (X v) = X' (Ψ v) := fun X X' h0 h0' hXb hXc v => by
    have : LinearMap.eqLocus (Ψ ∘ₗ X) (X' ∘ₗ Ψ) = ⊤ := by
      refine eq_top_of_modes ?_ (fun i n v hv => ?_) fun i n v hv => ?_
      · change Ψ (X (vacuum ι)) = X' (Ψ (vacuum ι))
        rw [h0, hvac, h0', map_zero]
      · change Ψ (X v) = X' (Ψ v) at hv
        change Ψ (X (bMode i n v)) = X' (Ψ (bMode i n v))
        obtain ⟨z, hz, hz'⟩ := hXb i n
        have h1 := LinearMap.congr_fun hz v
        have h2 := LinearMap.congr_fun hz' (Ψ v)
        rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ← eq_sub_iff_add_eq]
          at h1 h2
        rw [h1, hb, h2, map_sub, hb, hv]
        simp
      · change Ψ (X v) = X' (Ψ v) at hv
        change Ψ (X (cMode i n v)) = X' (Ψ (cMode i n v))
        obtain ⟨z, hz, hz'⟩ := hXc i n
        have h1 := LinearMap.congr_fun hz v
        have h2 := LinearMap.congr_fun hz' (Ψ v)
        rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ← eq_sub_iff_add_eq]
          at h1 h2
        rw [h1, hc, h2, map_sub, hc, hv]
        simp
    exact (LinearMap.mem_eqLocus.1 (this.ge trivial) : _)
  refine ⟨Ψ, hvac, fun f v => ?_, fun w v => ?_⟩
  · obtain ⟨m, hm, r, hr, rfl⟩ := Submodule.mem_sup.1
      (monomialTuples_sup_powerTuples.ge (Submodule.mem_top (x := f)))
    have h1 : Ψ (functionModes m v) = F m (Ψ v) := by
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨i, n⟩, rfl⟩ := hx
        change Ψ (functionMode (monomialAt i _) v) = F (monomialAt i _) (Ψ v)
        rw [functionMode_monomialAt, hb]
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | smul a x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
    rw [← functionModes_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      h1, functionModes_apply, key _ (F r) (functionMode_vacuum hr) (hF r hr)
        (fun i n => ⟨0, by
          rw [← functionMode_monomialAt, functionMode_mul_functionMode_add, zero_smul], by
          rw [hFF, zero_smul]⟩)
        fun i n => ⟨residueSum r (monomialAt i (n - 1)), by
          rw [← functionMode_mul_formMode_add, formMode_monomialAt, sub_add_cancel], hFG _ _⟩]
  · obtain ⟨m, hm, r, hr, rfl⟩ := Submodule.mem_sup.1
      (monomialTuples_sup_powerTuples.ge (Submodule.mem_top (x := w)))
    have h1 : Ψ (formModes m v) = G m (Ψ v) := by
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨i, n⟩, rfl⟩ := hx
        change Ψ (formMode (monomialAt i _) v) = G (monomialAt i _) (Ψ v)
        rw [formMode_monomialAt, hc, add_sub_cancel_right]
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | smul a x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
    rw [← formModes_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      h1, formModes_apply, key _ (G r) (formMode_vacuum hr) (hG r hr)
        (fun i n => ⟨residueSum (monomialAt i n) r, by
          rw [← functionMode_monomialAt, add_comm, functionMode_mul_formMode_add], by
          rw [add_comm, hFG]⟩)
        fun i n => ⟨0, by
          rw [← sub_add_cancel n 1, ← formMode_monomialAt, formMode_mul_formMode_add, zero_smul], by
          rw [hGG, zero_smul]⟩]

end FurtherNotions.Ghost

/-
The modules of type one separate the simply connected quantum group.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNLOperators
import Canon.Lemmas.QuantumGroup.LatticeMap
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight

/-!
# Type one modules separate the simply connected quantum group

Let `C` be a Cartan datum of finite type and `t` a unit that is not a root of unity, with a torus
form `χ` on the weight lattice in coordinates. Every simple module of the quantum group of the
root lattice extends to the quantum group of the weight lattice as a module of type one. The
weight lattice algebra is spanned by the products of a `K_γ`, `γ` a weight, and two ordered
monomials of the root lattice algebra; their matrix entries on the simple modules are those of
the monomials times characters of the dominant weights, so no combination kills every module.

## Main results

* `FurtherTheory.RibbonCompletion.eq_zero_of_forall_isTypeOne`: separation by modules of type
  one, for the weight lattice of a Cartan datum of finite type.
* `FurtherTheory.RibbonCompletion.eq_zero_of_forall_isTypeOne_slN`: the same for `U_t(sl_N)`.
-/

universe u

open QuantumGroup
open QuantumGroup.RootDatum (rootLattice)
open QuantumGroup.LatticeDatum (weightLattice)

noncomputable section

namespace FurtherTheory.RibbonCompletion

section General

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The coordinates of the elements of the root lattice in the fundamental weights. -/
def rootToWeight (C : CartanDatum I) : (I →₀ ℤ) →+ (I → ℤ) :=
  AddMonoidHom.mk' (fun γ => C.toWeight ⇑γ) fun β γ => by
    rw [Finsupp.coe_add, CartanDatum.toWeight_add]

/-- The simple roots go to the simple roots. -/
theorem rootToWeight_root (i : I) :
    rootToWeight C ((rootLattice C).root i) =
      (weightLattice C).root i := by
  rw [LatticeDatum.rootLattice_root]
  show C.toWeight ⇑(Finsupp.single i (1 : ℤ)) = _
  rw [Finsupp.single_eq_pi_single, CartanDatum.toWeight_single]
  rfl

/-- The pairings with the simple roots are those of the root lattice. -/
theorem rootToWeight_pairing (i : I) (μ : I →₀ ℤ) :
    (weightLattice C).pairing i (rootToWeight C μ) =
      (rootLattice C).pairing i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single j n =>
    have e : Finsupp.single j n = n • (rootLattice C).root j := by
      rw [LatticeDatum.rootLattice_root, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_zsmul, map_zsmul, map_zsmul, rootToWeight_root,
      LatticeDatum.weightLattice_pairing, LatticeDatum.weightLattice_root,
      LatticeDatum.rootLattice_root]
    simp [rootLattice, C.symm]

variable {k : Type u} [Field k] {t : kˣ} {χ : (I → ℤ) → (I → ℤ) → kˣ}
  (hχ : Uq.IsTorusForm t (weightLattice C) χ)
include hχ

/-- A torus form restricted to the root lattice is the invariant form. -/
theorem form_rootToWeight (γ : I →₀ ℤ) (y : I → ℤ) :
    χ (rootToWeight C γ) y = t ^ C.weight y γ := by
  induction γ using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, zpow_zero, hχ.symm, hχ.zero_right]
  | add a b ha hb => rw [map_add, map_add, hχ.add_left, ha, hb, zpow_add]
  | single j n =>
    let g : ℤ →+ Additive kˣ := AddMonoidHom.mk'
      (fun n => Additive.ofMul (χ (rootToWeight C (Finsupp.single j n)) y)) fun a b => by
        rw [Finsupp.single_add, map_add, hχ.add_left]
        rfl
    have h1 : g 1 = Additive.ofMul (t ^ ((C.d j : ℤ) * y j)) := by
      show Additive.ofMul (χ (rootToWeight C (Finsupp.single j 1)) y) = _
      rw [← LatticeDatum.rootLattice_root, rootToWeight_root, hχ.root_left,
        LatticeDatum.weightLattice_pairing]
    have h2 : g n = n • g 1 := by rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [CartanDatum.weight_single, mul_comm n, zpow_mul]
    rw [h1, ← ofMul_zpow] at h2
    exact h2

/-- A module of the root lattice algebra with a basis of weight vectors extends to the weight
lattice algebra, as a module of type one in which `K_γ` is the diagonal operator with entries
`χ γ (y a)`. -/
theorem exists_isTypeOne_extension (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) {M : Type u}
    [AddCommGroup M] [Module k M] [Module (Uq k t (rootLattice C)) M]
    [IsScalarTower k (Uq k t (rootLattice C)) M] {d : ℕ}
    (b : Module.Basis (Fin d) k M) (y : Fin d → I → ℤ)
    (hb : ∀ a, b a ∈ weightSpace t (rootLattice C) M (C.weight (y a))) :
    ∃ π : Uq k t (weightLattice C) →ₐ[k] Module.End k M,
      Uq.IsTypeOne χ π ∧
        (∀ γ a, π (Uq.K k t (weightLattice C) γ) (b a) = (χ γ (y a) : k) • b a) ∧
        ∀ (z : Uq k t (rootLattice C)) (v : M),
          π (Uq.mapLattice (rootToWeight C) rootToWeight_root rootToWeight_pairing z) v =
            z • v := by
  classical
  have hy : ∀ (a : Fin d) (v : M) (z : I → ℤ),
      v ∈ weightSpace t (rootLattice C) M (C.weight z) → y a ≠ z →
        b.repr v a = 0 := fun a v z hv hne =>
    UhB.repr_eq_zero_of_mem_weightSpace b (fun a => C.weight (y a)) hq hb hv
      fun h => hne (CartanDatum.weight_injective C h)
  let L : Uq k t (rootLattice C) →ₐ[k] Module.End k M := Algebra.lsmul k k M
  let T : (I → ℤ) → Module.End k M := fun γ => b.constr k fun a => (χ γ (y a) : k) • b a
  have hT : ∀ γ a, T γ (b a) = (χ γ (y a) : k) • b a := fun γ a => b.constr_basis k _ a
  have hTw : ∀ γ v z, v ∈ weightSpace t (rootLattice C) M (C.weight z) →
      T γ v = (χ γ z : k) • v := by
    intro γ v z hv
    conv_lhs => rw [← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : y a = z
    · rw [map_smul, hT, h, smul_comm]
    · rw [hy a v z hv h, zero_smul, map_zero, smul_zero]
  have hzero : T 0 = 1 := b.ext fun a => by
    rw [hT, hχ.symm, hχ.zero_right, Units.val_one, one_smul, Module.End.one_apply]
  have hadd : ∀ μ ν, T μ * T ν = T (μ + ν) := fun μ ν => b.ext fun a => by
    rw [Module.End.mul_apply, hT, map_smul, hT, hT, smul_smul, hχ.add_left, Units.val_mul,
      mul_comm]
  have hroot : ∀ γ a, T (rootToWeight C γ) (b a) =
      L (Uq.K k t (rootLattice C) γ) (b a) := fun γ a => by
    rw [hT, form_rootToWeight hχ]
    exact (hb a γ).symm
  have hroot' : ∀ γ, T (rootToWeight C γ) = L (Uq.K k t (rootLattice C) γ) :=
    fun γ => b.ext (hroot γ)
  have hgen : ∀ (e : Uq k t (rootLattice C)) (i : I) (ε : ℤ),
      e ∈ Uq.gradedPart k t (rootLattice C) (Finsupp.single i ε) → ∀ μ,
        T μ * L e = ((t ^ (ε * (weightLattice C).pairing i μ) : kˣ) : k) • (L e * T μ) := by
    intro e i ε he μ
    refine b.ext fun a => ?_
    have hv : L e (b a) ∈ weightSpace t (rootLattice C) M
        (C.weight (y a + C.toWeight ⇑(Finsupp.single i ε))) :=
      Uq.smul_mem_weightSpace_of_mem_gradedPart he (hb a)
    rw [Module.End.mul_apply, hTw μ _ _ hv, LinearMap.smul_apply, Module.End.mul_apply, hT,
      map_smul, smul_smul, hχ.add_right, Units.val_mul, mul_comm]
    congr 3
    have h1 : χ μ (C.toWeight ⇑(Finsupp.single i ε)) = t ^ C.weight μ (Finsupp.single i ε) :=
      (hχ.symm _ _).trans (form_rootToWeight hχ (Finsupp.single i ε) μ)
    rw [h1, CartanDatum.weight_single, LatticeDatum.weightLattice_pairing]
  have hEdeg : ∀ i, Uq.E k t (rootLattice C) i ∈
    Uq.gradedPart k t (rootLattice C) (Finsupp.single i 1) := fun i => by
    rw [← LatticeDatum.rootLattice_root]
    exact Uq.E_mem_gradedPart k t (rootLattice C) i
  have hFdeg : ∀ i, Uq.F k t (rootLattice C) i ∈
    Uq.gradedPart k t (rootLattice C) (Finsupp.single i (-1)) := fun i => by
    rw [Finsupp.single_neg, ← LatticeDatum.rootLattice_root]
    exact Uq.F_mem_gradedPart k t (rootLattice C) i
  let π : Uq k t (weightLattice C) →ₐ[k] Module.End k M :=
    Uq.lift (fun i => L (Uq.E k t (rootLattice C) i))
      (fun i => L (Uq.F k t (rootLattice C) i)) T hzero hadd
      (fun μ i => by rw [hgen _ i 1 (hEdeg i), one_mul])
      (fun μ i => by rw [hgen _ i (-1) (hFdeg i), neg_one_mul])
      (fun i => by
        rw [← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, map_smul, map_sub, ← hroot',
          ← hroot', map_neg, rootToWeight_root])
      (fun i j hij => by rw [← map_mul, ← map_mul, Uq.E_mul_F_comm hij])
      (fun i j hij => by rw [← map_qSerre, Uq.qSerre_E hij, map_zero])
      (fun i j hij => by rw [← map_qSerre, Uq.qSerre_F hij, map_zero])
  have hπK : ∀ γ a, π (Uq.K k t (weightLattice C) γ) (b a) = (χ γ (y a) : k) • b a := fun γ a => by
    rw [Uq.lift_K, hT]
  refine ⟨π, eq_top_iff.mpr ?_, hπK, fun z v => ?_⟩
  · rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_iSup_of_mem (y a) (Uq.mem_torusWeightSpace.mpr fun γ => hπK γ a)
  · have h : π.comp (Uq.mapLattice (rootToWeight C) rootToWeight_root rootToWeight_pairing) = L :=
      Uq.hom_ext (fun i => by simp [π]) (fun i => by simp [π]) fun μ => by
        simp [π, hroot']
    exact LinearMap.congr_fun (AlgHom.congr_fun h z) v

/-- **Separation.** For a Cartan datum of finite type and `t` not a root of unity, an element of
the quantum group of the weight lattice that acts by zero on every finite-dimensional module of
type one is zero. -/
theorem eq_zero_of_forall_isTypeOne (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1)
    {u : Uq k t (weightLattice C)}
    (hu : ∀ (M : Type u) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      (π : Uq k t (weightLattice C) →ₐ[k] Module.End k M),
        Uq.IsTypeOne χ π → π u = 0) :
    u = 0 := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨hdeg, ⟨bN, hbN⟩, ⟨bP, hbP⟩, ⟨B, hB⟩⟩ :=
    Uq.pbw_basis_of_isLongestWord (k := k) (q := t) hC hq hw
  obtain ⟨ι, hι⟩ : ∃ ι, ι = Uq.mapLattice (k := k) (q := t) (rootToWeight C) rootToWeight_root
      rootToWeight_pairing := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin w.length → ℕ) → I →₀ ℤ,
      ∀ n, wt n = ∑ r, n r • C.wordRoot w r := ⟨_, fun _ => rfl⟩
  have hwt0 : ∀ n, 0 ≤ wt n := fun n => by
    rw [hwt]
    exact Finset.sum_nonneg fun r _ =>
      nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) _
  obtain ⟨fF, hfF⟩ : ∃ fF : (Fin w.length → ℕ) → Uq k t (rootLattice C),
      ∀ n, fF n = (bN n : Uq k t (rootLattice C)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨eE, heE⟩ : ∃ eE : (Fin w.length → ℕ) → Uq k t (rootLattice C),
      ∀ n, eE n = (bP n : Uq k t (rootLattice C)) :=
    ⟨_, fun _ => rfl⟩
  have hFdeg : ∀ n, fF n ∈ Uq.gradedPart k t (rootLattice C) (-wt n) := fun n => by
    rw [hfF, hbN, hwt, ← Finset.sum_neg_distrib]
    refine Uq.prod_reverse_ofFn_mem_gradedPart _ _ fun r => ?_
    rw [← neg_nsmul]
    exact SetLike.pow_mem_graded _ (hdeg r).2
  have hEdeg : ∀ n, eE n ∈ Uq.gradedPart k t (rootLattice C) (wt n) := fun n => by
    rw [heE, hbP, hwt, ← List.sum_ofFn]
    unfold pbwMonomialE
    refine SetLike.list_prod_ofFn_mem_graded (A := Uq.gradedPart k t (rootLattice C))
      (fun r => n r • C.wordRoot w r) _ fun r => ?_
    exact SetLike.pow_mem_graded _ (hdeg r).1
  have hFneg : ∀ n, fF n ∈ Uq.negPart k t (rootLattice C) := fun n => by rw [hfF]; exact (bN n).2
  have hEpos : ∀ n, eE n ∈ Uq.posPart k t (rootLattice C) := fun n => by rw [heE]; exact (bP n).2
  have hFli : LinearIndependent k fF := by
    rw [funext hfF]
    exact bN.linearIndependent.map' (Uq.negPart k t (rootLattice C)).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hEli : LinearIndependent k eE := by
    rw [funext heE]
    exact bP.linearIndependent.map' (Uq.posPart k t (rootLattice C)).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  -- the products `K_γ ι (F^m E^n)` span
  obtain ⟨g, hg⟩ : ∃ g : ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I → ℤ)) →
      Uq k t (weightLattice C),
      ∀ m n γ, g (m, n, γ) = Uq.K k t (weightLattice C) γ * ι (fF m * eE n) :=
    ⟨fun σ => Uq.K k t (weightLattice C) σ.2.2 * ι (fF σ.1 * eE σ.2.1), fun _ _ _ => rfl⟩
  have hspan : Submodule.span k (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← Uq.span_K_mul_mapLattice (k := k) (q := t) (rootToWeight C)
      rootToWeight_root rootToWeight_pairing, Submodule.span_le]
    rintro _ ⟨lam, x, rfl⟩
    rw [← hι, SetLike.mem_coe]
    have hx : x ∈ Submodule.span k (Set.range B) := B.span_eq ▸ trivial
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero, mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem x hx =>
      obtain ⟨⟨m, j, n⟩, rfl⟩ := hx
      obtain ⟨s, hs⟩ : ∃ s : kˣ, (s : k) • (fF m * Uq.K k t (rootLattice C) j) =
          Uq.K k t (rootLattice C) j * fF m :=
        ⟨_, (Uq.K_mul_of_mem_gradedPart (hFdeg m) j).symm⟩
      have hx : B (m, j, n) = (s⁻¹ : kˣ) • (Uq.K k t (rootLattice C) j * fF m * eE n) := by
        rw [← hs, smul_mul_assoc, Units.smul_def, smul_smul, Units.inv_mul, one_smul, hfF, hbN,
          heE, hbP, hB]
      rw [hx, Units.smul_def, map_smul, mul_smul_comm, mul_assoc, map_mul, hι, Uq.mapLattice_K,
        ← mul_assoc, Uq.K_mul_K, ← hι, ← hg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨c, hc⟩ : ∃ c : ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I → ℤ)) →₀ k,
      Finsupp.linearCombination k g c = u :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ▸ trivial)
  by_contra hu0
  have hc0 : c ≠ 0 := fun h => hu0 (by rw [← hc, h, map_zero])
  -- a term whose second monomial has the least height
  obtain ⟨⟨m₀, n₀, γ₀⟩, hσ₀, hmin⟩ := Finset.exists_min_image c.support
    (fun σ => ∑ i, wt σ.2.1 i) (Finsupp.support_nonempty_iff.mpr hc0)
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin w.length → ℕ), M = c.support.image Prod.fst := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin w.length → ℕ), N = c.support.image fun σ => σ.2.1 :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (I → ℤ), G = c.support.image fun σ => σ.2.2 := ⟨_, rfl⟩
  have hsub : c.support ⊆ M ×ˢ N ×ˢ G := fun σ hσ => by
    rw [Finset.mem_product, Finset.mem_product, hM, hN, hG]
    exact ⟨Finset.mem_image_of_mem _ hσ, Finset.mem_image_of_mem _ hσ,
      Finset.mem_image_of_mem _ hσ⟩
  have hu_eq : u = ∑ m ∈ M, ∑ n ∈ N, ∑ γ ∈ G, c (m, n, γ) • g (m, n, γ) := by
    rw [← hc, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset c hsub (fun σ a => a • g σ) fun σ _ => zero_smul _ _,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_product]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I → ℕ, x₀ = fun i => max (wt m₀ i).toNat (wt n₀ i).toNat :=
    ⟨_, rfl⟩
  obtain ⟨nat, hnat⟩ : ∃ nat : (I → ℕ) → I → ℤ, ∀ x, nat x = fun i => (x i : ℤ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cm, hcm⟩ : ∃ cm : (I → ℤ) → k,
      ∀ γ, cm γ = c (m₀, n₀, γ) * (χ γ (-C.toWeight ⇑(wt m₀)) : k) := ⟨_, fun _ => rfl⟩
  have hp : ∀ z : I → ℕ, ∑ γ ∈ G, cm γ * (χ γ (nat (x₀ + z)) : k) = 0 := by
    intro z
    have hle : ∀ n : Fin w.length → ℕ, (∀ i, (wt n i).toNat ≤ x₀ i) →
        ∀ i, wt n i ≤ ((x₀ + z) i : ℕ) := fun n h i =>
      Int.toNat_le.mp ((h i).trans (Nat.le_add_right _ _))
    have hηx := hle m₀ fun i => hx₀ ▸ le_max_left _ _
    have hBx := hle n₀ fun i => hx₀ ▸ le_max_right _ _
    obtain ⟨d, b, y, hb⟩ := Uq.exists_basis_weight_simpleModule (k := k) (q := t) hC hq (x₀ + z)
    have := b.finiteDimensional_of_finite
    obtain ⟨π, hπ, hπK, hπι⟩ := exists_isTypeOne_extension hχ hq b y hb
    have hkill := hu _ π hπ
    obtain ⟨r, hr⟩ : ∃ r : k, r = ((t ^ C.weight (nat (x₀ + z)) (wt m₀) : kˣ) : k) :=
      ⟨_, rfl⟩
    have hr0 : r ≠ 0 := hr ▸ Units.ne_zero _
    have key := UhB.eq_zero_of_forall_sum_mul_repr_eq_zero hC hq (x₀ + z) b y hb fF eE hFli hEli
      (hwt0 m₀) hηx (hwt0 n₀) hBx (M.filter fun m => wt m = wt m₀)
      (N.filter fun n => wt n = wt n₀) (fun m _ => hFneg m)
      (fun m hm => (Finset.mem_filter.mp hm).2 ▸ hFdeg m) (fun n _ => hEpos n)
      (fun n hn => (Finset.mem_filter.mp hn).2 ▸ hEdeg n)
      (fun m n => r⁻¹ * ∑ γ ∈ G, c (m, n, γ) *
        (χ γ (nat (x₀ + z) - C.toWeight ⇑(wt m₀)) : k)) (fun a' a ha' ha => ?_) m₀
      (Finset.mem_filter.mpr ⟨by rw [hM]; exact Finset.mem_image_of_mem _ hσ₀, rfl⟩) n₀
      (Finset.mem_filter.mpr ⟨by rw [hN]; exact Finset.mem_image_of_mem _ hσ₀, rfl⟩)
    · rw [← (mul_eq_zero.mp key).resolve_left (inv_ne_zero hr0)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcm, sub_eq_add_neg, hχ.add_right, Units.val_mul]
      ring
    -- the entries of `g` from the weight of `a` to that of `a'`
    have hdiag : ∀ γ
        (v : SimpleModule t (rootLattice C) (C.weight fun i => (((x₀ + z) i : ℕ) : ℤ))),
        b.repr (π (Uq.K k t (weightLattice C) γ) v) a' = (χ γ (y a') : k) * b.repr v a' := by
      intro γ v
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hπK, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have hent : ∀ m n γ, b.repr (π (g (m, n, γ)) (b a)) a' =
        (χ γ (y a') : k) * b.repr ((fF m * eE n) • b a) a' := fun m n γ => by
      rw [hg, map_mul, Module.End.mul_apply, hdiag, hι, hπι]
    have hV : ∀ m n γ, ¬(wt m = wt m₀ ∧ wt n = wt n₀) →
        c (m, n, γ) * b.repr (π (g (m, n, γ)) (b a)) a' = 0 := by
      intro m n γ hne
      by_cases hc' : c (m, n, γ) = 0
      · rw [hc', zero_mul]
      rw [hent, UhB.repr_mul_smul_eq_zero_of_ne hC hq (x₀ + z) b y hb (hFdeg m) (hEdeg n)
        (hmin (m, n, γ) (Finsupp.mem_support_iff.mpr hc')) hne ha' ha, mul_zero, mul_zero]
    have hS : ∀ m n γ, wt m = wt m₀ → wt n = wt n₀ →
        c (m, n, γ) * b.repr (π (g (m, n, γ)) (b a)) a' =
          r⁻¹ * (c (m, n, γ) * (χ γ (nat (x₀ + z) - C.toWeight ⇑(wt m₀)) : k)) *
            b.repr ((fF m * Uq.K k t (rootLattice C) (wt m₀) * eE n) • b a) a' := by
      intro m n γ hm hn
      have h1 : (fF m * Uq.K k t (rootLattice C) (wt m₀) * eE n) • b a =
          r • (fF m * eE n) • b a := by
        rw [mul_smul, mul_smul (fF m), UhB.K_smul_smul_basis (x₀ + z) b y hb (hn ▸ hEdeg n) ha,
          smul_comm, mul_smul, hr, hnat]
      rw [hent, h1, map_smul b.repr r, Finsupp.smul_apply, smul_eq_mul, ha', hnat]
      field_simp
    have h0 : ∑ m ∈ M, ∑ n ∈ N, ∑ γ ∈ G, c (m, n, γ) * b.repr (π (g (m, n, γ)) (b a)) a' = 0 := by
      have h1 := congrArg (fun f => b.repr (f (b a)) a') hkill
      simp only [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at h1
      rw [← h1, hu_eq]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [← h0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h2
      · rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => (hS m n γ h1 h2).symm
      · exact (Finset.sum_eq_zero fun γ _ => hV m n γ fun h => h2 h.2).symm
    · exact (Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun γ _ =>
        hV m n γ fun h => h1 h.1).symm
  -- distinct weights give distinct characters of the dominant weights
  obtain ⟨Χ, hΧ⟩ : ∃ Χ : (I → ℤ) → (Multiplicative (I → ℕ) →* k),
      ∀ γ z, Χ γ z = (χ γ (nat (Multiplicative.toAdd z)) : k) :=
    ⟨fun γ =>
      { toFun := fun z => (χ γ (nat (Multiplicative.toAdd z)) : k)
        map_one' := by
          rw [hnat, toAdd_one]
          simp only [Pi.zero_apply, Nat.cast_zero]
          exact congrArg Units.val (hχ.zero_right γ)
        map_mul' := fun z z' => by
          rw [hnat, hnat, hnat, toAdd_mul, ← Units.val_mul, ← hχ.add_right]
          congr 2 }, fun _ _ => rfl⟩
  have hΧinj : Function.Injective Χ := by
    intro γ γ' h
    have hn : ∀ z : I → ℕ, χ γ (nat z) = χ γ' (nat z) := fun z => Units.ext (by
      have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd z)
      rwa [hΧ, hΧ, toAdd_ofAdd] at h1)
    refine hχ.separating γ γ' fun μ => ?_
    rw [hχ.symm μ γ, hχ.symm μ γ']
    have hμ : μ = nat (fun i => (μ i).toNat) + -nat (fun i => (-μ i).toNat) := by
      funext i
      simp only [hnat, Pi.add_apply, Pi.neg_apply]
      omega
    rw [hμ, hχ.add_right, hχ.add_right, hχ.neg_right, hχ.neg_right, hn, hn]
  have hli := (linearIndependent_monoidHom (Multiplicative (I → ℕ)) k).comp Χ hΧinj
  have hadd : ∀ z, nat (x₀ + z) = nat x₀ + nat z := fun z => by
    funext i
    simp [hnat]
  have h1 := linearIndependent_iff'.mp hli G (fun γ => cm γ * (χ γ (nat x₀) : k)) (by
    funext z
    rw [Finset.sum_apply, Pi.zero_apply, ← hp (Multiplicative.toAdd z)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Pi.smul_apply, Function.comp_apply, hΧ, smul_eq_mul, hadd, hχ.add_right,
      Units.val_mul, mul_assoc]) γ₀ (by
    rw [hG]
    exact Finset.mem_image_of_mem _ hσ₀)
  rw [hcm] at h1
  simp only [mul_eq_zero, Units.ne_zero, or_false] at h1
  exact Finsupp.mem_support_iff.mp hσ₀ h1

end General

/-- For `q` not a root of unity the modules of type one separate `U_t(sl_N)`, `t = q ^ N`. -/
theorem eq_zero_of_forall_isTypeOne_slN {k : Type u} [Field k] {m : ℕ} {q : kˣ}
    (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) {x : SlN.Algebra m (q ^ (m + 1))}
    (hx : ∀ W, SlN.IsTypeOne m q W → W.ρ x = 0) : x = 0 :=
  eq_zero_of_forall_isTypeOne (C := CartanDatum.typeA m) (SlN.isTorusForm_torusForm hgen)
    (CartanDatum.isFiniteType_typeA m) (SlN.pow_ne_one hgen)
    fun M _ _ _ π hπ => hx ⟨M, π⟩ ((SlN.isTypeOne_iff ⟨M, π⟩).mpr hπ)

end FurtherTheory.RibbonCompletion

end

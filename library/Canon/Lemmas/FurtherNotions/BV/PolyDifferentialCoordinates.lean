/-
Polydifferential operators in coordinates: sums of products of partial derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Products
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartComplex
import Canon.Lemmas.FurtherNotions.BV.PolyDifferentialForm
import Canon.Lemmas.FurtherNotions.ClassicalObservables.DiagonalOperator

/-!
# Polydifferential operators in coordinates

A map that takes several fields to one is a polydifferential operator exactly when it is, in
coordinates near each point, a finite sum of smooth functions times products of partial derivatives
of the components of the fields.

## Main results

* `BVTheory.exists_isPolyDifferentialOperator_iff`
-/

open scoped Manifold ContDiff Topology
open Set EllipticTorus DifferentialOperator
open FurtherNotions.ClassicalObservables FurtherNotions.PolyDifferential

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {N k r : ℕ}

/-- A smooth function of the coordinates is near each point a smooth function on the manifold. -/
theorem CubeChart.exists_contMDiff_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : CubeChart n M) {x₀ : M} (hx : x₀ ∈ ρ.source) {g : (Fin n → ℝ) → W}
    (hg : ContDiffOn ℝ ∞ g ρ.target) :
    ∃ f : M → W, ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ f ∧ ∀ᶠ x in 𝓝 x₀, f x = g (ρ.coord x) := by
  obtain ⟨ψ, hψ, -, hs, h1⟩ := exists_bump_eq_one (n := n) ρ.isOpen_source (finite_singleton x₀)
    (singleton_subset_iff.2 hx)
  refine ⟨fun x => ψ x • g (ρ.coord x), fun x => ?_, (h1 x₀ rfl).mono fun x hx =>
    (congrArg (· • g (ρ.coord x)) hx).trans (one_smul _ _)⟩
  by_cases h : x ∈ tsupport ψ
  · have hx' := hs h
    exact (hψ x).smul (((contMDiffOn_iff_contDiffOn.2 hg).contMDiffAt
      (ρ.isOpen_target.mem_nhds (ρ.coord_mem x hx'))).comp x
        (ρ.contMDiffOn_coord.contMDiffAt (ρ.isOpen_source.mem_nhds hx')))
  · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with z hz
    rw [hz, Pi.zero_apply, zero_smul]

/-- The partial derivatives of a component in coordinates are near each point the values of a
differential operator on the manifold. -/
theorem CubeChart.exists_partial (ρ : CubeChart n M) {x₀ : M} (hx : x₀ ∈ ρ.source)
    (α : Fin n → ℕ) (b : Fin N) :
    ∃ A : (M → Fin N → ℝ) → M → ℝ, (∃ r, IsDiffOpOfOrder (𝓡 n) r A) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u →
        A u x = multiPartial α (fun z => u (ρ.param z) b) (ρ.coord x) := by
  obtain ⟨ψ, hψ, -, hs, h1⟩ := exists_bump_eq_one (n := n) ρ.isOpen_source (finite_singleton x₀)
    (singleton_subset_iff.2 hx)
  have hP : IsDiffOpOfOrder 𝓘(ℝ, Fin n → ℝ) (0 + (indexList α).length)
      fun f : (Fin n → ℝ) → ℝ => multiPartial α f :=
    isDiffOpOfOrder_congr ((isDiffOpOfOrder_clm (ContinuousMultilinearMap.apply ℝ _ ℝ
      fun i : Fin (indexList α).length =>
        ((indexList α).map fun j => Pi.single j (1 : ℝ)).getD i 0)).comp
        (isDiffOpOfOrder_iteratedFDeriv (indexList α).length)) fun f hf => funext fun z =>
          partialList_eq_iteratedFDeriv (contMDiff_iff_contDiff.1 hf) _ z
  have hu : ∀ u : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u →
      ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ fun z => u (ρ.param z) b := fun u hu =>
    (contMDiff_pi_space.1 hu b).comp ρ.contMDiff_param
  refine ⟨fun u x => ψ x * multiPartial α (fun z => u (ρ.param z) b) (ρ.coord x),
    ⟨0 + (indexList α).length, isDiffOpOfOrder_of_vanishing (fun u hu' x => ?_) (fun u v hu' hv' => ?_)
      (fun c u hu' => ?_) fun fs hl hf x hx u hu' => ?_⟩,
    (h1 x₀ rfl).mono fun x hx u _ => (congrArg (· * _) hx).trans (one_mul _)⟩
  · by_cases h : x ∈ tsupport ψ
    · have hx' := hs h
      exact (hψ x).mul ((hP.contMDiff_apply _ (hu u hu')).contMDiffAt.comp x
        (ρ.contMDiffOn_coord.contMDiffAt (ρ.isOpen_source.mem_nhds hx')))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
  · funext x
    have := congrFun (hP.map_add _ _ (hu u hu') (hu v hv')) (ρ.coord x)
    exact (congrArg (ψ x * ·) this).trans (mul_add _ _ _)
  · funext x
    have := congrFun (hP.map_smul c _ (hu u hu')) (ρ.coord x)
    exact (congrArg (ψ x * ·) this).trans (mul_left_comm _ _ _)
  · by_cases h : x ∈ tsupport ψ
    · have hx' := ρ.param_coord x (hs h)
      have h0 := hP.apply_prod_smul_eq_zero (fs := fs.map fun f z => f (ρ.param z))
        (by rw [List.length_map, hl]) (fun g hg => by
          obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
          exact (hf f hf').comp ρ.contMDiff_param) (x := ρ.coord x) (fun g hg => by
          obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
          exact (congrArg f hx').trans (hx f hf')) (hu u hu')
      have e : (fun z => (fs.prod • u) (ρ.param z) b) =
          (fs.map fun f z => f (ρ.param z)).prod • fun z => u (ρ.param z) b := by
        funext z
        simp [Pi.list_prod_apply, Function.comp_def]
      exact (congrArg (fun g => ψ x * multiPartial α g (ρ.coord x)) e).trans
        ((congrArg (ψ x * ·) h0).trans (mul_zero _))
    · simp [image_eq_zero_of_notMem_tsupport h]

/-- A differential operator with scalar values is, in coordinates, a finite sum of smooth functions
times partial derivatives of the components. -/
theorem IsDiffOpOfOrder.exists_sum_partial {A : (M → Fin N → ℝ) → M → ℝ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (ρ : CubeChart n M) :
    ∃ c : (Fin n → ℕ) × Fin N → (Fin n → ℝ) → ℝ, (∀ p, ContDiffOn ℝ ∞ (c p) ρ.target) ∧
      ∀ R ≥ r, ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → ∀ z ∈ ρ.target, A u (ρ.param z) =
        ∑ p ∈ multiIndices (Fin n) R ×ˢ Finset.univ,
          c p z * multiPartial p.1 (fun y => u (ρ.param y) p.2) z := by
  rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨a₀⟩⟩
  · refine ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun R _ u _ z _ => ?_⟩
    rw [Subsingleton.elim u 0, hA.map_zero]
    simp
  obtain ⟨a, ha, h⟩ := ((isDiffOpOfOrder_clm (IX := 𝓡 n) (X := M) (ContinuousLinearMap.pi
    fun _ : Fin N => ContinuousLinearMap.id ℝ ℝ)).comp hA).exists_cube_form ρ
  refine ⟨fun p z =>
      if p.1 ∈ multiIndices (Fin n) (0 + r) then a p.1 z (Pi.single p.2 1) a₀ else 0,
    fun p => ?_, fun R hR u hu z hz => ?_⟩
  · by_cases hp : p.1 ∈ multiIndices (Fin n) (0 + r)
    · simp only [if_pos hp]
      exact contDiffOn_pi.1 ((ha _ hp).clm_apply contDiffOn_const) a₀
    · simp only [if_neg hp]
      exact contDiffOn_const
  · have hg : ContDiff ℝ ∞ fun y => u (ρ.param y) :=
      contMDiff_iff_contDiff.1 (hu.comp ρ.contMDiff_param)
    have hsub : multiIndices (Fin n) (0 + r) ⊆ multiIndices (Fin n) R := fun α hα =>
      mem_multiIndices.2 ((mem_multiIndices.1 hα).trans (by omega))
    refine (congrFun (h u hu z hz) a₀).trans ?_
    rw [Finset.sum_product, Finset.sum_apply, ← Finset.sum_subset hsub fun α _ hα =>
      Finset.sum_eq_zero fun b _ => by simp only [if_neg hα, zero_mul]]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [if_pos hα]
    rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := multiPartial_clm_comp isOpen_univ α
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) b) hg.contDiffOn (mem_univ z)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    refine congrArg₂ (· * ·) ?_ e.symm
    exact congrArg (fun v => a α z v a₀) (funext fun c => by simp [Pi.single_apply, eq_comm])

variable {E : FieldBundle n M}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A product of fields is a smooth array. -/
theorem isSmoothKernel_prod {e : Fin k → M → Fin E.size → ℝ}
    (he : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) :
    IsSmoothKernel (E := E) fun y α => ∏ j, e j (y j) (α j) :=
  contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun j _ =>
    (contMDiff_pi_space.1 (he j) (α j)).comp (contMDiff_pow_apply j)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator with scalar values times a smooth field. -/
theorem hasFiniteOrder_smul {D : Kernel E (k + 1) → (Fin (k + 1) → M) → ℝ}
    (hD : ∃ r, IsDiffOpOfOrder (powModel n (k + 1)) r D) {v : M → Fin E.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    HasFiniteOrder fun (s : Kernel E (k + 1)) x => D s (fun _ => x) • v x := by
  obtain ⟨r, hD⟩ := hD
  let Q : ((Fin (k + 1) → M) → ℝ) →ₗ[ℝ] (Fin (k + 1) → M) → Fin E.size → ℝ :=
    { toFun := fun w y => w y • v (y 0)
      map_add' := fun _ _ => funext fun _ => add_smul _ _ _
      map_smul' := fun c w => funext fun y => smul_assoc c (w y) (v (y 0)) }
  exact ⟨fun s => Q (D s), ⟨r, hD.pullback LinearMap.id Q id (fun _ hg => hg)
    (fun w hw => hw.smul (hv.comp (contMDiff_pow_apply 0))) (fun _ hg => hg) (fun _ _ => rfl)
    fun g w => funext fun y => smul_assoc (g y) (w y) (v (y 0))⟩, fun _ _ _ => rfl⟩

variable [SigmaCompactSpace M]

/-- **Polydifferential operators in coordinates.**  Let `β` take `k + 1` fields to a field.  It is
given by a polydifferential operator, applied to the product of the fields, exactly when in
coordinates near each point it is a finite sum of smooth functions times products of partial
derivatives, one of a component of each field. -/
theorem exists_isPolyDifferentialOperator_iff
    {β : (Fin (k + 1) → M → Fin E.size → ℝ) → M → Fin E.size → ℝ} :
    (∃ B : MultiOp E (k + 1), IsPolyDifferentialOperator B ∧
      ∀ e : Fin (k + 1) → M → Fin E.size → ℝ,
        (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
          B (fun y α => ∏ j, e j (y j) (α j)) = β e) ↔
      ∀ x₀ : M, ∃ (ρ : CubeChart n M) (r : ℕ)
        (c : (Fin (k + 1) → (Fin n → ℕ) × Fin E.size) → (Fin n → ℝ) → Fin E.size → ℝ),
        x₀ ∈ ρ.source ∧ (∀ p, ContDiffOn ℝ ∞ (c p) ρ.target) ∧
        ∀ e : Fin (k + 1) → M → Fin E.size → ℝ,
          (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) → ∀ z ∈ ρ.target,
            β e (ρ.param z) =
              ∑ p ∈ Fintype.piFinset fun _ => multiIndices (Fin n) r ×ˢ Finset.univ,
                (∏ j, multiPartial (p j).1 (fun y => e j (ρ.param y) (p j).2) z) • c p z := by
  classical
  constructor
  · rintro ⟨B, hB, hBβ⟩ x₀
    obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB x₀
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hBD
    obtain ⟨ρ, hx, hρU⟩ := exists_cubeChart (n := n) hUo hxU
    choose κ hκ b Q hb hQ hsum using fun a : Fin E.size => ((isDiffOpOfOrder_clm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.size => ℝ) a)).comp hD).exists_sum_prod
    choose q hq using hQ
    choose c hc hcQ using fun a w j => (hq a w j).exists_sum_partial ρ
    let R : ℕ := ∑ a, ∑ w, ∑ j, q a w j
    have hR : ∀ a w j, q a w j ≤ R := fun a w j =>
      (Finset.single_le_sum (f := fun j => q a w j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun w => ∑ j, q a w j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)).trans
            (Finset.single_le_sum (f := fun a => ∑ w, ∑ j, q a w j) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ a)))
    refine ⟨ρ, R, fun p z a => ∑ w, b a w (ρ.param z) * ∏ j, c a w j (p j) z, hx, fun p =>
      contDiffOn_pi.2 fun a => ContDiffOn.sum fun w _ => ContDiffOn.mul
        (contMDiff_iff_contDiff.1 ((hb a w).comp ρ.contMDiff_param)).contDiffOn
        (contDiffOn_prod fun j _ => hc a w j (p j)), fun e he z hz => funext fun a => ?_⟩
    have h1 := congrFun (hU _ (hρU (ρ.param_mem z hz)) _ (isSmoothKernel_prod he)) a
    rw [← hBβ e he, h1]
    refine (hsum a e he (ρ.param z)).trans ?_
    simp only [fun w j => hcQ a w j R (hR a w j) (e j) (he j) z hz]
    simp only [Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => by ring
  · intro h
    have hloc : ∀ x₀ : M, ∃ (B : MultiOp E (k + 1)) (O : Set M), HasFiniteOrder B ∧ IsOpen O ∧
        x₀ ∈ O ∧ ∀ x ∈ O, ∀ e : Fin (k + 1) → M → Fin E.size → ℝ,
          (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
            B (fun y α => ∏ j, e j (y j) (α j)) x = β e x := fun x₀ => by
      obtain ⟨ρ, r, c, hx, hc, hβ⟩ := h x₀
      choose v hv hvc using fun p => ρ.exists_contMDiff_eq hx (hc p)
      choose A hA hAe using fun (p : (Fin n → ℕ) × Fin E.size) => ρ.exists_partial hx p.1 p.2
      choose D hD hDe using fun p : Fin (k + 1) → (Fin n → ℕ) × Fin E.size =>
        exists_prod_operator (E := E) fun j => hA (p j)
      let S := Fintype.piFinset fun _ : Fin (k + 1) =>
        multiIndices (Fin n) r ×ˢ (Finset.univ : Finset (Fin E.size))
      have hev : ∀ᶠ x in 𝓝 x₀, x ∈ ρ.source ∧ ∀ p ∈ S, v p x = c p (ρ.coord x) ∧
          ∀ j u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (p j) u x =
            multiPartial (p j).1 (fun z => u (ρ.param z) (p j).2) (ρ.coord x) :=
        (ρ.isOpen_source.eventually_mem hx).and ((Filter.eventually_all_finset S).2 fun p _ =>
          (hvc p).and (Filter.eventually_all.2 fun j => hAe (p j)))
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hev
      refine ⟨_, O, HasFiniteOrder.sum S fun p _ => hasFiniteOrder_smul (hD p) (hv p), hOo, hxO,
        fun x hxO e he => ?_⟩
      obtain ⟨hxs, hS⟩ := hO x hxO
      have h2 := hβ e he _ (ρ.coord_mem x hxs)
      rw [ρ.param_coord x hxs] at h2
      rw [h2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hDe p e he, (hS p hp).1]
      exact congrArg (· • _) (Finset.prod_congr rfl fun j _ => (hS p hp).2 j _ (he j))
    choose B O hB hOo hxO hBO using hloc
    obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ O hOo
      fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
    refine ⟨fun s x => ∑ᶠ i, χ i x • B i s x,
      isPolyDifferentialOperator_iff_exists_hasFiniteOrder.2 fun x => ?_,
      fun e he => funext fun x => ?_⟩
    · obtain ⟨t, ht, hfin⟩ := χ.locallyFinite x
      refine ⟨_, HasFiniteOrder.sum hfin.toFinset fun i _ => (hB i).fun_smul (χ i).contMDiff, ?_⟩
      filter_upwards [ht] with z hz s _
      rw [Finset.sum_apply]
      exact finsum_eq_sum_of_support_subset _ fun i hi =>
        hfin.mem_toFinset.2 ⟨z, fun h => hi ((congrArg (· • B i s z) h).trans (zero_smul _ _)), hz⟩
    · have h1 : ∀ i, χ i x • B i (fun y α => ∏ j, e j (y j) (α j)) x = χ i x • β e x := fun i => by
        by_cases hx : χ i x = 0
        · rw [hx, zero_smul, zero_smul]
        · rw [hBO i x (hχ i (subset_tsupport _ hx)) e he]
      refine (finsum_congr h1).trans ?_
      rw [← finsum_smul, χ.sum_eq_one (mem_univ x), one_smul]

end BVTheory

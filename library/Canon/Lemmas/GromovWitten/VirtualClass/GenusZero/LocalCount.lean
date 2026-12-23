/-
The integral of a cocycle that is near its support the pull-back of the class of the origin.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.OriginCochain
import Canon.Lemmas.OpenCochains.Thom.PositiveSimplex
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.FinitePoints
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.SmallSimplex
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Sheet

/-!
# Counting the points over a regular value

Let a cocycle of top degree on a compact orbifold be near its support the pull-back of the class of
the origin along a map to a complex vector space.  Its integral is the number of the points over
each regular value near the origin, each divided by the order of its group.

Route: the class of the origin is moved to the value, excision extends its pull-back to the orbifold
with support at the points over the value, and there it has the value one.

## Main results

* `GromovWitten.eventually_integral_eq_finsum`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology StableMappingClass.Moduli
open OpenCochains
open ModuliIntersectionData (IsPositiveSimplexAtZero)

noncomputable section

namespace GromovWitten

/-- **The value at a regular point.**  An injective holomorphic map carries small positive simplices
round the centre of a chart to simplices on which the class of its value there is one. -/
theorem exists_simplex_originCochain_eq_one {m : ℕ} {X : Type} [TopologicalSpace X]
    (c : OrbifoldChart (m + 1) X) {O : Set (Fin (m + 1) → ℂ)} (hO : O ∈ 𝓝 0)
    {ψ : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂ} (hψ : DifferentiableOn ℂ ψ O) (hinj : InjOn ψ O)
    {W : Set c.source} (hW : IsOpen W) (hcW : c.centre ∈ W) :
    ∃ σ : C(stdSimplex ℝ (Fin (2 * (m + 1) + 1)), c.source), (∀ t, σ t ∈ W) ∧
      (∀ t, (σ t : Fin (m + 1) → ℂ) ∈ O) ∧ (∀ t, (∃ i, t i = 0) → (σ t : Fin (m + 1) → ℂ) ≠ 0) ∧
      c.orientation (Finsupp.single (SingularSimplex.ofMap σ) 1) c.centre ∧
      ∀ s : C(stdSimplex ℝ (Fin (2 * (m + 1) + 1)), Fin (m + 1) → ℂ),
        (∀ t, s t = ψ (σ t) - ψ 0) → originCochain (m + 1) (SingularSimplex.ofMap s) = 1 := by
  obtain ⟨O', hO'O, hO', h0⟩ := mem_nhds_iff.1 hO
  obtain ⟨W, hW, rfl⟩ := hW
  let A : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) := (LinearEquiv.ofBijective
    (fderiv ℂ ψ 0).toLinearMap (bijective_fderiv_of_injOn rfl hO' (hψ.mono hO'O) (hinj.mono hO'O)
      h0)).toContinuousLinearEquiv
  have hA : (fun v => ψ v - ψ 0 - A v) =o[𝓝 0] fun v => A v := by
    have h := (hψ.differentiableAt hO).hasFDerivAt.isLittleO
    simp only [sub_zero] at h
    exact h.trans_isBigO (A.isBigO_comp_rev _ _)
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero (m + 1)
  -- the size of the simplex
  have hS : c.source ∩ W ∩ O ∩ {v | ‖ψ v - ψ 0 - A v‖ ≤ 1 / 2 * ‖A v‖} ∩
      A ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : Fin (m + 1) → ℂ) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (c.isOpen_source.mem_nhds c.zero_mem) (hW.mem_nhds hcW)) hO) (hA.def (by norm_num)))
      (A.continuous.continuousAt.preimage_mem_nhds (by
        rw [map_zero]
        exact Metric.ball_mem_nhds _ one_pos))
  have hev : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z ∈ Metric.closedBall (0 : Fin (m + 1) → ℂ) 1,
      ρ • z ∈ c.source ∩ W ∩ O ∩ {v | ‖ψ v - ψ 0 - A v‖ ≤ 1 / 2 * ‖A v‖} ∩
        A ⁻¹' Metric.ball 0 1 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ => ?_
    have h1 : Continuous fun ρz : ℝ × (Fin (m + 1) → ℂ) => ρz.1 • ρz.2 := by fun_prop
    refine (h1.tendsto (0, z)).eventually ?_
    rwa [zero_smul]
  obtain ⟨ρ, hρ, hρ0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ0
  have hc : (c.centre : Fin (m + 1) → ℂ) = 0 := rfl
  obtain ⟨σ, hσ, hor⟩ := c.exists_smallSimplex c.centre hρ0 hp fun z hz => by
    rw [hc, zero_add]
    exact (hρ z (Metric.ball_subset_closedBall hz)).1.1.1.1
  simp only [hc, zero_add] at hσ
  have hσS : ∀ t, (σ t : Fin (m + 1) → ℂ) ∈ c.source ∩ W ∩ O ∩
      {v | ‖ψ v - ψ 0 - A v‖ ≤ 1 / 2 * ‖A v‖} ∩ A ⁻¹' Metric.ball 0 1 := fun t => by
    rw [hσ]
    exact hρ _ (Metric.ball_subset_closedBall ((convex_ball (0 : Fin (m + 1) → ℂ) 1).sum_mem
      (fun i _ => t.2.1 i) t.2.2 fun i _ => hp.1 i))
  have hσ0 : ∀ t, (∃ i, t i = 0) → (σ t : Fin (m + 1) → ℂ) ≠ 0 := fun t ht h => by
    rw [hσ] at h
    exact affine_ne_zero hp ht ((smul_eq_zero.1 h).resolve_left hρ0.ne')
  refine ⟨σ, fun t => (hσS t).1.1.1.2, fun t => (hσS t).1.1.2, hσ0, hor, fun s hs => ?_⟩
  -- deform the map into its derivative
  let G : C(stdSimplex ℝ (Fin (2 * (m + 1) + 1)) × unitInterval, Fin (m + 1) → ℂ) :=
    ⟨fun q => A (σ q.1) + (1 - (q.2 : ℝ)) • (s q.1 - A (σ q.1)), by fun_prop⟩
  have hG : ∀ t, (∃ i, t i = 0) → ∀ u, G (t, u) ∈ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) :=
      fun t ht u h => by
    have h1 : A (σ t) = -((1 - (u : ℝ)) • (s t - A (σ t))) := eq_neg_of_add_eq_zero_left h
    have h2 : ‖A (σ t)‖ ≤ 1 / 2 * ‖A (σ t)‖ := by
      have h3 : ‖s t - A (σ t)‖ ≤ 1 / 2 * ‖A (σ t)‖ := by
        rw [hs]
        exact (hσS t).1.2
      calc ‖A (σ t)‖ = (1 - (u : ℝ)) * ‖s t - A (σ t)‖ := by
            conv_lhs => rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 u.2.2)]
        _ ≤ ‖s t - A (σ t)‖ := mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ u.2.1)
        _ ≤ _ := h3
    have h4 : A (σ t) = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (A (σ t))])
    exact hσ0 t ht ((A.map_eq_zero_iff).1 h4)
  have h := (Manifold.homologousRel_single_ofMap_of_homotopy _ G hG (σ₀ := s)
    (σ₁ := ⟨fun t => A (σ t), by fun_prop⟩) (fun t => by simp [G])
      fun t => by simp [G]).linearCombination_eq (R := ℂ)
    (mem_relativeCochains_iff_isVanishingOn.1 (originCochain_mem (m + 1)).1)
    (originCochain_mem (m + 1)).2
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h
  refine h.trans ?_
  let S : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (ρ : ℂ) (Complex.ofReal_ne_zero.2 hρ0.ne'))).trans A
  have hSe : ∀ z, S z = A (ρ • z) := fun z => congrArg A (Complex.coe_smul ρ z)
  refine apply_eq_one_of_originClass ⟨_, originCochain_mem (m + 1)⟩ (Quotient.out_eq _)
    (isPositiveSimplexAtZero_comp hp S fun j => ?_) fun t => ?_
  · rw [hSe]
    exact (hρ _ (Metric.ball_subset_closedBall (hp.1 j))).2
  · rw [SingularSimplex.toMap_ofMap]
    change A (σ t) = _
    rw [hσ, ← hSe, affine_eq_sum_complex, affine_eq_sum_complex, map_sum]
    simp only [map_smul]

/-- **Excision** for a closed set in the interior of a subspace. -/
theorem bijective_map_subtypeVal {X : Type} [TopologicalSpace X] {N K : Set X} (hK : IsClosed K)
    (hKN : K ⊆ interior N) (n : ℕ) : Function.Bijective (relativeCohomology.map ℂ ℂ n
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) (mapsTo_preimage _ Kᶜ)) :=
  relativeCohomology.bijective_map_excision ℂ ℂ _ .subtypeVal _ (by
    rw [show range (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) = N from Subtype.range_val,
      hK.isOpen_compl.interior_eq]
    exact eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun h => hKN h) id) n _

/-- **Counting the points over a regular value.**  The cocycle `y` vanishes off the zeros `F` of `φ`
and is near them the pull-back of the class of the origin.  A value is regular when at the points
over it `φ` is injective and holomorphic in the charts. -/
theorem eventually_integral_eq_finsum {d : ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {weight : X → ℕ} {chart : X → OrbifoldChart d X}
    (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) {N F : Set X} (hN : IsClosed N)
    (hFN : F ⊆ interior N) (φ : C(N, Fin d → ℂ)) (hφ : ∀ x, φ x = 0 ↔ x.1 ∈ F)
    {y : singularCocyclesB ℂ X ℂ (2 * d)} (hy : IsVanishingOn y.1 Fᶜ)
    (hyφ : singularCochainMap ℂ ℂ (2 * d) (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) y.1 -
      singularCochainMap ℂ ℂ (2 * d) φ (originCochain d) ∈
        relativeCoboundaries ℂ N ℂ (φ ⁻¹' {0}ᶜ) (2 * d)) :
    ∀ᶠ q in 𝓝 (0 : Fin d → ℂ), (∀ x : N, φ x = q → ∃ O ∈ 𝓝 (0 : Fin d → ℂ),
      ∃ ψ : (Fin d → ℂ) → Fin d → ℂ, DifferentiableOn ℂ ψ O ∧ InjOn ψ O ∧
        ∀ v ∈ O, ∃ hv : (chart x).toFun v ∈ N, φ ⟨_, hv⟩ = ψ v) →
      h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk y)) =
        ∑ᶠ x ∈ φ ⁻¹' {q}, (weight x : ℂ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
  have := isCompact_iff_compactSpace.1 hN.isCompact
  let i : C(N, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Function.Injective i := Subtype.val_injective
  -- a ball of values of points in the interior
  obtain ⟨r, hr, hrN⟩ : ∃ r > 0, ∀ x : N, ‖φ x‖ ≤ r → x.1 ∈ interior N := by
    have hS : IsClosed (φ '' {x | x.1 ∉ interior N}) :=
      ((isOpen_interior.isClosed_compl.preimage i.continuous).isCompact.image φ.continuous).isClosed
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS.isOpen_compl.mem_nhds
      (show (0 : Fin (m + 1) → ℂ) ∉ _ from fun ⟨x, hx, h0⟩ => hx (hFN ((hφ x).1 h0))))
    exact ⟨r, hr, fun x hx => by_contra fun hn => h (mem_closedBall_zero_iff.2 hx) ⟨x, hn, rfl⟩⟩
  filter_upwards [Metric.closedBall_mem_nhds _ hr] with q hq hreg
  rw [mem_closedBall_zero_iff] at hq
  -- the points over the value
  have h0 : ∀ x : N, (chart x).toFun 0 = x := fun x => h.apply_zero x
  have hfin : (φ ⁻¹' {q}).Finite := by
    obtain ⟨t, ht, hqt⟩ := (isClosed_singleton.preimage φ.continuous).isCompact.elim_nhds_subcover
      (fun x => {y | φ y = q → y = x}) fun x hx => by
        obtain ⟨O, hO, ψ, -, hψ, hv⟩ := hreg x hx
        have hU := (chart x).isOpen_image (interior O ∩ (chart x).source) inter_subset_right
          (isOpen_interior.inter (chart x).isOpen_source)
        filter_upwards [(hU.preimage i.continuous).mem_nhds
          ⟨0, ⟨mem_interior_iff_mem_nhds.2 hO, (chart x).zero_mem⟩, h0 x⟩]
        rintro y ⟨v, hvO, hvy⟩ hy
        have hvO := interior_subset hvO.1
        obtain ⟨hN0, h1⟩ := hv 0 (mem_of_mem_nhds hO)
        obtain ⟨hNv, h2⟩ := hv v hvO
        have h3 : v = 0 := hψ hvO (mem_of_mem_nhds hO) (by
          rw [← h1, ← h2, show (⟨_, hNv⟩ : N) = y from Subtype.ext hvy, hy,
            show (⟨_, hN0⟩ : N) = x from Subtype.ext (h0 x)]
          exact hx.symm)
        exact Subtype.ext (hvy.symm.trans (h3 ▸ h0 x))
    exact t.finite_toSet.subset fun y hy => by
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hqt hy)
      exact hyx hy ▸ hxt
  let Z : Finset X := hfin.toFinset.map (.subtype _)
  have hZ : (Z : Set X) = i '' (φ ⁻¹' {q}) := by
    rw [Finset.coe_map, hfin.coe_toFinset]
    rfl
  let K : Set X := i '' {x | ‖φ x‖ ≤ r}
  have hK : IsClosed K := ((isClosed_le φ.continuous.norm continuous_const).isCompact.image
    i.continuous).isClosed
  have hKN : K ⊆ interior N := by
    rintro _ ⟨x, hx, rfl⟩
    exact hrN x hx
  have hZK : (Z : Set X) ⊆ K := by
    rw [hZ]
    exact image_mono fun x hx => (congrArg norm (mem_singleton_iff.1 hx)).trans_le hq
  have hFK : F ⊆ K := fun x hx => ⟨⟨x, interior_subset (hFN hx)⟩, by
    rw [mem_ofPred_eq, (hφ _).2 hx, norm_zero]
    exact hr.le, rfl⟩
  -- the class of the value, pulled back and extended to the orbifold
  let φq : C(N, Fin (m + 1) → ℂ) := φ - .const _ q
  let o : relativeCohomology ℂ (Fin (m + 1) → ℂ) ℂ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1)) :=
    Submodule.Quotient.mk ⟨_, originCochain_mem (m + 1)⟩
  have hZq : MapsTo φq (i ⁻¹' (Z : Set X)ᶜ) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun x hx hx0 =>
    hx (hZ ▸ mem_image_of_mem i (sub_eq_zero.1 hx0))
  have hKq : MapsTo φq (i ⁻¹' Kᶜ) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun x hx =>
    hZq fun hx' => hx (hZK hx')
  have hKφ : MapsTo φ (i ⁻¹' Kᶜ) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun x hx hx0 =>
    hx (hFK ((hφ x).1 hx0))
  obtain ⟨u, hu⟩ := (bijective_map_subtypeVal (N := N) Z.finite_toSet.isClosed (hZK.trans hKN)
    (2 * (m + 1))).2 (relativeCohomology.map ℂ ℂ _ φq hZq o)
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  -- the two classes agree
  have hχK : χ.1 ∈ relativeCocycles ℂ X ℂ Kᶜ (2 * (m + 1)) :=
    ⟨relativeCochains_le_of_subset (compl_subset_compl.2 hZK) _ χ.2.1, χ.2.2⟩
  have hyK : y.1 ∈ relativeCocycles ℂ X ℂ Kᶜ (2 * (m + 1)) :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2 (hy.mono (compl_subset_compl.2 hFK)),
      mem_singularCocycles_iff.1 y.2⟩
  have hcls : (Submodule.Quotient.mk ⟨y.1, hyK⟩ : relativeCohomology ℂ X ℂ Kᶜ (2 * (m + 1))) =
      Submodule.Quotient.mk ⟨χ.1, hχK⟩ := by
    refine (bijective_map_subtypeVal (N := N) hK hKN (2 * (m + 1))).1 ?_
    have e1 : relativeCohomology.map ℂ ℂ (2 * (m + 1)) i (mapsTo_preimage i Kᶜ)
        (Submodule.Quotient.mk ⟨y.1, hyK⟩) = relativeCohomology.map ℂ ℂ _ φ hKφ o :=
      (relativeCohomology.mk_eq_mk_iff
        (relativeCocycleMap ℂ ℂ (2 * (m + 1)) i (mapsTo_preimage i Kᶜ) ⟨y.1, hyK⟩)
        (relativeCocycleMap ℂ ℂ _ φ hKφ ⟨_, originCochain_mem (m + 1)⟩)).2
        (Submodule.map_mono (relativeCochains_le_of_subset hKφ _) hyφ)
    have e2 : relativeCohomology.map ℂ ℂ (2 * (m + 1)) i (mapsTo_preimage i Kᶜ)
        (Submodule.Quotient.mk ⟨χ.1, hχK⟩) = relativeCohomology.map ℂ ℂ _ φq hKq o :=
      (relativeCohomology.mk_eq_mk_iff
        (relativeCocycleMap ℂ ℂ (2 * (m + 1)) i (mapsTo_preimage i Kᶜ) ⟨χ.1, hχK⟩)
        (relativeCocycleMap ℂ ℂ _ φq hKq ⟨_, originCochain_mem (m + 1)⟩)).2
        (Submodule.map_mono (relativeCochains_le_of_subset
          (preimage_mono (compl_subset_compl.2 hZK)) _) ((relativeCohomology.mk_eq_mk_iff
            (relativeCocycleMap ℂ ℂ (2 * (m + 1)) i (mapsTo_preimage i (Z : Set X)ᶜ) χ)
            (relativeCocycleMap ℂ ℂ _ φq hZq ⟨_, originCochain_mem (m + 1)⟩)).1 hu))
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℂ ℂ _ hKφ hKq
      ⟨fun p => φ p.2 - (p.1 : ℝ) • q, by fun_prop⟩ (fun x => by simp) (fun x => by simp [φq])
        fun t x hx hx0 => hx ⟨x, ?_, rfl⟩) o
    rw [mem_ofPred_eq, sub_eq_zero.1 hx0, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg q) t.2.2).trans hq
  have hyχ : (Submodule.Quotient.mk y : singularCohomologyB ℂ X ℂ (2 * (m + 1))) =
      Submodule.Quotient.mk ⟨χ.1, mem_singularCocycles_iff.2 χ.2.2⟩ :=
    singularCohomologyB.mk_eq_mk_iff.2
      (LinearMap.map_le_range ((relativeCohomology.mk_eq_mk_iff _ _).1 hcls))
  -- the values at the points
  have hval : ∀ x : N, φ x = q → ∀ W : Set (chart x).source, IsOpen W → (chart x).centre ∈ W →
      ∃ g ∈ singularChainsIn (chart x).source W (2 * (m + 1)),
        (chart x).orientation g (chart x).centre ∧ Finsupp.linearCombination ℤ χ.1
          (singularChainPush (2 * (m + 1)) (chart x).map g) = 1 := by
    intro x hxq W hW hcW
    obtain ⟨O, hO, ψ, hψ, hinj, hv⟩ := hreg x hxq
    obtain ⟨σ, hσW, hσO, hσ0, hor, hσ⟩ :=
      exists_simplex_originCochain_eq_one (chart x) hO hψ hinj hW hcW
    have hψ0 : ψ 0 = q := by
      obtain ⟨hN0, h1⟩ := hv 0 (mem_of_mem_nhds hO)
      rw [← h1, show (⟨_, hN0⟩ : N) = x from Subtype.ext (h0 x), hxq]
    let σN : C(stdSimplex ℝ (Fin (2 * (m + 1) + 1)), N) :=
      ⟨fun t => ⟨(chart x).map (σ t), (hv _ (hσO t)).1⟩, by fun_prop⟩
    have hσN : ∀ t, φ (σN t) = ψ (σ t) := fun t => (hv _ (hσO t)).2
    have hb : singularChainBoundary N (2 * (m + 1)) (Finsupp.single (SingularSimplex.ofMap σN) 1) ∈
        singularChainsIn N (i ⁻¹' (Z : Set X)ᶜ) (2 * (m + 1) - 1) := by
      refine StableMappingClass.Recon.boundary_single_mem_of_faces _ fun t ht htZ => hσ0 t ht ?_
      rw [SingularSimplex.toMap_ofMap, hZ] at htZ
      refine hinj (hσO t) (mem_of_mem_nhds hO) ?_
      rw [← hσN, hψ0]
      exact hi.mem_set_image.1 htZ
    have e : Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (2 * (m + 1)) i χ.1)
        (Finsupp.single (SingularSimplex.ofMap σN) 1) = Finsupp.linearCombination ℤ
          (singularCochainMap ℂ ℂ (2 * (m + 1)) φq (originCochain (m + 1)))
            (Finsupp.single (SingularSimplex.ofMap σN) 1) :=
      congrArg (relativeCohomology.evalChain ℂ ℂ _ hb) hu
    rw [linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq,
      singularChainPush_single, singularChainPush_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul] at e
    refine ⟨_, single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _, hor, ?_⟩
    · rw [SingularSimplex.toMap_ofMap]
      exact hσW t
    · rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul]
      exact e.trans (hσ (φq.comp σN) fun t => by
        rw [hψ0, ← hσN]
        rfl)
  rw [hyχ, h.integral_eq_sum_of_finset hd (Z := Z) (a := fun _ => 1)
    (mem_relativeCochains_iff_isVanishingOn.1 χ.2.1) fun x hxZ => ?_,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_map]
  · simp
  · obtain ⟨x, hxq, rfl⟩ := Finset.mem_map.1 hxZ
    exact hval x (hfin.mem_toFinset.1 hxq)

end GromovWitten

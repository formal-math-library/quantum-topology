/-
The derivatives of the sections of moving vacua and the twists by characters.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Twist
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SectionVelocity
import Canon.Lemmas.FurtherProofs.LaszloHitchin.TwistOperator
import Canon.Lemmas.FurtherProofs.LaszloRoute.Coefficients
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniqueness
import Canon.Lemmas.FurtherProofs.LaszloVacuum.HasVacua

/-!
# Velocities and twists

The operators of a twist carry the vacua to those of the twisted sections, up to a number, since
both have the same zeros.  So the derivatives of twisted sections are the twisted derivatives, up to
a multiple of the section by a number that is the same for all sections.  The number is zero, since
a power of the twist is trivial.

## Main results

* `LaszloHitchin.IsVelocityAt.hasDerivAt_line`: the sections of vacua that move along a line.
* `LaszloHitchin.exists_isSectionOf_comp`: the sections of twisted vacua.
* `LaszloHitchin.IsVelocityAt.comp_twist`: the derivatives commute with the twists.
-/

noncomputable section

open FarTopology.ConformalBlocks Filter FurtherTheory.Faithful FlatConnection LaszloRoute Module
open QuantumRep.SUn Set
open scoped ContDiff Manifold MatrixGroups Topology

namespace LaszloHitchin

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}

/-- **The vacua composed with the operator of a twist** are those of the twisted sections, up to a
number. -/
theorem exists_isSectionOf_comp {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {κ : Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparison Q hN h hh κ) {χ : Fin g × Fin 2 → ZMod N}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {Θ : Module.End ℂ (vacuumModule hN k)}
    (hΘ : ∀ φ ∈ vacuaFibre hN k (mirrorMarking h), φ ∘ₗ Θ ∈ vacuaFibre hN k (mirrorMarking h))
    (hΘb : ∀ (ρ ρ' : Rep g N) w w', Glues h ρ w → Glues h ρ' w' →
      QuantumModuli.IsTwist χ ρ.toModuli ρ'.toModuli → ∃ b : ℂ, b ≠ 0 ∧
        ∀ φ ∈ vacuaFibre hN k (mirrorMarking h),
          φ (Θ (loopOrbitVector hN k w)) = b * φ (loopOrbitVector hN k w')) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ φ ∈ vacuaFibre hN k (mirrorMarking h), ∀ f, IsSectionOf hN k h κ φ f →
      IsSectionOf hN k h κ (φ ∘ₗ Θ) (a • (f ∘ Ψ.restrict)) := by
  have := (LaszloCone.hasConeCharts (d := 0) Q.two_le_genus Q.rank_pos).preconnectedSpace
    Q.two_le_genus Q.rank_pos
  have := LaszloVacuum.finiteDimensional_vacuaFibre Q.two_le_genus hN hh k
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  have hglue := exists_glues (N := N) Q.two_le_genus hh
  obtain ⟨e, he⟩ := hκ.exists_linearEquiv k
  have := e.symm.finiteDimensional
  let A : Module.End ℂ (Q.verlindeFibre k h hh) :=
    { toFun := fun s => ⟨s.1 ∘ Ψ.restrict, comp_twist_mem_verlindeFibre Ψ s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B : Module.End ℂ (Q.verlindeFibre k h hh) :=
    e.symm.toLinearMap ∘ₗ (Θ.dualMap.restrict hΘ) ∘ₗ e.toLinearMap
  have hA : Function.Injective A := fun s s' hs => Subtype.ext
    (Ψ.restrict.surjective.injective_comp_right (congrArg Subtype.val hs))
  have hB (s) : IsSectionOf hN k h κ ((e s).1 ∘ₗ Θ) (B s).1 := by
    have h1 := he (B s)
    rwa [show e (B s) = Θ.dualMap.restrict hΘ (e s) from e.apply_symm_apply _] at h1
  -- both sections have the same zeros
  have key (s) (p) : (B s).1 p = 0 ↔ (A s).1 p = 0 := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Rep g N, ρ.toModuli = Q.proj p.1 := Quotient.exists_rep (Q.proj p.1)
    obtain ⟨ρ', hρ'⟩ : ∃ ρ : Rep g N, ρ.toModuli = Q.proj (Ψ.restrict p).1 :=
      Quotient.exists_rep (Q.proj (Ψ.restrict p).1)
    obtain ⟨w, hw⟩ := hglue ρ
    obtain ⟨w', hw'⟩ := hglue ρ'
    obtain ⟨b, hb, h1⟩ := hΘb ρ ρ' w w' hw hw' (by
      rw [hρ, hρ', Ψ.restrict_apply]
      exact Ψ.rel_proj p.1)
    change _ ↔ s.1 (Ψ.restrict p) = 0
    rw [hB s ρ w p hw hρ.symm, he s ρ' w' _ hw' hρ'.symm, LinearMap.comp_apply,
      h1 _ (e s).2, mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right hb,
      or_iff_right (pow_ne_zero _ (hκ.ne_zero ρ w _ hw hρ.symm)),
      or_iff_right (pow_ne_zero _ (hκ.ne_zero ρ' w' _ hw' hρ'.symm))]
  obtain ⟨a, ha⟩ := exists_forall_eq_smul
    (B ∘ₗ (LinearEquiv.ofInjectiveEndo A hA).symm.toLinearMap) fun p t ht => (key _ p).2 <|
      (congrArg (fun s : Q.verlindeFibre k h hh => s.1 p)
        ((LinearEquiv.ofInjectiveEndo A hA).apply_symm_apply t)).trans ht
  have hBA (s) : B s = a • A s := by
    rw [← ha]
    exact congrArg B ((LinearEquiv.ofInjectiveEndo A hA).symm_apply_apply s).symm
  obtain ⟨a', ha', hBA'⟩ : ∃ a' : ℂ, a' ≠ 0 ∧ ∀ s, B s = a' • A s := by
    by_cases h0 : a = 0
    · have h1 (s) : A s = 0 := Subtype.ext (funext fun p => (key s p).1 (by simp [hBA, h0]))
      exact ⟨1, one_ne_zero, fun s => by rw [hBA, h1, smul_zero, smul_zero]⟩
    · exact ⟨a, h0, hBA⟩
  refine ⟨a', ha', fun φ hφ f hf => ?_⟩
  obtain ⟨s, hs⟩ := e.surjective ⟨φ, hφ⟩
  have h1 := hB s
  have h2 := he s
  rw [hs] at h1 h2
  rw [hf.unique h2 hh, show a' • (s.1 ∘ Ψ.restrict) = (B s).1 from (hBA' s ▸ rfl)]
  exact h1

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T}
  {κ : T → Q.Total → List (RootFactor N) → ℂ} {y e : T} {v : ℂ → ℂ} {ℓ : LaurentSeries ℂ}
  {s s' s'' : IrrTotal Q → ℂ}

/-- The velocity of a multiple. -/
theorem IsVelocityAt.smul (hss : IsVelocityAt hN h κ e y ℓ k s s') {c : ℂ} (hc : c ≠ 0) :
    IsVelocityAt hN h κ e y ℓ k (c • s) (c • s') := fun U φ F a hU hy hφ hφs hF hd p => by
  have h1 := hss U (fun z => c⁻¹ • φ z) (fun z => c⁻¹ • F z) a hU hy
    (fun z hz => ⟨Submodule.smul_mem _ _ (hφ z hz).1, (hφ z hz).2.smul _⟩)
    (fun u => contDiffOn_const.mul (hφs u)) (by rw [hF, inv_smul_smul₀ hc]) (fun u => ?_) p
  · have h2 := HasDerivAt.const_mul c h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc] at h2 ⊢
    exact h2.congr_deriv (by ring)
  · have h2 := HasDerivAt.const_mul c⁻¹ (hd u)
    exact h2.congr_deriv (by simp only [LinearMap.smul_apply, smul_eq_mul]; ring)

/-- The velocity of the section zero. -/
theorem IsVelocityAt.eq_zero (hss : IsVelocityAt hN h κ e y ℓ k (0 : IrrTotal Q → ℂ) s') :
    s' = 0 := funext fun p => by
  have h0 : HasLineDerivAt ℝ (fun _ : T => (0 : ℂ)) 0 y e := hasDerivAt_const _ _
  have h1 := hss univ 0 0 0 isOpen_univ (mem_univ y) (fun z _ => ⟨zero_mem _, fun ρ w p _ _ => by
    simp⟩) (fun u => contDiffOn_const) rfl (fun u => by simpa using h0) p
  simpa using h1.unique h0

variable [FiniteDimensional ℝ T]
  (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
  (hκ : IsComparisonFamily Q hN h hh W κ) (hy : y ∈ W)
  (hv : IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 v)
  (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s))

include hs hκ hy hv hℓ

/-- Every section belongs to a family of vacua that the vector field moves, up to one number for all
sections. -/
theorem exists_vacua_of_section (k : ℕ+) :
    ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k (h y) (hh y), ∃ (U : Set T)
      (φ : T → Dual ℂ (vacuumModule hN k)) (F : T → IrrTotal Q → ℂ), IsOpen U ∧ y ∈ U ∧
        (∀ z ∈ U, φ z ∈ vacuaFibre hN k (mirrorMarking (h z)) ∧
          IsSectionOf hN k (h z) (κ z) (φ z) (F z)) ∧
        (∀ z ∈ U, F z ∈ Q.verlindeFibre k (h z) (hh z)) ∧
        (∀ u, ContDiffOn ℝ ∞ (fun z => φ z u) U) ∧ F y = s ∧
        ∀ u, HasLineDerivAt ℝ (fun z => φ z u)
          (φ y (vectorFieldOperator hN k ℓ u) + a * φ y u) y e := by
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  obtain ⟨U, d, F, hyU, hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (c := h) (t₀ := y)
    (.of_forall hh) (.of_forall fun t x i j => (hs x i j).contDiffAt)
  obtain ⟨S, hS⟩ := hκ.exists_frame hs hF
  obtain ⟨a, ha⟩ := hF.hasDerivAt (fun τ => y + τ • e) (by fun_prop) 0 (by simpa) v ℓ hv hℓ
  refine ⟨a, fun s hsk => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((hS y ⟨hy, hyU⟩).2.2 hsk)
  refine ⟨W ∩ U, fun z => ∑ i, c i • F i z, fun z => ∑ i, c i • S i z, hκ.isOpen.inter hF.isOpen,
    ⟨hy, hyU⟩, fun z hz => ⟨hF.span_eq z hz.2 ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
        .sum_smul (fun i => ((hS z hz).1 i).2.2) _⟩, fun z hz => Submodule.sum_mem _
          fun i _ => Submodule.smul_mem _ _ ((hS z hz).1 i).1, fun u => ?_, rfl, fun u => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul
      ((hF.contDiffOn i u).mono inter_subset_right)
  · have h2 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ha i u).const_mul (c i)
    simpa only [HasLineDerivAt, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm a, zero_smul, add_zero] using h2

/-- The velocity of a holomorphic section is unique. -/
theorem IsVelocityAt.unique (hss : IsVelocityAt hN h κ e y ℓ k s s')
    (hss' : IsVelocityAt hN h κ e y ℓ k s s'') (hsk : s ∈ Q.verlindeFibre k (h y) (hh y)) :
    s' = s'' := funext fun p => by
  obtain ⟨a, ha⟩ := exists_vacua_of_section hs hκ hy hv hℓ k
  obtain ⟨U, φ, F, hU, hyU, hφ, -, hφs, hF, hd⟩ := ha s hsk
  exact add_right_cancel ((hss U φ F a hU hyU hφ hφs hF hd p).unique
    (hss' U φ F a hU hyU hφ hφs hF hd p))

/-- The velocity of a section of the `k`-th power of the line bundle is one. -/
theorem IsVelocityAt.smul_mul (hss : IsVelocityAt hN h κ e y ℓ k s s')
    (hsk : s ∈ Q.verlindeFibre k (h y) (hh y)) {c : Circle} {p q : IrrTotal Q}
    (hpq : c • p.1 = q.1) : s' q * (c : ℂ) ^ (k : ℕ) = s' p := by
  obtain ⟨a, ha⟩ := exists_vacua_of_section hs hκ hy hv hℓ k
  obtain ⟨U, φ, F, hU, hyU, hφ, hFk, hφs, rfl, hd⟩ := ha s hsk
  have h1 : HasLineDerivAt ℝ (fun z => F z q * (c : ℂ) ^ (k : ℕ)) _ y e :=
    HasDerivAt.mul_const (hss U φ F a hU hyU hφ hφs rfl hd q) ((c : ℂ) ^ (k : ℕ))
  have h2 := hss U φ F a hU hyU hφ hφs rfl hd p
  have h3 := (h1.congr_of_eventuallyEq (f₁ := fun z => F z p) (by
    filter_upwards [hU.mem_nhds hyU] with z hz
    exact ((hFk z hz).1.2 c p q hpq).symm)).unique h2
  have h4 := hsk.1.2 c p q hpq
  linear_combination h3 - a * h4

/-- **The sections of vacua that move along a line.** -/
theorem IsVelocityAt.hasDerivAt_line (hss : IsVelocityAt hN h κ e y ℓ k s s')
    {Φ : ℝ → Dual ℂ (vacuumModule hN k)} {G : ℝ → IrrTotal Q → ℂ} {a : ℂ}
    (hΦ : ∀ᶠ τ in 𝓝 0, Φ τ ∈ vacuaFibre hN k (mirrorMarking (h (y + τ • e))) ∧
      IsSectionOf hN k (h (y + τ • e)) (κ (y + τ • e)) (Φ τ) (G τ)) (h0 : G 0 = s)
    (hd : ∀ u, HasDerivAt (fun τ => Φ τ u)
      (Φ 0 (vectorFieldOperator hN k ℓ u) + a * Φ 0 u) 0) (p : IrrTotal Q) :
    HasDerivAt (fun τ => G τ p) (s' p + a * s p) 0 := by
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  obtain ⟨U, d, F, hyU, hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (c := h) (t₀ := y)
    (.of_forall hh) (.of_forall fun t x i j => (hs x i j).contDiffAt)
  obtain ⟨S, hS⟩ := hκ.exists_frame hs hF
  let γ : ℝ → T := fun τ => y + τ • e
  have hγ : ContDiff ℝ ∞ γ := by fun_prop
  have hγ0 : γ 0 = y := by simp [γ]
  obtain ⟨a₀, ha₀⟩ := hF.hasDerivAt γ hγ 0 (hγ0 ▸ hyU) v ℓ hv hℓ
  obtain ⟨O, x, m, hO, hyO, hOU, hm, hc⟩ := exists_coefficients_dual hF.isOpen hyU hF.contDiffOn
    (hF.linearIndependent y hyU)
  have hOγ : ∀ᶠ τ in 𝓝 0, γ τ ∈ W ∩ O := hγ.continuous.continuousAt.eventually
    (hγ0 ▸ (hκ.isOpen.inter hO).mem_nhds ⟨hy, hyO⟩)
  let c : Fin d → ℝ → ℂ := fun i τ => ∑ j, m i j (γ τ) * Φ τ (x j)
  have hcd (i) : DifferentiableAt ℝ (c i) 0 := DifferentiableAt.fun_sum fun j _ => by
    have h1 : DifferentiableAt ℝ (m i j) (γ 0) :=
      ((hm i j).contDiffAt (hO.mem_nhds (hγ0 ▸ hyO))).differentiableAt (by simp)
    exact (h1.comp 0 (hγ.differentiable (by simp) 0)).mul (hd (x j)).differentiableAt
  have hSd (i) : DifferentiableAt ℝ (fun τ => S i (γ τ) p) 0 := by
    have h1 : DifferentiableAt ℝ (fun z => S i z p) (γ 0) :=
      hγ0 ▸ ((hS y ⟨hy, hyU⟩).1 i).2.1.differentiableAt p
    exact h1.comp 0 (hγ.differentiable (by simp) 0)
  have hΦc : ∀ᶠ τ in 𝓝 0, Φ τ = ∑ i, c i τ • F i (γ τ) := by
    filter_upwards [hΦ, hOγ] with τ hτ hτO
    exact hc _ hτO.2 _ (hF.span_eq _ (hOU hτO.2) ▸ hτ.1)
  have hGc : ∀ᶠ τ in 𝓝 0, G τ = ∑ i, c i τ • S i (γ τ) := by
    filter_upwards [hΦ, hΦc, hOγ] with τ hτ hτc hτO
    refine IsSectionOf.unique (hτc ▸ hτ.2) (IsSectionOf.sum_smul (fun i =>
      ((hS _ ⟨hτO.1, hOU hτO.2⟩).1 i).2.2) _) (hh _)
  have hΦ0 := hΦc.self_of_nhds
  have hG0 := hGc.self_of_nhds
  rw [hγ0] at hΦ0 hG0
  -- the coefficients are multiplied by a number
  have hcc := hasDerivAt_coordinates (t := 0) (F := fun i τ => F i (γ τ)) (x := fun τ i => c i τ)
    (hγ0.symm ▸ hF.linearIndependent y hyU) hΦc hcd ha₀ hd
  have h1 : HasDerivAt (fun τ => ∑ i, c i 0 * S i (γ τ) p) (s' p + a₀ * s p) 0 := by
    have h1 := hss (W ∩ U) (fun z => ∑ i, c i 0 • F i z) (fun z => ∑ i, c i 0 • S i z) a₀
      (hκ.isOpen.inter hF.isOpen) ⟨hy, hyU⟩ (fun z hz => ⟨hF.span_eq z hz.2 ▸ Submodule.sum_mem _
        fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
          IsSectionOf.sum_smul (fun i => ((hS z hz).1 i).2.2) _⟩) (fun u => ?_) (hG0.symm.trans h0)
            (fun u => ?_) p
    · simpa [HasLineDerivAt] using h1
    · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact ContDiffOn.sum fun i _ => contDiffOn_const.mul
        ((hF.contDiffOn i u).mono inter_subset_right)
    · have h2 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ha₀ i u).const_mul (c i 0)
      rw [hγ0] at h2
      simpa only [HasLineDerivAt, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm a₀] using h2
  have h2 := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hSd i).hasDerivAt.const_mul (c i 0)).unique h1
  have h3 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hcc i).mul (hSd i).hasDerivAt
  refine (h3.congr_of_eventuallyEq (hGc.mono fun τ hτ => by simp [hτ])).congr_deriv ?_
  rw [Finset.sum_add_distrib, h2, ← h0, hG0, hγ0]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- The velocities of the twisted sections are the twisted velocities, up to one number. -/
theorem exists_velocity_comp_eq (k : ℕ+) {χ : Fin g × Fin 2 → ZMod N}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    ∃ ν : ℂ, ∀ s ∈ Q.verlindeFibre k (h y) (hh y), ∀ s' t', IsVelocityAt hN h κ e y ℓ k s s' →
      IsVelocityAt hN h κ e y ℓ k (s ∘ Ψ.restrict) t' →
        ∀ p, t' p = s' (Ψ.restrict p) + ν * s (Ψ.restrict p) := by
  let γ : ℝ → T := fun τ => y + τ • e
  have hγ : ContDiff ℝ ∞ γ := by fun_prop
  have hγ0 : γ 0 = y := by simp [γ]
  obtain ⟨Θ, hΘ, hΘb, hΘd⟩ := exists_twistOperator Q.two_le_genus hN (c := fun τ => h (γ τ))
    ⟨fun τ => hh _, fun x i j => (hs x i j).comp hγ⟩ χ 0
  obtain ⟨b, hb⟩ := hΘd v ℓ hv hℓ
  obtain ⟨a₀, ha₀⟩ := exists_vacua_of_section hs hκ hy hv hℓ k
  have hWγ : ∀ᶠ τ in 𝓝 0, γ τ ∈ W := hγ.continuous.continuousAt.eventually
    (hγ0 ▸ hκ.isOpen.mem_nhds hy)
  have hex' : ∀ᶠ τ in 𝓝 0, ∃ r : ℂ, r ≠ 0 ∧
      ∀ φ ∈ vacuaFibre hN k (mirrorMarking (h (γ τ))), ∀ f,
        IsSectionOf hN k (h (γ τ)) (κ (γ τ)) φ f →
          IsSectionOf hN k (h (γ τ)) (κ (γ τ)) (φ ∘ₗ Θ k τ) (r • (f ∘ Ψ.restrict)) := by
    filter_upwards [hΘ, hΘb, hWγ] with τ h1 h2 h3
    exact exists_isSectionOf_comp (hκ.isComparison hs h3) Ψ (h1 k)
      fun ρ ρ' w w' hw hw' hρ => by
        obtain ⟨b, hb, h4⟩ := h2 ρ ρ' w w' hw hw' hρ
        exact ⟨b ^ (k : ℕ), pow_ne_zero _ hb, h4 k⟩
  obtain ⟨r, hr⟩ := Filter.skolem.1 hex'
  have hr0 := hr.self_of_nhds.1
  -- the derivatives of the sections and of the twisted sections
  have key (s) (hsk : s ∈ Q.verlindeFibre k (h y) (hh y)) : ∃ f : ℝ → IrrTotal Q → ℂ, f 0 = s ∧
      (∀ s', IsVelocityAt hN h κ e y ℓ k s s' → ∀ p,
        HasDerivAt (fun τ => f τ p) (s' p + a₀ * s p) 0) ∧
      ∀ t', IsVelocityAt hN h κ e y ℓ k (s ∘ Ψ.restrict) t' → ∀ p,
        HasDerivAt (fun τ => r τ * f τ (Ψ.restrict p))
          (r 0 * (t' p + (a₀ + k * b) * s (Ψ.restrict p))) 0 := by
    obtain ⟨U, φ, F, hU, hyU, hφ, -, hφs, hFy, hd⟩ := ha₀ s hsk
    have hUγ : ∀ᶠ τ in 𝓝 0, γ τ ∈ U := hγ.continuous.continuousAt.eventually
      (hγ0 ▸ hU.mem_nhds hyU)
    have hFγ : F (γ 0) = s := hγ0.symm ▸ hFy
    refine ⟨fun τ => F (γ τ), hFγ, fun s' hss p => hss U φ F a₀ hU hyU hφ hφs hFy hd p,
      fun t' ht p => ?_⟩
    have h1 := (ht.smul hr0).hasDerivAt_line hs hκ hy hv hℓ
      (Φ := fun τ => φ (γ τ) ∘ₗ Θ k τ) (G := fun τ => r τ • (F (γ τ) ∘ Ψ.restrict))
      (a := a₀ + k * b) ?_ (congrArg (fun f => r 0 • (f ∘ Ψ.restrict)) hFγ)
      (hb k (fun τ => φ (γ τ)) a₀ ?_ fun u => ?_) p
    · exact h1.congr_deriv (by simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; ring)
    · filter_upwards [hr, hΘ, hUγ] with τ h2 h3 h4
      exact ⟨h3 k _ (hφ _ h4).1, h2.2 _ (hφ _ h4).1 _ (hφ _ h4).2⟩
    · filter_upwards [hUγ] with τ h4 using (hφ _ h4).1
    · rw [hγ0]
      exact hd u
  by_cases h0 : ∃ s ∈ Q.verlindeFibre k (h y) (hh y), ∃ p, s (Ψ.restrict p) ≠ 0
  · obtain ⟨s₁, hs₁, p₁, hp₁⟩ := h0
    obtain ⟨s', hss, -⟩ := exists_isVelocityAt hs hκ hy hv hℓ hs₁
    obtain ⟨t', htt, -⟩ := exists_isVelocityAt hs hκ hy hv hℓ
      (comp_twist_mem_verlindeFibre Ψ hs₁)
    obtain ⟨f, rfl, h1, h2⟩ := key s₁ hs₁
    have h3 := h1 s' hss (Ψ.restrict p₁)
    have hrd : DifferentiableAt ℝ r 0 := by
      refine ((h2 t' htt p₁).fun_div h3 hp₁).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [h3.continuousAt.eventually_ne hp₁] with τ hτ
      exact (mul_div_cancel_right₀ _ hτ).symm
    refine ⟨deriv r 0 / r 0 - k * b, fun s hsk s' t' hss htt p => ?_⟩
    obtain ⟨f, rfl, h1, h2⟩ := key s hsk
    have h4 := (h2 t' htt p).unique (hrd.hasDerivAt.mul (h1 s' hss (Ψ.restrict p)))
    field_simp
    linear_combination h4
  · push Not at h0
    refine ⟨0, fun s hsk s' t' hss htt p => ?_⟩
    obtain rfl : s = 0 := funext fun p => by
      simpa using h0 s hsk (Ψ.restrict.symm p)
    rw [hss.eq_zero, htt.eq_zero]
    simp

/-- **The derivatives of the sections and the twists.** -/
theorem IsVelocityAt.comp_twist {χ : Fin g × Fin 2 → ZMod N}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) (hsk : s ∈ Q.verlindeFibre k (h y) (hh y))
    (hss : IsVelocityAt hN h κ e y ℓ k s s') :
    IsVelocityAt hN h κ e y ℓ k (s ∘ Ψ.restrict) (s' ∘ Ψ.restrict) := by
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  have hex {s} (hsk : s ∈ Q.verlindeFibre k (h y) (hh y)) :=
    exists_isVelocityAt hs hκ hy hv hℓ hsk
  obtain ⟨ν, hν⟩ := exists_velocity_comp_eq hs hκ hy hv hℓ k Ψ
  obtain ⟨t', htt, -⟩ := hex (comp_twist_mem_verlindeFibre Ψ hsk)
  suffices h0 : ∀ p, ν * s p = 0 by
    rwa [show s' ∘ Ψ.restrict = t' from funext fun p => by
      rw [hν s hsk s' t' hss htt, h0, add_zero, Function.comp_apply]]
  intro p
  by_cases hp : s p = 0
  · rw [hp, mul_zero]
  -- the iterates
  have hmem (t) (ht : t ∈ Q.verlindeFibre k (h y) (hh y)) (j : ℕ) :
      t ∘ Ψ.restrict^[j] ∈ Q.verlindeFibre k (h y) (hh y) := by
    induction j with
    | zero => exact ht
    | succ j ih => exact comp_twist_mem_verlindeFibre Ψ ih
  have hit (j : ℕ) : IsVelocityAt hN h κ e y ℓ k (s ∘ Ψ.restrict^[j])
      fun p => s' (Ψ.restrict^[j] p) + j * ν * s (Ψ.restrict^[j] p) := by
    induction j with
    | zero => simpa using hss
    | succ j ih =>
      obtain ⟨t', htt, -⟩ := hex (hmem s hsk (j + 1))
      convert! htt using 1
      funext p
      rw [hν _ (hmem s hsk j) _ t' ih htt, Function.comp_apply, Function.iterate_succ_apply]
      push_cast
      ring
  have hproj (j : ℕ) (p) : Q.projIrr (Ψ.restrict^[j] p) = twistModuli (j • χ) (Q.projIrr p) := by
    induction j generalizing p with
    | zero => rw [zero_smul, twistModuli_zero, Function.iterate_zero, id]
    | succ j ih => rw [Function.iterate_succ_apply, ih, projIrr_twist, twistModuli_add, succ_nsmul]
  have hrot (p) : ∃ c : Circle, c • p.1 = (Ψ.restrict^[N] p).1 := by
    refine (Q.proj_eq_iff _ _).1 (congrArg Subtype.val (?_ : Q.projIrr p = Q.projIrr _))
    rw [hproj, show N • χ = 0 from funext fun x => by simp, twistModuli_zero]
  -- the last iterate is a multiple
  have := (LaszloCone.hasConeCharts (d := 0) Q.two_le_genus Q.rank_pos).preconnectedSpace
    Q.two_le_genus Q.rank_pos
  have := LaszloVacuum.finiteDimensional_vacuaFibre Q.two_le_genus hN (hh y) k
  obtain ⟨E, -⟩ := (hκ.isComparison hs hy).exists_linearEquiv k
  have := E.symm.finiteDimensional
  obtain ⟨μ, hμ⟩ := exists_forall_eq_smul (Q := Q) (k := k) (hh := hh y)
    { toFun := fun t => ⟨t.1 ∘ Ψ.restrict^[N], hmem _ t.2 N⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } fun p t ht => by
        obtain ⟨c, hc⟩ := hrot p
        have h1 := t.2.1.2 c p _ hc
        rw [ht, mul_eq_zero, or_iff_left (pow_ne_zero _ c.coe_ne_zero)] at h1
        exact h1
  have hμs : s ∘ Ψ.restrict^[N] = μ • s := congrArg Subtype.val (hμ ⟨s, hsk⟩)
  obtain ⟨c, hc⟩ := hrot p
  have h1 := hsk.1.2 c p _ hc
  have h2 := hss.smul_mul hs hκ hy hv hℓ hsk hc
  have h3 : s (Ψ.restrict^[N] p) = μ * s p := congrFun hμs p
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [h3, zero_mul, zero_mul] at h1
    exact hp h1.symm
  have h4 := hit N
  rw [hμs] at h4
  have h5 := congrFun ((hss.smul hμ0).unique hs hκ hy hv hℓ h4 (Submodule.smul_mem _ μ hsk)) p
  simp only [Pi.smul_apply, smul_eq_mul] at h5
  have h6 : μ * (c : ℂ) ^ (k : ℕ) = 1 := mul_right_cancel₀ hp (by
    rw [h3] at h1
    linear_combination h1)
  refine (mul_eq_zero.1 ?_).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℂ) ≠ 0)
  linear_combination s' p * h6 - (c : ℂ) ^ (k : ℕ) * h5 - h2 - N * ν * h1

end LaszloHitchin

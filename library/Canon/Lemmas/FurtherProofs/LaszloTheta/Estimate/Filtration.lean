/-
The dimension of spaces of sections for large orders of the pole.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Convexity

/-!
# The filtration of sections by a frame

A section with values in the span of `k` sections has a coefficient at the first of these, a
meromorphic function on the surface; the sections where it vanishes have values in the span of the
others.  So the space of such sections is no larger than `k` spaces of functions whose divisors are
those of the exterior products.

## Main definitions

* `LaszloTheta.frameSpan`: the subspaces spanned by the values of sections.
* `LaszloTheta.coefficient`: the coefficient at the first section of a frame.

## Main results

* `LaszloTheta.exists_finrank_le`: the dimension for large orders of the pole.
-/

noncomputable section

open Set Filter Function Module
open Matrix (unitaryGroup vecCons)
open scoped InnerProductSpace MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

/-- A space is no larger than the image and the kernel of a map together. -/
theorem finrank_le_finrank_add {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (Φ : V →ₗ[ℂ] W) {S T : Submodule ℂ V} {L : Submodule ℂ W} [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ T] [FiniteDimensional ℂ L] (h1 : ∀ v ∈ S, Φ v ∈ L)
    (h2 : ∀ v ∈ S, Φ v = 0 → v ∈ T) : finrank ℂ S ≤ finrank ℂ T + finrank ℂ L := by
  let φ : S →ₗ[ℂ] L := Φ.restrict h1
  let κ : LinearMap.ker φ →ₗ[ℂ] T := (S.subtype ∘ₗ Submodule.subtype _).codRestrict T fun v =>
    h2 _ v.1.2 (Subtype.ext_iff.1 v.2)
  have hκ : Injective κ := fun v v' hv =>
    Subtype.ext (Subtype.ext (show (κ v).1 = (κ v').1 by rw [hv]))
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 := LinearMap.finrank_le_finrank_of_injective hκ
  have h5 := Submodule.finrank_le (LinearMap.range φ)
  omega

variable {g k m M n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}

/-- The subspaces spanned by the values of sections, at the points where these are independent. -/
def frameSpan (u : Fin k → ℂ → Fin M → ℂ) (z : ℂ) : Submodule ℂ (Fin M → ℂ) :=
  LinearMap.ker (wedgeMul.flip (wedge fun a => u a z))

/-- Membership in a span. -/
theorem mem_frameSpan {u : Fin k → ℂ → Fin M → ℂ} {z : ℂ} {v : Fin M → ℂ} :
    v ∈ frameSpan u z ↔ wedgeMul v (wedge fun a => u a z) = 0 :=
  Iff.rfl

/-- The coefficient of the first vector of a frame in a section with values in its span. -/
def coefficient (u : Fin (k + 1) → ℂ → Fin M → ℂ) : (ℂ → Fin M → ℂ) →ₗ[ℂ] ℂ → ℂ where
  toFun f z := ⟪wedge fun a => u a z, wedgeMul (f z) (wedge fun a : Fin k => u a.succ z)⟫_ℂ /
    ⟪wedge fun a => u a z, wedge fun a => u a z⟫_ℂ
  map_add' f f' := funext fun z => by
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, inner_add_right, add_div]
  map_smul' a f := funext fun z => by
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, inner_smul_right, mul_div_assoc,
      RingHom.id_apply, smul_eq_mul]

variable {u : Fin (k + 1) → ℂ → Fin M → ℂ} {f : ℂ → Fin M → ℂ}

/-- The coefficient relates two exterior products. -/
theorem coefficient_smul {z : ℂ} (hf : f z ∈ frameSpan u z)
    (hu : LinearIndependent ℂ fun a => u a z) :
    wedgeMul (f z) (wedge fun a : Fin k => u a.succ z) =
      coefficient u f z • wedge fun a => u a z := by
  obtain ⟨a, ha⟩ := exists_wedgeMul_eq_smul hu hf
  rw [ha]
  congr 1
  change a = _ / _
  rw [ha, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (wedge_ne_zero_iff.2 hu))]

/-- The coefficient is a function on the surface. -/
theorem coefficient_apply_smul (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) (hu : ∀ a, u a ∈ polarSections h R m)
    (hf : f ∈ polarSections h R n) (y : SurfaceGroupExtension g) (z : ℍ) :
    coefficient u f (h y • z : ℍ) = coefficient u f z := by
  have hu' : ∀ a, (vecCons f (fun a : Fin k => u a.succ) : Fin (k + 1) → ℂ → Fin M → ℂ) a ∈
      polarSections h R (max n m) := Fin.cases (polarSections_mono (le_max_left _ _) hf)
    fun a => polarSections_mono (le_max_right _ _) (hu a.succ)
  have h1 := inner_wedge_smul hc hR hu hu' y z
  rw [wedge_succ fun a => vecCons f (fun a : Fin k => u a.succ) a _,
    wedge_succ fun a => vecCons f (fun a : Fin k => u a.succ) a z] at h1
  exact congrArg₂ (· / ·) h1 (inner_wedge_smul hc hR hu hu y z)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

/-- The order of the coefficient. -/
theorem le_meromorphicOrderAt_coefficient (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hu : IsSectionFrame h R m u) (hf : f ∈ polarSections h R n) (hfu : ∀ z, f z ∈ frameSpan u z)
    {D D' : X →₀ ℤ}
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt (fun w => wedge fun a => u a w) z)
    (hD' : ∀ z : ℍ, (D' (P z) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w => wedge fun a : Fin k => u a.succ w) z) (z : ℍ) :
    MeromorphicAt (coefficient u f) z ∧
      ((-(Finsupp.single (P Complex.I) (n : ℤ) + D - D') (P z) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (coefficient u f) z := by
  have hω := (hu.meromorphicAt hP hc hR z).1
  have h0 := hu.order_ne_top hP hc hR z
  have hfz := meromorphicAt_of_mem hP hc hR hf z
  obtain ⟨hη, hηo⟩ := le_meromorphicOrderAt_bilinear wedgeMul.toContinuousBilinearMap hfz.1
    (meromorphicAt_wedge fun a : Fin k => meromorphicAt_of_mem hP hc hR (hu.mem a.succ) z).1
    hfz.2 (hD' z)
  have h1 : ∀ᶠ w in 𝓝[≠] (z : ℂ), wedgeMul.toContinuousBilinearMap (f w)
      (wedge fun a : Fin k => u a.succ w) = coefficient u f w • wedge fun a => u a w := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hω).1 h0] with w hw
    exact coefficient_smul (hfu w) (wedge_ne_zero_iff.1 hw)
  have ha := meromorphicAt_of_smul_eq hω hη h0 h1
  refine ⟨ha, ?_⟩
  rw [meromorphicOrderAt_congr h1, fun_meromorphicOrderAt_smul ha hω, ← hD] at hηo
  generalize meromorphicOrderAt (coefficient u f) z = b at hηo
  rw [Finsupp.sub_apply, Finsupp.add_apply]
  cases b with
  | top => simp
  | coe b =>
    norm_cast at hηo ⊢
    omega

variable [CompactSpace X] [ConnectedSpace X]

/-- **One step of the filtration by a frame.** -/
theorem finrank_le_add_finrank_riemannRochSpace (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hu : IsSectionFrame h R m u) {D D' : X →₀ ℤ}
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt (fun w => wedge fun a => u a w) z)
    (hD' : ∀ z : ℍ, (D' (P z) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w => wedge fun a : Fin k => u a.succ w) z) (n : ℕ) :
    finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) ≤
      finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan fun a : Fin k => u a.succ)) +
        finrank ℂ (RiemannSurface.riemannRochSpace
          (Finsupp.single (P Complex.I) (n : ℤ) + D - D')) := by
  have hfin := finiteDimensional_polarSections (n := n) hP hc hR
  have hfin' := RiemannSurface.finiteDimensional_riemannRochSpace
    (Finsupp.single (P Complex.I) (n : ℤ) + D - D')
  choose σ hσ using hP.surjective
  let T : (ℂ → ℂ) →ₗ[ℂ] Germ (codiscrete X) ℂ :=
    { toFun := fun f => (fun x => f (σ x) : X → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hord : ∀ f ∈ polarSections h R n, ∀ z : ℍ,
      (fun x => coefficient u f (σ x)) ∘ P =ᶠ[𝓝[≠] (z : ℂ)] coefficient u f := fun f hf z => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)]
      with w hw
    obtain ⟨y, hy⟩ := (hP.eq_iff ⟨w, hw⟩ (σ (P w))).1 (hσ _).symm
    rw [comp_apply, ← hy, coefficient_apply_smul hc hR hu.mem hf y ⟨w, hw⟩]
  refine finrank_le_finrank_add (T ∘ₗ coefficient u) (fun f hf => ?_) fun f hf hf0 =>
    ⟨hf.1, fun z _ => ?_⟩
  · have ha := le_meromorphicOrderAt_coefficient hP hc hR hu hf.1 (fun z => hf.2 z (mem_univ z))
      hD hD'
    refine (RiemannSurface.coe_mem_riemannRochSpace fun x _ => ?_).2 fun x => ?_
    · rw [← hσ x, hP.meromorphicAt_apply]
      exact (ha (σ x)).1.congr (hord f hf.1 (σ x)).symm
    · rw [← hσ x, hP.order_apply, meromorphicOrderAt_congr (hord f hf.1 (σ x))]
      exact (ha (σ x)).2
  · refine mem_frameSpan.2 ?_
    by_cases hz : z.im ≤ 0 ∨ z ∈ markedOrbit h
    · rw [hf.1.2.2.1 z hz, map_zero, LinearMap.zero_apply]
    rw [not_or, not_le] at hz
    have h1 : ∀ᶠ w in 𝓝[≠] z, coefficient u f w = 0 := by
      have h2 := RiemannSurface.order_congr (Germ.coe_eq.1 hf0) (P z)
      rw [hP.order_apply _ ⟨z, hz.1⟩, hP.order_apply _ ⟨z, hz.1⟩,
        meromorphicOrderAt_congr (hord f hf.1 ⟨z, hz.1⟩)] at h2
      exact meromorphicOrderAt_eq_top_iff.1 (h2.trans
        (meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun w => rfl)))
    have h3 := analyticAt_bilinear wedgeMul.toContinuousBilinearMap
      (analyticAt_of_mem hP hf.1 (z := ⟨z, hz.1⟩) hz.2)
      (analyticAt_wedge fun a : Fin k => analyticAt_of_mem hP (hu.mem a.succ) (z := ⟨z, hz.1⟩) hz.2)
    refine tendsto_nhds_unique (l := 𝓝[≠] z) (h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hu.meromorphicAt hP hc hR ⟨z, hz.1⟩).1).1 (hu.order_ne_top hP hc hR ⟨z, hz.1⟩)] with w hw hw'
    exact ((coefficient_smul (hf.2 w (mem_univ w)) (wedge_ne_zero_iff.1 hw')).trans
      (by rw [hw, zero_smul])).symm

/-- **The dimension for large orders of the pole**: the sections with values in the span of `k`
sections are no more than `k` times the functions and the degree of the exterior product. -/
theorem exists_finrank_le (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    {c χ : ℤ} (hχ : ∀ D : X →₀ ℤ, c ≤ D.degree →
      (finrank ℂ (RiemannSurface.riemannRochSpace D) : ℤ) = D.degree + χ)
    {u : Fin k → ℂ → Fin M → ℂ} (hu : IsSectionFrame h R m u) {D : X →₀ ℤ}
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt (fun w => wedge fun a => u a w) z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) : ℤ) ≤
      k * (n + χ) + D.degree := by
  induction k generalizing D with
  | zero =>
    have hli : ∀ z, LinearIndependent ℂ fun a => u a z := fun z => linearIndependent_empty_type
    have hD0 : D = 0 := Finsupp.ext fun x => by
      obtain ⟨z, rfl⟩ := hP.surjective x
      have h1 : (fun w => wedge fun a => u a w) = fun _ => wedge fun a => u a z :=
        funext fun w => congrArg wedge (Subsingleton.elim _ _)
      have h2 := hD z
      rw [h1, (meromorphicOrderAt_eq_int_iff (n := 0) (MeromorphicAt.const _ _)).2
        ⟨_, analyticAt_const, wedge_ne_zero_iff.2 (hli z), by simp⟩] at h2
      exact WithTop.coe_inj.1 h2
    refine ⟨0, fun n _ => ?_⟩
    have hbot : polarSections h R n ⊓ Submodule.pi univ (frameSpan u) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun f hf => funext fun z => by
        simpa using (wedgeMul_wedge_eq_zero_iff (hli z)).1 (hf.2 z (mem_univ z))
    rw [hbot, hD0]
    simp
  | succ k ih =>
    obtain ⟨z₀, hz₀, hu₀⟩ := hu.exists_linearIndependent
    have hv : IsSectionFrame h R m fun a : Fin k => u a.succ :=
      ⟨fun a => hu.mem _, z₀, hz₀, hu₀.comp Fin.succ (Fin.succ_injective k)⟩
    obtain ⟨D', hD'⟩ := exists_divisor hP (fun z hz => (hv.meromorphicAt hP hc hR ⟨z, hz⟩).1)
      (hv.norm_wedge_smul hc hR) (hv.order_ne_top hP hc hR)
    obtain ⟨n₀, hn₀⟩ := ih hv hD'
    refine ⟨max n₀ (c - D.degree + D'.degree).toNat, fun n hn => ?_⟩
    have h1 := hn₀ n ((le_max_left _ _).trans hn)
    have h2 := finrank_le_add_finrank_riemannRochSpace hP hc hR hu hD (fun z => (hD' z).le) n
    have h3 := hχ (Finsupp.single (P Complex.I) (n : ℤ) + D - D') (by
      rw [map_sub, map_add, Finsupp.degree_single]
      have := Int.toNat_le.1 ((le_max_right _ _).trans hn)
      omega)
    rw [map_sub, map_add, Finsupp.degree_single] at h3
    push_cast
    linarith [(Int.ofNat_le.2 h2 : ((_ : ℕ) : ℤ) ≤ _)]

end LaszloTheta

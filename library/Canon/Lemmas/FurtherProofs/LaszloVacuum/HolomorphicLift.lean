/-
Holomorphic coordinates of the moduli space from ratios of sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# Ratios of sections as holomorphic coordinates

Where the ratios of finitely many holomorphic sections of a power of the line bundle separate the
tangent vectors of the irreducible locus they are coordinates of a holomorphic map into it.  Lifted
to the circle bundle, it makes the sections of all powers holomorphic functions of the ratios, up to
the powers of one function.

## Main results

* `LaszloVacuum.exists_analyticAt_leftInverse`: analytic left inverses.
* `LaszloVacuum.isHolomorphicFunctionAt_quotient`: sections as functions.
* `LaszloVacuum.exists_holomorphicLift`: the lift.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection Filter Function QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

namespace LaszloVacuum

/-- An analytic map with an injective derivative at a point has an analytic left inverse there. -/
theorem exists_analyticAt_leftInverse {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : V → W} {y : V} (hF : AnalyticAt ℂ F y) (hinj : Injective (fderiv ℂ F y)) :
    ∃ G : W → V, AnalyticAt ℂ G (F y) ∧ ∀ᶠ x in 𝓝 y, G (F x) = x := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  obtain ⟨p, hp⟩ := (fderiv ℂ F y).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let p' : W →L[ℂ] V := p.toContinuousLinearMap
  have hpF : AnalyticAt ℂ (fun x => p' (F x)) y := (p'.analyticAt _).comp hF
  have hd : fderiv ℂ (fun x => p' (F x)) y = (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) := by
    refine ((p'.hasFDerivAt.comp y hF.differentiableAt.hasFDerivAt).fderiv).trans ?_
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hp v
  have hs : HasStrictFDerivAt (fun x => p' (F x)) (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) y :=
    hd ▸ hpF.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph _
  refine ⟨fun w => e.symm (p' w), ?_, ?_⟩
  · have h1 : AnalyticAt ℂ e.symm (p' (F y)) :=
      e.analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source hpF hd
    exact h1.comp (p'.analyticAt _)
  · exact hs.eventually_left_inverse

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}

/-- The quotient of a holomorphic section by a power of a holomorphic frame is a holomorphic
function on the irreducible locus. -/
theorem isHolomorphicFunctionAt_quotient {k : ℕ+} {s e : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (hol : ∀ p, Q.IsHolomorphicAt h hh k s p)
    (he : e ∈ Q.smoothSections 1)
    {m : irreducibleModuli g n d}
    (hev : ∀ᶠ p in (𝓝 m).comap Q.projIrr, e p ≠ 0 ∧ Q.IsHolomorphicAt h hh 1 e p)
    {τ : irreducibleModuli g n d → IrrTotal Q} (hτ : ∀ x, Q.projIrr (τ x) = x) :
    letI := Q.charted
    IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh)
      (fun x => s (τ x) / e (τ x) ^ (k : ℕ)) m := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have hek : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (e ^ (k : ℕ)) :=
    (contDiff_id.pow _).contMDiff.comp he.1
  obtain ⟨φ, hφ, hφs⟩ := exists_coefficient hπ Q.surjective_mfderiv_proj (surjective_projIrr Q)
    (m := m) hs.1 hek (fun p q hpq => by
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
      rw [← hs.2 c p q hc, Pi.pow_apply, Pi.pow_apply, ← he.2 c p q hc]
      push_cast
      ring) (hev.mono fun p hp => pow_ne_zero _ hp.1)
  have hφm : IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) φ m := by
    obtain ⟨p, rfl⟩ := surjective_projIrr Q m
    have h1 := eventually_comap.1 hφs
    have h2 := (eventually_comap.1 hev).self_of_nhds p rfl
    have h3 := isHolomorphicSectionAt_pow ((he.1 p).mdifferentiableAt (by simp)) h2.2 k
    have h4 : s =ᶠ[𝓝 p] fun q => φ (Q.projIrr q) * (e ^ (k : ℕ)) q :=
      (hπ.continuous.continuousAt.eventually h1).mono fun q hq => hq q rfl
    exact (isHolomorphicSectionAt_mul_iff Q.θ k ((hπ p).mdifferentiableAt (by simp))
      (Q.surjective_mfderiv_proj p) (hφ _) h3.1 (pow_ne_zero _ h2.1) h3.2).1
        ((isHolomorphicSectionAt_congr h4).1 (hol p))
  refine hφm.congr_of_eventuallyEq ?_
  filter_upwards [eventually_comap.1 hφs, eventually_comap.1 hev] with x h1 h2
  rw [h1 _ (hτ x), hτ, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ (h2 _ (hτ x)).1)]

variable {ι : Type} [Fintype ι] {M : ℕ+}

/-- **Ratios of sections as holomorphic coordinates.** Where the ratios of finitely many sections
over the moduli space separate the tangent vectors, the sections of all powers are holomorphic
functions of these ratios times the powers of one function. -/
theorem exists_holomorphicLift {S : ι → Q.Total → ℂ} (hS : ∀ i, S i ∈ Q.globalSections M h hh)
    {a : ι} {p₀ : IrrTotal Q} (ha : S a p₀.1 ≠ 0)
    (hsep : ∀ v, (∀ i, mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
      (fun q : IrrTotal Q => S i q.1 / S a q.1) p₀ v = (0 : ℂ)) → Q.dproj p₀ v = 0) :
    ∃ (O : Set (ι → ℂ)) (σ : (ι → ℂ) → Q.Total) (e : (ι → ℂ) → ℂ), IsOpen O ∧
      (fun i => S i p₀.1 / S a p₀.1) ∈ O ∧ (∀ x ∈ O, e x ≠ 0) ∧
      (∀ K : ℕ+, ∀ s ∈ Q.globalSections K h hh,
        DifferentiableOn ℂ (fun x => s (σ x) / e x ^ (K : ℕ)) O) ∧
      ∀ᶠ p in 𝓝 p₀.1, Q.proj (σ fun i => S i p / S a p) = Q.proj p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  let m₀ := Q.projIrr p₀
  obtain ⟨e, he, hev⟩ := exists_frame Q h hh 1 m₀
  let τ := surjInv (surjective_projIrr Q)
  have hτ : ∀ x, Q.projIrr (τ x) = x := surjInv_eq (surjective_projIrr Q)
  -- the section of the `K`-th power as a function on the irreducible locus
  let φ : ∀ K : ℕ+, (Q.Total → ℂ) → irreducibleModuli g n d → ℂ := fun K s x =>
    s (τ x).1 / e (τ x) ^ (K : ℕ)
  obtain ⟨W, hW, hWo, hmW⟩ := eventually_nhds_iff.1 (eventually_comap.1 hev)
  have hφ : ∀ (K : ℕ+), ∀ s ∈ Q.globalSections K h hh, ∀ m ∈ W,
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) (φ K s) m :=
    fun K s hs m hm => isHolomorphicFunctionAt_quotient hs.2.1 hs.2.2.1 he
      (eventually_comap.2 (mem_of_superset (hWo.mem_nhds hm) hW)) hτ
  -- the ratios
  let f : ι → irreducibleModuli g n d → ℂ := fun i x => S i (τ x).1 / S a (τ x).1
  have hSτ : ∀ i (q : IrrTotal Q), f i (Q.projIrr q) = S i q.1 / S a q.1 := fun i q => by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff (τ (Q.projIrr q)).1 q.1).1 (congrArg Subtype.val (hτ _))
    have h1 := fun i => (hS i).2.1.2 c (τ (Q.projIrr q)) q hc
    simp only [comp_apply] at h1
    have h2 : (c : ℂ) ^ (M : ℕ) ≠ 0 := pow_ne_zero _ c.coe_ne_zero
    simp only [f, ← h1]
    exact mul_div_mul_right _ _ h2
  have he0 : ∀ x ∈ W, e (τ x) ≠ 0 := fun x hx => (hW x hx _ (hτ x)).1
  have hfa : ∀ᶠ x in 𝓝 m₀, S a (τ x).1 ≠ 0 := by
    filter_upwards [exists_projIrr_eq_mem_nhds Q
      (((hS a).1.comp continuous_subtype_val).isOpen_preimage _ isOpen_compl_singleton) ha]
      with x ⟨q, hq, hqx⟩ h0
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff q.1 (τ x).1).1 (congrArg Subtype.val (hqx.trans (hτ x).symm))
    refine hq (((hS a).2.1.2 c q (τ x) hc).symm.trans ?_)
    rw [comp_apply, h0, zero_mul]
  have hf : ∀ i, ∀ᶠ x in 𝓝 m₀,
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) (f i) x := fun i => by
    filter_upwards [hWo.mem_nhds hmW, hfa] with x hx hx0
    refine ((hφ M _ (hS i) x hx).mul ((hφ M _ (hS a) x hx).inv
      (div_ne_zero hx0 (pow_ne_zero _ (he0 x hx))))).congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds hx] with y hy
    rw [inv_div, div_mul_div_cancel₀ (pow_ne_zero _ (he0 y hy))]
  obtain ⟨z, hz, hzh⟩ := exists_isHolomorphicChart
    (hasHolomorphicFunctionsAt_complexStructure Q hh m₀)
    (finrank_eq_two_mul (hasHolomorphicFunctionsAt_complexStructure Q hh m₀))
  let F : (Fin _ → ℂ) → ι → ℂ := fun c i => f i (z.symm c)
  have hF : AnalyticAt ℂ F (z m₀) := AnalyticAt.pi fun i => hzh.analyticAt hz (hf i)
  have hinj : Injective (fderiv ℂ F (z m₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, hv⟩ := hzh.exists_dComplex_eq hz w
    have h1 : ∀ i, dComplex (𝓡 (moduliDim g n)) (f i) m₀ v = 0 := fun i => by
      have hd := (hzh.analyticAt hz (hf i)).differentiableAt
      rw [hzh.dComplex_eq hz (hf i).self_of_nhds.1, funext hv, hd.fderiv_restrictScalars ℝ]
      have h2 := ((hasFDerivAt_pi'.1 hF.differentiableAt.hasFDerivAt) i).fderiv
      exact (congrArg (fun L : (Fin _ → ℂ) →L[ℂ] ℂ => L w) h2).trans (congrFun hw i)
    obtain ⟨u, rfl⟩ := Q.surjective_mfderiv_proj p₀ v
    have h2 : Q.dproj p₀ u = 0 := hsep u fun i => by
      have h3 := mfderiv_comp p₀ ((hf i).self_of_nhds.1.mdifferentiableAt (by simp))
        ((hπ p₀).mdifferentiableAt (by simp))
      rw [show (fun q : IrrTotal Q => S i q.1 / S a q.1) = f i ∘ Q.projIrr from
        funext fun q => (hSτ i q).symm, h3]
      exact h1 i
    exact funext fun b => (hv b).symm.trans ((congrArg _ h2).trans (map_zero _))
  obtain ⟨G, hG, hGF⟩ := exists_analyticAt_leftInverse hF hinj
  have hF₀ : F (z m₀) = fun i => S i p₀.1 / S a p₀.1 := funext fun i =>
    (congrArg (f i) (z.left_inv hz)).trans (hSτ i p₀)
  have hD := z.isOpen_inter_preimage_symm hWo
  have hGD : ∀ᶠ x in 𝓝 (F (z m₀)), AnalyticAt ℂ G x ∧ G x ∈ z.target ∩ z.symm ⁻¹' W :=
    hG.eventually_analyticAt.and (hG.continuousAt.eventually (hD.mem_nhds (by
      rw [hGF.self_of_nhds]
      exact ⟨z.map_source hz, by rwa [mem_preimage, z.left_inv hz]⟩)))
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hGD
  refine ⟨O, fun x => (τ (z.symm (G x))).1, fun x => e (τ (z.symm (G x))), hOo, hF₀ ▸ hxO,
    fun x hx => he0 _ (hO x hx).2.2, fun K s hs x hx => ?_, ?_⟩
  · have h1 := hzh.differentiableAt (z.map_target (hO x hx).2.1) (hφ K s hs _ (hO x hx).2.2)
    rw [z.right_inv (hO x hx).2.1] at h1
    exact (h1.comp x (hO x hx).1.differentiableAt).differentiableWithinAt
  · have h1 : IsOpen {p | Q.proj p ∈ irreducibleModuli g n d} :=
      isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous
    rw [← h1.isOpenEmbedding_subtypeVal.map_nhds_eq p₀, eventually_map]
    filter_upwards [hπ.continuous.continuousAt.eventually ((z.continuousAt hz).eventually hGF),
      hπ.continuous.continuousAt.eventually (z.open_source.mem_nhds hz)] with q hq hqz
    have h2 : F (z (Q.projIrr q)) = fun i => S i q.1 / S a q.1 := funext fun i =>
      (congrArg (f i) (z.left_inv hqz)).trans (hSτ i q)
    rw [h2] at hq
    rw [hq, z.left_inv hqz]
    exact congrArg Subtype.val (hτ _)

end LaszloVacuum

end

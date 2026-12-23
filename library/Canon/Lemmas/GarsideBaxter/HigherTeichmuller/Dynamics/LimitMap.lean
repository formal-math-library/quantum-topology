/-
The limit flags of the homomorphisms near a positive one.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.WindowFlag

/-!
# The limit map near a positive homomorphism

Near a positive homomorphism the finitely many bounded deep steps between windows stay totally
positive, so every point of the projective line has a limit flag.  The limit flag is continuous in
the homomorphism and in the point, it is equivariant, and for the positive homomorphism it extends
the map on the endpoints of the axes.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_limitMap`: the limit map near a positive homomorphism.
-/

open Matrix FockGoncharov Projectivization Topology Set Filter GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg)

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}
  {T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ))} {h : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ}
  {f : Γ → RealPGL m} {Δ : Finset Γ}

/-- The classes with a totally positive lift form an open set. -/
theorem isOpen_setOf_hasPositiveLift : IsOpen {P : RealPGL m | HasPositiveLift P} := by
  have hS : IsOpen {A : GL (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive} := by
    have heq : {A : GL (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive} =
        ⋂ (k : Fin (m + 1)) (r : Fin k → Fin m) (c : Fin k → Fin m) (_ : StrictMono r)
          (_ : StrictMono c), {A : GL (Fin m) ℝ |
            0 < ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r c).det} := by
      ext A
      simp only [Set.mem_iInter]
      refine ⟨fun hA k r c hr hc => hA k r c hr hc, fun hA k r c hr hc => ?_⟩
      have hk : k ≤ m := by simpa using Fintype.card_le_of_injective r hr.injective
      exact hA ⟨k, Nat.lt_succ_of_le hk⟩ r c hr hc
    rw [heq]
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun r =>
      isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const (Units.continuous_val.matrix_submatrix r c).matrix_det
  convert QuotientGroup.isOpenMap_coe _ hS using 1
  ext P
  exact ⟨fun ⟨A, hA, hpos⟩ => ⟨A, hpos, hA⟩, fun ⟨A, hpos, hA⟩ => ⟨A, hA, hpos⟩⟩

/-- The axis point of the rotation by the complementary angle is the point at that angle. -/
theorem axisPoint_planeRotation (θ : ℝ) :
    axisPoint (planeRotation (Real.pi / 2 - θ)) = circlePoint θ := by
  rw [axisPoint, smul_mk_eq, circlePoint]
  refine mk_eq_of_eq_smul _ _ 1 ?_
  ext i
  fin_cases i <;>
    simp [coe_planeRotation, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Every point is the axis point of a frame. -/
theorem exists_axisPoint_eq (x : ℙ ℝ (Fin 2 → ℝ)) : ∃ e : SL(2, ℝ), axisPoint e = x := by
  obtain ⟨θ, rfl⟩ := exists_circlePoint_eq x
  exact ⟨_, axisPoint_planeRotation θ⟩

/-- The rotation depends continuously on the angle. -/
theorem continuous_planeRotation : Continuous fun θ : ℝ => planeRotation θ :=
  Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _

/-- A lift of an image carries limit flags to limit flags. -/
theorem IsLimitFlag.smul {ρ : Γ →* RealPGL m} (hρ : ⇑ρ = f) {e M : SL(2, ℝ)} {γ : Γ}
    (hM : (M : PSL(2, ℝ)) = ρ₀ γ) {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = f γ) {F : RealFlag m}
    (hF : IsLimitFlag ρ₀ C T h f e F) : IsLimitFlag ρ₀ C T h f (M * e) (A • F) := by
  intro n g t hg B hB
  have hg' : IsWindow ρ₀ C T (e * stretch ^ n) (γ⁻¹ * g) t := by
    have hMinv : ((M⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ γ⁻¹ := by rw [map_inv, ← hM]; rfl
    simpa [mul_assoc] using hg.smul hMinv
  have hB' : ((A⁻¹ * B : GL (Fin m) ℝ) : RealPGL m) = f (γ⁻¹ * g) := by
    rw [← hρ] at hA hB ⊢
    rw [map_mul, map_inv, ← hA, ← hB]
    rfl
  simpa [smul_smul, mul_assoc] using hF n _ t hg' (A⁻¹ * B) hB'

/-- The flag of an endpoint under a map that sends the points beyond a triple to non-negative flags
of its frame is the limit flag. -/
theorem isLimitFlag_endpoint {ρ : Γ →* RealPGL m} {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (heq : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    (hT : ∀ t ∈ T, ∀ i, t i ∈ geodesicEndpoints ρ₀)
    (hframe : ∀ (t : Fin 3 → ℙ ℝ (Fin 2 → ℝ)) (y : ℙ ℝ (Fin 2 → ℝ)),
      (∀ i, t i ∈ geodesicEndpoints ρ₀) → y ∈ geodesicEndpoints ρ₀ →
        IsInPositiveOrder ![t 0, t 1, t 2, y] →
        ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ h t • Ψ y = u • minusFlag m)
    {e : SL(2, ℝ)} (he : axisPoint e ∈ geodesicEndpoints ρ₀) :
    IsLimitFlag ρ₀ C T h ρ e (Ψ (axisPoint e)) := by
  intro n g t hg A hA
  obtain ⟨L, hL, hord⟩ :=
    hg.isInPositiveOrder_axis (fun h => one_ne_zero (congrFun h 0)) (w := ![1, 0]) rfl
  rw [← axisPoint, axisPoint_mul_stretch_pow] at hord
  have hL' : ((L⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ g⁻¹ := by rw [map_inv, ← hL]; rfl
  obtain ⟨u, hu, hgu⟩ := hframe t _ (hT t hg.1) (smul_mem_endpoints hL' he) hord
  rw [heq g⁻¹ L⁻¹ A⁻¹ hL' (by rw [map_inv, ← hA]; rfl) _ he, smul_smul] at hgu
  rw [hgu]
  exact isNonnegFlag_smul_minusFlag fun k r c hr hc => minor_nonneg hu.2 hr hc

/-- **The limit map near a positive homomorphism.**  Near a homomorphism that is positive through
`Ψ` there is an equivariant map from the projective line to the flags, continuous in the
homomorphism and in the angle, that extends `Ψ` from the endpoints of the axes. -/
theorem exists_limitMap (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (ρ : Γ →* RealPGL m) {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (heq : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x)) :
    ∃ (U : Set (RepSubspace fun _ : Γ →* RealPGL m => True))
      (ξ : (RepSubspace fun _ : Γ →* RealPGL m => True) → ℙ ℝ (Fin 2 → ℝ) → RealFlag m),
      U ∈ 𝓝 (⟨ρ, ρ, trivial, rfl⟩ : RepSubspace fun _ : Γ →* RealPGL m => True) ∧
      ContinuousOn (fun p : (RepSubspace fun _ : Γ →* RealPGL m => True) × ℝ =>
        ξ p.1 (circlePoint p.2)) (U ×ˢ univ) ∧
      (∀ f ∈ U, ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL m) = f.1 γ → ∀ x, ξ f (M • x) = A • ξ f x) ∧
      ∀ x ∈ geodesicEndpoints ρ₀, ξ ⟨ρ, ρ, trivial, rfl⟩ x = Ψ x := by
  classical
  obtain ⟨T, hT, hwin⟩ := exists_windowFamily hC hcov
  obtain ⟨Δ, hΔ'⟩ := exists_finite_steps (T := T) h₀ hC (isCompact_setOf_abs_le 65)
  have hΔ : CoversSteps ρ₀ C T Δ := hΔ'
  obtain ⟨h, hstep, hframe⟩ := exists_frames_of_map heq hpos
  set R := RepSubspace fun _ : Γ →* RealPGL m => True
  set U : Set R := {f | StepsPositive ρ₀ T h Δ f.1}
  set f₀ : R := ⟨ρ, ρ, trivial, rfl⟩
  have hU : IsOpen U := by
    simp only [U, StepsPositive, Set.ofPred_forall]
    exact isOpen_biInter_finset fun ε _ => isOpen_biInter_finset fun t _ =>
      isOpen_biInter_finset fun t' _ => isOpen_iInter_of_finite fun _ =>
        isOpen_setOf_hasPositiveLift.preimage
          (f := fun f : R => (h t : RealPGL m) * f.1 ε * (h t' : RealPGL m)⁻¹)
          ((continuous_const.mul ((continuous_apply ε).comp continuous_subtype_val)).mul
            continuous_const)
  have hf₀ : f₀ ∈ U := by
    rintro ε - t ht t' ht' ⟨M, hM, hord⟩
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ ε)
    obtain ⟨s, hs, hpos⟩ := hstep ε M hM t t' (hT t ht) (hT t' ht') hord A hA
    refine ⟨GeneralLinearGroup.scalar (Fin m) (Units.mk0 s hs) * (h t * A * (h t')⁻¹), ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
        (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := ℝ) ▸ ⟨_, rfl⟩), one_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA]
    · simpa [GeneralLinearGroup.coe_scalar, ← Matrix.smul_eq_diagonal_mul] using hpos
  -- the map
  choose ax hax using exists_axisPoint_eq
  set ξ : R → ℙ ℝ (Fin 2 → ℝ) → RealFlag m := fun f x =>
    if hf : ∃ F, IsLimitFlag ρ₀ C T h f.1 (ax x) F then hf.choose else plusFlag m
  have hξ : ∀ f ∈ U, ∀ e, IsLimitFlag ρ₀ C T h f.1 e (ξ f (axisPoint e)) := by
    intro f hf e
    obtain ⟨ρ', -, hρ'⟩ := f.2
    have hex := (existsUnique_isLimitFlag hρ' hΔ hf hwin (ax (axisPoint e))).exists
    simp only [ξ, dif_pos hex]
    exact IsLimitFlag.congr_axis hρ' hΔ hf hwin (hax _) hex.choose_spec
  have huniq : ∀ f ∈ U, ∀ e F, IsLimitFlag ρ₀ C T h f.1 e F → ξ f (axisPoint e) = F := by
    intro f hf e F hF
    obtain ⟨ρ', -, hρ'⟩ := f.2
    exact IsLimitFlag.unique hρ' hΔ hf hwin (hξ f hf e) hF
  refine ⟨U, ξ, hU.mem_nhds hf₀, ?_, ?_, fun x hx => ?_⟩
  · rintro ⟨f₁, θ₁⟩ ⟨hf₁, -⟩
    obtain ⟨ρ₁, -, hρ₁⟩ := f₁.2
    refine tendsto_nhds.2 fun O hO hmem => ?_
    change ξ f₁ (circlePoint θ₁) ∈ O at hmem
    rw [← axisPoint_planeRotation] at hmem
    set e₁ := planeRotation (Real.pi / 2 - θ₁) with he₁
    obtain ⟨n, hn⟩ : ∃ n : ℕ, {F : RealFlag m | InCone ρ₀ C T h f₁.1 (e₁ * stretch ^ n) F} ⊆ O := by
      refine exists_subset_nhds_of_compactSpace
        (V := fun n => {F : RealFlag m | InCone ρ₀ C T h f₁.1 (e₁ * stretch ^ n) F})
        (hV := directed_of_isDirected_le fun i j hij F hF =>
          inCone_stretch_antitone hρ₁ hΔ hf₁ hwin hij hF)
        (fun n => isClosed_setOf_inCone _) fun F hF => ?_
      rw [← huniq f₁ hf₁ e₁ F (Set.mem_iInter.1 hF)]
      exact hO.mem_nhds hmem
    obtain ⟨g, t, hg⟩ := hwin (e₁ * stretch ^ (n + 2))
    set W : Set (GL (Fin m) ℝ) :=
      {A | ∀ G : RealFlag m, IsNonnegFlag G → (A * (h t)⁻¹) • G ∈ O}
    have hW : IsOpen W := isOpen_iff_eventually.2 fun A hA =>
      isClosed_setOf_isNonnegFlag.isCompact.eventually_forall_of_forall_eventually fun G hG =>
        (((continuous_fst.mul continuous_const).smul continuous_snd).continuousAt
          (x := (A, G))).eventually (hO.mem_nhds (hA G hG))
    have hbox : ∀ i j, |(stretch ^ 2).1 i j| ≤ 65 := fun i j =>
      (abs_stretch_pow_le le_rfl i j).trans (by norm_num)
    obtain ⟨A₁, hA₁⟩ := QuotientGroup.mk_surjective (f₁.1 g)
    have hA₁W : A₁ ∈ W := fun G hG => hn <| by
      refine inCone_of_window hρ₁ hΔ hf₁ (P := stretch ^ 2) (isDeep_stretch_pow one_le_two) hbox
        (by rwa [mul_assoc, ← pow_add]) hA₁ ?_
      rw [smul_smul]
      simpa [mul_assoc] using hG
    -- near parameters
    set P : ℝ → SL(2, ℝ) := fun θ => (e₁ * stretch ^ (n + 2))⁻¹ *
      (planeRotation (Real.pi / 2 - θ) * stretch ^ (n + 4)) with hP
    have hPc : Continuous P := continuous_const.mul
      ((continuous_planeRotation.comp (continuous_const.sub continuous_id)).mul continuous_const)
    have hP₁ : P θ₁ = stretch ^ 2 := by
      rw [hP, inv_mul_eq_iff_eq_mul, he₁, mul_assoc, ← pow_add]
    have hev : ∀ᶠ θ in 𝓝 θ₁, IsDeep (P θ) ∧ ∀ i j, |(P θ).1 i j| < 65 := by
      refine ((hPc.tendsto θ₁).eventually (isOpen_isDeep.mem_nhds ?_)).and
        (eventually_all.2 fun i => eventually_all.2 fun j =>
          ((continuous_subtype_val.comp hPc).matrix_elem i j).abs.continuousAt.eventually_lt
            continuousAt_const ?_)
      · show IsDeep (P θ₁)
        rw [hP₁]
        exact isDeep_stretch_pow one_le_two
      · show |(P θ₁).1 i j| < 65
        rw [hP₁]
        exact (abs_stretch_pow_le le_rfl i j).trans_lt (by norm_num)
    have hev' : ∀ᶠ f in 𝓝 f₁, f.1 g ∈ ((↑) : GL (Fin m) ℝ → RealPGL m) '' W :=
      ((continuous_apply g).comp continuous_subtype_val).continuousAt.eventually
        ((QuotientGroup.isOpenMap_coe W hW).mem_nhds ⟨A₁, hA₁W, hA₁⟩)
    show ∀ᶠ p in 𝓝[U ×ˢ univ] (f₁, θ₁), ξ p.1 (circlePoint p.2) ∈ O
    filter_upwards [(hev'.prod_nhds hev).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    rintro ⟨f, θ⟩ ⟨⟨A, hAW, hA⟩, hdeep, hb⟩ ⟨hf, -⟩
    obtain ⟨ρ', -, hρ'⟩ := f.2
    show ξ f (circlePoint θ) ∈ O
    rw [← axisPoint_planeRotation]
    have hF := hξ f hf (planeRotation (Real.pi / 2 - θ)) (n + 4)
    rw [show planeRotation (Real.pi / 2 - θ) * stretch ^ (n + 4) =
      e₁ * stretch ^ (n + 2) * P θ by rw [hP, mul_inv_cancel_left]] at hF
    have := hAW _ (InCone.mono hρ' hΔ hf hdeep (fun i j => (hb i j).le) (hwin _) hF g t hg A hA)
    rw [smul_smul] at this
    simpa [mul_assoc] using this
  · intro f hf γ M A hM hA x
    obtain ⟨e, rfl⟩ := exists_axisPoint_eq x
    obtain ⟨ρ', -, hρ'⟩ := f.2
    rw [axisPoint, smul_smul]
    exact huniq f hf (M * e) _ ((hξ f hf e).smul hρ' hM hA)
  · obtain ⟨e, rfl⟩ := exists_axisPoint_eq x
    exact huniq f₀ hf₀ e _ (isLimitFlag_endpoint heq hT hframe hx)

end GarsideBaxter.HigherTeichmuller

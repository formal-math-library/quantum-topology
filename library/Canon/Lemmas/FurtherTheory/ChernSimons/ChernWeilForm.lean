/-
The Chern–Weil form of a connection in every degree, and its form on the base.
-/
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.ChernSimons.Universal.Descent
import Canon.Lemmas.ChernSimons.Universal.FormDescent

/-!
# The Chern–Weil form in every degree

For an invariant form of any degree the Chern–Weil form of a smooth one-form is smooth, and that of
a connection on a principal bundle is the pullback of a smooth form on the base.

## Main results

* `FurtherTheory.ChernWeil.chernWeilForm_apply`: the values of the Chern–Weil form.
* `FurtherTheory.ChernWeil.isSmoothForm_chernWeilForm`: it is smooth.
* `FurtherTheory.ChernWeil.exists_pullback_proj_eq`: a basic form descends, in any dimension.
* `FurtherTheory.ChernWeil.exists_baseForm`: the form on the base.
-/

open Bundle MulOpposite Set Function LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernWeil

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X] {p : ℕ} (pol : invariantForms I G p)
  (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)

/-- The `2p` indices are `p` pairs of neighbours. -/
theorem pair_eq (i : Fin p) (j : Fin 2) :
    (Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2))) ⟨i, j⟩ = ⟨2 * i + j, by omega⟩ := by
  ext
  simp [finProdFinEquiv, add_comm]

/-- The Chern–Weil form is the alternated product of the values of the curvature. -/
theorem chernWeilForm_apply (x : X) (v : Fin (2 * p) → TangentSpace J x) :
    invariantForms.chernWeilForm I J pol Θ x v =
      (2 ^ p : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * p)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        pol.1 fun i => curvatureForm I J Θ x (v (σ ⟨2 * i, by omega⟩))
          (v (σ ⟨2 * i + 1, by omega⟩)) := by
  refine (congrArg ((2 ^ p : ℝ)⁻¹ • ·)
    (MultilinearMap.alternatization_apply (chernWeilProduct I J pol Θ x).1 _)).trans ?_
  simp only [smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine congrArg _ (congrArg pol.1 (funext fun i => ?_))
  refine congrArg₂ (fun a b : GroupLieAlgebra I G => a + b)
    (congrArg (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x))
      (funext fun j => ?_)) (congrArg₂ (fun a b => ⁅Θ x (v (σ a)), Θ x (v (σ b))⁆)
        (pair_eq i 0) (pair_eq i 1))
  refine (congrArg (fun m => v (σ m)) (pair_eq i j)).trans ?_
  fin_cases j <;> rfl

/-- **The Chern–Weil form of a smooth one-form is smooth,** in every degree. -/
theorem isSmoothForm_chernWeilForm (hΘ : Manifold.IsSmoothForm J (oneForm Θ)) :
    Manifold.IsSmoothForm J (invariantForms.chernWeilForm I J pol Θ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_curvatureTwoForm hΘ
  obtain ⟨Alt, hAlt⟩ := Manifold.exists_alternatizationCLM F ℝ (2 * p)
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℝ :=
    { toMultilinearMap := (show MultilinearMap ℝ (fun _ : Fin p => E) ℝ from pol.1)
      cont := MultilinearMap.continuous_of_finiteDimensional_real _ }
  let M2 := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F)
  let e := (Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2)))
  let T₀ : MultilinearMap ℝ (fun _ : Fin p => M2 E)
      (MultilinearMap ℝ (fun _ : Fin (2 * p) => F) ℝ) :=
    { toFun := fun φ => (MultilinearMap.compMultilinearMap (β := fun _ : Fin p => Fin 2)
        (N := fun _ _ => F) P.toMultilinearMap fun i => (φ i).toMultilinearMap).domDomCongr e
      map_update_add' := fun φ i a b => by
        ext v
        have h (c : M2 E) := funext fun j =>
          apply_update (fun j (ψ : M2 E) => ψ fun l => v (e ⟨j, l⟩)) φ i c j
        exact (congrArg P (h (a + b))).trans ((P.map_update_add _ _ _ _).trans
          (congrArg₂ (· + ·) (congrArg P (h a)) (congrArg P (h b))).symm)
      map_update_smul' := fun φ i t a => by
        ext v
        have h (c : M2 E) := funext fun j =>
          apply_update (fun j (ψ : M2 E) => ψ fun l => v (e ⟨j, l⟩)) φ i c j
        exact (congrArg P (h (t • a))).trans ((P.map_update_smul _ _ _ _).trans
          (congrArg (t • ·) (congrArg P (h a))).symm) }
  let T := T₀.mkContinuousMultilinear ‖P‖ fun φ v => by
    refine (P.le_opNorm fun i => φ i fun l => v (e ⟨i, l⟩)).trans ?_
    rw [mul_assoc, ← e.prod_comp (fun i => ‖v i‖), Fintype.prod_sigma, ← Finset.prod_mul_distrib]
    gcongr with i
    exact (φ i).le_opNorm _
  intro x₀
  have hsm : ContDiffOn ℝ ∞ (fun z => (2 ^ p : ℝ)⁻¹ •
      Alt (T fun _ => (Manifold.formInChartB J x₀ Φ z).toContinuousMultilinearMap))
      (extChartAt J x₀).target :=
    (Alt.contDiff.comp_contDiffOn (T.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun _ =>
      (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := F) (F := E)
        (ι := Fin 2)).toContinuousLinearMap.contDiff.comp_contDiffOn (hΦ x₀)))).const_smul _
  refine hsm.congr fun z _ => ?_
  set y := (extChartAt J x₀).symm z
  set D : F →L[ℝ] F := tangentCoordChange J x₀ y y
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (chernWeilForm_apply pol Θ y fun i => D (v i)).trans ?_
  show _ = (2 ^ p : ℝ)⁻¹ • Alt _ v
  rw [hAlt, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine congrArg _ (congrArg pol.1 (funext fun i => ?_))
  refine (hΦc y _ _).symm.trans (congrArg (Φ y) (funext fun j => ?_))
  refine Eq.trans ?_ (congrArg (fun m => D (v (σ m))) (pair_eq i j)).symm
  fin_cases j <;> rfl

end Manifold

section Bundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- **A basic form descends,** in any dimension: a smooth form that is invariant under the group
and vanishes when one vector is vertical is the pullback of a smooth form on the base. -/
theorem exists_pullback_proj_eq {k : ℕ} (hP : P.IsSmooth IM I IP)
    {α : (q : P.E) → TangentSpace IP q [⋀^Fin k]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm IP α)
    (hinv : ∀ g : G, Manifold.pullback IP IP (fun q : P.E => op g • q) α = α)
    (hor : ∀ q (v : Fin k → TangentSpace IP q), (∃ i, mfderiv IP IM P.proj q (v i) = 0) →
      α q v = 0) :
    ∃ Ω : (b : M) → TangentSpace IM b [⋀^Fin k]→L[ℝ] ℝ,
      Manifold.IsSmoothForm IM Ω ∧ Manifold.pullback IP IM P.proj Ω = α := by
  choose r hr using P.surjective_proj
  choose U s hU hb hs hsr hsU using fun b => hP.exists_section (r b)
  simp only [hr] at hb hsr
  have hπ : MDifferentiable IP IM P.proj := hP.contMDiff_proj.mdifferentiable (by simp)
  have hpull : Manifold.pullback IP IM P.proj (fun b => Manifold.pullback IM IP (s b) α b) = α := by
    funext q
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨g, hg⟩ := P.exists_smul_eq (hr (P.proj q)).symm
    have hgd : MDifferentiableAt IP IP (fun q : P.E => op g • q) q :=
      (hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have key : ∀ a b : P.E, a = b → ∀ w : Fin k → EP,
        (show EP [⋀^Fin k]→L[ℝ] ℝ from α a) w = (show EP [⋀^Fin k]→L[ℝ] ℝ from α b) w := by
      rintro a _ rfl w; rfl
    rw [← congrFun (hinv g) q]
    refine (key _ _ (hsr (P.proj q)) _).trans (Eq.trans ?_ (key _ _ hg _).symm)
    refine Manifold.apply_eq_of_horizontal (show EP [⋀^Fin k]→L[ℝ] ℝ from α (r (P.proj q)))
      (show EP →ₗ[ℝ] EM from (mfderiv IP IM P.proj (r (P.proj q))).toLinearMap)
      (hor (r (P.proj q))) fun i => ?_
    have h1 := mfderiv_comp_apply_of_eq (g := P.proj) (f := s (P.proj q)) (P.proj q) (hπ _)
      (((hs (P.proj q)).contMDiffAt ((hU _).mem_nhds (hb _))).mdifferentiableAt (by simp))
      (hsr (P.proj q)) (mfderiv IP IM P.proj q (v i))
    rw [(Filter.eventuallyEq_of_mem ((hU _).mem_nhds (hb _)) (hsU (P.proj q)) :
      P.proj ∘ s (P.proj q) =ᶠ[𝓝 (P.proj q)] id).mfderiv_eq, mfderiv_id] at h1
    have h2 := mfderiv_comp_apply_of_eq (g := P.proj) (f := fun q : P.E => op g • q) q (hπ _) hgd hg
      (v i)
    rw [show P.proj ∘ (fun q : P.E => op g • q) = P.proj from funext fun q => P.proj_smul _ q] at h2
    exact h1.symm.trans h2
  refine ⟨_, Manifold.isSmoothForm_of_pullback_section hπ (fun b => ⟨s b, ?_, ?_⟩) (by rwa [hpull]),
    hpull⟩
  · filter_upwards [(hU b).mem_nhds (hb b)] with y hy
    exact (hs b).contMDiffAt ((hU b).mem_nhds hy)
  · filter_upwards [(hU b).mem_nhds (hb b)] with y hy
    exact hsU b y hy

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] {hP : P.IsSmooth IM I IP}
  {Θ : ∀ q : P.E, TangentSpace IP q →L[ℝ] GroupLieAlgebra I G}

/-- **The Chern–Weil form descends.** A connection has a smooth form on the base that pulls back to
its Chern–Weil form, for an invariant form of any degree. -/
theorem exists_baseForm {p : ℕ} (hΘ : P.IsConnection I IP hP Θ) (pol : invariantForms I G p) :
    ∃ Ω : (b : M) → TangentSpace IM b [⋀^Fin (2 * p)]→L[ℝ] ℝ, Manifold.IsSmoothForm IM Ω ∧
      Manifold.pullback IP IM P.proj Ω = invariantForms.chernWeilForm I IP pol Θ := by
  refine exists_pullback_proj_eq hP (isSmoothForm_chernWeilForm pol Θ
    (isSmoothForm_oneForm hΘ.contMDiff)) (fun g => ?_) fun q v ⟨i, hi⟩ => ?_
  · funext q
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (chernWeilForm_apply pol Θ _ _).trans (Eq.trans ?_ (chernWeilForm_apply pol Θ q v).symm)
    exact congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ((congrArg pol.1
      (funext fun i => hΘ.curvatureForm_smul g q _ _)).trans (pol.2.2 g⁻¹ _)))
  · obtain ⟨ξ, hξ⟩ := hP.exists_orbitVector_eq (I := I) q (v i) hi
    have h1 : ∀ w, curvatureForm I IP Θ q (v i) w = 0 := fun w => by
      rw [← hξ]; exact hΘ.curvatureForm_vertical q ξ w
    have h2 : ∀ w, curvatureForm I IP Θ q w (v i) = 0 := fun w => by
      rw [PrincipalBundle.curvatureForm_swap, h1, neg_zero]
    rw [chernWeilForm_apply, Finset.sum_eq_zero, mul_zero]
    intro σ _
    obtain ⟨c, hc⟩ := Nat.even_or_odd' (σ.symm i)
    refine mul_eq_zero_of_right _ (pol.1.map_coord_zero ⟨c, by omega⟩ ?_)
    rcases hc with hc | hc
    · rw [show (⟨2 * c, by omega⟩ : Fin (2 * p)) = σ.symm i from Fin.ext hc.symm,
        σ.apply_symm_apply, h1]
    · rw [show (⟨2 * c + 1, by omega⟩ : Fin (2 * p)) = σ.symm i from Fin.ext hc.symm,
        σ.apply_symm_apply, h2]

end Bundle

end FurtherTheory.ChernWeil

end

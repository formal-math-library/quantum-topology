/-
Modifications of flat bundles in `SU(N)` by a family of words.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Removable
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Unitary
import Canon.Lemmas.FurtherProofs.LaszloGluing.Families
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings

/-!
# Families of words make irreducible bundles

A word makes the flat bundle of an irreducible representation in `SU(N)` from another flat bundle.
The words nearby, on the surfaces nearby, make the bundles of irreducible representations that
depend smoothly on the word and the surface.

## Main results

* `LaszloRoute.IsUnitaryGluing.det_eq`: the determinant of a modification is constant.
* `LaszloRoute.exists_isModificationFamilyAt`: the families of representations.
* `LaszloRoute.exists_isWordFamilyAt`: the case of the trivial bundle.
-/

noncomputable section

open Complex Filter Set Topology Metric FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ} {d : ZMod N}

/-- **The determinant of a modification** by a representation in `U(N)` is constant, and the
determinant of the representation is one if that of the modification is not zero. -/
theorem IsUnitaryGluing.det_eq {ι : RelatorGroup g →* SL(2, ℝ)}
    {U V : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsUnitaryGluing ι U V w r A B)
    (h : IsProperCocompact ι) (hr : 0 < r) (hU : ∀ x, (U x).det = 1) {τ : Fin g × Fin 2 → ℝ}
    (hV : ∀ x, (V x).det = exp (τ x * I)) :
    (∀ z ∈ offMarked ι, (A z).det = (B 0).det) ∧
      (∀ s ∈ ball (0 : ℂ) r, (B s).det = (B 0).det) ∧ ∀ x, (V x).det * (B 0).det = (B 0).det := by
  have hdet : Differentiable ℂ (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) :=
    contDiff_det.differentiable (by simp)
  have hBd : DifferentiableOn ℂ (fun s => (B s).det) (ball 0 r) :=
    hdet.comp_differentiableOn hAB.differentiableOn
  have hBd' : DifferentiableOn ℂ (fun z => (B (z - I)).det) (ball I r) :=
    hBd.comp (by fun_prop) fun z hz => by simpa [dist_eq_norm] using hz
  have hBA : ∀ᶠ z in 𝓝[≠] I, (A z).det = (B (z - I)).det := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds I hr), self_mem_nhdsWithin] with z hz h0
    rw [hAB.eq_mul (z - I) (by simpa [dist_eq_norm] using hz) (sub_ne_zero.2 h0), Matrix.det_mul,
      det_loopMatrix, mul_one, add_sub_cancel]
  have hR : ∀ γ v, ‖ContinuousLinearMap.mul ℂ ℂ (angleHom τ γ : ℂ) v‖ = ‖v‖ := fun γ v => by
    rw [ContinuousLinearMap.mul_apply', norm_mul, Circle.norm_coe, one_mul]
  have hτ : ∀ x, (angleHom τ (PresentedGroup.of x) : ℂ) = (V x).det := fun x => by
    rw [hV, ← Circle.coe_exp]
    exact congrArg _ (PresentedGroup.toGroup.of _)
  obtain ⟨a, ha, hσ⟩ := exists_eq_const_of_removable (u := fun z => (A z).det) h hR
    (fun γ z hz => apply_moebius_of_generators (σ := angleHom τ) (S := fun z => (A z).det)
      (fun x z hz => by
        have h1 := congrArg Matrix.det (hAB.apply_moebius x z hz)
        rw [Matrix.det_mul, Matrix.det_mul, hU, mul_one, ← hτ] at h1
        exact h1) γ hz)
    (fun z hz => (hdet _).comp z (hAB.differentiableAt z hz))
    (hBd'.analyticAt (ball_mem_nhds I hr)) hBA
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h1 : ∀ᶠ z in 𝓝[≠] I, (B (z - I)).det = a := by
    filter_upwards [hBA, eventually_moebius_ne h hI hI] with z h1 h2
    rw [← h1, ha z h2]
  have h2 := (hBd'.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := a)) (convex_ball I r).isPreconnected (mem_ball_self hr) h1.frequently
  have h3 : ∀ s ∈ ball (0 : ℂ) r, (B s).det = a := fun s hs => by
    simpa using h2 (x := I + s) (by simpa [dist_eq_norm] using hs)
  have h4 := h3 0 (mem_ball_self hr)
  exact ⟨fun z hz => (ha z hz).trans h4.symm, fun s hs => (h3 s hs).trans h4.symm, fun x => by
    rw [h4, ← hτ]
    exact hσ _⟩

/-- The scalar multiples of a modification. -/
theorem IsUnitaryGluing.smul {ι : RelatorGroup g →* SL(2, ℝ)}
    {U V : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsUnitaryGluing ι U V w r A B) (a : ℂ) :
    IsUnitaryGluing ι U V w r (fun z => a • A z) fun s => a • B s where
  differentiableAt z hz := (hAB.differentiableAt z hz).const_smul a
  apply_moebius x z hz := by rw [smul_mul_assoc, hAB.apply_moebius x z hz, mul_smul_comm]
  differentiableOn := hAB.differentiableOn.const_smul a
  eq_mul s hs h0 := by rw [hAB.eq_mul s hs h0, smul_mul_assoc]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))}

/-- A small angle with trivial `N`-th power vanishes. -/
theorem eventually_angle_eq_zero [NeZero N] {X : Type*} {l : Filter X} {τ : X → ℝ}
    (hτ : Tendsto τ l (𝓝 0)) : ∀ᶠ x in l, exp (τ x * I) ^ N = 1 → τ x = 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  filter_upwards [hτ.eventually (ball_mem_nhds 0 (div_pos Real.pi_pos hN))] with x hx h1
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : (N : ℝ) * τ x = k * (2 * Real.pi) := by simpa using congrArg im hk
  have h3 : |(N : ℝ) * τ x| < Real.pi := by
    rw [abs_mul, abs_of_pos hN, mul_comm]
    exact (lt_div_iff₀ hN).1 (by simpa using hx)
  have h4 : k = 0 := by
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h3
    have h5 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  rw [h4, Int.cast_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hN.ne'

/-- **Families of words make irreducible bundles** near a parameter from a given bundle. -/
theorem exists_isModificationFamilyAt (hg : 2 ≤ g) (hN : N ≠ 0)
    (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    (hL : ∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t₀) {a : Tuple g N}
    (ha : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre N d).1)
    {ρ₀ : IrreducibleRep g N d} {r₁ : ℝ} (hr₁ : 0 < r₁) {A₀ B₀ : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hw : IsModificationData (mirrorMarking (h t₀)) (values a) (values (tuple ρ₀)) (wordAt L t₀) r₁
      A₀ B₀) :
    ∃ ρ r A B, ρ t₀ = ρ₀ ∧ IsModificationFamilyAt h t₀ (values a) L ρ r A B := by
  classical
  have : NeZero N := ⟨hN⟩
  obtain ⟨c, hc, hc₀⟩ := exists_chart (by omega) ρ₀
  set u₀ := c.toOpenPartialHomeomorph ρ₀.toModuli with hu₀
  have hu : u₀ ∈ c.target := c.map_source hc
  -- the markings as points of Teichmüller space for all parameters
  obtain ⟨h', he, hh'⟩ := exists_eventuallyEq_isTeichmullerPoint hh
  have he₀ : h' t₀ = h t₀ := he.self_of_nhds
  have hh₀ := hh.self_of_nhds
  have hval : ∀ u x, chartValue c (u, 0) x = values (tuple (c.family u)) x := fun u x => by
    rw [chartValue_zero, values_tuple]
  have hw' := hw.isUnitaryGluing hg hh₀
  rw [← hc₀, ← funext (hval u₀)] at hw'
  obtain ⟨y, r, A, B, hr, hy0, hy, hAB, hA, hB, hB0⟩ := exists_unitary_gluing (c := c) hg hh'
    (fun x i j => (hs x i j).congr_of_eventuallyEq (he.mono fun t ht =>
      congrArg (fun k => (markedGenerator k x).1 i j) ht)) ha hu hL hr₁ (he₀ ▸ hw') hw.det_disc
  rw [he₀] at hA
  -- the determinant
  let δ : T → ℂ := fun t => (B t 0).det
  have hδ : ContDiffAt ℝ ∞ δ t₀ := (contDiff_det.restrict_scalars ℝ).contDiffAt.comp t₀
    (hB.comp t₀ (f := fun t => (t, (0 : ℂ))) (by fun_prop))
  let b : T → ℂ := fun t => exp (-log (δ t) / N)
  have hb : ContDiffAt ℝ ∞ b t₀ := by
    have h1 : ContDiffAt ℂ ∞ log (δ t₀) := contDiffAt_log (by simp [δ, hB0])
    exact ((h1.restrict_scalars ℝ).comp t₀ hδ).neg.div_const (N : ℂ) |>.cexp
  have hbδ : ∀ᶠ t in 𝓝 t₀, δ t ≠ 0 ∧ b t ^ N * δ t = 1 := by
    have h1 : δ t₀ ≠ 0 := by simp [δ, hB0]
    filter_upwards [hδ.continuousAt.eventually_ne h1] with t ht
    refine ⟨ht, ?_⟩
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), exp_neg, exp_log ht,
      inv_mul_cancel₀ ht]
  have hτ : ∀ᶠ t in 𝓝 t₀, ∀ x, exp ((y t).2 x * I) ^ N = 1 → (y t).2 x = 0 :=
    eventually_all.2 fun x => eventually_angle_eq_zero (by
      have h1 := (continuous_apply x).continuousAt.tendsto.comp hy.snd.continuousAt.tendsto
      simpa [hy0, Function.comp_def] using h1)
  have hdet : ∀ y x, (chartValue c y x).det = exp ((N • y.2) x * I) := fun y x => by
    have e2 : ((c.family y.1).holonomy (FreeGroup.of x)).det = 1 := by
      rw [← values_tuple]
      exact (Matrix.mem_specialUnitaryGroup_iff.1 (tuple (c.family y.1) x).2).2
    rw [chartValue, Matrix.det_smul, Fintype.card_fin, e2, mul_one, ← exp_nat_mul, ← mul_assoc]
    simp
  refine ⟨fun t => c.family (y t).1, r, fun t z => b t • A t z, fun t s => b t • B t s, ?_, hr, ?_,
    fun x => ?_, fun z hz hz' i j => ?_, fun i j => ?_⟩
  · simp only [hy0, hc₀]
  · filter_upwards [hAB, he, hh, hbδ, hτ] with t h1 h2 h3 h4 h5
    rw [h2] at h1
    obtain ⟨h6, h7, h8⟩ := h1.det_eq (isProperCocompact_mirrorHom hg h3) hr
      (fun x => (Matrix.mem_specialUnitaryGroup_iff.1 (a x).2).2) (hdet (y t))
    have h9 : (y t).2 = 0 := funext fun x => h5 x (by
      have e1 := mul_right_cancel₀ h4.1 ((h8 x).trans (one_mul _).symm)
      rw [hdet] at e1
      rw [← exp_nat_mul, ← e1, ← mul_assoc]
      simp)
    have h10 : y t = ((y t).1, 0) := Prod.ext rfl h9
    rw [h10, funext (hval (y t).1)] at h1
    refine (h1.smul (b t)).isModificationData hg h3 (fun z hz => ?_) fun s hs => ?_
    · rw [Matrix.det_smul, Fintype.card_fin, h6 z hz]
      exact h4.2
    · rw [Matrix.det_smul, Fintype.card_fin, h7 s hs]
      exact h4.2
  · have h1 := c.contDiffAt_family u₀ hu x
    have h2 : (y t₀).1 = u₀ := by rw [hy0]
    rw [← h2] at h1
    exact ContDiffAt.comp t₀ (g := fun z => (tuple (c.family z) x).1) (f := fun t => (y t).1) h1
      hy.fst
  · have h1 : z ∈ offMarked (mirrorHom (h t₀)) := by
      rw [offMarked_mirrorHom hg hh₀]
      exact ⟨hz, hz'⟩
    exact contDiffAt_matrix_iff.1 ((hb.comp (t₀, z) contDiffAt_fst).smul (hA z h1)) i j
  · exact contDiffAt_matrix_iff.1 ((hb.comp (t₀, (0 : ℂ)) contDiffAt_fst).smul hB) i j

/-- **Families of words glue irreducible bundles** near a parameter. -/
theorem exists_isWordFamilyAt (hg : 2 ≤ g) (hN : 2 ≤ N)
    (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    (hL : ∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t₀) {ρ₀ : IrreducibleRep g N 0}
    (hw : Glues (h t₀) ρ₀.1 (wordAt L t₀)) :
    ∃ ρ r A B, ρ t₀ = ρ₀ ∧ IsWordFamilyAt h t₀ L ρ r A B := by
  obtain ⟨r₁, hr₁, A₀, B₀, hdata⟩ := LaszloLoops.exists_isGluingData hg hh.self_of_nhds hw
  obtain ⟨ρ, r, A, B, hρ, hF⟩ := exists_isModificationFamilyAt (d := 0) (a := 1) hg (by omega) hh hs
    hL (by simp [specialUnitaryCentre]; rfl) hr₁ (isModificationData_one.2 hdata)
  exact ⟨ρ, r, A, B, hρ, hF.pos, hF.isModificationData.mono fun q hq => isModificationData_one.1 hq,
    fun x => contDiffAt_matrix_iff.1 (hF.contDiffAt_value x), hF.contDiffAt_upperHalfPlane,
    hF.contDiffAt_disc⟩

end LaszloRoute

end

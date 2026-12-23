/-
Frames of the prequantum line bundle with the connection forms of vacua.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PotentialChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TipFamily
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloGluing.Existence
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Velocity
import Canon.Lemmas.FurtherProofs.LaszloSection.ConnectionForm
import Canon.Lemmas.FurtherProofs.LaszloSection.PairForm
import Canon.Lemmas.FurtherProofs.LaszloSection.ResiduePairing

/-!
# Frames with the connection forms of vacua

Two families of vacua of consecutive levels have no zeros over an open set of the moduli space.  The
difference of their connection forms has the curvature of the prequantum line bundle, so near every
class, reducible or not, it is the connection form of a family of frames.

## Main result

* `FurtherProofs.LaszloSection.exists_connectionFrame`
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin LaszloLoops LaszloRoute QuantumRep.SUn
open Filter Function Set Topology
open scoped ContDiff Manifold MatrixGroups Real

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

section Family

variable [FiniteDimensional ℝ T] (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {U : Set T} (hU : IsOpen U)
  (hh : ∀ t ∈ U, IsTeichmullerPoint (h t))
  (hs : ∀ t ∈ U, ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t)
  {m : ℕ} {Ψ : T → Module.Dual ℂ (vacuumModule hN m)}
  {Ψ' : T → Module.Dual ℂ (vacuumModule hN (m + 1))} (hΨ : IsVacuaFamily hN m h U Ψ)
  (hΨ' : IsVacuaFamily hN (m + 1) h U Ψ') {O : Set (SpecialUnitaryModuli g N 0)} (hO : IsOpen O)
  (h0 : ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
    Ψ t (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (m + 1) w) ≠ 0)

include hh hΨ hΨ' h0 in
omit [FiniteDimensional ℝ T] in
/-- The difference of the connection forms at the velocity of a family of irreducible
representations. -/
theorem exists_connectionForm_sub_eq {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {F : S → IrreducibleRep g N 0} {s : S} (hF : IsSmoothFamilyAt 𝓘(ℝ, S) F s) {t : T} (ht : t ∈ U)
    (hsO : (F s).toModuli.1 ∈ O) (v : S) : letI := Q.charted
    ∀ L : (F s).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)), IsTangentMap (F s) L →
      ∃ k : (F s).tangentCocycles, (∀ x i j, HasLineDerivAt ℝ (fun s => Rep.value (F s).1 x i j)
          ((k.1 (FreeGroup.of x) * Rep.value (F s).1 x) i j) s v) ∧
        (mfderiv 𝓘(ℝ, S) (𝓡 (moduliDim g N)) (fun s => (F s).toModuli) s v :
          EuclideanSpace ℝ (Fin (moduliDim g N))) = L k ∧
        connectionForm Q hN (h t) (Ψ t) (F s).toModuli (L k) -
            connectionForm Q hN (h t) (Ψ' t) (F s).toModuli (L k) =
          vacuumForm hN (h t) (Ψ t) (Rep.value (F s).1) (fun x => k.1 (FreeGroup.of x)) -
            vacuumForm hN (h t) (Ψ' t) (Rep.value (F s).1) fun x => k.1 (FreeGroup.of x) := by
  have : NeZero N := ⟨by omega⟩
  let := Q.charted
  have := Q.isManifold
  intro L hL
  obtain ⟨k, hk, hkL⟩ := exists_velocityCocycle Q.smooth_iff (two_pos.trans_le Q.two_le_genus) hF
    hL v
  obtain ⟨w, hw⟩ := exists_glues Q.two_le_genus (hh t ht) (F s).1
  have hw0 := h0 t ht (F s).1 w hw hsO
  refine ⟨k, fun x i j => ?_, hkL, ?_⟩
  · simp only [value_eq_holonomy]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hk x) i) j
  · rw [connectionForm_apply Q hN (hh t ht) (hΨ.mem t ht) hw hw0.1 L hL,
      connectionForm_apply Q hN (hh t ht) (hΨ'.mem t ht) hw hw0.2 L hL]

include hU hh hs hΨ hΨ' hO h0 in
/-- Along a smooth family of irreducible representations the difference of the connection forms is,
near a parameter, given by maps of class `C^n`, with the curvature of the line bundle. -/
theorem exists_contDiffAt_connectionForm_sub {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F : S → IrreducibleRep g N 0} {s₀ : S}
    (hF : ∀ᶠ s in 𝓝 s₀, IsSmoothFamilyAt 𝓘(ℝ, S) F s) {t₀ : T} (ht₀ : t₀ ∈ U)
    (hs₀ : (F s₀).toModuli.1 ∈ O) (n : ℕ) : letI := Q.charted
    ∃ a : T × S → S →L[ℝ] ℂ, ContDiffAt ℝ n a (t₀, s₀) ∧
      (∀ᶠ q : T × S in 𝓝 (t₀, s₀), ∀ v, a q v =
        connectionForm Q hN (h q.1) (Ψ q.1) (F q.2).toModuli
            (mfderiv 𝓘(ℝ, S) (𝓡 (moduliDim g N)) (fun s => (F s).toModuli) q.2 v) -
          connectionForm Q hN (h q.1) (Ψ' q.1) (F q.2).toModuli
            (mfderiv 𝓘(ℝ, S) (𝓡 (moduliDim g N)) (fun s => (F s).toModuli) q.2 v)) ∧
      (n ≠ 0 → ∀ u v, fderiv ℝ (fun s => a (t₀, s)) s₀ u v - fderiv ℝ (fun s => a (t₀, s)) s₀ v u =
        -(2 * π * Complex.I) * Q.form (F s₀).toModuli
          (mfderiv 𝓘(ℝ, S) (𝓡 (moduliDim g N)) (fun s => (F s).toModuli) s₀ u)
          (mfderiv 𝓘(ℝ, S) (𝓡 (moduliDim g N)) (fun s => (F s).toModuli) s₀ v)) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨a, ha, haβ, had⟩ := exists_contDiffAt_vacuumForm_sub Q.two_le_genus hN hU hh hs hΨ hΨ' ht₀
    (ρ := fun s => (F s).1) (s₀ := s₀) (hF.mono fun s hs x i j => by
      simpa only [value_eq_holonomy] using (hs x i j).contDiffAt)
    (fun w hw => h0 t₀ ht₀ _ w hw hs₀) n
  have hFO : ∀ᶠ s in 𝓝 s₀, (F s).toModuli.1 ∈ O :=
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg hF.self_of_nhds).continuousAt.eventually
      ((hO.preimage continuous_subtype_val).mem_nhds hs₀)
  refine ⟨a, ha, ?_, fun hn u v => ?_⟩
  · filter_upwards [haβ, (hU.eventually_mem ht₀).prod_nhds (hF.and hFO)] with q hq hq' v
    obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (F q.2)
    obtain ⟨k, hk, hkL, hf⟩ := exists_connectionForm_sub_eq Q hN hh hΨ hΨ' h0 hq'.2.1 hq'.1
      hq'.2.2 v L hL
    rw [hkL, hf]
    exact hq v _ hk
  · obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (F s₀)
    obtain ⟨k, hk, hkL, -⟩ := exists_connectionForm_sub_eq Q hN hh hΨ hΨ' h0 hF.self_of_nhds ht₀
      hs₀ u L hL
    obtain ⟨k', hk', hkL', -⟩ := exists_connectionForm_sub_eq Q hN hh hΨ hΨ' h0 hF.self_of_nhds ht₀
      hs₀ v L hL
    obtain ⟨X, X', hX, hX', h1⟩ := had hn u v _ _ hk hk'
    rw [h1, hkL, hkL', residueForm_eq_form Q (hh t₀ ht₀) L hL k k' X X' hX hX']

include hU hh hs hΨ hΨ' hO h0 in
/-- Near an irreducible class there are frames with the difference of the connection forms. -/
theorem exists_isFrameFamily_of_irreducible (x : irreducibleModuli g N 0) (hx : x.1 ∈ O) :
    ∃ O₁, IsOpen O₁ ∧ x.1 ∈ O₁ ∧ ∃ s, IsFrameFamily Q U O₁
      (fun t m v => connectionForm Q hN (h t) (Ψ t) m v - connectionForm Q hN (h t) (Ψ' t) m v)
        s := by
  classical
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨F, hF⟩ := IsModuliAtlas.exists_chartFamily Q.smooth_iff hg x
  set e := extChartAt (𝓡 (moduliDim g N)) x with he
  have hFx : (F (e x)).toModuli = x := hF.self_of_nhds.2.trans (extChartAt_to_inv x)
  have hF1 := (hF.mono fun y hy => hy.1).eventually_nhds
  have hFO : ∀ᶠ y in 𝓝 (e x), (F y).toModuli.1 ∈ O :=
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg hF.self_of_nhds.1).continuousAt.eventually
      ((hO.preimage continuous_subtype_val).mem_nhds (show (F (e x)).toModuli.1 ∈ O by rwa [hFx]))
  have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N))) (𝓡 (moduliDim g N))
      (fun y => (F y).toModuli) (e x)) := by
    have h2 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 (moduliDim g N))
      (mem_extChartAt_target x)).bijective
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h2
    have h3 : (fun y => (F y).toModuli) =ᶠ[𝓝 (e x)] e.symm := hF.mono fun y hy => hy.2
    rwa [h3.mfderiv_eq]
  let b : T × EuclideanSpace ℝ (Fin (moduliDim g N)) → EuclideanSpace ℝ (Fin (moduliDim g N)) → ℂ :=
    fun q v => connectionForm Q hN (h q.1) (Ψ q.1) (F q.2).toModuli
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N))) (𝓡 (moduliDim g N))
          (fun y => (F y).toModuli) q.2 v) -
      connectionForm Q hN (h q.1) (Ψ' q.1) (F q.2).toModuli
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N))) (𝓡 (moduliDim g N))
          (fun y => (F y).toModuli) q.2 v)
  let a : T × EuclideanSpace ℝ (Fin (moduliDim g N)) →
      EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ := fun q =>
    if hq : ∃ A : EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ, ∀ v, A v = b q v then hq.choose
    else 0
  have hab : ∀ {A : EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ} {q}, (∀ v, A v = b q v) →
      a q = A := fun {A q} hA => by
    have hq : ∃ A : EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ, ∀ v, A v = b q v := ⟨A, hA⟩
    simp only [a, dif_pos hq]
    exact ContinuousLinearMap.ext fun v => (hq.choose_spec v).trans (hA v).symm
  have key : ∀ᶠ y in 𝓝 (e x), ∀ z ∈ U, ∀ n : ℕ,
      ∃ A : T × EuclideanSpace ℝ (Fin (moduliDim g N)) →
        EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ, ContDiffAt ℝ n A (z, y) ∧
        a =ᶠ[𝓝 (z, y)] A ∧ (∀ v, A (z, y) v = b (z, y) v) ∧ (n ≠ 0 → ∀ u v,
          fderiv ℝ (fun y => A (z, y)) y u v - fderiv ℝ (fun y => A (z, y)) y v u =
            -(2 * π * Complex.I) * Q.form (F y).toModuli
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N))) (𝓡 (moduliDim g N))
                (fun y => (F y).toModuli) y u)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N))) (𝓡 (moduliDim g N))
                (fun y => (F y).toModuli) y v)) := by
    filter_upwards [hF1, hFO] with y hy hyO z hz n
    obtain ⟨A, hA, hAb, hAd⟩ := exists_contDiffAt_connectionForm_sub Q hN hU hh hs hΨ hΨ' hO h0 hy
      hz hyO n
    exact ⟨A, hA, hAb.mono fun q hq => hab hq, hAb.self_of_nhds, hAd⟩
  obtain ⟨O₁, hO₁, hx₁, s, hs⟩ := exists_isFrameFamily_of_family Q (x₀ := e x) hF1.self_of_nhds
    (D := fun y v => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N))) (𝓡 (moduliDim g N))
      (fun y => (F y).toModuli) y v) (.of_forall fun y v => rfl) hbij (U := U)
    (β := fun t m v => connectionForm Q hN (h t) (Ψ t) m v - connectionForm Q hN (h t) (Ψ' t) m v)
    (a := a) (key.mono fun y hy z hz => contDiffAt_infty.2 fun n => by
      obtain ⟨A, hA, haA, -⟩ := hy z hz n
      exact hA.congr_of_eventuallyEq haA)
    (key.mono fun y hy z hz v => by
      obtain ⟨A, -, haA, hA, -⟩ := hy z hz 0
      rw [haA.self_of_nhds, hA])
    (key.mono fun y hy z hz u v => by
      obtain ⟨A, -, haA, -, hA⟩ := hy z hz 1
      have h1 : (fun y => a (z, y)) =ᶠ[𝓝 y] fun y => A (z, y) :=
        (Continuous.prodMk_right z).continuousAt.eventually haA
      rw [h1.fderiv_eq]
      exact hA one_ne_zero u v)
  exact ⟨O₁, hO₁, hFx ▸ hx₁, s, hs⟩

include hU hh hs hΨ hΨ' h0 in
/-- Along a smooth curve of representations, reducible ones included, the difference of the forms of
the vacua is smooth. -/
theorem exists_contDiffOn_vacuumForm_sub {γ : ℝ → Rep g N} (hγ : IsSmoothCurve γ)
    (hγO : ∀ t, (γ t).toModuli ∈ O) : letI := Q.charted
    ∃ f : T × ℝ → ℂ, ContDiffOn ℝ ∞ f (U ×ˢ univ) ∧
      ∀ z ∈ U, ∀ (γ' : ℝ → IrreducibleRep g N 0) (t : ℝ), (∀ᶠ s in 𝓝 t, (γ' s).1 = γ s) →
        f (z, t) =
          connectionForm Q hN (h z) (Ψ z) (γ' t).toModuli
              (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun s => (γ' s).toModuli) t (1 : ℝ)) -
            connectionForm Q hN (h z) (Ψ' z) (γ' t).toModuli
              (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun s => (γ' s).toModuli) t (1 : ℝ)) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  have hv : ∀ t x i j, ContDiffAt ℝ ∞ (fun t => (γ t).value x i j) t := fun t x i j =>
    (hγ x i j).contDiffAt
  -- the logarithmic derivative of the curve
  let c : ℝ → Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ := fun t x =>
    Matrix.of (fun i j => deriv (fun t => (γ t).value x i j) t) * star ((γ t).value x)
  have hu : ∀ t x, star ((γ t).value x) * (γ t).value x = 1 := fun t x =>
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 ((γ t).1 (some x)).2).1
  have hc : ∀ t x i j, HasLineDerivAt ℝ (fun t => (γ t).value x i j) ((c t x * (γ t).value x) i j) t
      (1 : ℝ) := fun t x i j => by
    simp only [c, mul_assoc, hu, mul_one, Matrix.of_apply]
    have h1 := ((hv t x i j).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
    simpa using h1
  let f : T × ℝ → ℂ := fun q => vacuumForm hN (h q.1) (Ψ q.1) (γ q.2).value (c q.2) -
    vacuumForm hN (h q.1) (Ψ' q.1) (γ q.2).value (c q.2)
  refine ⟨f, fun q hq => ContDiffAt.contDiffWithinAt (contDiffAt_infty.2 fun n => ?_),
    fun z hz γ' t ht => ?_⟩
  · obtain ⟨a, ha, haf, -⟩ := exists_contDiffAt_vacuumForm_sub Q.two_le_genus hN hU hh hs hΨ hΨ'
      hq.1 (ρ := γ) (s₀ := q.2) (.of_forall hv) (fun w hw => h0 q.1 hq.1 _ w hw (hγO _)) n
    refine (ha.clm_apply contDiffAt_const (g := fun _ => (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [haf] with q hq
    exact (hq 1 _ (hc q.2)).symm
  · have hγ' : IsSmoothFamilyAt 𝓘(ℝ) γ' t := fun x i j => by
      refine ((hv t x i j).congr_of_eventuallyEq (ht.mono fun s hs => ?_)).contMDiffAt
      rw [← value_eq_holonomy, hs]
    obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (γ' t)
    obtain ⟨k, hk, hkL, hf⟩ := exists_connectionForm_sub_eq Q hN hh hΨ hΨ' h0 hγ' hz
      (by have := hγO t; rwa [← ht.self_of_nhds] at this) 1 L hL
    have hkc : c t = fun x => k.1 (FreeGroup.of x) := funext fun x => by
      have h1 : c t x * (γ t).value x = k.1 (FreeGroup.of x) * (γ t).value x := by
        ext i j
        refine (hc t x i j).unique ?_
        rw [← ht.self_of_nhds]
        exact (hk x i j).congr_of_eventuallyEq (ht.mono fun s hs => by simp only [hs])
      have h2 : (γ t).value x * star ((γ t).value x) = 1 := mul_eq_one_comm.1 (hu t x)
      simpa only [mul_assoc, h2, mul_one] using congrArg (· * star ((γ t).value x)) h1
    rw [hkL, hf, ← hkc, ht.self_of_nhds]

include hU hh hs hΨ hΨ' hO h0 in
/-- **Frames with the difference of the connection forms of two vacua** of consecutive levels exist
near every class, reducible or not. -/
theorem exists_connectionFrame {x₀ : SpecialUnitaryModuli g N 0} (hx₀ : x₀ ∈ O) :
    ∃ O', IsOpen O' ∧ x₀ ∈ O' ∧ O' ⊆ O ∧ ∃ s, IsFrameFamily Q U O'
      (fun t m v => connectionForm Q hN (h t) (Ψ t) m v - connectionForm Q hN (h t) (Ψ' t) m v) s ∧
      (∀ p, Q.proj p ∈ O' → ContDiffOn ℝ ∞ (fun z => s z p) U) ∧
      ContinuousOn (fun y : T × Q.Total => s y.1 y.2) (U ×ˢ (Q.proj ⁻¹' O')) ∧
      ContinuousOn (fun y : T × Q.Total => fderiv ℝ (fun z => s z y.2) y.1)
        (U ×ˢ (Q.proj ⁻¹' O')) := by
  obtain ⟨O', hO', hx, s, hs', h1, h2, h3⟩ := (LaszloCone.hasConeCharts Q.two_le_genus
    Q.rank_pos).exists_isFrameFamily Q hU hO
      (exists_isFrameFamily_of_irreducible Q hN hU hh hs hΨ hΨ' hO h0)
      (fun γ hγ hγO => exists_contDiffOn_vacuumForm_sub Q hN hU hh hs hΨ hΨ' h0 hγ hγO) hx₀
  have h4 : U ×ˢ (Q.proj ⁻¹' (O' ∩ O)) ⊆ U ×ˢ (Q.proj ⁻¹' O') := fun q hq => ⟨hq.1, hq.2.1⟩
  exact ⟨O' ∩ O, hO'.inter hO, ⟨hx, hx₀⟩, inter_subset_right, s, hs'.mono inter_subset_left,
    fun p hp => h1 p hp.1, h2.mono h4, h3.mono h4⟩

end Family

end FurtherProofs.LaszloSection

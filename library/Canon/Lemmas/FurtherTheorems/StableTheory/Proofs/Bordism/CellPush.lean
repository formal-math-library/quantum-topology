/-
Maps of closed manifolds of dimension up to four pushed off the middle of a cell.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.FibreSurgery
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.LowFilling
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Pushing a map off the middle of a cell

A map of a closed manifold to a space with an open cell is homotopic to one which is smooth near
the preimage of the middle of the cell, with the middle as a regular value.  The preimage is then a
closed manifold with trivial normal bundle.  If its dimension is one, two or three it bounds, and
a surgery along it gives a bordant map which misses the middle of the cell.

## Main results

* `FurtherTheorems.StableTheory.exists_regularValue`: Sard's theorem for closed manifolds.
* `FurtherTheorems.StableTheory.exists_homotopic_regular`: the middle of the cell as a regular value.
* `FurtherTheorems.StableTheory.exists_isBordantMap_forall_ne`: the surgery.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB MeasureTheory

noncomputable section

namespace FurtherTheorems.StableTheory

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- **Sard's theorem** for a closed manifold: a smooth map to a vector space has regular values in
every nonempty open set. -/
theorem exists_regularValue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) {U : Set V} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ v ∈ U, ∀ x, f x = v → Surjective (mfderiv I 𝓘(ℝ, V) f x) := by
  borelize V
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (chartAt H x).source) fun x => chart_source_mem_nhds H x
  let C : M → Set V := fun x₀ => (f ∘ (extChartAt I x₀).symm) ''
    {z | z ∈ (extChartAt I x₀).target ∧ ¬ Surjective (fderiv ℝ (f ∘ (extChartAt I x₀).symm) z)}
  have hfc : ∀ x₀, ContDiffOn ℝ ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target := fun x₀ =>
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hnull : (Measure.addHaar (G := V)) (⋃ x₀ ∈ s, C x₀) = 0 :=
    (measure_biUnion_null_iff hs).2 fun x₀ _ =>
      FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero _
        (r := finrank ℝ E + 1) (by omega) (by omega) (isOpen_extChartAt_target x₀)
        ((hfc x₀).of_le (by exact_mod_cast le_top))
  obtain ⟨v, hvU, hv⟩ : ∃ v ∈ U, v ∉ ⋃ x₀ ∈ s, C x₀ := by
    by_contra! h
    exact (hU.measure_pos _ hne).ne' (measure_mono_null h hnull)
  refine ⟨v, hvU, fun x hx w => ?_⟩
  obtain ⟨x₀, hx₀, hxs⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ ⋃ x ∈ s, (chartAt H x).source)
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hz := (extChartAt I x₀).map_source hx'
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ x) = x := (extChartAt I x₀).left_inv hx'
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)
  have hsur : Surjective (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
    by_contra h
    exact hv (mem_iUnion₂.2 ⟨x₀, hx₀, _, ⟨hz, h⟩, (congrArg f hleft).trans hx⟩)
  obtain ⟨u, hu⟩ := hsur w
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hf.mdifferentiableAt (by simp)) hsymm, hleft] at hu
  exact ⟨_, hu⟩

/-- **A map to a space with an open cell is homotopic to one which is smooth near the preimage of
the middle of the cell**, with the middle as a regular value. -/
theorem exists_homotopic_regular [T2Space M] {k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {Φ : (Fin k → ℝ) → Y} (hΦ : Topology.IsOpenEmbedding Φ) (f : C(M, Y)) :
    ∃ (f' : C(M, Y)) (ψ : M → Fin k → ℝ) (W : Set M), f.Homotopic f' ∧
      ContMDiff I 𝓘(ℝ, Fin k → ℝ) ∞ ψ ∧
      (∀ x, ψ x = 0 → Surjective (mfderiv I 𝓘(ℝ, Fin k → ℝ) ψ x)) ∧ IsOpen W ∧
      (∀ x ∈ W, f' x = Φ (ψ x)) ∧ ∀ x v, f' x = Φ v → ‖v‖ ≤ 1 / 2 → x ∈ W := by
  classical
  let V := Fin k → ℝ
  let inv : Y → V := invFun Φ
  have hinv : ∀ v, inv (Φ v) = v := leftInverse_invFun hΦ.injective
  let U : Set M := f ⁻¹' range Φ
  have hU : IsOpen U := hΦ.isOpen_range.preimage f.continuous
  let φ : M → V := fun x => inv (f x)
  have hφf : ∀ x ∈ U, Φ (φ x) = f x := fun x ⟨v, hv⟩ => by
    show Φ (inv (f x)) = f x
    rw [← hv, hinv]
  have hinvc : ContinuousOn inv (range Φ) := fun y ⟨v, hv⟩ => by
    have h := (hΦ.continuousAt_iff (f := Φ) (g := inv) (x := v)).1
      (by rw [show inv ∘ Φ = id from funext hinv]; exact continuousAt_id)
    exact hv ▸ h.continuousWithinAt
  have hφ : ContinuousOn φ U := hinvc.comp f.continuous.continuousOn fun _ h => h
  -- the function to the cell, extended and made smooth
  let A : Set M := f ⁻¹' (Φ '' Metric.closedBall 0 3)
  have hA : IsClosed A :=
    ((isCompact_closedBall (0 : V) 3).image hΦ.continuous).isClosed.preimage f.continuous
  have hAU : A ⊆ U := fun x ⟨v, _, hv⟩ => ⟨v, hv⟩
  obtain ⟨φ₁, hφ₁⟩ := ContinuousMap.exists_restrict_eq hA
    (⟨A.domRestrict φ, continuousOn_iff_continuous_domRestrict.1 (hφ.mono hAU)⟩ : C(A, V))
  have hφ₁' : ∀ x ∈ A, φ₁ x = φ x := fun x hx => DFunLike.congr_fun hφ₁ ⟨x, hx⟩
  obtain ⟨ψ₀, hψ₀, -⟩ := φ₁.continuous.exists_contMDiff_approx I ⊤ (ε := fun _ => (1 / 8 : ℝ))
    continuous_const fun _ => by norm_num
  obtain ⟨w, hw, hwr⟩ := exists_regularValue ψ₀.contMDiff
    (Metric.isOpen_ball (x := (0 : V)) (ε := 1 / 8)) ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let ψ : M → V := fun x => ψ₀ x - w
  have hψφ : ∀ x ∈ A, ‖ψ x - φ x‖ ≤ 1 / 4 := fun x hx => by
    have h1 : ‖ψ₀ x - φ₁ x‖ < 1 / 8 := by simpa [dist_eq_norm] using hψ₀ x
    have h2 : ‖w‖ < 1 / 8 := by simpa using hw
    rw [show ψ x - φ x = (ψ₀ x - φ₁ x) - w by rw [hφ₁' x hx]; simp only [ψ]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the homotopy
  let lam : V → ℝ := fun v => max 0 (min 1 (2 - ‖v‖))
  have hlam : Continuous lam :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hlam0 : ∀ v, 2 ≤ ‖v‖ → lam v = 0 := fun v hv =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hlam1 : ∀ v, ‖v‖ ≤ 1 → lam v = 1 := fun v hv => by
    show max 0 (min 1 (2 - ‖v‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hlamI : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let move : unitInterval × M → V := fun p =>
    φ p.2 + ((p.1 : ℝ) * lam (φ p.2)) • (ψ p.2 - φ p.2)
  let F : unitInterval × M → Y := fun p => if p.2 ∈ U then Φ (move p) else f p.2
  have hψc : Continuous ψ := ψ₀.contMDiff.continuous.sub continuous_const
  have hUo : IsOpen {p : unitInterval × M | p.2 ∈ U} := hU.preimage continuous_snd
  have hmove : ContinuousOn move {p | p.2 ∈ U} := by
    have h1 : ContinuousOn (fun p : unitInterval × M => φ p.2) {p | p.2 ∈ U} :=
      hφ.comp continuous_snd.continuousOn fun _ h => h
    exact h1.add (((continuous_subtype_val.comp continuous_fst).continuousOn.mul
      (hlam.comp_continuousOn h1)).smul ((hψc.comp continuous_snd).continuousOn.sub h1))
  let B : Set M := f ⁻¹' (Φ '' Metric.closedBall 0 2)
  have hB : IsClosed B :=
    ((isCompact_closedBall (0 : V) 2).image hΦ.continuous).isClosed.preimage f.continuous
  have hFB : ∀ p : unitInterval × M, p.2 ∉ B → F p = f p.2 := fun p hp => by
    by_cases h : p.2 ∈ U
    · have h2 : 2 ≤ ‖φ p.2‖ := le_of_lt (not_le.1 fun h3 => hp
        ⟨φ p.2, by simpa using h3, hφf _ h⟩)
      show (if p.2 ∈ U then Φ (move p) else f p.2) = _
      rw [if_pos h, show move p = φ p.2 by simp [move, hlam0 _ h2], hφf _ h]
    · exact if_neg h
  have hF : Continuous F := continuous_iff_continuousAt.2 fun p => by
    by_cases h : p.2 ∈ U
    · refine (hΦ.continuous.continuousAt.comp (hmove.continuousAt (hUo.mem_nhds h))).congr ?_
      filter_upwards [hUo.mem_nhds h] with q hq
      exact (if_pos hq).symm
    · have hpB : p.2 ∉ B := fun ⟨v, _, hv⟩ => h ⟨v, hv⟩
      refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(hB.isOpen_compl.preimage continuous_snd).mem_nhds hpB] with q hq
      exact (hFB q hq).symm
  have hF0 : ∀ x, F (0, x) = f x := fun x => by
    by_cases h : x ∈ U
    · show (if x ∈ U then Φ (move (0, x)) else f x) = _
      rw [if_pos h, show move (0, x) = φ x by simp [move], hφf _ h]
    · exact if_neg h
  let W : Set M := f ⁻¹' (Φ '' Metric.ball 0 1)
  refine ⟨⟨fun x => F (1, x), hF.comp (continuous_const.prodMk continuous_id)⟩, ψ, W,
    ⟨⟨⟨F, hF⟩, hF0, fun _ => rfl⟩⟩, ψ₀.contMDiff.sub contMDiff_const, fun x hx => ?_,
    (hΦ.isOpenMap _ Metric.isOpen_ball).preimage f.continuous, fun x hx => ?_, fun x v hx hv => ?_⟩
  · obtain hd := ((hasFDerivAt_id (𝕜 := ℝ) (ψ₀ x)).sub_const w).hasMFDerivAt.comp x
      (ψ₀.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    intro u
    obtain ⟨z, hz⟩ := hwr x (sub_eq_zero.1 hx) u
    exact ⟨z, (congrArg (fun L => L z) hd.mfderiv).trans hz⟩
  · obtain ⟨v, hv, hvx⟩ := hx
    have hxU : x ∈ U := ⟨v, hvx⟩
    have hv1 : φ x = v := by
      show inv (f x) = v
      rw [← hvx, hinv]
    show (if x ∈ U then Φ (move (1, x)) else f x) = Φ (ψ x)
    rw [if_pos hxU]
    refine congrArg Φ ?_
    show φ x + (((1 : unitInterval) : ℝ) * lam (φ x)) • (ψ x - φ x) = ψ x
    rw [hlam1 _ (by rw [hv1]; exact (mem_ball_zero_iff.1 hv).le), Icc.coe_one, mul_one, one_smul,
      add_sub_cancel]
  · have hxU : x ∈ U := by_contra fun h => h ⟨v, (hx.symm.trans (if_neg h) :)⟩
    have h1 : φ x + lam (φ x) • (ψ x - φ x) = v := hΦ.injective (by
      have h2 : F (1, x) = Φ (move (1, x)) := if_pos hxU
      have h3 : move (1, x) = φ x + lam (φ x) • (ψ x - φ x) := by simp [move]
      rw [← h3, ← h2]
      exact hx)
    refine ⟨φ x, mem_ball_zero_iff.2 (not_le.1 fun h => ?_), hφf x hxU⟩
    rcases le_total 2 ‖φ x‖ with h2 | h2
    · rw [hlam0 _ h2, zero_smul, add_zero] at h1
      rw [h1] at h2
      linarith
    · have hxA : x ∈ A := ⟨φ x, by simpa using h2.trans (by norm_num), hφf x hxU⟩
      have h3 : ‖lam (φ x) • (ψ x - φ x)‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (hlamI _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hlamI _).2).trans (hψφ x hxA)
      have h4 : φ x = v - lam (φ x) • (ψ x - φ x) := eq_sub_of_add_eq h1
      have h5 : ‖φ x‖ ≤ ‖v‖ + ‖lam (φ x) • (ψ x - φ x)‖ :=
        (congrArg norm h4).le.trans (norm_sub_le _ _)
      linarith

end Regular

/-- **Pushing a map off the middle of a cell.**  A map of a closed oriented manifold to a space with
an open cell, of codimension one, two or three in the manifold, is bordant to a map which misses
the middle of the cell. -/
theorem exists_isBordantMap_forall_ne {k q m : ℕ} (hkq : k + q = m) (h₁ : 1 ≤ q) (h₂ : q ≤ 3)
    (N : ClosedOrientedManifold m) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {Φ : (Fin k → ℝ) → Y} (hΦ : Topology.IsOpenEmbedding Φ) (f : C(N.carrier, Y)) :
    ∃ (L : ClosedOrientedManifold m) (f₁ : C(L.carrier, Y)), IsBordantMap f f₁ ∧
      ∀ l, f₁ l ≠ Φ 0 := by
  obtain ⟨f', ψ, W, hff', hψ, hψr, hW, hWf', hW'⟩ := exists_homotopic_regular (I := 𝓡 m) hΦ f
  let M₀ : TopologicalSpace.Opens N.carrier := ⟨W, hW⟩
  let g : Fin k → M₀ → ℝ := fun l x => ψ x l
  have hval : ∀ x : M₀, IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ (Subtype.val : M₀ → N.carrier) x :=
    Manifold.isLocalDiffeomorph_subtype_val M₀
  have hψl : ∀ l, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ fun x => ψ x l := contMDiff_pi_space.1 hψ
  have hreg : Manifold.IsRegularZeroSet (𝓡 m) q g := by
    refine ⟨fun l x => (hψl l _).comp x (hval x).contMDiffAt,
      fun x _ => BoundarylessManifold.isInteriorPoint, by simp; omega, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hψr x (funext hx) w
    obtain ⟨u, hu⟩ := ((hval x).bijective_mfderiv (by simp)).2 v
    refine ⟨u, fun l => ?_⟩
    have h1 : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun x => ψ x l) x (mfderiv (𝓡 m) (𝓡 m)
        (Subtype.val : M₀ → N.carrier) x u) = w l := by
      have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) l).hasFDerivAt
        (x := ψ x)).hasMFDerivAt.comp (x : N.carrier) (hψ.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [hu]
      exact (congrArg (fun L => L v) h2.mfderiv).trans (congrFun hv l)
    exact (congrArg (fun L => L u) (mfderiv_comp x ((hψl l).mdifferentiableAt (by simp))
      ((hval x).mdifferentiableAt (by simp)))).trans h1
  have hK : IsCompact {x | ∀ l, |g l x| ≤ 1 / 2} := by
    refine Subtype.isCompact_iff.2 ?_
    have h : IsClosed (f' ⁻¹' (Φ '' Metric.closedBall 0 (1 / 2))) :=
      ((isCompact_closedBall _ _).image hΦ.continuous).isClosed.preimage f'.continuous
    convert h.isCompact using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ψ y, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 hy),
        (hWf' y y.2).symm⟩
    · rintro ⟨v, hv, hvx⟩
      have hv' := mem_closedBall_zero_iff.1 hv
      have hx := hW' x v hvx.symm hv'
      have h1 : ψ x = v := hΦ.injective ((hWf' x hx).symm.trans hvx.symm)
      exact ⟨⟨x, hx⟩, fun l => (congrArg (fun u => |u l|) h1).le.trans
        ((norm_le_pi_norm v l).trans hv'), rfl⟩
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) N.carrier
  have : LocallyCompactSpace N.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) N.carrier
  have : LocallyCompactSpace M₀ := M₀.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace M₀ := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ := hreg.chartedSpace
  have := hreg.isManifold
  obtain ⟨δ, T, hδ, hδ₀, -, hT0, hTd, hTi, -, hTg⟩ := hreg.exists_tube (by norm_num) hK
    fun x _ => BoundarylessManifold.isInteriorPoint
  have hZc : IsCompact (Manifold.zeroSet g) :=
    hK.of_isClosed_subset hreg.isClosed fun x hx l => by
      rw [show g l x = 0 from hx l, abs_zero]
      norm_num
  have : CompactSpace (Manifold.zeroSet g) := isCompact_iff_compactSpace.1 hZc
  have : LocallyConnectedSpace (Manifold.zeroSet g) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin q)) (Manifold.zeroSet g)
  have : IsManifold (𝓡 m) 1 N.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hTd' : ∀ p, (∀ l, |p.1 l| < δ) → IsLocalDiffeomorphAt
      (𝓘(ℝ, Fin k → ℝ).prod (𝓡 q)) (𝓡 m) ∞ (fun p => (T p : N.carrier)) p := fun p hp =>
    IsLocalDiffeomorphAt.comp (𝓡 m) N.carrier (hTd p hp) (hval (T p))
  let w := Manifold.Orientation.ofModel 𝓘(ℝ, Fin k → ℝ) (Module.finBasis ℝ (Fin k → ℝ)).orientation
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod N.orientation w hδ hTd'
  let F : ClosedOrientedManifold q := { carrier := Manifold.zeroSet g, orientation := R }
  obtain ⟨L, f₁, hf₁, hr⟩ := exists_isBordantMap_cubeSurgery hkq N F w
    (fun p => (T p : N.carrier)) hδ (fun p hp p' hp' h => hTi hp hp' (Subtype.val_injective h)) hTd'
    hR f' (ContinuousMap.const _ PUnit.unit) (isEndExtendable_punit h₁ h₂ F _)
    ⟨fun y => Φ y.1, hΦ.continuous.comp continuous_fst⟩
    fun p hp => (hWf' _ (T p).2).trans (congrArg Φ (funext (hTg p hp)))
  refine ⟨L, f₁, (IsBordantMap.of_homotopic hff').trans hf₁, fun l hl => ?_⟩
  rcases hr (mem_range_self l) with ⟨x, hx, hxl⟩ | ⟨y, hy, hyl⟩
  · have hx0 : f' x = Φ 0 := hxl.trans hl
    have hxW := hW' x 0 hx0 (by norm_num)
    have h0 : ψ x = 0 := hΦ.injective ((hWf' x hxW).symm.trans hx0)
    exact hx ⟨(0, ⟨⟨x, hxW⟩, fun l => congrFun h0 l⟩), rfl, congrArg Subtype.val (hT0 _)⟩
  · exact hy.1 (hΦ.injective (hyl.trans hl))

end FurtherTheorems.StableTheory

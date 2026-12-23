/-
Solutions with compact support along regular trajectories.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularOnto
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.CompactSolutions

/-!
# Solutions along regular trajectories

Let two critical points be non-degenerate.  Along each regular trajectory between them, and for all
weights below one bound, each family of forms with compact support is the linearised equation of a
path of pairs with compact support, up to an error as small as we please, and the norm of class
`L²_1` of this path is bounded.  Conversely a trajectory is regular if no decaying family of forms
is orthogonal to the linearised equation.

## Main results

* `FarTopology.InstantonClosed.exists_compactSolution_of_isRegular`: **the solutions.**
* `FarTopology.InstantonClosed.isRegular_of_forall_orthogonal`: **the converse.**
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A symmetric operator with an eigenbasis without the eigenvalue zero is injective. -/
theorem injective_of_eigenBasis {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : T.IsSymmetric) {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)}
    {ev : ι → S} {lam : ι → ℝ} (hb : ∀ k, (ev k : Completion S) = b k)
    (heig : ∀ k, T (ev k) = lam k • ev k)
    (hne : ∀ k, lam k ≠ 0) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => Completion.coe_eq_zero_iff.1
    ((b.repr.map_eq_zero_iff).1 (lp.ext (funext fun k => ?_)))
  rw [HilbertBasis.repr_apply_apply, ← hb k, Completion.inner_coe]
  refine (mul_eq_zero.1 ?_).resolve_left (hne k)
  rw [← real_inner_smul_left, ← heig, hT, hu, inner_zero_right]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β : Form M}

/-- Small shifts of the functions leave no kernel at a non-degenerate point. -/
private theorem exists_injective {c : Form M} (hc : IsConnection c) (hn : IsNondegenerate P π c) :
    ∃ μ > 0, ∀ s, s ≠ 0 → |s| < μ → Function.Injective (shiftedHessianEnd P π hc s 0) := by
  obtain ⟨μ, hμ, h⟩ := exists_shiftedEndBasis P π hc hn
  refine ⟨μ, hμ, fun s hs hs' => ?_⟩
  obtain ⟨ι, b, ev, lam, hb, heig, hgap, -⟩ := h s 0 |s| le_rfl (by simp)
  refine injective_of_eigenBasis ((solvableOperator_hessianEnd P π hc).isSymmetric.add
    ((isSymmetric_functionEnd.smul (RCLike.conj_to_real)).add
      (isSymmetric_formPart.smul (RCLike.conj_to_real)))) hb heig fun k h0 => ?_
  rcases hgap k with h1 | h1
  · exact hs (h1 ▸ h0)
  · rw [h0, abs_zero] at h1
    linarith

/-- One shift for both ends. -/
private theorem exists_shift (hα : IsConnection α) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) :
    ∃ r > 0, Function.Injective (shiftedHessianEnd P π hα (2 * r) 0) ∧
      Function.Injective (shiftedHessianEnd P π hβ (-2 * r) 0) := by
  obtain ⟨μ, hμ, hinjα⟩ := exists_injective hα hαn
  obtain ⟨ν, hν, hinjβ⟩ := exists_injective hβ hβn
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ r < min (μ / 2) (ν / 2) := exists_between (by positivity)
  simp only [lt_min_iff] at hr'
  exact ⟨r, hr, hinjα (2 * r) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith),
    hinjβ (-2 * r) (by simp [hr.ne']) (by rw [abs_of_neg (by linarith)]; linarith)⟩

variable [ConnectedSpace M]

/-- **Solutions with compact support** along regular trajectories, up to a small error, for all
small weights. -/
theorem exists_compactSolution_of_isRegular (hα : IsConnection α) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) :
    ∃ ε > 0, ∀ {A : ℝ → Form M}, IsFlowLine P π α β A → IsRegular P π A →
      ∀ {a b : ℝ}, 0 ≤ a → a < ε → 0 ≤ b → b < ε → ∃ L, 0 ≤ L ∧
        ∀ {w : PairPath M} (hw : IsBddPairPath e w), HasCompactSupport w → ∀ η > 0,
          ∃ (u r : PairPath M) (hu : IsBddPairPath e u) (hr : IsBddPairPath e r),
            HasCompactSupport u ∧ HasCompactSupport r ∧
            (∀ t, (linearizedOperator P π A u t).2 = (w t + r t).2) ∧
            mass (smallWeight a b) hr.fieldPath ≤ η * mass (smallWeight a b) hw.fieldPath ∧
            ∫ t, Real.exp (smallWeight a b t) ^ 2 * (‖hu.fieldPath t‖ ^ 2 +
              (‖hu.timeDeriv.fieldPath t‖ ^ 2 + ‖extendedHessianEnd hα (hu.fieldPath t)‖ ^ 2)) ≤
                L * mass (smallWeight a b) hw.fieldPath := by
  obtain ⟨r, hr, hm, hp⟩ := exists_shift hα hβ hαn hβn
  obtain ⟨Bp, hBp, hBps, ι, b₀, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_shiftedEnd P π hα hβ hβn _ _ hp
  obtain ⟨Bm, hBm, hBms, ι', b₀', ev', lam', hb', hAe', hne', hfin'⟩ :=
    exists_shiftedEnd P π hα hα hαn _ _ hm
  obtain ⟨μp, hμp, hgap⟩ := exists_gap hne hfin
  obtain ⟨μm, hμm, hgap'⟩ := exists_gap hne' hfin'
  have hsymm : ∀ φ ψ : PairFields e,
      ⟪(-(toCompletion ∘ₗ extendedHessianEnd (e := e) hα)) φ, toCompletion ψ⟫ =
        ⟪toCompletion φ, (-(toCompletion ∘ₗ extendedHessianEnd (e := e) hα)) ψ⟫ := fun φ ψ => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hα φ ψ]
  have hgp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) Bp μp := by
    simpa using isEndGap_of_eigenbasis hb hAe hsymm hBps hfin hμp 0 fun k => by simpa using hgap k
  have hgm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) Bm μm := by
    simpa using isEndGap_of_eigenbasis hb' hAe' hsymm hBms hfin' hμm 0 fun k => by
      simpa using hgap' k
  refine ⟨min μp μm, lt_min hμp hμm, fun {A} h hreg {a b} ha ha' hb0 hb0' => ?_⟩
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα hβ hα) hd (fun j => isBddSmooth_const (0 : ℝ) j)
  obtain ⟨κ, hκ, C, hlp, hlm⟩ := exists_velocityTerm_sub_le h hα hβ hB (exists_rate_tanh r)
  have hsq := hasSquareSolutions_smallWeight hsymm hκ hBps hb hAe hfin
    (fun k => (min_le_left μp μm).trans (hgap k)) (hlp Bp hBp) hBms hb' hAe' hfin'
    (fun k => (min_le_right μp μm).trans (hgap' k)) (hlm Bm hBm) (Submodule.eq_top_iff'.2
      ((isRegular_iff_forall_exists_isWeak h hα hβ hB (exists_rate_tanh r) hαn hβn
        (exists_damping_tanh hr.le) hm hp).1 hreg)) ha ha' hb0 hb0'
  obtain ⟨N, hN, hsol⟩ := hsq.exists_isWeak ha hb0
  obtain ⟨L, hL, hex⟩ := hB.exists_compactSolution hα
    (D := fun u t => linearizedOperator P π A u t - ((-2 * r * Real.tanh t) • (u t).1, 0))
    (fun u t => Eq.symm <|
      toPair_velocityTerm_smoothField (p := fun t => -2 * r * Real.tanh t) h hα u t)
    hκ (hlp Bp hBp) (hlm Bm hBm) hgp hgm
    (hasDerivAt_smallWeight a b) (continuous_smallRate a b) (abs_smallRate_le ha hb0) hN hsol
  refine ⟨L, hL, fun {w} hw hs η hη => ?_⟩
  obtain ⟨u, r', hu, hr', hus, hrs, hD, h1, h2⟩ := hex hw hs η hη
  refine ⟨u, r', hu, hr', hus, hrs, fun t => ?_, h1, h2⟩
  have h3 := congrArg Prod.snd (congrFun hD t)
  simpa using h3

/-- **The converse.**  A trajectory is regular if no decaying family of forms is orthogonal to the
linearised equation. -/
theorem isRegular_of_forall_orthogonal {A : ℝ → Form M} (h : IsFlowLine P π α β A)
    (hα : IsConnection α) (hβ : IsConnection β) (hαn : IsNondegenerate P π α)
    (hβn : IsNondegenerate P π β)
    (H : ∀ c ∈ sections e, (∀ t, (c t).1 = 0) →
      (∀ u ∈ sections e, ∫ t, l2Inner e (linearizedOperator P π A u t).2 (c t).2 = 0) → c = 0) :
    IsRegular P π A := by
  obtain ⟨r, hr, hm, hp⟩ := exists_shift hα hβ hαn hβn
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα hβ hα) hd (fun j => isBddSmooth_const (0 : ℝ) j)
  refine (isRegular_iff_forall_exists_isWeak h hα hβ hB (exists_rate_tanh r) hαn hβn
    (exists_damping_tanh hr.le) hm hp).2 fun f =>
      exists_isWeak_of_adjoint_eq_zero h hα hβ hB (exists_rate_tanh r) hαn hβn
        (exists_damping_tanh hr.le) hm hp (fun c hc hc1 _ _ hkill t => ?_) f
  set D : PairPath M → PairPath M := fun u t =>
    linearizedOperator P π A u t - ((-2 * r * Real.tanh t) • (u t).1, 0)
  have hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P π hα h.1 (fun t => -2 * r * Real.tanh t) 0 t (smoothField e u t) -
        extendedHessianEnd hα (smoothField e u t)) :=
    fun u t => Eq.symm <|
      toPair_velocityTerm_smoothField (p := fun t => -2 * r * Real.tanh t) h hα u t
  have hc0 : (c : PairPath M) = 0 := H c hc hc1 fun u hu => by
    have hus : u ∈ sectionsSubmodule e := (Set.ext_iff.1 coe_sectionsSubmodule u).2 hu
    have hws := hB.maps_sections hα hD u hus
    refine (integral_congr_ae (.of_forall fun t => ?_)).trans
      (hkill _ _ (hB.isWeak_boundedFields hα hD (u := ⟨u, hus⟩) (f := ⟨_, hws⟩) rfl))
    show _ = ⟪(smoothField e ⟨_, sectionsSubmodule_le_smoothPaths hws⟩ t :
      Completion (PairFields e)), _⟫
    rw [Completion.inner_coe, inner_eq_integral_pairInner, toPair_smoothField, toPair_smoothField,
      integral_pairInner_zero_fst (hc1 t)]
    exact congrArg (l2Inner e · _) (sub_zero _).symm
  exact toPair_injective (by rw [toPair_smoothField, hc0, map_zero]; rfl)

end FarTopology.InstantonClosed

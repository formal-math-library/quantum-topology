/-
Stokes' theorem for forms with compact support on the solutions with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MetricStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveCharts

/-!
# Stokes' theorem on the space of solutions

Two positive parametrisations of the solutions differ by a map with positive determinants.  Basic
forms give forms on the parameters which correspond to each other.  So the integral of the
derivative of a basic form is zero if the form vanishes at all solutions whose orbits are not in a
compact set.

## Main result

* `QuaternionBundle.Ends.IsRegularUpTo.integral_eq_zero_of_isCompact`: Stokes' theorem.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Alternating maps which vanish on certain vectors. -/
private theorem alternatingMap_add_eq {X : Type*} [AddCommGroup X] [Module ℝ X] {l : ℕ}
    (f : X [⋀^Fin l]→ₗ[ℝ] ℝ) {a c : Fin l → X} (h : ∀ y i, y i = c i → f y = 0) :
    f (a + c) = f a := by
  classical
  have h1 := f.toMultilinearMap.map_add_univ a c
  refine h1.trans ((Finset.sum_eq_single Finset.univ (fun s _ hs => ?_) (by simp)).trans ?_)
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! h2
      exact hs (Finset.eq_univ_of_forall h2)
    exact h _ i (Finset.piecewise_eq_of_notMem _ _ _ hi)
  · rw [Finset.piecewise_univ]
    rfl

/-- The determinant of a change of positive parametrisations. -/
private theorem det_pos {a a' d δ : ℝ} {σ σ' : ℤ} (h : σ * |a| = a) (h' : σ' * |a'| = a')
    (hδ : |δ| = 1) (hσ : σ' = SignType.sign δ * σ) (hd : a' * d = δ * a) (ha : a ≠ 0)
    (ha' : a' ≠ 0) : 0 < d ∧ |a| = d * |a'| := by
  have h1 : ((SignType.sign δ : ℤ) : ℝ) = δ := by
    rcases eq_or_eq_neg_of_abs_eq hδ with rfl | rfl <;> simp
  have h2 : δ * σ ≠ 0 := mul_ne_zero (fun h => by simp [h] at hδ) fun h0 => ha (by
    rw [← h, h0, zero_mul])
  have h3 : |a| = d * |a'| := mul_left_cancel₀ h2 (by
    rw [← h, ← h', hσ, Int.cast_mul, h1] at hd
    linear_combination -hd)
  have h4 := abs_pos.2 ha'
  exact ⟨pos_of_mul_pos_left (h3 ▸ abs_pos.2 ha) h4.le, h3⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K] {k l : ℕ}
  {V V' : Set (EuclideanSpace ℝ (Fin k))}
  {γ γ' : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K} {s t : EuclideanSpace ℝ (Fin k)}

/-- The tangent vector with given coordinates. -/
private def frameVector (P : Perturbation F) (A : M → FormSpace) (v : EuclideanSpace ℝ (Fin k)) :
    M → FormSpace := ∑ i, v i • (Problem.direction (P.problem.frameAt ((), A) k i)).2

omit [SigmaCompactSpace M] in
/-- The pull-back of a form which vanishes on covariant derivatives. -/
private theorem pullback_eq (h : Problem.IsSmoothChart (P := P.problem) (k := k) V γ) (hs : s ∈ V)
    {Ω : SectionForm M FormSpace l} {𝒟 : Set (M → FormSpace)} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : (γ s).field ∈ 𝒟) (v : Fin l → EuclideanSpace ℝ (Fin k)) :
    Ω.pullback (fun u => (γ u).field) s v =
      Ω (γ s).field fun i => frameVector P (γ s).field (Problem.transition γ s (v i)) := by
  choose ξ hξ hξ0 h1 using fun i => h.exists_gaugePart s hs (v i)
  refine Eq.trans (congrArg (Ω (γ s).field) (funext fun i => ?_))
    (alternatingMap_add_eq (Ω (γ s).field) (c := fun i => F.covForm (γ s).field (ξ i)) fun y i hy =>
      hΩ.apply_eq_zero h𝒟 (γ s).isSolution.isField.1 (hξ i) (hξ0 i) hy)
  refine (congrArg Prod.snd (h1 i)).trans ?_
  rw [Prod.snd_add, Prod.snd_sum]
  rfl

/-- **Changes of positive parametrisations** have positive determinants, and the densities and the
forms correspond to each other. -/
private theorem exists_change {C : ℝ≥0} {S 𝒟 : Set (M → FormSpace)}
    (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field)
    (hC : F.imaginaryForms.IsEmbedded C) (hfirst : ∀ z : P.problem.SolutionSpace K, ∀ c : ℝ≥0,
      0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : F.boundedGaugeGroup, g • p.1 = p.2) →
        ENNReal.ofReal ‖Problem.coordinates k z p.1 - Problem.coordinates k z p.2‖ ≤
          c * (edist p.1 z + edist p.2 z))
    {o : (P.family Unit).Signs S} (ho : o.IsInvariant) (hK : ∀ z ∈ K, z.2 ∈ S)
    (h : Problem.IsPositiveChart (P := P.problem) (k := k) o.sgn V γ)
    (h' : Problem.IsPositiveChart (P := P.problem) (k := k) o.sgn V' γ') (hs : s ∈ V) (ht : t ∈ V')
    (hst : (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk (γ' t))
    {Ω : SectionForm M FormSpace l} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : ∀ z : P.problem.SolutionSpace K, z.field ∈ 𝒟) :
    ∃ (θ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (θ' : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)), θ s = t ∧
        HasFDerivAt θ θ' s ∧ (∀ᶠ u in 𝓝 s,
          (OrbitSpace.mk (γ' (θ u)) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk (γ u)) ∧
        0 < θ'.det ∧ orbitDensity (Problem.coordinates k) γ s =
          θ'.det * orbitDensity (Problem.coordinates k) γ' t ∧
        Ω.pullback (fun u => (γ u).field) s =
          (Ω.pullback (fun u => (γ' u).field) t).compContinuousLinearMap θ' := by
  obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 hst
  obtain ⟨R, hR⟩ := Perturbation.exists_isFrameChange (hreg (γ s)) (γ s).isSolution.isField hC g
  have hcoord : ∀ᶠ y in 𝓝 (γ s), Problem.coordinates k (g • γ s) (g • y) =
      R (Problem.coordinates k (γ s) y) := by
    filter_upwards [Metric.eball_mem_nhds (γ s) ENNReal.zero_lt_top] with y hy
    have h1 : edist (γ s) y ≠ ⊤ := by
      rw [edist_comm]
      exact hy.ne
    rw [Perturbation.coordinates_eq h1, Perturbation.coordinates_eq (by rwa [edist_smul_left]),
      ← innerCoordinates_apply, ← innerCoordinates_apply, ← hR.innerCoordinates_eq,
      Problem.SolutionSpace.field_smul, Problem.SolutionSpace.field_smul,
      QuaternionBundle.difference_gaugeTransform]
  obtain ⟨θ, θ', h1, h2, h3, h4⟩ := IsOrbitChart.exists_change
    (fun g y y' => edist_smul_left g y y') hfirst h.toIsOrbitChart h'.toIsOrbitChart hs ht hg hcoord
  have hdet : (Problem.transition γ' t).det * θ'.det =
      LinearMap.det R.toLinearEquiv.toLinearMap * (Problem.transition γ s).det :=
    (LinearMap.det_comp _ _).symm.trans ((congrArg ContinuousLinearMap.det h4).trans
      (LinearMap.det_comp _ _))
  have hfield : (γ' t).field = F.gaugeTransform (fun x => (g.1.1 x)⁻¹) (γ s).field :=
    (congrArg Problem.SolutionSpace.field hg).symm
  obtain ⟨h5, h6⟩ := det_pos (h.sgn_mul_abs_det s hs) (h'.sgn_mul_abs_det t ht)
    (δ := LinearMap.det R.toLinearEquiv.toLinearMap) (by
      rw [← LinearMap.normDet_eq_abs_det]
      exact R.toLinearIsometry.normDet_eq_one)
    (by
      have h7 := hR.sgn_eq (hreg (γ s)) (γ s).isSolution.isField hC ho (hK _ (γ s).mem)
        (hfield ▸ hK _ (γ' t).mem)
      rw [← hfield] at h7
      exact h7) hdet (h.det_transition_ne_zero hs) (h'.det_transition_ne_zero ht)
  refine ⟨θ, θ', h1, h2, h3.mono fun u hu => OrbitSpace.mk_eq_iff.2 hu.2, h5, h6, ?_⟩
  ext v
  rw [pullback_eq h.toIsSmoothChart hs hΩ (h𝒟 _),
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    pullback_eq h'.toIsSmoothChart ht hΩ (h𝒟 _)]
  have h7 (i : Fin l) : frameVector P (γ' t).field (Problem.transition γ' t (θ' (v i))) =
      QuaternionBundle.conjForm (fun x => (g.1.1 x)⁻¹)
        (frameVector P (γ s).field (Problem.transition γ s (v i))) := by
    rw [hfield, show Problem.transition γ' t (θ' (v i)) = R (Problem.transition γ s (v i)) from
      DFunLike.congr_fun h4 (v i)]
    exact hR.sum_eq _
  refine (hΩ.apply_gaugeTransform (h𝒟 _) (γ s).isSolution.isField.1
    (QuaternionBundle.inv_mem_gaugeGroup g.1.2) fun i => ?_).symm.trans ?_
  · have h8 : frameVector P (γ s).field (Problem.transition γ s (v i)) =
        (Problem.direction (∑ i', Problem.transition γ s (v i) i' •
          P.problem.frameAt ((), (γ s).field) k i')).2 := by
      rw [map_sum, Prod.snd_sum]
      simp only [map_smul]
      rfl
    rw [h8]
    exact QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet _).isSmooth
  · rw [← hfield]
    exact congrArg _ (funext fun i => (h7 i).symm)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}

/-- **Stokes' theorem** for forms with compact support on the space of solutions. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.integral_eq_zero_of_isCompact [I.Boundaryless]
    (hW : W.IsRegularUpTo P (k + 1 : ℕ)) (hP : P.IsSmoothTerm) (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {o : (P.family Unit).Signs (W.withLimits x)} (ho : o.IsInvariant)
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.IsIntegrand (W.solutions P) Ω Ω')
    {C : Set (OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (k + 1 : ℕ))))} (hC : IsCompact C)
    (h0 : ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x (k + 1 : ℕ)),
      OrbitSpace.mk z ∉ C → Ω z.field = 0) : W.integral o Ω' = 0 := by
  obtain ⟨𝒟, h𝒟, hb, hb', hS⟩ := hΩ.exists_isExtDeriv
  have hz (z : P.problem.SolutionSpace (W.ofDimension P.problem x (k + 1 : ℕ))) : z.field ∈ 𝒟 := by
    obtain ⟨K, -, m, δ, hδ, h⟩ := hS z.field ⟨x, z.isSolution, z.mem.1⟩
    refine h _ z.isSolution.isField.1 fun y _ => ?_
    exact (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)).trans_le zero_le
  obtain ⟨D, hD⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC' := F.imaginaryForms.isEmbedded hD
  obtain ⟨S, hS, hs'⟩ := hW.exists_hasSlices
  have hfin : Module.Finite ℝ (Unit × EuclideanSpace ℝ (Fin (k + 1))) :=
    have : Module.Finite ℝ (EuclideanSpace ℝ (Fin (k + 1))) := inferInstance
    Module.Finite.prod
  let ι := {p : Set (EuclideanSpace ℝ (Fin (k + 1))) × (EuclideanSpace ℝ (Fin (k + 1)) →
    P.problem.SolutionSpace (W.ofDimension P.problem x (k + 1 : ℕ))) //
      Problem.IsPositiveChart (P := P.problem) (k := k + 1) o.sgn p.1 p.2 ∧
        LocallyLipschitzOn p.1 p.2}
  have hA : IsFormAtlas (ι := ι) (fun i => i.1.1)
      (fun i s => (OrbitSpace.mk (i.1.2 s) : OrbitSpace F.boundedGaugeGroup _))
      (fun i => orbitDensity (Problem.coordinates (k + 1)) i.1.2)
      (fun i => Ω.pullback fun s => (i.1.2 s).field) := by
    refine ⟨fun i => i.2.1.isOpen, fun i => i.2.1.isOpenEmbedding, fun i s hs => ?_, fun i s hs =>
      abs_pos.2 (i.2.1.det_transition_ne_zero hs), fun i => ?_,
      fun i j s t hs ht hst => ?_⟩
    · obtain ⟨C, t, ht, hC⟩ := i.2.2 hs
      exact ⟨C, t, ht, fun u hu u' hu' => (OrbitSpace.edist_mk_le _ _).trans (hC hu hu')⟩
    · exact (h𝒟.contDiffOn i.2.1.isOpen i.2.1.isSmoothFamily fun s _ => hz _).of_le
        (by exact_mod_cast le_top)
    · exact exists_change (fun z => hW.isRegularPoint le_rfl z) hC' (fun z c hc =>
        Perturbation.eventually_norm_coordinates_le (fun z => hW.isRegularPoint le_rfl z) hC' hS
          (hs' x _ le_rfl) z hc) ho (fun z hz => hz.1) i.2.1 j.2.1 hs ht hst hb hz
  let e := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
  let f (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (k + 1 : ℕ)))) : ℝ :=
    P.problem.value o.sgn (Ω'.onPairs Unit)
      (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field)
  have hf (i : ι) (s) (hs : s ∈ i.1.1) : orbitDensity (Problem.coordinates (k + 1)) i.1.2 s *
      f (OrbitSpace.mk (i.1.2 s)) = extDeriv (Ω.pullback fun s => (i.1.2 s).field) s e := by
    have h1 : f (OrbitSpace.mk (i.1.2 s)) = P.problem.value o.sgn (Ω'.onPairs Unit)
        ((i.1.2 s).parameter, (i.1.2 s).field) :=
      hW.value_eq le_rfl ho hb' (hz _) (OrbitSpace.exists_mk_eq _).choose_spec.symm
    rw [h1, i.2.1.density_mul_value hs, h𝒟.extDeriv_eq i.2.1.isOpen i.2.1.isSmoothFamily
      (fun s _ => hz _) s hs]
    · refine congrArg (Ω' (i.1.2 s).field) (funext fun j => ?_)
      simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      rfl
    · exact fun y j ξ hξ hξ0 hy => hb'.apply_eq_zero (hz _) (i.1.2 s).isSolution.isField.1 hξ hξ0
        (congrArg Prod.snd hy)
  have hcov (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (k + 1 : ℕ)))) :
      ∃ i : ι, ∃ s ∈ i.1.1, OrbitSpace.mk (i.1.2 s) = q := by
    obtain ⟨z, rfl⟩ := q.exists_mk_eq
    obtain ⟨r, hr, γ, h1, h2, h3⟩ := hW.exists_isPositiveChart hP hE hM o k.succ_ne_zero z
    exact ⟨⟨(_, γ), h2, h3⟩, 0, mem_ball_self hr, h1⟩
  have h0' (i : ι) (s) (_ : s ∈ i.1.1) (hsC : OrbitSpace.mk (i.1.2 s) ∉ closure C) :
      Ω.pullback (fun s => (i.1.2 s).field) s = 0 := by
    ext v
    rw [SectionForm.pullback_apply, h0 _ fun h => hsC (subset_closure h)]
    rfl
  refine Complex.ofReal_eq_zero.2 (hA.integral_eq_zero e
    (fun i => (hW.isVolume_volume le_rfl).2 _ _ i.2.1.toIsOrbitChart) hC.closure
    (fun q _ => hcov q) h0' (fun q hq => ?_) hf).2
  obtain ⟨i, s, hs, rfl⟩ := hcov q
  have h1 : extDeriv (Ω.pullback fun s => (i.1.2 s).field) s = 0 := by
    refine extDeriv_eq_zero_of_eventuallyEq ?_
    filter_upwards [i.2.1.isOpen.mem_nhds hs, ((hA.locallyLipschitzOn i).continuousOn.continuousAt
      (i.2.1.isOpen.mem_nhds hs)).eventually (isClosed_closure.isOpen_compl.mem_nhds hq)]
      with u hu hu' using h0' i u hu hu'
  have h2 := hf i s hs
  rw [h1] at h2
  exact (mul_eq_zero.1 h2).resolve_left (hA.pos i hs).ne'

end FurtherProofs.InstantonKnot

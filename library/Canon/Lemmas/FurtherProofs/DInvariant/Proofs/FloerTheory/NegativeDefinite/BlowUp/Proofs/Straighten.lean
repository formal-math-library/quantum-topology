import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.StructurePaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.TubeFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.MovePunctures

/-!
# A pair straightened at a point

Read in a positive ball a pair without a puncture at the centre is deformed, in a small ball and
off its punctures, to the structure of `ℂ × ℂ` near the centre: first the readings are shrunk to
that at the centre, then this is joined to the complex one through positive structures.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.complexR4`, `complexTube`: the
  complex structure.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_straightened`: the
  deformation. -/

open Set Filter Function Metric Module Topology

open scoped Manifold ContDiff

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.LoopSurgery
  FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Multiplication by `i` of `ℂ × ℂ`, read in four-space. -/
def complexR4 : R4 →L[ℝ] R4 :=
  (Kirby.toR4 : (ℂ × ℂ) →L[ℝ] R4).comp
    ((Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)).comp (Kirby.toR4.symm : R4 →L[ℝ] ℂ × ℂ))

/-- The complex structure in the coordinates. -/
theorem complexR4_toR4 (q : ℂ × ℂ) : complexR4 (Kirby.toR4 q) = Kirby.toR4 (Complex.I • q) :=
  congrArg (fun p => Kirby.toR4 (Complex.I • p)) (Kirby.toR4.symm_apply_apply q)

/-- It is a complex structure. -/
theorem complexR4_sq (v : R4) : complexR4 (complexR4 v) = -v := by
  obtain ⟨q, rfl⟩ := Kirby.toR4.surjective v
  rw [complexR4_toR4, complexR4_toR4, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

/-- The complex structure in the coordinates of a tube vector. -/
def complexTube : TubeVector →L[ℝ] TubeVector :=
  (ballVector.symm : R4 →L[ℝ] TubeVector).comp
    (complexR4.comp (ballVector : TubeVector →L[ℝ] R4))

/-- It is a complex structure. -/
theorem complexTube_sq (v : TubeVector) : complexTube (complexTube v) = -v := by
  simp [complexTube, complexR4_sq]

/-- It is positive. -/
theorem isPositiveTubeMap_complexTube : IsPositiveTubeMap complexTube := by
  refine (isPositiveTubeMap_iff_exists_pos complexTube_sq).2 ⟨tubeBasis 0, tubeBasis 2, ?_⟩
  have hb : ∀ i, ballVector (tubeBasis i) = EuclideanSpace.single i (1 : ℝ) := fun i => by
    simp [ballVector]
  have h : ∀ i j : Fin 4, (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) →
      complexTube (tubeBasis i) = tubeBasis j := fun i j hij => by
    refine ballVector.injective ?_
    simp only [complexTube, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hb]
    have e₀ : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) = Kirby.toR4 (1, 0) := by
      ext k; fin_cases k <;> simp [Kirby.toR4_apply]
    have e₂ : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = Kirby.toR4 (0, 1) := by
      ext k; fin_cases k <;> simp [Kirby.toR4_apply]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e₀, complexR4_toR4]
      ext k; fin_cases k <;> simp [Kirby.toR4_apply]
    · rw [e₂, complexR4_toR4]
      ext k; fin_cases k <;> simp [Kirby.toR4_apply]
  rw [h 0 1 (Or.inl ⟨rfl, rfl⟩), h 2 3 (Or.inr ⟨rfl, rfl⟩),
    show (![tubeBasis 0, tubeBasis 1, tubeBasis 2, tubeBasis 3] : Fin 4 → _) = tubeBasis from
      funext fun i => by fin_cases i <;> rfl, Basis.det_self]
  exact one_pos

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The complex structure written in the frame of a map is its differential times `i`. -/
theorem tubeWrite_complexTube {f : R4 → X} {v : R4}
    (hf : IsTubeReading oX f (ballFrame f)) (w : R4) :
    tubeWrite (ballFrame f v) complexTube (mfderiv (𝓡 4) (𝓡∂ 4) f v w) =
      mfderiv (𝓡 4) (𝓡∂ 4) f v (complexR4 w) := by
  have e : ∀ w : R4, ballFrame f v (ballVector.symm w) = mfderiv (𝓡 4) (𝓡∂ 4) f v w := fun w =>
    congrArg (fun u : R4 => mfderiv (𝓡 4) (𝓡∂ 4) f v u) (ballVector.apply_symm_apply w)
  rw [← e w, ← e (complexR4 w), hf.tubeWrite_apply]
  simp [complexTube]

/-- A field written in the frame of an open embedding from a continuous field of readings is
continuous in time and vector. -/
theorem continuousWithinAt_of_readings {f : R4 → X} (hA : IsTubeReading oX f (ballFrame f))
    (hf : IsOpenEmbedding f) {U : Set X} {K : ℝ × R4 → TubeVector →L[ℝ] TubeVector}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ (f ⁻¹' U)))
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {O : Set X} (hO : IsOpen O) (hOf : O ⊆ range f)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, f v ∈ U → f v ∈ O →
      H t (f v) = tubeWrite (ballFrame f v) (K (t, v)))
    {q₀ : ℝ × TangentBundle (𝓡∂ 4) X}
    (hq₀ : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) (hr : q₀.2.1 ∈ O) :
    ContinuousWithinAt
      (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
        (⟨q.2.1, H q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) q₀ := by
  have hproj : Continuous fun q : ℝ × TangentBundle (𝓡∂ 4) X => q.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  rw [← continuousWithinAt_inter ((hO.preimage hproj).mem_nhds hr)]
  let s : Set (ℝ × TangentBundle (𝓡∂ 4) X) :=
    (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) ∩ (fun q => q.2.1) ⁻¹' O
  have hq₀' : q₀ ∈ s := ⟨hq₀, hr⟩
  refine (continuousWithinAt_iff_continuousAt_domRestrict _ hq₀').2 ?_
  let ζ : ↥s → R4 := fun q => invFun f q.1.2.1
  have hζ : ∀ q, f (ζ q) = q.1.2.1 := fun q => invFun_eq (hOf q.2.2)
  have hζc : Continuous ζ := hf.isEmbedding.continuous_iff.2
    ((hproj.comp continuous_subtype_val).congr fun q => (hζ q).symm)
  have hu : Continuous fun q : ↥s => (⟨f (ζ q), q.1.2.2⟩ : TangentBundle (𝓡∂ 4) X) :=
    (continuous_snd.comp continuous_subtype_val).congr fun q =>
      tangentBundle_mk_eq (hζ q).symm rfl
  have hw := (hA.comp hζc).continuousWithinAt_tubeWrite (M := fun q => K (q.1.1, ζ q))
    (u := fun q => q.1.2.2) (s := univ) (z₀ := ⟨q₀, hq₀'⟩)
    (hK.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk hζc)
      fun q => ⟨q.2.1.1, show f (ζ q) ∈ U by rw [hζ]; exact q.2.1.2⟩).continuousWithinAt
    hu.continuousWithinAt
  rw [continuousWithinAt_univ] at hw
  refine hw.congr (Eventually.of_forall fun q => ?_)
  refine tangentBundle_mk_eq (hζ q) ?_
  have key : ∀ x, x = q.1.2.1 → (H q.1.1 x : R4 →L[ℝ] R4) = H q.1.1 q.1.2.1 := fun x hx => by
    rw [hx]
  rw [← key _ (hζ q), ← hH _ q.2.1.1 _ (by rw [hζ]; exact q.2.1.2) (by rw [hζ]; exact q.2.2)]
  rfl

/-- A written field of positive structures is a structure inducing the orientation. -/
theorem structure_of_tubeWrite {f : R4 → X} (hA : IsTubeReading oX f (ballFrame f)) (v : R4)
    {M : TubeVector →L[ℝ] TubeVector} (hM : ∀ w, M (M w) = -w) (hp : IsPositiveTubeMap M) :
    (∀ w, tubeWrite (ballFrame f v) M (tubeWrite (ballFrame f v) M w) = -w) ∧
      InducesOrientationAt oX (f v) (tubeWrite (ballFrame f v) M) :=
  ⟨hA.tubeWrite_sq v hM, (hA.isPositiveTubeMap_iff v (hA.tubeWrite_sq v hM)).1
    (by rwa [hA.tubeRead_tubeWrite])⟩

/-- **A pair is made standard near a point**: in a positive ball about a point which is no
puncture the pair is deformed off its punctures, and nowhere outside the ball, to a family which
at time one is multiplication by `i` near the centre. -/
theorem exists_straightened [T2Space X] {f : R4 → X}
    (hf : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ f) (hinj : Injective f)
    (hp : (Manifold.Orientation.euclidean 4).Preserves oX f) (S : AlmostComplexPair oX)
    (h0 : f 0 ∉ S.punctures) :
    ∃ (H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (r : ℝ), 0 < r ∧
      IsAlmostComplexFamilyOn oX (S.punctures : Set X)ᶜ H ∧
      (∀ x ∉ S.punctures, H 0 x = S.J x) ∧ (∀ x ∉ range f, ∀ t, H t x = S.J x) ∧
      ∀ v, ‖v‖ < r → f v ∉ S.punctures ∧
        ∀ w, H 1 (f v) (mfderiv (𝓡 4) (𝓡∂ 4) f v w) =
          mfderiv (𝓡 4) (𝓡∂ 4) f v (complexR4 w) := by
  classical
  have hA := isTubeReading_ballFrame hf hp
  have hfe : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  obtain ⟨ε, hε, hεP⟩ := Metric.mem_nhds_iff.1 ((S.punctures.finite_toSet.isClosed.isOpen_compl
    |>.preimage hfe.continuous).mem_nhds (show (0 : R4) ∈ f ⁻¹' (S.punctures : Set X)ᶜ from h0))
  set R := ε / 2 with hR
  have hR0 : 0 < R := by positivity
  have hgood : ∀ v : R4, ‖v‖ ≤ R → f v ∉ S.punctures := fun v hv =>
    hεP (mem_ball_zero_iff.2 (by linarith))
  let V : Set R4 := f ⁻¹' (S.punctures : Set X)ᶜ
  let M : R4 → TubeVector →L[ℝ] TubeVector := fun v => tubeRead (ballFrame f v) (S.J (f v))
  have hS := fun x (hx : x ∉ S.punctures) =>
    S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hx
  have hM : ContinuousOn M V :=
    hA.continuousOn_tubeRead fun v => S.isAlmostComplex.1.comp
      (f := fun z => ((0 : ℝ), (⟨f z, ballFrame f z v⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_const.prodMk (hA.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn
      fun z hz => ⟨left_mem_Icc.2 zero_le_one, hz⟩
  have hMsq : ∀ v ∈ V, ∀ w, M v (M v w) = -w := fun v hv => hA.tubeRead_sq v (hS _ hv).1
  have hMpos : ∀ v ∈ V, IsPositiveTubeMap (M v) := fun v hv =>
    (hA.isPositiveTubeMap_iff v (hS _ hv).1).2 (hS _ hv).2
  have h0V : (0 : R4) ∈ V := h0
  -- the structure at the centre joined to the complex one
  have hconn : IsPathConnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
  obtain ⟨γ, hγ⟩ := hconn.joinedIn (upright (M 0)) (upright_ne_zero (hMsq 0 h0V))
    (upright complexTube) (upright_ne_zero complexTube_sq)
  obtain ⟨G, hG, hGsq, hGpos, hG0, hG1⟩ := exists_path_of_upright (Z := PUnit.{1})
    (M₀ := fun _ => M 0) (M₁ := fun _ => complexTube) continuous_const continuous_const
    (fun _ => hMsq 0 h0V) (fun _ => complexTube_sq) (fun _ => hMpos 0 h0V)
    (fun _ => isPositiveTubeMap_complexTube) (F := fun p => γ p.1)
    (γ.continuous.comp continuous_fst) (fun p => hγ p.1) (fun _ => γ.source) (fun _ => γ.target)
  let cut : R4 → ℝ := fun v => max 0 (min 1 (2 - 2 * ‖v‖ / R))
  have hcut1 : ∀ v : R4, ‖v‖ < R / 2 → cut v = 1 := fun v hv => by
    have : 2 * ‖v‖ / R ≤ 1 := by rw [div_le_one hR0]; linarith
    simp [cut, min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 2 * ‖v‖ / R)]
  have hcut0 : ∀ v : R4, R ≤ ‖v‖ → cut v = 0 := fun v hv => by
    have : 2 ≤ 2 * ‖v‖ / R := by rw [le_div_iff₀ hR0]; linarith
    exact max_eq_left (min_le_of_right_le (by linarith))
  let σ : ℝ × R4 → ℝ := fun q => 2 * (projIcc (0 : ℝ) 1 zero_le_one q.1) * cut q.2
  have hσc : Continuous σ :=
    (continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub
        ((continuous_const.mul continuous_snd.norm).div_const R))))
  have hσ0 : ∀ q, 0 ≤ σ q := fun q => mul_nonneg (mul_nonneg zero_le_two
    (projIcc (0 : ℝ) 1 zero_le_one q.1).2.1) (le_max_left _ _)
  let K : ℝ × R4 → TubeVector →L[ℝ] TubeVector := fun q =>
    if σ q ≤ 1 then M ((1 - σ q) • q.2) else G (σ q - 1) PUnit.unit
  have hmem : ∀ q : ℝ × R4, q.2 ∈ V → σ q ≤ 1 → (1 - σ q) • q.2 ∈ V := fun q hq hσ1 => by
    rcases le_or_gt R ‖q.2‖ with h | h
    · simpa [σ, hcut0 _ h] using hq
    · refine hgood _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hσ0 q])).trans h.le
  have hK : ContinuousOn K (Icc 0 1 ×ˢ V) := by
    refine ContinuousOn.if (fun q hq => ?_) ?_
      ((hG.comp ((hσc.sub continuous_const).prodMk continuous_const)).continuousOn)
    · have h1 : σ q = 1 := frontier_le_subset_eq hσc continuous_const hq.2
      rw [h1, sub_self, zero_smul]
      exact (hG0 PUnit.unit).symm
    · refine hM.comp (((continuous_const.sub hσc).smul continuous_snd).continuousOn) fun q hq => ?_
      exact hmem q hq.1.2 (closure_minimal (fun _ h => h) (isClosed_le hσc continuous_const) hq.2)
  have hKsq : ∀ q : ℝ × R4, q.2 ∈ V → ∀ w, K q (K q w) = -w := fun q hq w => by
    by_cases h : σ q ≤ 1
    · simp only [K, if_pos h]
      exact hMsq _ (hmem q hq h) w
    · simp only [K, if_neg h]
      exact hGsq _ _ w
  have hKpos : ∀ q : ℝ × R4, q.2 ∈ V → IsPositiveTubeMap (K q) := fun q hq => by
    by_cases h : σ q ≤ 1
    · simp only [K, if_pos h]
      exact hMpos _ (hmem q hq h)
    · simp only [K, if_neg h]
      exact hGpos _ _
  let H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun t x =>
    if x ∈ range f then (tubeWrite (ballFrame f (invFun f x)) (K (t, invFun f x)) : R4 →L[ℝ] R4)
    else S.J x
  have happly : ∀ t v, H t (f v) = tubeWrite (ballFrame f v) (K (t, v)) := fun t v => by
    have key : ∀ w, w = v → (tubeWrite (ballFrame f w) (K (t, w)) : R4 →L[ℝ] R4) =
        tubeWrite (ballFrame f v) (K (t, v)) := fun w hw => by rw [hw]
    exact (if_pos (mem_range_self v)).trans (key _ (leftInverse_invFun hinj v))
  have hstay : ∀ t v, σ (t, v) = 0 → H t (f v) = S.J (f v) := fun t v h => by
    rw [happly, show K (t, v) = M v by simp [K, h]]
    exact hA.tubeWrite_tubeRead v _
  have hout : ∀ x ∉ f '' closedBall 0 R, ∀ t, H t x = S.J x := fun x hx t => by
    by_cases hxr : x ∈ range f
    · obtain ⟨v, rfl⟩ := hxr
      have hv : R ≤ ‖v‖ := le_of_not_gt fun hv => hx ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩
      exact hstay t v (by simp [σ, hcut0 v hv])
    · exact if_neg hxr
  refine ⟨H, R / 2, by positivity, ⟨fun q hq => ?_, fun t ht x hx => ?_⟩, fun x _ => ?_,
    fun x hx t => if_neg hx, fun v hv => ⟨hgood v (by linarith), fun w => ?_⟩⟩
  · by_cases hr : q.2.1 ∈ f '' closedBall 0 R
    · exact continuousWithinAt_of_readings hA hfe hK hfe.isOpen_range Subset.rfl
        (fun t _ v _ _ => happly t v) hq (image_subset_range _ _ hr)
    · refine ((S.isAlmostComplex.1 (0, q.2) ⟨left_mem_Icc.2 zero_le_one, hq.2⟩).comp
        (f := fun p : ℝ × TangentBundle (𝓡∂ 4) X => ((0 : ℝ), p.2))
        (continuous_const.prodMk continuous_snd).continuousWithinAt
        fun p hp => ⟨left_mem_Icc.2 zero_le_one, hp.2⟩).congr_of_eventuallyEq ?_
        (by simp [hout _ hr])
      have hK' : IsClosed (f '' closedBall 0 R) :=
        ((isCompact_closedBall 0 R).image hfe.continuous).isClosed
      filter_upwards [nhdsWithin_le_nhds ((hK'.isOpen_compl.preimage
        ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds hr)] with p hp
      simp [hout p.2.1 hp]
  · show (∀ v, H t x (H t x v) = -v) ∧ InducesOrientationAt oX x (H t x)
    by_cases hxr : x ∈ range f
    · obtain ⟨v, rfl⟩ := hxr
      rw [happly]
      exact structure_of_tubeWrite hA v (hKsq (t, v) hx) (hKpos (t, v) hx)
    · rw [show H t x = S.J x from if_neg hxr]
      exact hS x hx
  · by_cases hxr : x ∈ range f
    · obtain ⟨v, rfl⟩ := hxr
      exact hstay 0 v (by simp [σ])
    · exact if_neg hxr
  · have h2 : σ (1, v) = 2 := by simp [σ, hcut1 v hv]
    have hK1 : K (1, v) = complexTube := by
      rw [show K (1, v) = G (σ (1, v) - 1) PUnit.unit from if_neg (by rw [h2]; norm_num), h2,
        show (2 : ℝ) - 1 = 1 by norm_num]
      exact hG1 _
    rw [happly, hK1]
    exact tubeWrite_complexTube hA w

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end

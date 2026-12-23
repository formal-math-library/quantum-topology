import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.Frames.Maps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.TubeReading

/-!
# Moving punctures

Inside disjoint positive balls about the punctures a pair is read in the frames of the balls and
its readings are translated along short segments, cut off near the boundary of the balls.  Off
the segments this is an isotopy, so the pair with the translated punctures has the same class; the
new punctures may be put outside any set without interior.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_ballReading`: a positive ball with its frame
  about an interior point.
* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.exists_spinC_eq_disjoint`: the
  punctures off a set. -/

open Set Filter Function Module Topology

open scoped Manifold ContDiff

open FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

@[reducible] private def E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The coordinates of four-space in those of a tube vector. -/
def ballVector : TubeVector ≃L[ℝ] E4 :=
  (tubeBasis.equiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

/-- The frame of a ball. -/
def ballFrame (T : E4 → X) (v : E4) : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (T v) :=
  (mfderiv (𝓡 4) (𝓡∂ 4) T v : E4 →L[ℝ] E4).comp (ballVector : TubeVector →L[ℝ] E4)

/-- The frame of a positive ball reads positively. -/
theorem isTubeReading_ballFrame {T : E4 → X} (hT : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ T)
    (hp : (Manifold.Orientation.euclidean 4).Preserves oX T) :
    IsTubeReading oX T (ballFrame T) := by
  refine ⟨?_, fun v => ((hT v).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    ballVector.bijective, fun v B hB => ?_⟩
  · refine (hT.contMDiff.continuous_tangentMap (by simp)).comp
      (f := fun p : E4 × TubeVector => (⟨p.1, ballVector p.2⟩ : TangentBundle (𝓡 4) E4)) ?_
    rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_modelSpace_iff.2
      ⟨continuous_fst.continuousOn, (ballVector.continuous.comp continuous_snd).continuousOn⟩
  · let e : Basis (Fin (finrank ℝ E4)) ℝ (TangentSpace (𝓡 4) v) :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    have he : e.orientation = (Manifold.Orientation.euclidean 4).toFun v :=
      Basis.orientation_reindex _ _
    obtain ⟨c, hc, hec⟩ : ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
        (TangentSpace (𝓡∂ 4) (T v)), c.orientation = oX.toFun (T v) ∧
          ∀ i, mfderiv (𝓡 4) (𝓡∂ 4) T v (e i) = c i := by
      obtain ⟨L, hL, hLo⟩ := hp v
      refine ⟨(e.map L).reindex (finCongr rfl), ?_, fun i => ?_⟩
      · rw [Basis.orientation_reindex, Basis.orientation_map, he]
        exact hLo
      · rw [Basis.reindex_apply, Basis.map_apply]
        exact (hL _).symm
    rw [← hc]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Basis.reindex_apply, hB]
    refine Eq.trans ?_ ((hec i).trans (congrArg c (Fin.ext rfl)))
    show (mfderiv (𝓡 4) (𝓡∂ 4) T v : E4 →L[ℝ] E4) (ballVector (tubeBasis _)) = _
    exact congrArg _ (by simp [ballVector, e]; erw [Basis.reindex_apply]; simp)

/-- Every interior point is the centre of a positive ball in a given neighbourhood. -/
theorem exists_ballReading {x : X} (hx : (𝓡∂ 4).IsInteriorPoint x) {O : Set X} (hO : IsOpen O)
    (hxO : x ∈ O) : ∃ T : E4 → X, IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ T ∧ Injective T ∧
      T 0 = x ∧ range T ⊆ O ∧ IsTubeReading oX T (ballFrame T) := by
  obtain ⟨j₀, hj₀e, hj₀, hj₀x⟩ :=
    Canon.exists_isLocalDiffeomorph_univBall (n := 4) (I := 𝓡∂ 4) hx
  obtain ⟨j, hj, hji, hjp, hjx⟩ : ∃ j : E4 → X, IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ j ∧
      Injective j ∧ (Manifold.Orientation.euclidean 4).Preserves oX j ∧ j 0 = x := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) oX
      ((hj₀ 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨j₀, hj₀, hj₀e.injective, Manifold.Orientation.preserves_of_connected hj₀ h, hj₀x⟩
    · let D : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
        (ℝ ∙ (EuclideanSpace.single 0 1 : E4))ᗮ.reflection.toContinuousLinearEquiv.toDiffeomorph
      have hD0 : D 0 = 0 := map_zero (ℝ ∙ (EuclideanSpace.single 0 1 : E4))ᗮ.reflection
      have hl : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (j₀ ∘ D) := fun v =>
        IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (hj₀ _)
      refine ⟨j₀ ∘ D, hl, hj₀e.injective.comp D.injective,
        Manifold.Orientation.preserves_of_connected hl (x₀ := 0) ?_, by simp [hD0, hj₀x]⟩
      have h₁ : (-Manifold.Orientation.euclidean 4).PreservesAt oX j₀ (D 0) := by
        rw [hD0, ← Manifold.Orientation.neg_neg oX]
        exact Manifold.Orientation.preservesAt_neg_neg_iff.2 h
      have h₂ : (Manifold.Orientation.euclidean 4).PreservesAt
          (-Manifold.Orientation.euclidean 4) D 0 := by
        rw [← Manifold.Orientation.neg_neg (Manifold.Orientation.euclidean 4)]
        refine Manifold.Orientation.preservesAt_neg_neg_iff.2 ?_
        rw [Manifold.Orientation.neg_neg]
        exact HandleCalculus.Wall.preservesAt_neg_reflection_four 0
      exact Manifold.Orientation.PreservesAt.comp h₁ h₂
        ((hj₀ _).contMDiffAt.mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 ((hO.preimage hj.contMDiff.continuous).mem_nhds
    (show (0 : E4) ∈ j ⁻¹' O by rwa [mem_preimage, hjx]))
  have hs := HandleCalculus.Wall.isLocalDiffeomorph_squash (E := E4) hr
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ (j ∘ HandleCalculus.Wall.squash r) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hs v) (hj _)
  refine ⟨_, hl, hji.comp (HandleCalculus.Wall.injective_squash hr),
    by simp [HandleCalculus.Wall.squash_zero, hjx], ?_, isTubeReading_ballFrame hl fun v =>
      Manifold.Orientation.PreservesAt.comp (hjp _) (HandleCalculus.Wall.preserves_squash hr v)
        ((hj _).contMDiffAt.mdifferentiableAt (by simp))
        ((hs v).contMDiffAt.mdifferentiableAt (by simp))⟩
  rintro _ ⟨v, rfl⟩
  exact hrO (mem_ball_zero_iff.2 (HandleCalculus.Wall.norm_squash_lt hr v))

/-- The cut off of the translation. -/
def pushCutoff (v : E4) : ℝ := max 0 (min 1 (2 - ‖v‖))

/-- The translation by `a`, cut off, at the time `t`, in each of the balls. -/
def pushShift {m : ℕ} (a : Fin m → E4) (t : ℝ) (z : Fin m × E4) : Fin m × E4 :=
  (z.1, z.2 - (t * pushCutoff z.2) • a z.1)

/-- The translation is continuous. -/
theorem continuous_pushShift {m : ℕ} (a : Fin m → E4) : Continuous (uncurry (pushShift a)) := by
  have ha : Continuous a := continuous_of_discreteTopology
  unfold pushShift pushCutoff Function.uncurry
  fun_prop

/-- A translated point at the centre lies on the segment. -/
theorem eq_smul_of_pushShift_eq_zero {m : ℕ} {a : Fin m → E4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : Fin m × E4} (h : (pushShift a t z).2 = 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, z.2 = s • a z.1 :=
  ⟨t * pushCutoff z.2, ⟨mul_nonneg ht.1 (le_max_left _ _),
    mul_le_one₀ ht.2 (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))⟩, sub_eq_zero.1 h⟩

/-- At the end exactly the translated centre arrives at the centre. -/
theorem eq_of_pushShift_one_eq_zero {m : ℕ} {a : Fin m → E4} (ha : ∀ i, ‖a i‖ < 1)
    {z : Fin m × E4} (h : (pushShift a 1 z).2 = 0) : z.2 = a z.1 := by
  have hz : z.2 = pushCutoff z.2 • a z.1 := by
    simpa [pushShift, sub_eq_zero] using h
  have hn : ‖z.2‖ ≤ 1 := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _) (ha _).le
  rwa [show pushCutoff z.2 = 1 by
    rw [pushCutoff, min_eq_left (by linarith), max_eq_right zero_le_one], one_smul] at hz

section Moved

variable {m : ℕ} {Φ : Fin m × E4 → X}
  {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (Φ z)} {a : Fin m → E4}

/-- The structure `J` with its readings translated in the balls. -/
def movedJ (Φ : Fin m × E4 → X) [Nonempty (Fin m × E4)]
    (A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (Φ z)) (a : Fin m → E4)
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (t : ℝ) (x : X) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  open Classical in
  if x ∈ range Φ then
    (tubeWrite (A (invFun Φ x)) (tubeRead (A (pushShift a t (invFun Φ x)))
      (J (Φ (pushShift a t (invFun Φ x))))) : E4 →L[ℝ] E4)
  else J x

variable [T2Space X] [Nonempty (Fin m × E4)] (hA : IsTubeReading oX Φ A) (hΦ : IsOpenEmbedding Φ)
  {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

omit [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] in
include hΦ in
/-- The moved structure in a ball. -/
theorem movedJ_apply (t : ℝ) (z : Fin m × E4) :
    movedJ Φ A a J t (Φ z) =
      tubeWrite (A z) (tubeRead (A (pushShift a t z)) (J (Φ (pushShift a t z)))) := by
  have key : ∀ w, w = z → (tubeWrite (A w) (tubeRead (A (pushShift a t w))
      (J (Φ (pushShift a t w)))) : E4 →L[ℝ] E4) =
      tubeWrite (A z) (tubeRead (A (pushShift a t z)) (J (Φ (pushShift a t z)))) :=
    fun w hw => by rw [hw]
  exact (if_pos (mem_range_self z)).trans (key _ (leftInverse_invFun hΦ.injective z))

omit [T2Space X] in
include hA hΦ in
/-- Where nothing moves the structure stays. -/
theorem movedJ_eq_of_notMem {t : ℝ} {x : X} (hx : x ∉ Φ '' {z | ‖z.2‖ < 2} ∨ t = 0) :
    movedJ Φ A a J t x = J x := by
  by_cases hr : x ∈ range Φ
  · obtain ⟨z, rfl⟩ := hr
    have hz : pushShift a t z = z := by
      rcases hx with hx | rfl
      · have h2 : 2 ≤ ‖z.2‖ := le_of_not_gt fun h2 => hx ⟨z, h2, rfl⟩
        simp [pushShift, pushCutoff, min_eq_right (by linarith : 2 - ‖z.2‖ ≤ 1), h2]
      · simp [pushShift]
    have key : ∀ w, w = z → tubeRead (A w) (J (Φ w)) = tubeRead (A z) (J (Φ z)) :=
      fun w hw => by rw [hw]
    rw [movedJ_apply hΦ, key _ hz, hA.tubeWrite_tubeRead]
  · exact if_neg hr

include hA hΦ in
/-- **The moved structures form a family** where no translated point is at a centre. -/
theorem isAlmostComplexFamilyOn_movedJ (S : AlmostComplexPair oX) (hJ : J = S.J)
    (hP : ∀ z, Φ z ∈ S.punctures ↔ z.2 = 0) (hPr : (S.punctures : Set X) ⊆ range Φ)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {U : Set X}
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, Φ z ∈ U → (pushShift a (τ t) z).2 ≠ 0) :
    IsAlmostComplexFamilyOn oX U fun t => movedJ Φ A a J (τ t) := by
  subst hJ
  have hK : IsClosed (Φ '' {z | ‖z.2‖ ≤ 2}) := by
    refine (IsCompact.image ?_ hΦ.continuous).isClosed
    exact ((isCompact_univ (X := Fin m)).prod (isCompact_closedBall (0 : E4) 2)).of_isClosed_subset
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
      fun z hz => ⟨trivial, mem_closedBall_zero_iff.2 hz⟩
  have hM : ContinuousOn (fun z => tubeRead (A z) (S.J (Φ z))) {z | z.2 ≠ 0} :=
    hA.continuousOn_tubeRead fun v => S.isAlmostComplex.1.comp
      (f := fun z => ((0 : ℝ), (⟨Φ z, A z v⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_const.prodMk (hA.continuous.comp
        (continuous_id.prodMk continuous_const))).continuousOn
      fun z hz => ⟨left_mem_Icc.2 zero_le_one, fun h => hz ((hP z).1 h)⟩
  have hgood : ∀ z : Fin m × E4, z.2 ≠ 0 → ∀ v, S.J (Φ z) (S.J (Φ z) v) = -v := fun z hz =>
    (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (Φ z) fun h => hz ((hP z).1 h)).1
  refine ⟨fun q₀ hq₀ => ?_, fun t ht x hx => ?_⟩
  · by_cases hr : q₀.2.1 ∈ Φ '' {z | ‖z.2‖ ≤ 2}
    · have hmem : {q : ℝ × TangentBundle (𝓡∂ 4) X | q.2.1 ∈ range Φ} ∈ 𝓝 q₀ :=
        (hΦ.isOpen_range.preimage
          ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds
          (image_subset_range _ _ hr)
      rw [← continuousWithinAt_inter hmem]
      let s : Set (ℝ × TangentBundle (𝓡∂ 4) X) :=
        (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) ∩ {q | q.2.1 ∈ range Φ}
      have hq₀' : q₀ ∈ s := ⟨hq₀, image_subset_range _ _ hr⟩
      refine (continuousWithinAt_iff_continuousAt_domRestrict _ hq₀').2 ?_
      let ζ : ↥s → Fin m × E4 := fun q => invFun Φ q.1.2.1
      have hζ : ∀ q, Φ (ζ q) = q.1.2.1 := fun q => invFun_eq q.2.2
      have hζc : Continuous ζ := hΦ.isEmbedding.continuous_iff.2
        (((FiberBundle.continuous_proj _ _).comp
          (continuous_snd.comp continuous_subtype_val)).congr fun q => (hζ q).symm)
      have key : ∀ (x y : X) (u : E4), x = y →
          (⟨x, u⟩ : TangentBundle (𝓡∂ 4) X) = ⟨y, u⟩ := fun x y u h => by rw [h]
      have hu : Continuous fun q : ↥s => (⟨Φ (ζ q), q.1.2.2⟩ : TangentBundle (𝓡∂ 4) X) :=
        (continuous_snd.comp continuous_subtype_val).congr
          fun q => (key _ _ q.1.2.2 (hζ q).symm)
      have hsh : Continuous fun q : ↥s => pushShift a (τ q.1.1) (ζ q) :=
        (continuous_pushShift a).comp (f := fun q : ↥s => (τ q.1.1, ζ q))
          ((hτ.comp (continuous_fst.comp continuous_subtype_val)).prodMk hζc)
      have hne : ∀ q : ↥s, (pushShift a (τ q.1.1) (ζ q)).2 ≠ 0 := fun q =>
        hU _ q.2.1.1 _ (by rw [hζ]; exact q.2.1.2)
      have hw := (hA.comp hζc).continuousWithinAt_tubeWrite
        (M := fun q => tubeRead (A (pushShift a (τ q.1.1) (ζ q)))
          (S.J (Φ (pushShift a (τ q.1.1) (ζ q)))))
        (u := fun q => q.1.2.2) (s := univ) (z₀ := ⟨q₀, hq₀'⟩)
        (hM.comp_continuous hsh hne).continuousWithinAt hu.continuousWithinAt
      rw [continuousWithinAt_univ] at hw
      refine hw.congr (Eventually.of_forall fun q => ?_)
      have key' : ∀ x, x = Φ (ζ q) →
          (⟨x, movedJ Φ A a S.J (τ q.1.1) x q.1.2.2⟩ : TangentBundle (𝓡∂ 4) X) =
            ⟨Φ (ζ q), movedJ Φ A a S.J (τ q.1.1) (Φ (ζ q)) q.1.2.2⟩ := fun x hx => by rw [hx]
      refine ((key' _ (hζ q).symm).trans ?_).symm
      rw [movedJ_apply hΦ]
    · have hP₀ : q₀.2.1 ∉ S.punctures := fun h => hr <| by
        obtain ⟨z, hz⟩ := hPr h
        exact ⟨z, by simp [((hP z).1 (hz ▸ h) : z.2 = 0)], hz⟩
      have heq : ∀ q : ℝ × TangentBundle (𝓡∂ 4) X, q.2.1 ∉ Φ '' {z | ‖z.2‖ ≤ 2} →
          movedJ Φ A a S.J (τ q.1) q.2.1 = S.J q.2.1 := fun q hq =>
        movedJ_eq_of_notMem hA hΦ (Or.inl fun ⟨z, hz, e⟩ => hq ⟨z, le_of_lt (show ‖z.2‖ < 2 from hz), e⟩)
      have hS : ContinuousWithinAt (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
          (⟨q.2.1, S.J q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X))
          (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) q₀ := by
        refine ContinuousAt.continuousWithinAt ?_
        have hopen : IsOpen {q : TangentBundle (𝓡∂ 4) X | q.1 ∉ S.punctures} :=
          (S.punctures.finite_toSet.isClosed.preimage (FiberBundle.continuous_proj _ _)).isOpen_compl
        have hc : ContinuousOn (fun q : TangentBundle (𝓡∂ 4) X =>
            (⟨q.1, S.J q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X)) {q | q.1 ∉ S.punctures} :=
          S.isAlmostComplex.1.comp (f := fun q => ((0 : ℝ), q))
            (continuous_const.prodMk continuous_id).continuousOn
            fun q hq => ⟨left_mem_Icc.2 zero_le_one, hq⟩
        exact ((hc.continuousAt (hopen.mem_nhds hP₀)).comp continuousAt_snd :)
      refine hS.congr_of_eventuallyEq ?_ (by beta_reduce; rw [heq q₀ hr])
      filter_upwards [nhdsWithin_le_nhds ((hK.isOpen_compl.preimage
        ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds hr)] with q hq
      rw [heq q hq]
  · by_cases hr : x ∈ range Φ
    · obtain ⟨z, rfl⟩ := hr
      have h0 := hU t ht z hx
      show (∀ v, movedJ Φ A a S.J (τ t) (Φ z) (movedJ Φ A a S.J (τ t) (Φ z) v) = -v) ∧
        InducesOrientationAt oX (Φ z) (movedJ Φ A a S.J (τ t) (Φ z))
      rw [movedJ_apply hΦ]
      have hsq := hA.tubeRead_sq (pushShift a (τ t) z) (hgood _ h0)
      refine ⟨hA.tubeWrite_sq z hsq, (hA.isPositiveTubeMap_iff z (hA.tubeWrite_sq z hsq)).1 ?_⟩
      rw [hA.tubeRead_tubeWrite]
      exact (hA.isPositiveTubeMap_iff _ (hgood _ h0)).2 (S.isAlmostComplex.2 0
        (left_mem_Icc.2 zero_le_one) _ fun h => h0 ((hP _).1 h)).2
    · beta_reduce
      rw [show movedJ Φ A a S.J (τ t) x = S.J x from if_neg hr]
      exact S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x fun h => hr (hPr h)

end Moved

/-- **The punctures of a pair may be put off a set without interior** within its class. -/
theorem AlmostComplexPair.exists_spinC_eq_disjoint [T2Space X] (S : AlmostComplexPair oX)
    {K : Set X} (hKi : interior K = ∅) :
    ∃ S' : AlmostComplexPair oX, S'.spinC = S.spinC ∧ ∀ p ∈ S'.punctures, p ∉ K := by
  classical
  rcases S.punctures.eq_empty_or_nonempty with h0 | hne
  · exact ⟨S, rfl, by simp [h0]⟩
  let m := S.punctures.card
  have : Nonempty (Fin m) := ⟨⟨0, hne.card_pos⟩⟩
  let p : Fin m → X := fun i => (S.punctures.equivFin.symm i).1
  have hpi : Injective p := Subtype.val_injective.comp S.punctures.equivFin.symm.injective
  have hpP : ∀ x, x ∈ S.punctures ↔ ∃ i, p i = x := fun x =>
    ⟨fun h => ⟨S.punctures.equivFin ⟨x, h⟩, by simp [p]⟩, by
      rintro ⟨i, rfl⟩; exact (S.punctures.equivFin.symm i).2⟩
  obtain ⟨O, hO, hOd⟩ := S.punctures.finite_toSet.t2_separation
  choose T hT hTi hT0 hTO hTA using fun i =>
    exists_ballReading (oX := oX) (S.isInterior (p i) ((hpP _).2 ⟨i, rfl⟩)) (hO (p i)).2
      (hO (p i)).1
  let Φ : Fin m × E4 → X := fun z => T z.1 z.2
  let A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (Φ z) := fun z => ballFrame (T z.1) z.2
  have hA : IsTubeReading oX Φ A := by
    refine ⟨?_, fun z => (hTA z.1).bijective z.2, fun z => (hTA z.1).positive z.2⟩
    exact ((continuous_prod_of_discrete_left (f := fun q : Fin m × E4 × TubeVector =>
      (⟨T q.1 q.2.1, ballFrame (T q.1) q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X))).2
        fun i => (hTA i).continuous).comp
      (f := fun q : (Fin m × E4) × TubeVector => (q.1.1, (q.1.2, q.2))) (by fun_prop)
  have hsep : ∀ i j v w, T i v = T j w → i = j := fun i j v w h => by
    by_contra hij
    exact Set.disjoint_left.1 (hOd ((hpP _).2 ⟨i, rfl⟩) ((hpP _).2 ⟨j, rfl⟩) (hpi.ne hij))
      (hTO i ⟨v, rfl⟩) (h ▸ hTO j ⟨w, rfl⟩)
  have hΦi : Injective Φ := by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    obtain rfl := hsep i j v w h
    exact Prod.ext rfl (hTi i h)
  have hΦ : IsOpenEmbedding Φ :=
    .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun i =>
      (hT i).contMDiff.continuous) hΦi
      (isOpenMap_prod_of_discrete_left.2 fun i => (hT i).isOpenMap)
  have hΦP : ∀ z, Φ z ∈ S.punctures ↔ z.2 = 0 := fun z => by
    refine ⟨fun h => ?_, fun h => (hpP _).2 ⟨z.1, by simp [Φ, h, hT0]⟩⟩
    obtain ⟨j, hj⟩ := (hpP _).1 h
    have e := hΦi (show Φ z = Φ (j, 0) by rw [← hj]; exact (hT0 j).symm)
    rw [e]
  have hPr : (S.punctures : Set X) ⊆ range Φ := fun x hx => by
    obtain ⟨j, rfl⟩ := (hpP x).1 hx
    exact ⟨(j, 0), hT0 j⟩
  -- short segments out of the closed set
  have hex : ∀ i, ∃ v : E4, ‖v‖ < 1 ∧ v ≠ 0 ∧ T i v ∉ K := fun i => by
    have hopen : IsOpen (T i '' (Metric.ball 0 1 \ {0})) :=
      (hT i).isOpenMap _ (Metric.isOpen_ball.sdiff isClosed_singleton)
    have hne' : (T i '' (Metric.ball 0 1 \ {0})).Nonempty :=
      ⟨_, mem_image_of_mem _ (show EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ _ from
        ⟨by rw [mem_ball_zero_iff, PiLp.norm_single]; norm_num,
          fun h => by simpa using congrArg (fun v : E4 => v 0) (mem_singleton_iff.1 h)⟩)⟩
    by_contra! hall
    obtain ⟨y, hy⟩ := hne'
    refine (hKi ▸ interior_maximal ?_ hopen hy : y ∈ (∅ : Set X)).elim
    rintro _ ⟨v, hv, rfl⟩
    exact hall v (mem_ball_zero_iff.1 hv.1) hv.2
  choose a ha ha0 haK using hex
  have hint : ∀ i v, (𝓡∂ 4).IsInteriorPoint (T i v) := fun i v =>
    ((hT i v).contMDiffAt.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      ((hT i v).mfderivToContinuousLinearEquiv (by simp)).surjective
      BoundarylessManifold.isInteriorPoint
  let P' : Finset X := Finset.univ.image fun i => Φ (i, a i)
  have hfam₁ : IsAlmostComplexFamilyOn oX (P' : Set X)ᶜ fun _ => movedJ Φ A a S.J 1 :=
    isAlmostComplexFamilyOn_movedJ hA hΦ S rfl hΦP hPr (τ := fun _ => 1) continuous_const
      fun t _ z hz h => hz <| Finset.mem_image.2
        ⟨z.1, Finset.mem_univ _, congrArg Φ (Prod.ext rfl (eq_of_pushShift_one_eq_zero ha h).symm)⟩
  let S' : AlmostComplexPair oX :=
    { punctures := P'
      isInterior := fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hint i (a i)
      J := fun x => if x ∈ P' then 0 else movedJ Φ A a S.J 1 x
      eq_zero := fun x hx => if_pos hx
      isAlmostComplex := ⟨hfam₁.1.congr fun q hq => by
          beta_reduce
          rw [if_neg (show q.2.1 ∉ P' from fun h => hq.2 h)],
        fun t ht x hx => by
          simpa only [if_neg (show x ∉ P' from fun h => hx h)] using hfam₁.2 t ht x hx⟩ }
  refine ⟨S', (Quot.sound ?_).symm, fun x hx => ?_⟩
  swap
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact haK i
  let γ : Fin m → ℝ → X := fun i s => T i (s • a i)
  let c₀ : Fin 0 → Circle → X := fun q => q.elim0
  let g : Fin m × Icc (0 : ℝ) 1 ⊕ Fin 0 × Circle → X :=
    Sum.elim (fun q => γ q.1 q.2) fun q => c₀ q.1 q.2
  have hgi : Injective g := by
    rintro (⟨i, s, hs⟩ | q) (⟨j, u, hu⟩ | q') h
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (hΦi (a₁ := (i, s • a i)) (a₂ := (j, u • a j)) h)
      obtain rfl := smul_left_injective ℝ (ha0 i) h2
      rfl
    all_goals first | exact q.1.elim0 | exact q'.1.elim0
  have hgc : Continuous g := by
    refine Continuous.sumElim ?_ continuous_of_discreteTopology
    exact hΦ.continuous.comp (f := fun q : Fin m × Icc (0 : ℝ) 1 => (q.1, (q.2 : ℝ) • a q.1))
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).smul
        ((continuous_of_discreteTopology (f := a)).comp continuous_fst)))
  have hC : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ z, Φ z ∈ (range g)ᶜ →
      (pushShift a t z).2 ≠ 0 := fun t ht z hz h => by
    obtain ⟨s, hs, hzs⟩ := eq_smul_of_pushShift_eq_zero ht h
    exact hz ⟨.inl (z.1, ⟨s, hs⟩), show T z.1 (s • a z.1) = Φ z by rw [← hzs]⟩
  have hPC : ∀ x ∈ (S.punctures : Set X) ∪ P', x ∈ range g := by
    rintro x (hx | hx)
    · obtain ⟨i, rfl⟩ := (hpP x).1 hx
      exact ⟨.inl (i, ⟨0, left_mem_Icc.2 zero_le_one⟩), by simp [g, γ, hT0]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ⟨.inl (i, ⟨1, right_mem_Icc.2 zero_le_one⟩), by simp [g, γ, Φ]⟩
  refine ⟨range g, fun t => movedJ Φ A a S.J t, ⟨m, 0, γ, c₀, fun i => ⟨?_, ?_⟩,
    fun q => q.elim0, fun i s _ => ?_, fun q => q.elim0,
    (hgc.isClosedEmbedding hgi).isEmbedding, rfl⟩, hPC,
    isAlmostComplexFamilyOn_movedJ hA hΦ S rfl hΦP hPr continuous_id hC, fun x hx => ⟨?_, ?_⟩⟩
  · exact ((hT i).contMDiff.comp (contMDiff_iff_contDiff.2 (by fun_prop))).contMDiffOn
  · intro s hs
    have hd : HasFDerivAt (fun u : ℝ => u • a i)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (a i)) s :=
      ((hasFDerivAt_id s).smul_const (a i))
    show Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (T i ∘ fun u : ℝ => u • a i) (Icc 0 1) s)
    rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc zero_lt_one s hs))
      (((hT i).contMDiff.mdifferentiableAt (by simp)).comp s hd.hasMFDerivAt.mdifferentiableAt),
      ((((hT i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        hd.hasMFDerivAt).mfderiv)]
    exact ((hT i _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (f := fun u : ℝ => u • a i) (smul_left_injective ℝ (ha0 i))
  · exact hint i _
  · exact movedJ_eq_of_notMem hA hΦ (Or.inr rfl)
  · exact (if_neg fun h => hx (hPC x (Or.inr h))).symm

end FurtherProofs.DInvariant.FloerAnalysis

end

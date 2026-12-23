/-
The triangles of a family over the triangle that is changed in the ends.
-/
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Meets
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGluedTop
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergyFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationClassIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationPieces
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedFamily

/-!
# Triangles of a family with moved coordinates

With the vertices permuted the triangles of a family over the triangle that is changed in its ends
are those of a family over the triangle.  So they are smooth off the vertices and decay there, and
their energy and their taming are bounded by constants that do not depend on where the family is
changed.

## Main results

* `FurtherProofs.FloerNaturality.energy_rotateTriangle`: the energy of a rotated triangle.
* `FurtherProofs.FloerNaturality.exists_isPieceTriangle_moveEnds`: smoothness and decay.
* `FurtherProofs.FloerNaturality.exists_energy_le_moveEnds`: the energy.
* `FurtherProofs.FloerNaturality.exists_taming_cornerForm_moveEnds`: the taming.
-/

open Complex Filter Function Metric Set FloerAnalysis HeegaardFloer
open scoped Manifold Topology Real ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The automorphism carries the open disc onto itself, injectively. -/
theorem bijOn_vertexShiftFun : BijOn vertexShiftFun (ball 0 1) (ball 0 1) := by
  have hmem : MapsTo vertexShiftFun (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, vertexShiftFun (vertexShiftFun (vertexShiftFun z)) = z :=
    fun z hz => congrArg Subtype.val (vertexShift_iterate_three ⟨z, ball_subset_closedBall hz⟩)
  refine ⟨hmem, fun a ha b hb h => ?_, fun z hz => ⟨_, hmem (hmem hz), h3 z hz⟩⟩
  rw [← h3 a ha, h, h3 b hb]

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The energy** of a rotated triangle is that of the triangle. -/
theorem energy_rotateTriangle
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun p : X => TangentSpace 𝓘(ℝ, E) p)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1)) :
    energy G (ball 0 1) (diskExtension (rotateTriangle u)) =
      energy G (ball 0 1) (diskExtension u) := by
  have heq : EqOn (diskExtension (rotateTriangle u)) (diskExtension u ∘ vertexShiftFun)
      (ball 0 1) := fun z hz => diskExtension_rotateTriangle u (ball_subset_closedBall hz)
  rw [energy_congr_of_eqOn G isOpen_ball heq, EN.energy_comp_of_hasDerivAt measurableSet_ball
    (fun z hz => hasDerivAt_vertexShiftFun (mem_ball_zero_iff.1 hz).le)
    bijOn_vertexShiftFun.injOn fun z hz => (hu.contMDiffAt (isOpen_ball.mem_nhds
      (bijOn_vertexShiftFun.mapsTo hz))).mdifferentiableAt (by simp),
    bijOn_vertexShiftFun.image_eq]

end Energy

/-- A map that meets the diagonal at isolated points of the open disc does so after an injective
change of the variable. -/
theorem eventually_nodup_comp {S : Type*} [TopologicalSpace S] [T2Space S]
    {d : ℕ} {f : ℂ → SymmetricProductSpace S d}
    (hf : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (cornerForm 1 f w)).Nodup) {g : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hmap : MapsTo g (Ioo (0 : ℝ) 1 ×ˢ univ) (ball 0 1))
    (hinj : InjOn g (Ioo (0 : ℝ) 1 ×ˢ univ)) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (f (g w))).Nodup := by
  set F : ℝ × ℝ → ℝ × ℝ := fun p => equivRealProdCLM (stripInv (g p)) with hF
  have hΩ : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hFS : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), F p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      discChart 1 ((F p).1 + (F p).2 * I) = g p := fun p hp => by
    have hn := mem_ball_zero_iff.1 (hmap hp)
    refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
    · simpa [hF] using re_stripInv_pos hn
    · simpa [hF] using re_stripInv_lt_one hn
    · rw [discChart, one_mul]
      simp only [hF, equivRealProdCLM_apply, re_add_im]
      exact stripMap_stripInv hn
  have hFc : ContinuousOn F (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    equivRealProdCLM.continuous.comp_continuousOn (continuousOn_stripInv.comp hg fun p hp =>
      ⟨ball_subset_closedBall (hmap hp), fun h => by
        have hn := mem_ball_zero_iff.1 (hmap hp)
        rcases h with h | h <;> rw [h] at hn <;> simp at hn⟩)
  have hne : Tendsto F (𝓝[≠] z) (𝓝[≠] F z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hFc.continuousAt (hΩ.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hz), self_mem_nhdsWithin] with w hw hwz h
    exact hwz (hinj hw hz (by rw [← (hFS w hw).2, h, (hFS z hz).2]))
  filter_upwards [hne.eventually (hf _ (hFS z hz).1), nhdsWithin_le_nhds (hΩ.mem_nhds hz)]
    with w hw hwΩ
  rwa [cornerForm, (hFS w hwΩ).2] at hw

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R)
include hK hR

/-- The values of the changed family are nearly symmetric. -/
theorem isNearlySymmetric_moveEnds {T : ℝ} (hRT : R ≤ T) {z : ℂ} (hz : z ∈ puncturedTriangle) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      fun _ => moveEnds T (vertexPaths Jab Jbc Jac) K z := by
  obtain ⟨z', hz', he⟩ := exists_moveEnds_eq hR hRT
    (eq_vertexPaths (zero_le_one.trans hR) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2) hz
  rw [he]
  exact (hK.2.1 z' hz').1.2

/-- The triangles of the changed family, rotated. -/
theorem rotateTriangle_mem_of_moveEnds {T : ℝ} (hRT : R ≤ T) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ) :
    rotateTriangle u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K)) (rotateClass ψ) :=
  rotateTriangle_mem_triangleModuli (fun _ hz => (isNearlySymmetric_moveEnds Δ hK hR hRT
    (mem_puncturedTriangle_of_mem_ball hz)).1.1 0 (left_mem_Icc.2 zero_le_one)) hu

include hij hjl hil hab hbc hac in
/-- **Smoothness and decay** of the triangles of the changed family. -/
theorem exists_isPieceTriangle_moveEnds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : SymmetricProductSpace D.Surface D.d → E}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) e) {T : ℝ} (hRT : R < T) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle ∧
      ∃ C > 0, IsPieceTriangle e x.1 y.1 v.1 C u := by
  obtain ⟨hsm, C, hC, h⟩ := Δ.exists_isPieceTriangle_of_mem hil.symm hij hjl.symm
    (isNearlySymmetricPathFor_reverse Δ hac) hab (isNearlySymmetricPathFor_reverse Δ hbc) he
    (isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT)
    (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x) (v := ⟨y.1, y.2.2, y.2.1⟩)
    (rotateTriangle_mem_of_moveEnds Δ hK hR hRT.le hu)
  have hsm' := contMDiffOn_rotateTriangle hsm
  obtain ⟨C', hC', h'⟩ := h.exists_rotate he.contMDiff hsm hC
  obtain ⟨C'', hC'', h''⟩ := h'.exists_rotate he.contMDiff hsm' hC'
  have hsm'' := contMDiffOn_rotateTriangle hsm'
  rw [rotateTriangle_rotateTriangle_rotateTriangle] at h'' hsm''
  exact ⟨hsm'', C'', hC'', h''⟩

/-- **One constant of taming** serves all the changed families. -/
theorem exists_taming_moveEnds :
    ∃ C : ℝ, 0 < C ∧ ∀ T, R ≤ T → ∀ z ∈ puncturedTriangle, ∀ p : Fin D.d → D.Surface, Injective p →
      ∀ v w : Fin D.d → ℂ,
        mkDeriv p w = moveEnds T (vertexPaths Jab Jbc Jac) K z (SymmetricProductSpace.mk p)
          (mkDeriv p v) →
          0 ≤ ∑ k, Δ.metric.inner (p k) (I * v k) (w k) ∧
          ∑ k, (Δ.metric.inner (p k) (v k) (v k) + Δ.metric.inner (p k) (w k) (w k)) ≤
            C * ∑ k, Δ.metric.inner (p k) (I * v k) (w k) := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C, hC, hCb⟩ := exists_taming_triangleFamily hg hV hdiag (ι := Unit)
    (K := fun _ => K) continuous_const fun _ => hK
  refine ⟨C, hC, fun T hRT z hz p hp v w hvw => ?_⟩
  obtain ⟨z', hz', he⟩ := exists_moveEnds_eq hR hRT
    (eq_vertexPaths (zero_le_one.trans hR) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2) hz
  exact hCb () z' hz' p hp v w (he ▸ hvw)

include hij hjl hil hab hbc hac in
/-- **The energy** of the triangles is at most a constant times a bound of the multiplicities at the
marked points, wherever the family is changed. -/
theorem exists_energy_le_moveEnds
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) :
    ∃ C : ℝ≥0, ∀ T, R < T → ∀ (x : D.Generator i j) (y : D.Generator j l)
      (v : D.Generator i l) (ψ : D.TriClass x y v),
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ, ∀ M : ℕ,
        (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) →
          energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming_moveEnds Δ hK hR
  obtain ⟨C, -, hC⟩ := exists_isTamedField_of_taming (g := Δ.metric) G hV hdiag hC₁
  obtain ⟨K₀, hK₀⟩ := Δ.exists_energy_le_of_isTamedField G (i := l) (j := i) (l := j)
  refine ⟨C.toNNReal * K₀, fun T hRT x y v ψ u hu M hM => ?_⟩
  have hu' := rotateTriangle_mem_of_moveEnds Δ hK hR hRT.le hu
  have hfam := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT
  have hM' : ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z (rotateClass ψ) m → m ≤ (M : ℤ) :=
    fun z hz m hm => hM z hz m (by
      have := isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass hm)
      rwa [rotateClass_rotateClass_rotateClass] at this)
  rw [ENNReal.coe_mul, ← energy_rotateTriangle G hu.2.2.1]
  exact hK₀ _ C.toNNReal hfam
    (fun z hz => (hC _ fun p hp a b hab => htame T hRT.le _
      (vertexShiftFun_mem_puncturedTriangle hz) p hp a b hab).mono (Real.le_coe_toNNReal C))
    ⟨v.1, v.2.2, v.2.1⟩ x ⟨y.1, y.2.2, y.2.1⟩ _ _ hu'
    (Δ.triangle_energy_ne_top G hil.symm hij hjl.symm (isNearlySymmetricPathFor_reverse Δ hac) hab
      (isNearlySymmetricPathFor_reverse Δ hbc) hfam (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x)
      (v := ⟨y.1, y.2.2, y.2.1⟩) hu') M hM'

include hij hjl hil hab hbc hac in
/-- **The taming** of the triangles, in every turned and translated chart, with one constant, and
their isolated points on the diagonal. -/
theorem exists_taming_cornerForm_moveEnds :
    ∃ C > 0, ∀ T, R < T → ∀ {x : D.Generator i j} {y : D.Generator j l}
      {v : D.Generator i l} {ψ : D.TriClass x y v}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ →
      ∀ {r : ℂ}, ‖r‖ = 1 → ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension u)) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension u)) τ w)).Nodup := by
  obtain ⟨C, hC, hCb⟩ := exists_taming_moveEnds Δ hK hR
  refine ⟨C, hC, fun T hRT {x y v ψ u} hu {r} hr τ z hz => ?_⟩
  have hball : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      discChart r (p.1 + (p.2 + τ : ℝ) * I) ∈ ball (0 : ℂ) 1 := fun p hp =>
    mem_ball_zero_iff.2 (norm_discChart_lt hr (by simpa using hp.1))
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), moveEnds T (vertexPaths Jab Jbc Jac) K z q
        (moveEnds T (vertexPaths Jab Jbc Jac) K z q w) = -w := fun z hz =>
    (isNearlySymmetric_moveEnds Δ hK hR hRT.le hz).1.1 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨?_, ?_⟩
  · have hsol : IsStripSolution univ univ (fun p : ℝ × ℝ =>
        moveEnds T (vertexPaths Jab Jbc Jac) K (discChart r (p.1 + p.2 * I)))
        (Ioo (0 : ℝ) 1 ×ˢ univ) (cornerForm r (diskExtension u)) :=
      ⟨isOpen_Ioo.prod isOpen_univ, fun p hp =>
        (contMDiffAt_cornerForm hr hu.2.2.1 hp.1.1).contMDiffWithinAt, fun p hp =>
          mfderiv_cornerForm_equation hr (fun z hz => hsq z (mem_puncturedTriangle_of_mem_ball hz))
            hu.2.2.1 hu.2.2.2 hp.1.1, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
    have hsol' := hsol.translate_preimage τ
    have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension u) (p + (0, τ))) =
        Bubble.shiftTime (cornerForm r (diskExtension u)) τ := funext fun p =>
      congrArg (cornerForm r (diskExtension u)) (Prod.ext (by simp) rfl)
    rw [hfun] at hsol'
    have hmem := mem_puncturedTriangle_of_mem_ball
      (z := discChart r (((z + (0, τ)).1 : ℂ) + (z + (0, τ)).2 * I)) (by simpa using hball z hz)
    exact isTamedAt_of_equation (fun p hp a b hb => (hCb T hRT.le _ hmem p hp a b hb).2)
      (eq_apply_of_add_apply_eq_zero _ (hsq _ hmem _)
        (hsol'.equation z ⟨⟨by simpa using hz.1, mem_univ _⟩, hz⟩))
  · obtain ⟨_, -, hdiag⟩ := Δ.exists_taming_cornerForm hil.symm hij hjl.symm
      (isNearlySymmetricPathFor_reverse Δ hac) hab (isNearlySymmetricPathFor_reverse Δ hbc)
      (isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT)
    have hbij := bijOn_vertexShiftFun.comp bijOn_vertexShiftFun
    have hinj : InjOn (fun p : ℝ × ℝ => discChart r (p.1 + (p.2 + τ : ℝ) * I))
        (Ioo (0 : ℝ) 1 ×ˢ univ) := fun p hp q hq h => by
      have h' := injOn_discChart (fun h0 : r = 0 => by simp [h0] at hr)
        (show ((p.1 : ℂ) + (p.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
          simpa using hp.1)
        (show ((q.1 : ℂ) + (q.2 + τ : ℝ) * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 by
          simpa using hq.1) h
      exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')
    have hcont : ContinuousOn (fun p : ℝ × ℝ => discChart r (p.1 + (p.2 + τ : ℝ) * I))
        (Ioo (0 : ℝ) 1 ×ˢ univ) := fun p hp => ((contDiffAt_discChart_coord (p := (p.1, p.2 + τ))
      (Ioo_subset_Icc_self hp.1)).continuousAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + τ))
        (by fun_prop)).continuousWithinAt
    have hshift : ContinuousOn vertexShiftFun (ball 0 1) :=
      contDiffOn_vertexShiftFun.continuousOn.mono ball_subset_closedBall
    have h := eventually_nodup_comp (f := diskExtension (rotateTriangle u)) (fun w hw => by
      simpa [Bubble.shiftTime] using (hdiag (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x)
        (v := ⟨y.1, y.2.2, y.2.1⟩) (rotateTriangle_mem_of_moveEnds Δ hK hR hRT.le hu)
        norm_one 0 w hw).2)
      ((hshift.comp hshift bijOn_vertexShiftFun.mapsTo).comp hcont hball)
      (hbij.mapsTo.comp hball) (hbij.injOn.comp hinj hball) hz
    filter_upwards [h, nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)] with w hw hwz
    have hb := hball w hwz
    have he := (diskExtension_rotateTriangle u (ball_subset_closedBall (hbij.mapsTo hb))).trans
      (congrArg (diskExtension u) (congrArg Subtype.val
        (vertexShift_iterate_three ⟨_, ball_subset_closedBall hb⟩)))
    exact (congrArg (fun q => (SymmetricProductSpace.points q).Nodup) he).mp hw

end FurtherProofs.FloerNaturality

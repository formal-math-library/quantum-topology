/-
Solutions of low energy on sums of a cylinder and the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.GluedSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.JoinedCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SmallEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.UniqueSum

/-!
# Solutions of low energy on the sums along the circles of latitude

The cylinder over a closed three-manifold with a knot is joined to the projective plane along thin
tubes about the circles of latitude.  A solution whose energy is at most that of the odd bundle on
the plane is joined from a critical connection and the solution on the plane.  Their holonomies
around the tube agree.  The holonomy of the solution on the plane runs through all angles as the
circle of latitude moves, so each critical class without a holonomy `1` or `-1` along the knot
belongs to exactly one solution, and there are no others.

## Main definition

* `FurtherProofs.InstantonKnot.LatitudeSum.IsLow`: the solutions of low energy.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.exists_isLow`: solutions from both sides.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.exists_parameter`: one for each class.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Constant

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {L : Type*} [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  [T2Space L] {T' : MetricFrame I' L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
  {S : CircleSum N.Slice L M u ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : L}

omit [T2Space M] [T2Space L] in
/-- The constant connection is flat where both sides meet. -/
theorem CircleSum.IsSplit.curvature_constant (h : S.IsSplit W G Q F' Q') (hB : N.term.IsCritical B)
    (hp : p ∈ S.inner.source) (hp' : S.inner p ∈ S.outer.target) {w : Circle × ℂ}
    (hw : ‖w.2‖ ≤ S.size 2) (hpw : (S.outer.symm (S.inner p)).2 = S.tube w) (i j : Fin 4) :
    F'.curvature (G.components (S.constant B) ∘ S.inner) i j p = 0 := by
  have h1 : N.bundle.cylinder.IsConnection (pathForm fun _ => B) := hB.1.path.isConnection_pathForm
  have h2 : F.forms.IsSmoothAt (S.constant B) (S.inner p) :=
    (h.isIdentification_outer.symm.forms.isSmoothAt_comp_iff
      (f := pathForm fun _ => B) hp').2 (h1.1.isSmoothAt _)
  have h3 (i j : Fin 4) : F.curvature (S.constant B) i j (S.inner p) = 0 := by
    have h4 : (pathForm fun _ => B) =ᶠ[𝓝 (S.outer.symm (S.inner p))] S.constant B ∘ S.outer := by
      filter_upwards [S.outer.open_source.mem_nhds (S.outer.map_target hp')] with q hq
      simp only [Function.comp_apply, CircleSum.constant, S.outer.left_inv hq]
      rfl
    rw [← S.outer.right_inv hp', ← QuaternionBundle.curvature_comp (F' := N.bundle.cylinder)
      h.isIdentification_outer (S.outer.map_target hp')
      (by rw [S.outer.right_inv hp']; exact h2.isDiffAt), ← QuaternionBundle.curvature_congr h4]
    exact curvature_pathForm_eq_zero hB.1 (fun m => by rw [hpw]; exact h.curvature_tube hB hw _ _)
      i j
  have h4 : (F.stretch G).forms.IsSmoothAt (G.components (S.constant B)) (S.inner p) :=
    (MetricBundle.isSmoothAt_components G F.toMetricBundle).2 h2
  rw [QuaternionBundle.curvature_comp h.isIdentification_inner hp h4.isDiffAt,
    F.curvature_stretch G h2]
  simp [PropertyP.rotated, h3]

end Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable (D : LatitudeSum W)

/-- The pair `z` of a parameter and a connection is a solution whose energy is at most that of the
odd bundle on the projective plane. -/
structure IsLow (r : ℝ) (z : ℝ × (M → FormSpace)) : Prop where
  isSolution : ((D.family r).problem fun _ _ => ()).IsSolution z
  energy_le : ∀ᶠ R in atTop, W.energy z.2 R ≤ Real.pi ^ 2 / 2

variable {D} {r : ℝ} {z : ℝ × (M → FormSpace)}

theorem IsLow.selfDualCurvature_add_eq_zero (hz : D.IsLow r z) (x : M) (i : Fin 3) :
    (F.stretch (D.metric z.1)).selfDualCurvature ((D.metric z.1).components z.2) i x +
      (D.family r).term z.1 z.2 x i.succ = 0 := by
  have h := congrFun (congrArg WithLp.ofLp (congrFun hz.isSolution.equation_eq_zero x)) i.succ
  rw [← D.metric_family r]
  exact h

variable [I.Boundaryless] [T2Space M] [MeasurableSpace ProjectivePlane]
  [BorelSpace ProjectivePlane]

/-- **Solutions of low energy are joined** from a critical connection and the solution on the
plane. -/
theorem IsLow.isJoined (hz : D.IsLow r z) (hr : 0 < r) {r₁ η C : ℝ} (hr₁ : D.sum.radius 0 < r₁)
    (hr₁' : 16 * r₁ < D.sum.radius 1) {B' : ProjectivePlane → FormSpace}
    (hB' : (D.tube z.1).IsOnlySolution (D.side z.1) (D.sideTerm r z.1) B' (D.width / 4) r₁ η C
      (Real.pi * z.1.sigmoid)) {B : {B // N.term.IsCritical B}} {y : N.CriticalClass}
    (hy : z.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) fun _ => y) : y = ⟦B⟧ ∧
      D.sum.IsJoined (D.metric z.1) (D.side z.1) z.2 B.1 B' (16 * r₁) := by
  have hw := D.radius_lt
  have h0 := D.sum.radius_pos
  have h2 : 0 < D.sum.radius 2 := h0.trans (D.sum.strictMono_radius (by decide))
  obtain ⟨h1, B₁, hB₁, h2⟩ := (D.isSplit hr z.1).exists_isJoined (D.map_tube z.1) Real.pi_pos
    one_pos hB'.toIsRigid hr₁ hr₁' hw.le (by linarith) (hB'.isDetermined (h0.trans hr₁) le_rfl)
    hz.isSolution.isField.1 hz.selfDualCurvature_add_eq_zero hy
    (hz.energy_le.mono fun R h => h.trans_eq hB'.integral_chargeDensity.symm)
  exact ⟨h1.symm, h2.congr_left (Quotient.exact hB₁)⟩

/-- **Solutions of low energy from both sides.**  A critical connection and the solution on the
plane which are gauge equivalent in the tube are joined to a solution of low energy. -/
theorem exists_isLow [ConnectedSpace N.Slice] (hr : 0 < r) {s r₁ σ σ' η C θ : ℝ}
    {B' : ProjectivePlane → FormSpace} (hB' : (D.tube s).IsOnlySolution (D.side s)
      (D.sideTerm r s) B' (D.width / 4) r₁ η C θ) (hσ : D.sum.radius 0 ≤ σ) (hσσ' : σ < σ')
    (hσ' : σ' < D.sum.radius 1) {B : {B // N.term.IsCritical B}}
    (hB : (D.side s).IsGaugeEquivalentOn ((D.tube s).map '' tubeDomain σ (D.sum.radius 1))
      ((D.metric s).components (D.sum.constant B.1) ∘ D.sum.inner) B') :
    ∃ A ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) fun _ => ⟦B⟧, D.IsLow r (s, A) ∧
      (∀ᶠ R in atTop, W.energy A R = Real.pi ^ 2 / 2) ∧
        D.sum.IsJoined (D.metric s) (D.side s) A B.1 B' σ' ∧
          (∀ p ∉ (D.tube s).core σ', (D.metric s).components A (D.sum.inner p) = B' p) ∧
            ∃ R, (∀ k, (W.toEnd (.inl k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R) ∧
              ∀ k, (W.toEnd (.inr k)).IsConstantAfter A (⟦B⟧ : N.CriticalClass) R := by
  have hw := D.radius_lt
  have h2 : 0 < D.sum.radius 2 := D.sum.radius_pos.trans (D.sum.strictMono_radius (by decide))
  obtain ⟨A, hA, ⟨K, hK⟩, h0, h1, h2, ⟨R, h3⟩, h4⟩ := (D.isSplit hr s).exists_connection
    (D.map_tube s) Real.pi_pos one_pos hB'.toIsRigid hB'.equation_eq_zero hσ hσσ' hσ' hw.le
      (by linarith) hB
  have h5 := h4.mono fun R h => h.trans hB'.integral_chargeDensity
  refine ⟨A, ⟨A, R, hA, .of_isNear (.refl T A), Sum.forall.2 h3⟩, ⟨⟨⟨hA, K, hK⟩, funext fun x =>
    PiLp.ext (Fin.cases ?_ fun i => ?_), rfl⟩, h5.mono fun R h => h.le⟩, h5, h0, h1, R, h3⟩
  · obtain ⟨P, -, hP, -⟩ := (D.family r).exists_perturbation s
    exact (zero_add _).trans ((congrArg (fun f => f A x 0) hP).symm.trans (P.apply_zero x hA))
  · have h5 := h2 x i
    rw [← D.metric_family r] at h5
    exact h5

/-- **One solution for each class.**  The solutions of low energy from the class of a critical
connection with a twist along the knot belong to one parameter and to one class of connections, and
they return to the class of the critical connection. -/
theorem IsThin.exists_parameter [ConnectedSpace N.Slice] (hD : D.IsThin)
    (B : {B // N.term.IsCritical B})
    (hB : N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B.1) :
    ∃ s : ℝ, ∀ r > 0, (r ≤ Real.sin (Real.pi * s.sigmoid) / 2 →
      ∃ A ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) fun _ => ⟦B⟧, D.IsLow r (s, A) ∧
        ∀ᶠ R in atTop, W.energy A R = Real.pi ^ 2 / 2) ∧
      ∀ z, D.IsLow r z → r ≤ Real.sin (Real.pi * z.1.sigmoid) / 2 →
        ∀ y, z.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) (fun _ => y) → z.1 = s ∧ y = ⟦B⟧ ∧
          ∀ z', D.IsLow r z' → z'.1 = s → ∀ y',
            z'.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) (fun _ => y') →
              F.IsGaugeEquivalent z.2 z'.2 := by
  obtain ⟨r₁, hr₁, hr₁', η, hη, C, -, hD⟩ := hD
  have hw := D.radius_lt
  have h01 : D.sum.radius 0 < D.sum.radius 1 := D.sum.strictMono_radius (by decide)
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h0 := D.sum.radius_pos
  have hπ := Real.pi_pos
  -- a circle in the tube
  let v : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (0, EuclideanSpace.single 0 ((16 * r₁ + D.sum.radius 1) / 2))
  have hv2 : ‖v.2‖ = (16 * r₁ + D.sum.radius 1) / 2 := by
    simp only [v, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hv : v ∈ tubeDomain (16 * r₁) (D.sum.radius 1) :=
    ⟨by rw [hv2]; linarith, by rw [hv2]; linarith⟩
  have hv' : v ∈ tubeDomain (D.sum.radius 0) (D.sum.radius 1) := ⟨by linarith [hv.1], hv.2⟩
  -- the holonomy of the critical connection
  let a (s : ℝ) : ℝ := ((D.tube s).holonomy (D.side s)
    ((D.metric s).components (D.sum.constant B.1) ∘ D.sum.inner) (latitudeMap (1 / 2) v)).re
  have ha (s : ℝ) : a s = a 0 := congrArg QuaternionAlgebra.re (D.holonomy_components_eq hv' s 0)
  have ha1 : |a 0| < 1 := by
    have h := (D.isSplit one_pos 0).abs_re_holonomy_lt_one (D.map_tube 0) hπ (by linarith) B.2 hB
      hv'
    rwa [D.map_tube] at h
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Real.pi * s.sigmoid = Real.arccos (a 0) := by
    have h : Real.arccos (a 0) / Real.pi ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_lt] at ha1
      refine ⟨div_pos (Real.arccos_pos.2 ha1.2) hπ, (div_lt_one hπ).2 ?_⟩
      exact lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
        rw [Real.arccos_eq_pi] at h
        linarith
    rw [← Real.range_sigmoid] at h
    obtain ⟨s, hs⟩ := h
    exact ⟨s, by rw [hs, mul_div_cancel₀ _ hπ.ne']⟩
  have hs' : Real.cos (Real.pi * s.sigmoid) = a 0 := by
    rw [abs_lt] at ha1
    rw [hs, Real.cos_arccos ha1.1.le ha1.2.le]
  refine ⟨s, fun r hr => ⟨fun hrs => ?_, fun z hz hrz y hy => ?_⟩⟩
  · obtain ⟨B', hB'⟩ := hD s r ⟨hr, hrs⟩
    have hv₁ : v ∈ tubeDomain r₁ (D.sum.radius 1) := ⟨by linarith [hv.1], hv.2⟩
    have h1 : (D.side s).IsGaugeEquivalentOn ((D.tube s).map '' tubeDomain r₁ (D.sum.radius 1))
        ((D.metric s).components (D.sum.constant B.1) ∘ D.sum.inner) B' := by
      refine FlatTube.isGaugeEquivalentOn_of_re_holonomy_eq hπ one_pos (h0.trans hr₁).le
        (by linarith) (fun w hw => ?_) (fun w hw => ⟨hB'.isConnection.1.isSmoothAt _, fun i =>
          ⟨hB'.isConnection.2 _ i, fun j => hB'.curvature_eq_zero
            (mem_image_of_mem _ (show ‖w.2‖ ≤ _ by linarith [hw.2])) i j⟩⟩) hv₁ ?_
      · have hw' : w ∈ tubeDomain (D.sum.radius 0) (D.sum.radius 1) := ⟨hr₁.trans hw.1, hw.2⟩
        have h2 := D.sum.inner_mem_target (D.map_tube s) (by linarith) hw'
        obtain ⟨b, hb, hb'⟩ := D.sum.exists_norm_lt (D.map_tube s) (by linarith) hw'
        rw [D.map_tube]
        refine ⟨(D.isSplit hr s).isSmoothAt_constant B.2.1 h2.1 h2.2, fun i => ⟨?_, fun j =>
          (D.isSplit hr s).curvature_constant B.2 h2.1 h2.2 (w := (_, b)) hb.le hb' i j⟩⟩
        have h3 (x : M) (j : Fin 4) : (D.sum.constant B.1 x j).re = 0 :=
          Fin.cases rfl (fun j => B.2.1.2 _ j) j
        simp [MetricFrame.Stretch.components_apply, Fin.sum_univ_four, h3]
      · rw [hB'.re_holonomy (by linarith [hv.2]), hs', ← ha s, D.map_tube]
    obtain ⟨A, hA, h2, h3, -⟩ := exists_isLow hr hB' hr₁.le (by linarith : r₁ < 16 * r₁) hr₁' h1
    exact ⟨A, hA, h2, h3⟩
  · obtain ⟨B', hB'⟩ := hD z.1 r ⟨hr, hrz⟩
    obtain ⟨h1, h2⟩ := hz.isJoined hr hr₁ hr₁' hB' hy
    have h3 := FlatTube.re_holonomy_eq_of_isGaugeEquivalentOn (U := D.tube z.1) (by linarith)
      (by linarith) (fun w hw => ?_) (by
        rw [D.map_tube]
        exact h2.isGaugeEquivalentOn (D.isSplit hr z.1) (D.map_tube z.1) (by linarith)
          (by linarith)) hv
    · rw [hB'.re_holonomy (by linarith [hv.2]), D.map_tube] at h3
      have h4 : Real.cos (Real.pi * z.1.sigmoid) = Real.cos (Real.pi * s.sigmoid) :=
        h3.symm.trans ((ha z.1).trans hs'.symm)
      have h5 (t : ℝ) : Real.pi * t.sigmoid ∈ Icc 0 Real.pi :=
        ⟨by positivity [Real.sigmoid_pos t], mul_le_of_le_one_right hπ.le t.sigmoid_le_one⟩
      have h6 : z.1 = s := Real.sigmoid_injective
        (mul_left_cancel₀ hπ.ne' (Real.injOn_cos (h5 _) (h5 _) h4))
      refine ⟨h6, h1, ?_⟩
      rintro ⟨t, A'⟩ hz' rfl y' hy'
      obtain rfl : z.1 = t := h6
      exact h2.isGaugeEquivalent (D.isSplit hr z.1) (D.map_tube z.1) hπ (by linarith) hr₁'
        (by linarith) (fun w => hB'.exists_extension (by linarith) hr₁' (by linarith))
        (hz'.isJoined hr hr₁ hr₁' hB' hy').2 (.refl _)
    · have h2 := D.sum.inner_mem_target (D.map_tube z.1) (by linarith)
        (v := w) ⟨by linarith [hw.1], hw.2⟩
      rw [D.map_tube]
      exact (D.isSplit hr z.1).isSmoothAt_constant B.2.1 h2.1 h2.2

end LatitudeSum

end FurtherProofs.InstantonKnot

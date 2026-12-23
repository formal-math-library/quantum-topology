/-
Reflected metrics on a sum along a small circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Distortion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Conjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.VertexSolutions

/-!
# Reflections of the metrics

Near the line opposite to a vertex the metrics on the side of the projective plane are invariant
under the reflection in this line.  So the reflection changes them on a compact part of the affine
plane only, and on the path from the metrics near the vertex to their images there are no solutions
with little energy.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.IsReflection.exists_isCompact_metric`: the metrics.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsReflection.eventually_not_energy_le`: the path.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The motion of the circles of latitude commutes with complex conjugation. -/
theorem IsLatitudeMotion.apply_conjugate
    {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {R : ℝ} (h : IsLatitudeMotion ψ R)
    (t : ℝ) (p : ProjectivePlane) : ψ t (conjugate p) = conjugate (ψ t p) := by
  obtain ⟨κ, h1, -, -, r, -, h2⟩ := h.exists_eq_monomial
  simp only [h1, h2, share_conjugate, conjugate_monomial]

/-- Complex conjugation as a homeomorphism. -/
private def conjugateHomeomorph : ProjectivePlane ≃ₜ ProjectivePlane where
  toFun := conjugate
  invFun := conjugate
  left_inv := conjugate_conjugate
  right_inv := conjugate_conjugate
  continuous_toFun := contMDiff_conjugate.continuous
  continuous_invFun := contMDiff_conjugate.continuous

private theorem isIsometry_conjugate {C : latitudeFrame.Stretch} {c : ℝ}
    (hC : ∀ x, C.toFun x = c • 1) : (latitudeFrame.stretch C).IsIsometry (latitudeFrame.stretch C)
      conjugateHomeomorph.toOpenPartialHomeomorph where
  contMDiffOn := contMDiff_conjugate.contMDiffOn
  contMDiffOn_symm := contMDiff_conjugate.contMDiffOn
  exists_turn x _ := ⟨_, derivMatrix_conjugate_mem x, MetricFrame.mfderiv_stretch_eq_iff.2 (by
    rw [hC, hC, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum.IsReflection

variable {D : LatitudeSum W} {j : Fin 3} {r : M ≃ₘ⟮I, I⟯ M} (hr : D.IsReflection j r)
include hr

/-- **The reflected metrics** differ from the given ones only on a compact part of the affine
plane. -/
theorem exists_isCompact_metric (hj : j ≠ 2) : ∃ K, IsCompact K ∧ K ⊆ D.affinePart j ∧
    ∀ (s : ℝ) (G : T.Stretch), (∀ x, (G.toFun x).PosDef) →
      (T.stretch G).IsIsometry (T.stretch (D.metric s)) r.toHomeomorph.toOpenPartialHomeomorph →
        ∀ x ∉ K, G.toFun x = (D.metric s).toFun x := by
  obtain ⟨C, hC, hCB, h1⟩ := hr.exists_isCompact
  obtain ⟨V, hV, hV', h2⟩ := eventually_nhdsSet_iff_exists.1 hr.eventually_eq
  set B := latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}
  have hBs : Bᶜ ⊆ D.sum.inner.source := D.compl_image_latitudeMap_subset
  set O := Bᶜ ∩ conjugate ⁻¹' Bᶜ
  have hOo : IsOpen O := D.isClosed_image_latitudeMap.isOpen_compl.inter
    (D.isClosed_image_latitudeMap.isOpen_compl.preimage contMDiff_conjugate.continuous)
  have hOB : Disjoint O B := disjoint_left.2 fun p hp => hp.1
  have hOj (p) (hp : share j p = 0) : p ∈ O :=
    ⟨D.notMem_image_latitudeMap hj hp,
      D.notMem_image_latitudeMap hj ((share_conjugate j p).trans hp)⟩
  have hCs : C ⊆ D.sum.inner.source := fun p hp => hBs (disjoint_left.1 hCB hp)
  refine ⟨D.sum.inner '' (C \ (V ∩ O)), (hC.diff (hV.inter hOo)).image_of_continuousOn
    (D.sum.inner.continuousOn.mono (sdiff_subset.trans hCs)), image_mono fun p hp =>
      ⟨disjoint_left.1 hCB hp.1, fun h => hp.2 ⟨hV' h, hOj p h⟩⟩, fun s G hG hGr x hx => ?_⟩
  have hs : ((D.metric s).toFun x).PosDef := by
    have h3 := (D.isOver 1).posDef s x
    rwa [D.metric_family] at h3
  by_cases hxO : x ∈ D.sum.inner '' (V ∩ O)
  · obtain ⟨c, C', hC', he⟩ := D.exists_isIsometry_place (s := s) (G := D.metric s) hOo hOB
      fun _ _ _ => rfl
    set ψ := D.motion s.sigmoid
    have h3 {p} (hp : p ∈ O) : (D.place s hOo).symm (D.sum.inner p) = ψ p :=
      congrArg ψ (D.sum.inner.left_inv (hBs hp.1))
    have h4 {p} (hp : p ∈ O) : ψ p ∈ (D.place s hOo).source ∧
        D.place s hOo (ψ p) = D.sum.inner p := by
      have h5 : ψ.symm (ψ p) = p := ψ.symm_apply_apply p
      refine ⟨⟨mem_univ _, ?_⟩, congrArg D.sum.inner h5⟩
      show ψ.symm (ψ p) ∈ D.sum.inner.source ∩ O
      rw [h5]
      exact ⟨hBs hp.1, hp⟩
    have h5 {p} (hp : p ∈ O) : conjugate p ∈ O := ⟨hp.2, by
      rw [mem_preimage, conjugate_conjugate]
      exact hp.1⟩
    have h6 {p} (hp : p ∈ O) :
        conjugate ((D.place s hOo).symm (D.sum.inner p)) = ψ (conjugate p) :=
      (congrArg conjugate (h3 hp)).trans (D.isLatitudeMotion.apply_conjugate _ p).symm
    refine hGr.toFun_eq ((he.symm.trans (isIsometry_conjugate hC')).trans he) (mem_univ x) ?_ ?_
      (hG x) hs
    · obtain ⟨p, hp, rfl⟩ := hxO
      refine ⟨⟨?_, mem_univ _⟩, ?_⟩
      · have h7 := (D.place s hOo).map_source (h4 hp.2).1
        rwa [(h4 hp.2).2] at h7
      · show conjugate ((D.place s hOo).symm (D.sum.inner p)) ∈ (D.place s hOo).source
        rw [h6 hp.2]
        exact (h4 (h5 hp.2)).1
    · filter_upwards [(D.sum.inner.isOpen_image_of_subset_source (hV.inter hOo)
        (inter_subset_right.trans (inter_subset_left.trans hBs))).mem_nhds hxO]
      rintro _ ⟨p, hp, rfl⟩
      refine (h2 p hp.1).trans ?_
      show _ = D.place s hOo (conjugate ((D.place s hOo).symm (D.sum.inner p)))
      rw [h6 hp.2, (h4 (h5 hp.2)).2]
  · have hCc := hC.image_of_continuousOn (D.sum.inner.continuousOn.mono hCs)
    have h3 : x ∉ D.sum.inner '' C := by
      rintro ⟨p, hp, rfl⟩
      exact hx ⟨p, ⟨hp, fun h => hxO ⟨p, h, rfl⟩⟩, rfl⟩
    refine hGr.toFun_eq (MetricFrame.isIdentification_refl_iff.2 rfl).isIsometry (mem_univ x)
      (mem_univ x) ?_ (hG x) hs
    filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds h3] with y hy using h1 y hy

/-- **On the path from the metrics near a vertex to the reflected ones** there are no solutions with
little energy. -/
theorem eventually_not_energy_le [I.Boundaryless] [ConnectedSpace N.Slice]
    (hE : Module.finrank ℝ E = 4) (hN : N.term.IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hj : j ≠ 2) (hD : D.HasDiscs j) : ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)),
      ∀ G' : T.Stretch, (∀ x, (G'.toFun x).PosDef) →
        (T.stretch G').IsIsometry (T.stretch (D.metric s)) r.toHomeomorph.toOpenPartialHomeomorph →
          ∀ r₀ > 0, ∀ c ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G : T.Stretch,
            (∀ x, G.toFun x = (1 - a) • (D.metric s).toFun x + a • G'.toFun x) →
              ∀ A, F.IsConnection A → (∀ x (m : Fin 3),
                (F.stretch G).selfDualCurvature (G.components A) m x +
                  D.partialTerm r₀ s c A x m.succ = 0) →
                    ¬ ∀ᶠ R in atTop, W.energy A R ≤ Real.pi ^ 2 / 2 := by
  obtain ⟨K, hK, hKD, h1⟩ := hr.exists_isCompact_metric hj
  have hKj : Disjoint K (D.line j) := disjoint_left.2 fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hKD hx
    rintro ⟨q, hq, h3⟩
    exact hp.2 (D.sum.inner.injOn hq.1 (D.compl_image_latitudeMap_subset hp.1) h3 ▸ hq.2)
  have hrK : Disjoint (r '' K) (D.line j) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, h3⟩
    have h4 : share j (conjugate q) = 0 := (share_conjugate j q).trans hq.2
    have h5 := hr.eventually_eq.self_of_nhdsSet _ h4
    rw [conjugate_conjugate, h3] at h5
    exact disjoint_left.1 hKj hx ⟨conjugate q, ⟨D.compl_image_latitudeMap_subset
      (D.notMem_image_latitudeMap hj h4), h4⟩, r.injective h5⟩
  obtain ⟨b₁, hb₁⟩ := D.exists_condition_metric_le hj hK hKj
  obtain ⟨b₂, hb₂⟩ := D.exists_condition_metric_le hj (hK.image r.continuous) hrK
  obtain ⟨b₃, hb₃⟩ := T.exists_condition_derivMatrix_le (T' := T) (r := fun (_ : ℝ) x => r x)
    (r.contMDiff.comp contMDiff_snd) (fun _ x => MetricFrame.det_derivMatrix_ne_zero
      (r.contMDiff.mdifferentiable (by simp) x) (r.symm.contMDiff.mdifferentiable (by simp) (r x))
        (.of_forall r.symm_apply_apply)) ((isCompact_singleton (x := 0)).prod hK)
  filter_upwards [hb₁, hb₂, D.eventually_not_energy_le hE hN hM hT hj hD hK hKD
    (16 * max (24 * b₁ ^ 2) (24 * (b₂ * b₃) ^ 2) ^ 3)] with s hs₁ hs₂ hs G' hG' hr' r₀ hr₀ c hc a ha
      G hG
  refine hs r₀ hr₀ c hc G (fun x hx => ?_) fun x hx => ?_
  · rw [hG, h1 s G' hG' hr' x hx, ← add_smul, sub_add_cancel, one_smul]
  · refine MetricFrame.Stretch.distortion_le_of_eq_add ha ?_ (hG' x) ?_ ?_ (hG x)
    · have h2 := (D.isOver 1).posDef s x
      rwa [D.metric_family] at h2
    · refine ((D.metric s).distortion_le_condition x).trans (le_trans ?_ (le_max_left _ _))
      gcongr
      exacts [condition_nonneg _, hs₁ x hx]
    · refine (G'.distortion_le_condition x).trans (le_trans ?_ (le_max_right _ _))
      gcongr
      · exact condition_nonneg _
      · refine (hr'.condition_le (mem_univ x)).trans ?_
        exact mul_le_mul (hs₂ _ ⟨x, hx, rfl⟩) (hb₃ (0, x) ⟨rfl, hx⟩) (condition_nonneg _)
          ((condition_nonneg _).trans (hs₂ _ ⟨x, hx, rfl⟩))

end LatitudeSum.IsReflection

end FurtherProofs.InstantonKnot

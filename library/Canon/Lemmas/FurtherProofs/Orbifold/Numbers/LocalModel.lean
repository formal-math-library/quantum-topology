/-
Small parts of three-orbifolds in quotients of closed manifolds by involutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.InvolutiveFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.RotationModel
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Involution
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.LinearChart

/-!
# Local models of three-orbifolds

Near a point whose local group has order at most two an orbifold of dimension three, with its metric
and a bundle of quaternion algebras, is a part of a closed one which is the quotient of a closed
manifold by involutions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isInvolutive`
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The orientation of a composite changes with a sign in the middle. -/
private theorem det_derivMatrix_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : InstantonKnot.MetricFrame I M 3) (T' : InstantonKnot.MetricFrame J N 3)
    {f : M → V} {g : V → N} {y : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f y)
    (hg : MDifferentiableAt 𝓘(ℝ, V) J g 0) (hy : f y = 0) :
    (T.derivMatrix T' (fun u => g (-f u)) y).det =
      -(T.derivMatrix T' (fun u => g (f u)) y).det := by
  have h1 : HasMFDerivAt 𝓘(ℝ, V) J g (f y) (mfderiv 𝓘(ℝ, V) J g 0 : V →L[ℝ] E') := by
    rw [hy]
    exact hg.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, V) J g (-f y) (mfderiv 𝓘(ℝ, V) J g 0 : V →L[ℝ] E') := by
    rw [hy, neg_zero]
    exact hg.hasMFDerivAt
  have h3 (v : E) : (mfderiv I J (fun u => g (-f u)) y : E →L[ℝ] E') v =
      -(mfderiv I J (fun u => g (f u)) y : E →L[ℝ] E') v := by
    refine (congrArg (fun L : E →L[ℝ] E' => L v) (h2.comp y hf.hasMFDerivAt.neg).mfderiv).trans
      (Eq.trans ?_ (congrArg (fun L : E →L[ℝ] E' => -L v) (h1.comp y hf.hasMFDerivAt).mfderiv).symm)
    exact map_neg (mfderiv 𝓘(ℝ, V) J g 0 : V →L[ℝ] E') ((mfderiv I 𝓘(ℝ, V) f y : E →L[ℝ] V) v)
  have h4 : g (-f y) = g (f y) := by rw [hy, neg_zero]
  have h5 : T.derivMatrix T' (fun u => g (-f u)) y = -T.derivMatrix T' (fun u => g (f u)) y := by
    ext i j
    refine (congrArg (fun z => (T'.coeff j z : E' →ₗ[ℝ] ℝ)
      ((mfderiv I J (fun u => g (-f u)) y : E →L[ℝ] E') (T.frame i y))) h4).trans ?_
    exact (congrArg (T'.coeff j (g (f y)) : E' →ₗ[ℝ] ℝ) (h3 (T.frame i y))).trans
      (map_neg (T'.coeff j (g (f y)) : E' →ₗ[ℝ] ℝ) _)
  rw [h5, Matrix.det_neg]
  simp [pow_succ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Small parts of three-orbifolds are parts of quotients by involutions**, together with their
metrics and bundles, near each point whose local group has order at most two. -/
theorem QuaternionBundle.exists_isInvolutive {T : MetricFrame I X 3} (F : QuaternionBundle T)
    (hX : IsSharp I X) {x : X} (h : IsDoubleAt I (lift x : Cover I X)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : OrbifoldSpace (𝓡 3) Y) (_ : IsInvolutive (𝓡 3) Y) (T' : MetricFrame (𝓡 3) Y 3)
      (F' : QuaternionBundle T') (j : OpenPartialHomeomorph X Y), x ∈ j.source ∧
        F.toMetricBundle.IsIdentification F'.toMetricBundle j := by
  obtain ⟨W, s, e, m, hyW, -, hW, hs, he, hmm, hem⟩ := h.exists_involution univ_mem
  set y : Cover I X := lift x
  have hm : m ∈ s := (hs m).2 (.inr rfl)
  have hmy : move m y = y := by
    obtain rfl | h := hem
    exacts [he y hyW, h]
  have hWy : W ∈ 𝓝 y := hW.isOpen.mem_nhds hyW
  have hmm' : ∀ᶠ u in 𝓝 y, move m (move m u) = u := mem_of_superset hWy hmm
  have hmW : y ∈ (move m).source := hW.subset_source hm hyW
  obtain ⟨L, a, hLa, hdet⟩ := T.exists_rotation hmW hmy
  have haa (v) : a (a v) = v := by
    obtain ⟨v, rfl⟩ := L.surjective v
    exact (congrArg a (hLa v)).trans ((hLa _).trans (congrArg L
      (mfderiv_mfderiv_of_involution ((contMDiffOn_move m).contMDiffAt
        ((move m).open_source.mem_nhds hmW)) hmm' hmy v)))
  obtain ⟨R, B, hB, hBm, hRm, hR, hRB⟩ := F.exists_involutiveFrame hmW hmy hmm'
  obtain ⟨φ, ρ, hφO, hyφ, hφy, -, h1, h2, h3⟩ := exists_linearChart
    (mem_of_superset hWy fun u hu => (contMDiffOn_move m).contMDiffAt
      ((move m).open_source.mem_nhds (hW.subset_source hm hu))) hmm' hmy L a hLa
    (inter_mem hWy (inter_mem hR hRB))
  -- the fibres of the projection near the point
  have hproj {u v : Cover I X} (hu : u ∈ φ.source) (hv : v ∈ φ.source) :
      proj u = proj v ↔ v = u ∨ v = move m u := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hW.surjOn (hφO hu).1 ⟨(hφO hv).1, h.symm⟩
      obtain rfl | rfl := (hs k).1 hk
      exacts [.inl (he u (hφO hu).1), .inr rfl]
    · rintro (rfl | rfl)
      exacts [rfl, (proj_move m (hW.subset_source hm (hφO hu).1)).symm]
  have haB (ha : ∀ v, a v = v) (q : ℍ[ℝ]) : B q = q := by
    obtain ⟨u, hur, hu⟩ := dense_regular.inter_nhds_nonempty (φ.open_source.mem_nhds hyφ)
    obtain ⟨q, rfl⟩ := (R u).surjective q
    have h := (hφO hu).2.2 hur q
    rw [φ.injOn (h3 u hu).1 hu (((h3 u hu).2).trans (ha _))] at h
    exact h.symm
  obtain ⟨Y, _, _, _, _, _, T', F', g, R', hY, hg, hg1, hg2, hgp, hR'm, hR', hR'B⟩ :=
    exists_rotationModel haa hdet hB hBm haB
  have hgi {v w} : g v = g w ↔ v = w :=
    g.injOn.eq_iff (hg.ge (mem_univ _)) (hg.ge (mem_univ _))
  let θ (c : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    (φ.trans c.toHomeomorph.toOpenPartialHomeomorph).trans g
  have hθs (c) : (θ c).source = φ.source := by
    ext
    simp [θ, hg]
  have hθ (c) : ContMDiffOn I (𝓡 3) ∞ (θ c) (θ c).source :=
    (hg1.comp c.contDiff.contMDiff).comp_contMDiffOn (h1.mono (hθs c).le)
  have hθ' (c) : ContMDiffOn (𝓡 3) I ∞ (θ c).symm (θ c).target :=
    (h2.comp' c.symm.contDiff.contMDiff.contMDiffOn).comp' hg2
  have hyθ (c) : y ∈ (θ c).source := (hθs c).ge hyφ
  -- the orientation is kept after a change of the signs of the coordinates
  obtain ⟨c, hc, hd⟩ : ∃ c : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, a (c v) = c (a v)) ∧ 0 < (T.cover.derivMatrix T'.cover (θ c) y).det := by
    have h4 : (T.cover.derivMatrix T'.cover (θ (.refl ℝ _)) y).det ≠ 0 :=
      InstantonKnot.MetricFrame.det_derivMatrix_ne_zero (g := (θ (.refl ℝ _)).symm)
        (((hθ _).contMDiffAt ((θ _).open_source.mem_nhds (hyθ _))).mdifferentiableAt (by simp))
        (((hθ' _).contMDiffAt ((θ _).open_target.mem_nhds
          ((θ _).map_source (hyθ _)))).mdifferentiableAt (by simp))
        (mem_of_superset ((θ _).open_source.mem_nhds (hyθ _)) fun u hu => (θ _).left_inv hu)
    obtain h4 | h4 := h4.lt_or_gt
    · exact ⟨.neg ℝ, map_neg a, (neg_pos.2 h4).trans_eq (det_derivMatrix_neg T.cover T'.cover
        ((h1.contMDiffAt (φ.open_source.mem_nhds hyφ)).mdifferentiableAt (by simp))
          (hg1.mdifferentiable (by simp) 0) hφy).symm⟩
    · exact ⟨.refl ℝ _, fun _ => rfl, h4⟩
  have hθp {u v : Cover I X} (hu : u ∈ φ.source) (hv : v ∈ φ.source) :
      proj (θ c u) = proj (θ c v) ↔ proj u = proj v := by
    rw [hproj hu hv]
    refine (hgp _ _).trans (or_congr (hgi.trans ?_) (hgi.trans ?_))
    · exact c.injective.eq_iff.trans (φ.injOn.eq_iff hv hu)
    · show c (φ v) = a (c (φ u)) ↔ _
      rw [hc, c.injective.eq_iff, ← (h3 u hu).2]
      exact φ.injOn.eq_iff hv (h3 u hu).1
  have hR'i (z) (p q : ℍ[ℝ]) : (R' z).symm (p * q) = (R' z).symm p * (R' z).symm q :=
    (R' z).injective (by simp [hR'm])
  have hθy : θ c y = g 0 := by
    show g (c (φ y)) = g 0
    rw [hφy, map_zero]
  have hlift : θ c y = lift (proj (θ c y)) := by
    obtain h4 | h4 := (hgp 0 (lift (proj (g 0)))).1 (proj_lift _).symm
    · rw [hθy, h4]
    · rw [hθy, h4, map_zero]
  have hcov : F.cover.IsCovered F'.cover (θ c)
      fun u => (R u).trans (R' (θ c u)).symm := by
    refine InstantonKnot.MetricBundle.isCovered_of_forall fun s u hu hs => ?_
    have hk := T.cover.mem_source_index u
    have h4 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun z =>
        (((R z).symm.trans (F.cover.turn (T.cover.index u) z)).toContinuousLinearEquiv :
          ℍ[ℝ] →L[ℝ] ℍ[ℝ])) u := InstantonKnot.contMDiffAt_clm_of_apply fun q =>
      (InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 ((hφO (hθs c ▸ hu)).2.1 q)
    exact (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (h4.clm_apply
      (((hR' _ s).1 hs).comp u ((hθ c).contMDiffAt ((θ c).open_source.mem_nhds hu))))
  have hreg (u) (hu : u ∈ (θ c).source) (v) (hv : v ∈ (θ c).source) (hur : u ∈ regular)
      (huv : proj u = proj v) :
      (R u).trans (R' (θ c u)).symm = (R v).trans (R' (θ c v)).symm := by
    rw [hθs] at hu hv
    by_cases h4 : v = u
    · rw [h4]
    obtain rfl := ((hproj hu hv).1 huv).resolve_left h4
    have h5 : θ c (move m u) = g (a (c (φ u))) := by
      show g (c (φ (move m u))) = _
      rw [(h3 u hu).2, hc]
    refine LinearIsometryEquiv.ext fun q => ?_
    show (R' (θ c u)).symm (R u q) = (R' (θ c (move m u))).symm (R (move m u) q)
    rw [LinearIsometryEquiv.eq_symm_apply, h5, hR'B, (hφO hu).2.2 hur]
    · exact congrArg B ((R' (θ c u)).apply_symm_apply _)
    · rw [hc, ← (h3 u hu).2]
      exact fun h => h4 (φ.injOn hv hu (c.injective h))
  obtain ⟨T₁, F₁, j, hj⟩ := F.exists_isIdentification_of_isCovered F' hX hY (hθ c) (hθ' c)
    (fun u hu v hv => hθp (hθs c ▸ hu) (hθs c ▸ hv)) (hyθ c) hlift hd hcov
    (fun u p q => by simp [hRm, hR'i]) hreg
  exact ⟨Y, _, ‹_›, ‹_›, _, ‹_›, T₁, F₁, j, hj⟩

end FurtherProofs.Orbifold

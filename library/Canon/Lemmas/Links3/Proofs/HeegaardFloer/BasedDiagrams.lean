/-
Based diagrams and multi-pointed Heegaard diagrams on surfaces.
-/
import Canon.Export.Surgery.SurfaceDiagram
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerCrossing
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.SURG.AxesVelocity
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Based diagrams and Heegaard diagrams on surfaces

A based diagram `FarFloer.Based.BasedDiagram` is given on a Riemann surface and does not count its
circles; a multi-pointed Heegaard diagram `Export.IsSurfaceDiagram` of genus `g` with `k` basepoints
is given on an oriented smooth surface and has `g + k - 1` circles in each family.  Every oriented
closed surface underlies a Riemann surface, so the two notions agree for based diagrams with this
number of circles, at least one in each family.

## Main results

* `isSurfaceDiagram_iff`: the diagrams with at least one circle in each family are the based
  diagrams with `genus + k - 1` circles.
* `crosses_iff`: transversality by velocities and by positive charts is the same.
* `isAdmissible_iff`, `isLevel_toBasedDiagram_iff`, `holdsForGenericPath_iff`: admissibility, the
  filtration levels and generic paths of based diagrams.
-/

open Set Function Filter Topology HeegaardFloer FarFloer.Based Manifold3 Export
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Published3.Links.BasedDiagrams

/-- The complex line as the plane. -/
private def plane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

private theorem plane_apply (z : ℂ) : plane z 0 = z.re ∧ plane z 1 = z.im := by
  simp [plane]

/-- The reflection of the plane in its first axis. -/
private def reflection : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  plane.symm.trans (Complex.conjCLE.trans plane)

private theorem reflection_apply (v : EuclideanSpace ℝ (Fin 2)) :
    reflection v 0 = v 0 ∧ reflection v 1 = -v 1 := by
  obtain ⟨z, rfl⟩ := plane.surjective v
  simp [reflection, plane_apply]

/-- The reflection reverses the orientation of the plane. -/
private theorem preserves_reflection :
    (-Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      reflection := by
  have hd : LinearMap.det (reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0 := by
    have : (reflection.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (plane.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (plane.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) := rfl
    rw [this, LinearMap.det_conj, Complex.det_conjAe]
    norm_num
  set w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Manifold.Orientation.euclidean 2).toFun 0
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv reflection (-w)
  rw [(_root_.Orientation.map_eq_neg_iff_det_neg (-w) reflection.toLinearEquiv (by simp)).2 hd,
    _root_.Orientation.neg_neg_eq] at h
  exact h

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- A smooth chart onto the disc in which two sets are the two axes gives a positive chart onto the
plane in which they are the axes. -/
theorem exists_positiveChart (o : Manifold.Orientation (𝓡 2) X) {A B : Set X} {p : X}
    {Ψ : OpenPartialHomeomorph X ℂ} (ht : Ψ.target = Metric.ball 0 1) (hp : p ∈ Ψ.source)
    (h0 : Ψ p = 0) (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Ψ Ψ.source)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ Ψ.symm Ψ.target)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) :
    ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)),
      c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X ∧
      (∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 2) c x) ∧
      c.target = univ ∧ p ∈ c.source ∧ c p = 0 ∧
      (∀ x ∈ c.source, x ∈ A ↔ c x 1 = 0) ∧ ∀ x ∈ c.source, x ∈ B ↔ c x 0 = 0 := by
  set U := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hU : ∀ z ∈ Metric.ball (0 : ℂ) 1, ((U.symm z).re = 0 ↔ z.re = 0) ∧
      ((U.symm z).im = 0 ↔ z.im = 0) := fun z hz => by
    have hpos : 0 < (√(1 - ‖z‖ ^ 2))⁻¹ := by
      have : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    constructor <;> simp [U, OpenPartialHomeomorph.univUnitBall, hpos.ne']
  set c := (Ψ.trans U.symm).transHomeomorph plane.toHomeomorph with hc
  have hcs : c.source = Ψ.source := by
    ext x
    simp only [hc, OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, mem_preimage]
    exact and_iff_left_of_imp fun hx => (ht ▸ Ψ.map_source hx :)
  have hct : c.target = univ := by
    ext v
    simp only [hc, OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.trans_target,
      mem_preimage, mem_inter_iff, mem_univ, iff_true]
    exact ⟨mem_univ _, ht ▸ U.map_source (mem_univ _)⟩
  have hcx : ∀ x, c x = plane (U.symm (Ψ x)) := fun x => rfl
  have hcf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source :=
    (plane.contDiff.comp_contDiffOn
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm).contMDiffOn.comp (hcs ▸ hf)
      fun x hx => (ht ▸ Ψ.map_source (hcs ▸ hx) :)
  have hcb : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target :=
    hs.comp (OpenPartialHomeomorph.contDiff_univUnitBall.comp
      plane.symm.contDiff).contMDiff.contMDiffOn fun v _ =>
        show U (plane.symm v) ∈ Ψ.target by rw [ht]; exact U.map_source (mem_univ _)
  have hcm := c.mem_maximalAtlas_of_contMDiffOn hcf hcb
  have hconn : IsPreconnected c.source := by
    rw [← c.symm_image_target_eq_source, hct]
    exact isPreconnected_univ.image _ (by simpa only [hct] using c.continuousOn_symm)
  have hcl : ∀ x ∈ c.source, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c x := fun x hx =>
    ⟨⟨c.toPartialEquiv, c.open_source, c.open_target, hcf, hcb⟩, hx, fun _ _ => rfl⟩
  have hcA : ∀ x ∈ c.source, x ∈ A ↔ c x 1 = 0 := fun x hx => by
    rw [(hax x (hcs ▸ hx)).1, hcx, (plane_apply _).2,
      (hU _ (ht ▸ Ψ.map_source (hcs ▸ hx))).2]
  have hcB : ∀ x ∈ c.source, x ∈ B ↔ c x 0 = 0 := fun x hx => by
    rw [(hax x (hcs ▸ hx)).2, hcx, (plane_apply _).1,
      (hU _ (ht ▸ Ψ.map_source (hcs ▸ hx))).1]
  have hc0 : c p = 0 := by
    rw [hcx, h0, OpenPartialHomeomorph.univUnitBall_symm_apply_zero, map_zero]
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o
    (Manifold.Orientation.euclidean 2) (by simp) hconn hcl with h | h
  · exact ⟨c, hcm, h, hct, hcs ▸ hp, hc0, hcA, hcB⟩
  · refine ⟨c.transHomeomorph reflection.toHomeomorph,
      (c.transHomeomorph _).mem_maximalAtlas_of_contMDiffOn
        (reflection.contDiff.contMDiff.comp_contMDiffOn hcf)
        (hcb.comp reflection.symm.contDiff.contMDiff.contMDiffOn fun _ hv => hv),
      fun x hx => (preserves_reflection (c x)).comp (h x hx)
        (reflection.differentiableAt.mdifferentiableAt)
        ((hcl x hx).mdifferentiableAt (by simp)), ?_, hcs ▸ hp, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp [hct]
    · exact (congrArg reflection hc0).trans (map_zero _)
    · exact (hcA x hx).trans (by simp [(reflection_apply _).2])
    · exact (hcB x hx).trans (by simp [(reflection_apply _).1])

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A diffeomorphism carries smoothly embedded circles to smoothly embedded circles. -/
theorem isSmoothEmbedding_comp_iff (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {c : Circle → S} :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Φ ∘ c) ↔
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  have : T2Space X := Φ.toHomeomorph.t2Space
  rw [Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp),
    Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)]
  have hc : ContMDiff (𝓡 1) (𝓡 2) ∞ (Φ ∘ c) ↔ ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
    Φ.contMDiff_diffeomorph_comp_iff (by simp)
  rw [hc, (show Injective Φ from Φ.injective).of_comp_iff]
  refine and_congr_right fun hs => and_congr_right fun _ => forall_congr' fun x => ?_
  rw [mfderiv_comp x (Φ.contMDiff.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _),
    ← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) (c x)).injective.of_comp_iff _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- Near a point of one of finitely many disjoint circles lies no point of the others. -/
private theorem eventually_mem_range_iff [T2Space X] {d : ℕ} {c : Fin d → Circle → X}
    (hc : ∀ i, Continuous (c i)) (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (i : Fin d) (s : Circle) : ∀ᶠ x in 𝓝 (c i s), x ∈ range (c i) ↔ x ∈ circleSet c := by
  have hcl : ∀ j, j ≠ i → ∀ᶠ x in 𝓝 (c i s), x ∉ range (c j) := fun j hj =>
    (isCompact_range (hc j)).isClosed.isOpen_compl.mem_nhds fun h =>
      (hd hj).le_bot ⟨h, mem_range_self s⟩
  filter_upwards [eventually_all.2 fun j => eventually_imp_distrib_left.2 (hcl j)] with x hx
  refine ⟨fun h => mem_iUnion.2 ⟨i, h⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact (em (j = i)).elim (fun e => e ▸ hj) fun hne => absurd hj (hx j hne)

/-- Two families of smooth circles on a Riemann surface cross transversally exactly when, at each
common point, some positive chart of the oriented smooth surface has them as axes. -/
theorem crosses_iff (o : Manifold.Orientation (𝓡 2) X) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
    {d : ℕ} {a b : Fin d → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (ha' : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb' : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    CurveFamily.Crosses a b ↔
      ∀ p ∈ circleSet (fun i => Φ ∘ a i) ∩ circleSet fun i => Φ ∘ b i,
        ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)),
          c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X ∧
          (∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 2) c x) ∧
          c.target = univ ∧ p ∈ c.source ∧ c p = 0 ∧
          (∀ x ∈ c.source, x ∈ circleSet (fun i => Φ ∘ a i) ↔ c x 1 = 0) ∧
          ∀ x ∈ c.source, x ∈ circleSet (fun i => Φ ∘ b i) ↔ c x 0 = 0 := by
  have hsm : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    hc.contMDiff.comp contMDiff_circleExp
  have hΦd : ∀ {c : Fin d → Circle → S},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (Φ ∘ c i)) (range (Φ ∘ c j)) := fun hc i j hij => by
    simpa only [range_comp] using (disjoint_image_iff (f := Φ) Φ.injective).2 (hc hij)
  have hA := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding ha ha'
  have hB := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hb hb'
  constructor
  · rintro hab p ⟨hpa, hpb⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpa
    obtain ⟨j, t, hst⟩ := mem_iUnion.1 hpb
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨-, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := FloerAnalysis.exists_straightening_crossing
      (n := ⊤) (by simp) hA hB hab (fun i => hsm (ha i)) (fun i => hsm (hb i))
      (Φ.injective hst).symm (U := univ) univ_mem
    have hmem : ∀ {c : Fin d → Circle → S} (x : X),
        x ∈ circleSet (fun i => Φ ∘ c i) ↔ Φ.symm x ∈ circleSet c := fun {c} x => by
      obtain ⟨y, rfl⟩ : ∃ y, Φ y = x := Φ.surjective x
      rw [circleSet_comp, (show Injective Φ from Φ.injective).mem_set_image, Φ.symm_apply_apply]
    refine exists_positiveChart o
      (Ψ := Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans Ψ) ?_ ?_ ?_ ?_ ?_ fun x hx => ?_
    · simp [hΨ.target_eq]
    · simpa using hΨ.mem_source
    · simpa using hΨ.map_self
    · exact hΨ.contMDiffOn.comp Φ.symm.contMDiff.contMDiffOn fun x hx => hx.2
    · exact Φ.contMDiff.comp_contMDiffOn (hΨ.contMDiffOn_symm.mono fun z hz => hz.1)
    · rw [hmem, hmem]
      exact hax _ hx.2
  · intro h i j s t hst
    have hp : Φ (a i s) ∈ circleSet (fun i => Φ ∘ a i) ∩ circleSet fun i => Φ ∘ b i :=
      ⟨mem_iUnion.2 ⟨i, s, rfl⟩, mem_iUnion.2 ⟨j, t, congrArg Φ hst.symm⟩⟩
    obtain ⟨c, hc, -, -, hcs, -, hcA, hcB⟩ := h _ hp
    have : T2Space X := Φ.toHomeomorph.t2Space
    have hn : ∀ e : Circle → S, Φ.symm ∘ Φ ∘ e = e := fun e =>
      funext fun u => Φ.symm_apply_apply (e u)
    have := FloerAnalysis.Surgery.im_conj_velocity_ne_zero_of_axesChart Φ
      ((isSmoothEmbedding_comp_iff Φ).2 (ha i)) ((isSmoothEmbedding_comp_iff Φ).2 (hb j))
      (congrArg Φ hst) hc hcs ?_ ?_
    · rwa [hn, hn] at this
    · filter_upwards [c.open_source.mem_nhds hcs, eventually_mem_range_iff
        (fun i => Φ.continuous.comp (hA.continuous i)) (hΦd ha') i s] with z hz h
      exact h.trans (hcA z hz)
    · have hj := eventually_mem_range_iff (fun i => Φ.continuous.comp (hB.continuous i))
        (hΦd hb') j t
      rw [show (Φ ∘ b j) t = (Φ ∘ a i) s from congrArg Φ hst.symm] at hj
      filter_upwards [c.open_source.mem_nhds hcs, hj] with z hz h
      exact h.trans (hcB z hz)

/-- One basepoint in each component: the condition is kept by a homeomorphism. -/
private theorem component_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
    {d k : ℕ} (c : Fin d → Circle → Y) (w : Fin k → Y) :
    (∀ x ∈ (circleSet fun i => e ∘ c i)ᶜ,
        ∃! m, (e ∘ w) m ∈ connectedComponentIn (circleSet fun i => e ∘ c i)ᶜ x) ↔
      ∀ p ∉ ⋃ i, range (c i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p := by
  have hs : (circleSet fun i => e ∘ c i)ᶜ = e '' (⋃ i, range (c i))ᶜ := by
    rw [circleSet_comp, image_compl_eq e.bijective]
    rfl
  rw [hs, forall_mem_image]
  refine forall₂_congr fun p hp => ?_
  rw [← e.image_connectedComponentIn hp]
  simp only [comp_apply, e.injective.mem_set_image]

/-- A based diagram has a basepoint. -/
theorem k_pos (D : BasedDiagram) : 0 < D.k := by
  obtain ⟨p, hp⟩ := (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower).nonempty
  obtain ⟨m, -⟩ := D.lower_component p hp
  exact m.pos

/-- **Based diagrams and Heegaard diagrams of surfaces.**  Families of at least one circle each and
basepoints on an oriented surface form a multi-pointed Heegaard diagram exactly when a based diagram
with the same genus, circles and basepoints lies on some Riemann surface whose underlying oriented
smooth surface this is.  So a based diagram is such a diagram exactly when it has `genus + k - 1`
circles in each family. -/
theorem isSurfaceDiagram_iff (o : Manifold.Orientation (𝓡 2) X) {g k : ℕ} (hd : 0 < g + k - 1)
    (α β : Fin (g + k - 1) → Circle → X) (w : Fin k → X) :
    IsSurfaceDiagram o g k α β w ↔
      ∃ (D : BasedDiagram) (Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hd : g + k - 1 = D.d)
        (hk : k = D.k), D.genus = g ∧
        (∃ oS : Manifold.Orientation 𝓘(ℝ, ℂ) D.Surface, (∀ x, oS.toFun x =
          (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
          oS.Preserves o Φ) ∧
        (∀ i, α i = Φ ∘ D.lower (Fin.cast hd i)) ∧ (∀ j, β j = Φ ∘ D.upper (Fin.cast hd j)) ∧
        ∀ m, w m = Φ (D.w (Fin.cast hk m)) := by
  constructor
  · intro h
    obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, -⟩ :=
      FloerAnalysis.Diag.exists_generic_complexStructure h.isOfType o (finite_empty (α := X))
    have hn : ∀ {ι : Type} (e : ι → X), Φ ∘ Φ.symm ∘ e = e := fun e =>
      funext fun u => Φ.apply_symm_apply (e u)
    have hn' : ∀ {ι : Type} (e : ι → X), Φ.toHomeomorph ∘ Φ.symm ∘ e = e := hn
    have hsm : ∀ {e : Circle → X}, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ e →
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ.symm ∘ e) := fun {e} he =>
      (isSmoothEmbedding_comp_iff Φ).1 ((hn e).symm ▸ he)
    have hdis : ∀ {c : Fin (g + k - 1) → Circle → X},
        (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
        Pairwise fun i j => Disjoint (range (Φ.symm ∘ c i)) (range (Φ.symm ∘ c j)) :=
      fun hc i j hij => by
        simpa only [range_comp] using (disjoint_image_iff (f := Φ.symm) Φ.symm.injective).2 (hc hij)
    refine ⟨{ genus := g
              k := k
              d := g + k - 1
              d_pos := hd
              Surface := S
              isOfType := hS
              lower := fun i => Φ.symm ∘ α i
              upper := fun j => Φ.symm ∘ β j
              w := Φ.symm ∘ w
              lower_isSmoothEmbedding := fun i => hsm (h.alpha_isSmoothEmbedding i)
              upper_isSmoothEmbedding := fun j => hsm (h.beta_isSmoothEmbedding j)
              lower_disjoint := hdis h.alpha_disjoint
              upper_disjoint := hdis h.beta_disjoint
              transverse := ?_
              w_injective := ?_
              w_notMem := ?_
              lower_component := ?_
              upper_component := ?_ }, Φ, rfl, rfl, rfl, ⟨oS, hoS, hΦ⟩, fun i => (hn _).symm,
              fun j => (hn _).symm, fun m => (Φ.apply_symm_apply _).symm⟩
    · refine (crosses_iff o Φ (fun i => hsm (h.alpha_isSmoothEmbedding i))
        (fun j => hsm (h.beta_isSmoothEmbedding j)) (hdis h.alpha_disjoint)
        (hdis h.beta_disjoint)).2 ?_
      simpa only [hn] using h.transverse
    · refine Φ.symm.injective.comp fun i j hij => ?_
      have hi : w i ∈ (circleSet α)ᶜ := fun hi => h.basepoint_notMem i (Or.inl hi)
      exact (h.alpha_component _ hi).unique (mem_connectedComponentIn hi)
        (hij ▸ mem_connectedComponentIn hi)
    · intro m hm
      refine h.basepoint_notMem m (hm.imp ?_ ?_) <;>
      · intro hm
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨i, s, Φ.symm.injective hs⟩
    · refine (component_iff Φ.toHomeomorph (fun i => Φ.symm ∘ α i) (Φ.symm ∘ w)).1 ?_
      simpa only [hn'] using h.alpha_component
    · refine (component_iff Φ.toHomeomorph (fun j => Φ.symm ∘ β j) (Φ.symm ∘ w)).1 ?_
      simpa only [hn'] using h.beta_component
  · rintro ⟨D, Φ, hdD, hk, hg, -, hα, hβ, hw⟩
    subst hg hk
    obtain rfl : α = fun i => Φ ∘ D.lower (Fin.cast hdD i) := funext hα
    obtain rfl : β = fun j => Φ ∘ D.upper (Fin.cast hdD j) := funext hβ
    obtain rfl : w = Φ ∘ D.w := funext hw
    have hU : ∀ c : Fin D.d → Circle → D.Surface,
        ⋃ i, range (c (Fin.cast hdD i)) = ⋃ i, range (c i) := fun c =>
      (finCongr hdD).surjective.iUnion_comp fun i => range (c i)
    have hdis : ∀ {c : Fin D.d → Circle → D.Surface},
        (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
        Pairwise fun i j => Disjoint (range (c (Fin.cast hdD i))) (range (c (Fin.cast hdD j))) :=
      fun hc i j hij => hc ((Fin.cast_injective hdD).ne hij)
    have hdis' : ∀ {c : Fin D.d → Circle → D.Surface},
        (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
        Pairwise fun i j => Disjoint (range (Φ ∘ c (Fin.cast hdD i)))
          (range (Φ ∘ c (Fin.cast hdD j))) := fun hc i j hij => by
      simpa only [range_comp] using (disjoint_image_iff (f := Φ) Φ.injective).2 (hdis hc hij)
    refine ⟨D.isOfType.of_homeomorph Φ.toHomeomorph, k_pos D,
      fun i => (isSmoothEmbedding_comp_iff Φ).2 (D.lower_isSmoothEmbedding _),
      fun j => (isSmoothEmbedding_comp_iff Φ).2 (D.upper_isSmoothEmbedding _),
      hdis' D.lower_disjoint, hdis' D.upper_disjoint,
      (crosses_iff o Φ (fun i => D.lower_isSmoothEmbedding _)
        (fun j => D.upper_isSmoothEmbedding _) (hdis D.lower_disjoint)
        (hdis D.upper_disjoint)).1 fun i j s t hst => D.transverse _ _ s t hst, fun m hm => ?_,
      (component_iff Φ.toHomeomorph (fun i => D.lower (Fin.cast hdD i)) D.w).2 ?_,
      (component_iff Φ.toHomeomorph (fun i => D.upper (Fin.cast hdD i)) D.w).2 ?_⟩
    · refine D.w_notMem m (hm.imp ?_ ?_) <;>
      · intro hm
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨_, s, Φ.injective hs⟩
    · rw [hU]
      exact D.lower_component
    · rw [hU]
      exact D.upper_component

/-- A based diagram is admissible exactly when its circles and basepoints are admissible on the
whole surface. -/
theorem isAdmissible_iff (D : BasedDiagram) :
    D.IsAdmissible ↔ IsAdmissibleDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
  Iff.rfl

/-- The filtration levels of a pointed diagram are those of the based diagram with the same circles
and basepoints. -/
theorem isLevel_toBasedDiagram_iff (D : FloerAnalysis.PointedDiagram) {Γ : Type*}
    [AddCommGroupWithOne Γ] (z : Finset D.Surface) (A : D.Generator → Γ) :
    (FarFloer.Signs.toBasedDiagram D).IsLevel z A ↔ D.IsLevel z A :=
  Iff.rfl

/-- A property holds for a generic path of the data of a based diagram exactly when it holds for a
generic path of nearly symmetric structures for the same marked points, open set and metric. -/
theorem holdsForGenericPath_iff {D : BasedDiagram} (A : NearlySymmetricData D)
    (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d, TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) :
    A.HoldsForGenericPath P ↔ HeegaardFloer.HoldsForGenericPath A.exists_isNearlySymmetric P :=
  Iff.rfl

end Published3.Links.BasedDiagrams

end

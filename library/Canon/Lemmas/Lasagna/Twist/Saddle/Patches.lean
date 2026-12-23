/-
Surfaces of four-space given by coordinates near each point.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Coordinates
import Canon.Lemmas.Manifold.DomainChart

/-!
# Surfaces from patches

A compact set of points of `ℝ⁴` with a set of boundary points, a set of frames and a set of normal
vectors is a framed oriented surface as soon as near each of its points there are coordinates in
which the points are a half plane, the frames the positive bases of its tangent planes and the
normal vectors the values of a smooth field off these planes.  A surface has such coordinates.

## Main definitions and results

* `Lasagna.IsPatch`: coordinates and a field near a point.
* `Lasagna.Surface.exists_of_patches`: the surface.
* `Lasagna.Surface.exists_isPatch`: the patches of a surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Lasagna

open GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- On `U`, in the coordinates `Φ`, the points `C` are the half plane `z = 0`, `u₀ ≥ 0`, the
points `B` its edge, the frames `F` its positive bases and the vectors `N` the values of the field
`n`, which is off the half plane. -/
structure IsPatch (C B : Set E4) (F : Set (TE4 × TE4)) (N : Set TE4) (U : Set E4)
    (Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ))) (n : E4 → E4) : Prop where
  /-- The patch is open. -/
  isOpen : IsOpen U
  /-- The coordinates are defined on it. -/
  subset_source : U ⊆ Φ.source
  /-- The coordinates are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ Φ Φ.source
  /-- The inverse is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ Φ.symm Φ.target
  /-- The points. -/
  mem_iff : ∀ y ∈ U, y ∈ C ↔ (Φ y).2 = 0 ∧ 0 ≤ (Φ y).1.1
  /-- The boundary points. -/
  mem_boundary_iff : ∀ y ∈ U, y ∈ B ↔ (Φ y).2 = 0 ∧ (Φ y).1.1 = 0
  /-- The frames. -/
  frames_iff : ∀ p : TE4 × TE4, p.1.proj ∈ C ∩ U → (p ∈ F ↔ p.2.proj = p.1.proj ∧
    (fderiv ℝ Φ p.1.proj (vec p.1)).2 = 0 ∧ (fderiv ℝ Φ p.1.proj (vec p.2)).2 = 0 ∧
    ∀ a b, (fderiv ℝ Φ p.1.proj a).2 = (1, 0) → (fderiv ℝ Φ p.1.proj b).2 = (0, 1) →
      0 < frameDet (spaceTime (vec p.1)) (spaceTime (vec p.2)) (spaceTime a) (spaceTime b))
  /-- The normal vectors. -/
  normal_iff : ∀ v : TE4, v.proj ∈ C ∩ U → (v ∈ N ↔ vec v = n v.proj)
  /-- The field is smooth. -/
  contDiffOn_normal : ContDiffOn ℝ ∞ n U
  /-- The field is nowhere tangent. -/
  normal_transverse : ∀ y ∈ C ∩ U, (fderiv ℝ Φ y (n y)).2 ≠ 0

/-- Sets which agree on a smaller open set have the same patch there. -/
theorem IsPatch.congr {C B C' B' U U' : Set E4} {F F' : Set (TE4 × TE4)} {N N' : Set TE4}
    {Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ))} {n : E4 → E4}
    (h : IsPatch C B F N U Φ n) (hU : IsOpen U') (hsub : U' ⊆ U)
    (hC : ∀ y ∈ U', y ∈ C' ↔ y ∈ C) (hB : ∀ y ∈ U', y ∈ B' ↔ y ∈ B)
    (hF : ∀ p : TE4 × TE4, p.1.proj ∈ C' ∩ U' → (p ∈ F' ↔ p ∈ F))
    (hN : ∀ v : TE4, v.proj ∈ C' ∩ U' → (v ∈ N' ↔ v ∈ N)) :
    IsPatch C' B' F' N' U' Φ n where
  isOpen := hU
  subset_source := hsub.trans h.subset_source
  contDiffOn := h.contDiffOn
  contDiffOn_symm := h.contDiffOn_symm
  mem_iff y hy := (hC y hy).trans (h.mem_iff y (hsub hy))
  mem_boundary_iff y hy := (hB y hy).trans (h.mem_boundary_iff y (hsub hy))
  frames_iff p hp := (hF p hp).trans (h.frames_iff p ⟨(hC _ hp.2).1 hp.1, hsub hp.2⟩)
  normal_iff v hv := (hN v hv).trans (h.normal_iff v ⟨(hC _ hv.2).1 hv.1, hsub hv.2⟩)
  contDiffOn_normal := h.contDiffOn_normal.mono hsub
  normal_transverse y hy := h.normal_transverse y ⟨(hC _ hy.2).1 hy.1, hsub hy.2⟩

namespace Patches

/-- The equations of coordinates are independent. -/
theorem surjective_snd_fderiv {Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ))}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΨ : ContDiffOn ℝ ∞ Φ.symm Φ.target) {y : E4}
    (hy : y ∈ Φ.source) : Surjective fun w : E4 => (fderiv ℝ Φ y w).2 := by
  intro z
  have hΦd := (hΦ.contDiffAt (Φ.open_source.mem_nhds hy)).differentiableAt (by simp)
  have hΨd := (hΨ.contDiffAt
    (Φ.open_target.mem_nhds (Φ.map_source hy))).differentiableAt (by simp)
  refine ⟨fderiv ℝ Φ.symm (Φ y) (0, z), ?_⟩
  have e : (Φ ∘ Φ.symm) =ᶠ[𝓝 (Φ y)] id := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hy)] with w hw
    exact Φ.right_inv hw
  have h1 := fderiv_comp (Φ y) ((Φ.left_inv hy).symm ▸ hΦd) hΨd
  rw [e.fderiv_eq, fderiv_id, Φ.left_inv hy] at h1
  exact congrArg Prod.snd (DFunLike.congr_fun h1 ((0 : ℝ × ℝ), z)).symm

/-- An injective linear map from a plane into the kernel of a map onto a plane has the whole
kernel as its range. -/
theorem range_eq_ker {P : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    (hP : finrank ℝ P = 2) {i : P →ₗ[ℝ] E4} (hi : Injective i) {D : E4 →ₗ[ℝ] ℝ × ℝ}
    (hD : Surjective D) (hle : ∀ v, D (i v) = 0) : LinearMap.range i = LinearMap.ker D := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.2 (hle v)
  · have h1 := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hD, finrank_top, finrank_prod, finrank_self,
      finrank_euclideanSpace_fin] at h1
    rw [LinearMap.finrank_range_of_inj hi, hP]
    omega

variable {C B U : Set E4} {F : Set (TE4 × TE4)} {N : Set TE4}
  {Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ))} {n : E4 → E4}
  [ChartedSpace (EuclideanHalfSpace 2) C]

/-- The differential of the inclusion. -/
def valDiff (s : C) : E2 →L[ℝ] E4 := mvfderiv (𝓡∂ 2) (Subtype.val : C → E4) s

/-- Tangent vectors of the set are killed by the equations. -/
theorem snd_fderiv_valDiff (hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : C → E4))
    (h : IsPatch C B F N U Φ n) {s : C} (hs : (s : E4) ∈ U) (v : E2) :
    (fderiv ℝ Φ s (valDiff s v)).2 = 0 := by
  have hd := (h.contDiffOn.contDiffAt
    (Φ.open_source.mem_nhds (h.subset_source hs))).differentiableAt (by simp)
  have hc := mfderiv_comp s hd.snd.mdifferentiableAt ((hval s).mdifferentiableAt (by simp))
  have he : ((fun y => (Φ y).2) ∘ (Subtype.val : C → E4)) =ᶠ[𝓝 s] fun _ => (0 : ℝ × ℝ) := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (h.isOpen.mem_nhds hs)] with s' hs'
    exact ((h.mem_iff _ hs').1 s'.2).1
  rw [he.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, fderiv.snd hd] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The frames over a point are the bases with positive determinant with a pair which the
equations carry to a positive pair. -/
theorem pair_mem_frames_iff [IsManifold (𝓡∂ 2) ∞ C]
    (hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : C → E4))
    (h : IsPatch C B F N U Φ n) {s : C} (hinj : Injective (valDiff s)) (hs : (s : E4) ∈ U)
    {a b : E4} (hab : 0 < pairDet (fderiv ℝ Φ s a).2 (fderiv ℝ Φ s b).2)
    (c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)) :
    ((⟨s, valDiff s (c 0)⟩, ⟨s, valDiff s (c 1)⟩) : TE4 × TE4) ∈ F ↔
      0 < frameDet (spaceTime (valDiff s (c 0))) (spaceTime (valDiff s (c 1)))
        (spaceTime a) (spaceTime b) := by
  let D : R3 × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    ((fderiv ℝ Φ s).comp (spaceTime.symm : R3 × ℝ →L[ℝ] E4))
  have hDs : ∀ z, D (spaceTime z) = (fderiv ℝ Φ s z).2 := fun z => by simp [D]
  let Q : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] R3 × ℝ :=
    spaceTime.toLinearEquiv.toLinearMap ∘ₗ (valDiff s).toLinearMap
  have hQi : Injective Q := spaceTime.injective.comp hinj
  have hker : ∀ v, D (Q v) = 0 := fun v => (hDs _).trans (snd_fderiv_valDiff hval h hs v)
  have hli : ∀ u w : ℝ, u • Q (c 0) + w • Q (c 1) = 0 → u = 0 ∧ w = 0 := fun u w h0 => by
    have e : u • c 0 + w • c 1 = 0 := hQi (by rw [map_add, map_smul, map_smul, h0, map_zero])
    have h3 := Fintype.linearIndependent_iff.1 c.linearIndependent ![u, w]
      (by simpa [Fin.sum_univ_two] using e)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  obtain ⟨a', ha'⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm (h.subset_source hs)
    (1, 0)
  obtain ⟨b', hb'⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm (h.subset_source hs)
    (0, 1)
  have ha : D (spaceTime a') = (1, 0) := (hDs _).trans ha'
  have hb : D (spaceTime b') = (0, 1) := (hDs _).trans hb'
  have key : 0 < frameDet (Q (c 0)) (Q (c 1)) (spaceTime a') (spaceTime b') ↔
      0 < frameDet (Q (c 0)) (Q (c 1)) (spaceTime a) (spaceTime b) :=
    frameDet_pos_iff (D := D) (hker _) (hker _) hli ha hb (by rw [hDs, hDs]; exact hab)
  rw [h.frames_iff _ ⟨s.2, hs⟩]
  refine ⟨fun hp => key.1 (hp.2.2.2 a' b' ha' hb'),
    fun hp => ⟨rfl, snd_fderiv_valDiff hval h hs _, snd_fderiv_valDiff hval h hs _,
      fun a'' b'' ha'' hb'' => ?_⟩⟩
  exact (frameDet_pos_congr (D := D) (hker _) (hker _) hli ha hb ((hDs _).trans ha'')
    ((hDs _).trans hb'')).1 (key.2 hp)

/-- **The orientation over a point.** -/
theorem exists_frameOrientation [IsManifold (𝓡∂ 2) ∞ C]
    (hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : C → E4))
    (h : IsPatch C B F N U Φ n) {s : C} (hinj : Injective (valDiff s)) (hs : (s : E4) ∈ U) :
    ∃ o : _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) s) (Fin 2),
      ∀ c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s), c.orientation = o ↔
        ((⟨s, valDiff s (c 0)⟩, ⟨s, valDiff s (c 1)⟩) : TE4 × TE4) ∈ F := by
  obtain ⟨a, ha⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm (h.subset_source hs)
    (1, 0)
  obtain ⟨b, hb⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm (h.subset_source hs)
    (0, 1)
  have hab : 0 < pairDet (fderiv ℝ Φ s a).2 (fderiv ℝ Φ s b).2 := by
    rw [show (fderiv ℝ Φ s a).2 = _ from ha, show (fderiv ℝ Φ s b).2 = _ from hb]
    simp [pairDet]
  let Q : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] R3 × ℝ :=
    spaceTime.toLinearEquiv.toLinearMap ∘ₗ (valDiff s).toLinearMap
  let g : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) → ℝ := fun c =>
    frameDet (Q (c 0)) (Q (c 1)) (spaceTime a) (spaceTime b)
  have hchange : ∀ c e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s), g c = e.det c * g e := by
    intro c e
    have hc : ∀ k, Q (c k) = e.repr (c k) 0 • Q (e 0) + e.repr (c k) 1 • Q (e 1) := fun k => by
      rw [← Q.map_smul, ← Q.map_smul, ← Q.map_add]
      exact congrArg Q ((e.sum_repr (c k)).symm.trans (Fin.sum_univ_two _))
    simp only [g]
    rw [hc 0, hc 1, frameDet_change_left, Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply]
    ring
  let e₀ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hg₀ : g e₀ ≠ 0 := by
    refine frameDet_ne_zero (D := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      ((fderiv ℝ Φ s).comp (spaceTime.symm : R3 × ℝ →L[ℝ] E4))) ?_ ?_ (fun u w h0 => ?_) ?_ ?_
    · exact (congrArg (fun z => (fderiv ℝ Φ s z).2) (spaceTime.symm_apply_apply _)).trans
        (snd_fderiv_valDiff hval h hs (e₀ 0))
    · exact (congrArg (fun z => (fderiv ℝ Φ s z).2) (spaceTime.symm_apply_apply _)).trans
        (snd_fderiv_valDiff hval h hs (e₀ 1))
    · have hQi : Injective Q := spaceTime.injective.comp hinj
      have e : u • e₀ 0 + w • e₀ 1 = 0 := hQi (by rw [map_add, map_smul, map_smul, h0, map_zero])
      have h3 := Fintype.linearIndependent_iff.1 e₀.linearIndependent ![u, w]
        (by simpa [Fin.sum_univ_two] using e)
      exact ⟨by simpa using h3 0, by simpa using h3 1⟩
    · simpa using ha
    · simpa using hb
  have hfin : ∀ c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s), 0 < g c ↔
      ((⟨s, valDiff s (c 0)⟩, ⟨s, valDiff s (c 1)⟩) : TE4 × TE4) ∈ F :=
    fun c => (pair_mem_frames_iff hval h hinj hs hab c).symm
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s), 0 < g e := by
    rcases lt_or_gt_of_ne hg₀ with h1 | h1
    · refine ⟨e₀.adjustToOrientation (-e₀.orientation), ?_⟩
      rw [hchange _ e₀]
      refine mul_pos_of_neg_of_neg ?_ h1
      refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (e₀.isUnit_det _).ne_zero
      exact Module.Ray.ne_neg_self _ (((e₀.orientation_eq_iff_det_pos _).2 hpos).trans
        (Basis.orientation_adjustToOrientation _ _))
    · exact ⟨e₀, h1⟩
  refine ⟨e.orientation, fun c => ?_⟩
  rw [← hfin, hchange c e, mul_pos_iff_of_pos_right he, ← e.orientation_eq_iff_det_pos c, eq_comm]

/-- The change between two charts at a point of both, as an equivalence. -/
theorem exists_coordChangeEquiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {x x₀ : M} (hx : x ∈ (extChartAt I x₀).source) :
    ∃ T : TangentSpace I x₀ ≃ₗ[ℝ] TangentSpace I x,
      (∀ u, T u = tangentCoordChange I x₀ x x u) ∧
      ∀ v, T.symm v = tangentCoordChange I x x₀ x v :=
  ⟨LinearEquiv.ofLinearMap (f := (tangentCoordChange I x₀ x x : E →ₗ[ℝ] E))
    (g := (tangentCoordChange I x x₀ x : E →ₗ[ℝ] E))
    (LinearMap.ext fun _ => (tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source x)))
    (LinearMap.ext fun _ => (tangentCoordChange_comp
      ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans (tangentCoordChange_self hx)),
    fun _ => rfl, fun _ => rfl⟩

/-- Orientations indexed another way move along linear isomorphisms. -/
theorem map_reindex_symm {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [Fintype ι] [DecidableEq ι] (σ : ι ≃ Fin 2) (T : W ≃ₗ[ℝ] V)
    (e : Basis (Fin 2) ℝ W) :
    _root_.Orientation.map ι T.symm
        ((_root_.Orientation.reindex ℝ V σ).symm (e.map T).orientation) =
      (_root_.Orientation.reindex ℝ W σ).symm e.orientation := by
  rw [_root_.Orientation.reindex_symm, _root_.Orientation.reindex_symm,
    ← Basis.orientation_reindex, ← Basis.orientation_reindex, ← Basis.orientation_map]
  congr 1
  exact Basis.eq_of_apply_eq fun i => by simp

/-- The orientations over the points are locally constant. -/
theorem eventually_map_frameOrientation [IsManifold (𝓡∂ 2) ∞ C]
    (hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : C → E4))
    (hvinj : ∀ s : C, Injective (valDiff s))
    {o : ∀ s : C, _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) s) (Fin 2)}
    (ho : ∀ (s : C) (c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)), c.orientation = o s ↔
      ((⟨s, valDiff s (c 0)⟩, ⟨s, valDiff s (c 1)⟩) : TE4 × TE4) ∈ F)
    (h : IsPatch C B F N U Φ n) {s₀ : C} (hs₀ : (s₀ : E4) ∈ U)
    (σ : Fin (finrank ℝ E2) ≃ Fin 2) :
    ∀ᶠ s in 𝓝 s₀, ∃ A : TangentSpace (𝓡∂ 2) s ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) s₀,
      (∀ v, A v = tangentCoordChange (𝓡∂ 2) s s₀ s v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E2)) A
          ((_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s) σ).symm (o s)) =
        (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s₀) σ).symm (o s₀) := by
  have hsrc := h.subset_source hs₀
  obtain ⟨a', ha'⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm
    hsrc (1, 0)
  obtain ⟨b', hb'⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm
    hsrc (0, 1)
  let e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s₀) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.adjustToOrientation (o s₀)
  have he : e.orientation = o s₀ := Basis.orientation_adjustToOrientation _ _
  let P : E4 → ℝ := fun y => pairDet (fderiv ℝ Φ y a').2 (fderiv ℝ Φ y b').2
  have hP0 : 0 < P s₀ := by
    simp only [P, show (fderiv ℝ Φ s₀ a').2 = _ from ha',
      show (fderiv ℝ Φ s₀ b').2 = _ from hb']
    simp [pairDet]
  have hPc : ContinuousAt P s₀ := by
    have hd : ∀ v, ContinuousAt (fun y => (fderiv ℝ Φ y v).2) (s₀ : E4) := fun v =>
      (((h.contDiffOn.continuousOn_fderiv_of_isOpen Φ.open_source
        (by simp)).continuousAt (Φ.open_source.mem_nhds hsrc)).clm_apply
          continuousAt_const).snd
    simp only [P, pairDet]
    exact ((hd a').fst.mul (hd b').snd).sub ((hd a').snd.mul (hd b').fst)
  let T₀ : C → E2 → E2 := fun s v => tangentCoordChange (𝓡∂ 2) s₀ s s v
  have hL : ∀ v, ContinuousAt (fun s : C => spaceTime (valDiff s (T₀ s v))) s₀ := fun v =>
    spaceTime.continuous.continuousAt.comp
      ((Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
        ((hval s₀).of_le (m := 1) (by simp))).clm_apply continuousAt_const)
  let W : C → (R3 × ℝ) × (R3 × ℝ) := fun s =>
    (spaceTime (valDiff s (T₀ s (e 0))), spaceTime (valDiff s (T₀ s (e 1))))
  let g : C → ℝ := fun s => frameDet (W s).1 (W s).2 (spaceTime a') (spaceTime b')
  have hW : ContinuousAt W s₀ := (hL (e 0)).prodMk (hL (e 1))
  have hg : ContinuousAt g s₀ := ContinuousAt.comp
    (g := fun z : (R3 × ℝ) × (R3 × ℝ) => frameDet z.1 z.2 (spaceTime a') (spaceTime b'))
    (continuous_frameDet_left (spaceTime a') (spaceTime b')).continuousAt hW
  have hg0 : 0 < g s₀ := by
    have hT : ∀ v, T₀ s₀ v = v := fun v =>
      tangentCoordChange_self (mem_extChartAt_source s₀)
    show 0 < frameDet (spaceTime (valDiff s₀ (T₀ s₀ (e 0))))
      (spaceTime (valDiff s₀ (T₀ s₀ (e 1)))) (spaceTime a') (spaceTime b')
    rw [show T₀ s₀ (e 0) = e 0 from hT _, show T₀ s₀ (e 1) = e 1 from hT _]
    exact (pair_mem_frames_iff hval h (hvinj s₀) hs₀ hP0 e).1 ((ho s₀ e).1 he)
  have h1 : ∀ᶠ s in 𝓝 s₀, 0 < g s := hg.eventually (lt_mem_nhds hg0)
  have h2 : ∀ᶠ y in 𝓝 (s₀ : E4), 0 < P y ∧ y ∈ U :=
    (hPc.eventually (lt_mem_nhds hP0)).and (h.isOpen.mem_nhds hs₀)
  have h3 : ∀ᶠ s : C in 𝓝 s₀, 0 < P s ∧ (s : E4) ∈ U :=
    (continuous_subtype_val.tendsto s₀).eventually h2
  filter_upwards [h1, h3, extChartAt_source_mem_nhds (I := 𝓡∂ 2) s₀] with s hgs hs hsx
  obtain ⟨hPs, hsU⟩ := hs
  obtain ⟨T, hT, hT'⟩ := exists_coordChangeEquiv (I := 𝓡∂ 2) hsx
  refine ⟨T.symm, hT', ?_⟩
  have hcs : (e.map T).orientation = o s := (ho s (e.map T)).2
    ((pair_mem_frames_iff hval h (hvinj s) hsU hPs (e.map T)).2 (by
      simpa only [g, W, T₀, Basis.map_apply, hT] using hgs))
  rw [← hcs, ← he]
  exact map_reindex_symm σ T e

/-- A frame over a point is a basis of the tangent plane. -/
theorem exists_basis_of_mem_frames [IsManifold (𝓡∂ 2) ∞ C]
    (hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : C → E4))
    (h : IsPatch C B F N U Φ n) {s : C} (hinj : Injective (valDiff s)) (hs : (s : E4) ∈ U)
    {p : TE4 × TE4} (hp : p ∈ F) (hps : p.1.proj = (s : E4)) :
    ∃ c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      p = (⟨s, valDiff s (c 0)⟩, ⟨s, valDiff s (c 1)⟩) := by
  obtain ⟨h2, hu, hv, hpos⟩ := (h.frames_iff p (hps ▸ ⟨s.2, hs⟩)).1 hp
  rw [hps] at h2 hu hv hpos
  have hsrc := h.subset_source hs
  obtain ⟨a', ha'⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm hsrc (1, 0)
  obtain ⟨b', hb'⟩ := surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm hsrc (0, 1)
  let i : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] E4 := (valDiff s).toLinearMap
  let Q : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] R3 × ℝ := spaceTime.toLinearEquiv.toLinearMap ∘ₗ i
  have hker := range_eq_ker finrank_euclideanSpace_fin (i := i) hinj
    (D := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (fderiv ℝ Φ s)).toLinearMap)
    (surjective_snd_fderiv h.contDiffOn h.contDiffOn_symm hsrc) (snd_fderiv_valDiff hval h hs)
  obtain ⟨x₀, hx₀⟩ : vec p.1 ∈ LinearMap.range i := hker.ge hu
  obtain ⟨x₁, hx₁⟩ : vec p.2 ∈ LinearMap.range i := hker.ge hv
  have hli : LinearIndependent ℝ ![x₀, x₁] := by
    rw [LinearIndependent.pair_iff]
    intro u w h0
    have h1 := congrArg Q h0
    rw [Q.map_add, Q.map_smul, Q.map_smul, Q.map_zero, show Q x₀ = _ from congrArg spaceTime hx₀,
      show Q x₁ = _ from congrArg spaceTime hx₁] at h1
    exact ((combination_eq_zero (hpos a' b' ha' hb').ne' (x := u) (y := w) (z := 0) (r := 0)
      (by simpa using h1)).imp_right And.left)
  let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by
      rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)
  have hc0 : c 0 = x₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
  have hc1 : c 1 = x₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
  refine ⟨c, ?_⟩
  rw [hc0, hc1]
  exact Prod.ext (Bundle.TotalSpace.ext hps (heq_of_eq hx₀.symm))
    (Bundle.TotalSpace.ext h2 (heq_of_eq hx₁.symm))

end Patches

open Patches

/-- **Surfaces from patches.** -/
theorem Surface.exists_of_patches {C B : Set E4} {F : Set (TE4 × TE4)} {N : Set TE4}
    (hC : IsCompact C) (hB : B ⊆ C) (hF : ∀ p ∈ F, p.1.proj ∈ C) (hN : ∀ v ∈ N, v.proj ∈ C)
    (h : ∀ x ∈ C, ∃ U Φ n, x ∈ U ∧ IsPatch C B F N U Φ n) :
    ∃ S : Surface (𝓡 4) E4, S.carrier = C ∧ S.boundary = B ∧ S.frames = F ∧ S.normal = N := by
  classical
  replace h := fun x : C => h x x.2
  choose U Φ n hxU hP using h
  set A : E2 ≃L[ℝ] ℝ × ℝ := planeSigned 1 (one_mul 1) with hA
  have hA0 : ∀ z, (A z).1 = z 0 := fun z => by rw [hA, planeSigned_apply]
  have hAs : ∀ w : ℝ × ℝ, A.symm w 0 = w.1 := fun w => by rw [← hA0, A.apply_symm_apply]
  have hrange : range (𝓡∂ 2) = {z : E2 | 0 ≤ z 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  -- the charts
  have hchart : ∀ x : C, ∃ c : Manifold.DomainChart (𝓡∂ 2) C,
      c.source = U x ∧ ∀ y, c.coord y = A.symm (Φ x y).1 := fun x => by
    have hT : IsOpen ((Φ x).target ∩ (Φ x).symm ⁻¹' U x) :=
      (Φ x).symm.continuousOn.isOpen_inter_preimage (Φ x).open_target (hP x).isOpen
    refine ⟨{
      source := U x
      domain := (fun z => (A z, (0 : ℝ × ℝ))) ⁻¹' ((Φ x).target ∩ (Φ x).symm ⁻¹' U x)
      coord := fun y => A.symm (Φ x y).1
      param := fun z => (Φ x).symm (A z, 0)
      isOpen_source := (hP x).isOpen
      isOpen_domain := hT.preimage (A.continuous.prodMk continuous_const)
      contDiffOn_coord := A.symm.contDiff.comp_contDiffOn
        (((hP x).contDiffOn.mono (hP x).subset_source).fst)
      contDiffOn_param := (hP x).contDiffOn_symm.comp
        (A.contDiff.prodMk contDiff_const).contDiffOn fun z hz => hz.1
      coord_mem := ?_
      param_mem := ?_
      param_coord := ?_
      coord_param := ?_ }, rfl, fun y => rfl⟩
    · rintro y ⟨hyC, hy⟩
      obtain ⟨h2, h1⟩ := ((hP x).mem_iff y hy).1 hyC
      have e : ((Φ x y).1, (0 : ℝ × ℝ)) = Φ x y := Prod.ext rfl h2.symm
      refine ⟨?_, ?_⟩
      · simp only [mem_preimage, A.apply_symm_apply, e]
        exact ⟨(Φ x).map_source ((hP x).subset_source hy),
          by rw [mem_preimage, (Φ x).left_inv ((hP x).subset_source hy)]; exact hy⟩
      · rw [hrange]
        simpa [hAs] using h1
    · rintro z ⟨hz, hzr⟩
      rw [hrange] at hzr
      refine ⟨((hP x).mem_iff _ hz.2).2 ?_, hz.2⟩
      rw [(Φ x).right_inv hz.1]
      exact ⟨rfl, by simpa [hA0] using hzr⟩
    · rintro y ⟨hyC, hy⟩
      obtain ⟨h2, -⟩ := ((hP x).mem_iff y hy).1 hyC
      simp only [A.apply_symm_apply]
      rw [show (((Φ x y).1, (0 : ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ)) = Φ x y from Prod.ext rfl h2.symm]
      exact (Φ x).left_inv ((hP x).subset_source hy)
    · rintro z ⟨hz, -⟩
      simp only [(Φ x).right_inv hz.1, A.symm_apply_apply]
  have hch : ∀ x : C, ∃ c : Manifold.DomainChart (𝓡∂ 2) C, (x : E4) ∈ c.source := fun x => by
    obtain ⟨c, hc, -⟩ := hchart x
    exact ⟨c, hc ▸ hxU x⟩
  let _ : ChartedSpace (EuclideanHalfSpace 2) C := Manifold.DomainChart.chartedSpace hch
  have : IsManifold (𝓡∂ 2) ∞ C := Manifold.DomainChart.isManifold hch
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hval := Manifold.DomainChart.contMDiff_val hch
  have hvinj : ∀ s : C, Injective (valDiff s) := Manifold.DomainChart.injective_mfderiv_val hch
  choose o ho using fun s : C => exists_frameOrientation hval (hP s) (hvinj s) (hxU s)
  let σ : Fin (finrank ℝ E2) ≃ Fin 2 := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  -- the orientation
  let oC : Manifold.Orientation (𝓡∂ 2) C :=
    { toFun := fun s => (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s) σ).symm (o s)
      locally_const := fun s₀ =>
        eventually_map_frameOrientation hval hvinj ho (hP s₀) (hxU s₀) σ }
  have hmN : ∀ s : C, (⟨s, n s s⟩ : TE4) ∈ N := fun s =>
    ((hP s).normal_iff _ ⟨s.2, hxU s⟩).2 rfl
  refine ⟨{
    carrier := C
    boundary := B
    frames := F
    normal := N
    exists_parametrization' := ⟨C, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oC, Subtype.val, fun s => ⟨s, n s s⟩, hval, Subtype.val_injective, hvinj,
      ?_, fun s => rfl, ?_, Subtype.range_val.symm, ?_, ?_, ?_⟩ }, rfl, rfl, rfl, rfl⟩
  · intro s
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hval s, ?_⟩
    refine (((hP s).contDiffOn_normal.contDiffAt ((hP s).isOpen.mem_nhds (hxU s))).contMDiffAt.comp
      s (hval s)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hP s).isOpen.mem_nhds (hxU s))] with s' hs'
    have e : n s' s' = n s (s' : E4) :=
      ((hP s).normal_iff ⟨(s' : E4), n s' s'⟩ ⟨s'.2, hs'⟩).1 (hmN s')
    simpa using e
  · intro s w hw
    refine (hP s).normal_transverse s ⟨s.2, hxU s⟩ ?_
    rw [show n s s = valDiff s w from eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hw).2]
    exact snd_fderiv_valDiff hval (hP s) (hxU s) w
  · have hbo : ∀ s : C, (𝓡∂ 2).IsInteriorPoint s ↔ 0 < (Φ s s).1.1 := fun s => by
      obtain ⟨c, hcs, hcc⟩ := hchart s
      rw [c.isInteriorPoint_iff hch s (hcs ▸ hxU s), hcc,
        interior_range_modelWithCornersEuclideanHalfSpace]
      simp [hAs]
    ext y
    constructor
    · intro hy
      refine ⟨⟨y, hB hy⟩, ?_, rfl⟩
      set s : C := ⟨y, hB hy⟩
      have hb := ((hP s).mem_boundary_iff y (hxU s)).1 hy
      by_contra hnb
      have hi : 0 < (Φ s y).1.1 :=
        (hbo s).1 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint s).2 hnb)
      exact hi.not_ge hb.2.le
    · rintro ⟨s, hb, rfl⟩
      refine ((hP s).mem_boundary_iff s (hxU s)).2 ?_
      obtain ⟨h2, h1⟩ := ((hP s).mem_iff s (hxU s)).1 s.2
      exact ⟨h2, le_antisymm (not_lt.1 fun hlt =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint s).1 ((hbo s).2 hlt) hb) h1⟩
  · ext p
    constructor
    · intro hp
      set s : C := ⟨p.1.proj, hF p hp⟩
      obtain ⟨c, hc⟩ := exists_basis_of_mem_frames hval (hP s) (hvinj s) (hxU s) hp rfl
      exact ⟨s, c, ((ho s c).2 (hc ▸ hp)).trans (Equiv.apply_symm_apply _ _).symm, hc⟩
    · rintro ⟨s, b, hb, rfl⟩
      exact (ho s b).1 (hb.trans (Equiv.apply_symm_apply _ _))
  · ext v
    constructor
    · intro hv
      exact ⟨⟨v.proj, hN v hv⟩, Bundle.TotalSpace.ext rfl
        (heq_of_eq (((hP ⟨v.proj, hN v hv⟩).normal_iff v
          ⟨hN v hv, hxU ⟨v.proj, hN v hv⟩⟩).1 hv).symm)⟩
    · rintro ⟨s, rfl⟩
      exact hmN s

/-- **The patches of a surface.** -/
theorem Surface.exists_isPatch (S : Surface (𝓡 4) E4) {V : Set E4} (hV : IsOpen V) {x : E4}
    (hx : x ∈ S.carrier) (hxV : x ∈ V) {n : E4 → E4} (hn : ContDiffOn ℝ ∞ n V)
    (hnS : ∀ y ∈ S.carrier ∩ V, (⟨y, n y⟩ : TE4) ∈ S.normal) :
    ∃ U Φ, x ∈ U ∧ U ⊆ V ∧ IsPatch S.carrier S.boundary S.frames S.normal U Φ n := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_coordinates S hx
  obtain ⟨X, _, _, _, _, _, oX, j, ν, -, hjinj, hjd, -, hνp, hνn, hSc, -, hSf, hSn⟩ :=
    S.exists_parametrization'
  have hD : ∀ (t : X), j t ∈ Φ.source → ∀ v, (fderiv ℝ Φ (j t)
      (mfderiv (𝓡∂ 2) (𝓡 4) j t v : E4)).2 = 0 := by
    intro t ht
    let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) t) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.adjustToOrientation
        (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) t)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun t))
    have hb := hΦ.tangent _ (hSf.ge ⟨t, b, Basis.orientation_adjustToOrientation _ _, rfl⟩) ht
    let D : TangentSpace (𝓡∂ 2) t →ₗ[ℝ] ℝ × ℝ :=
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp ((fderiv ℝ Φ (j t)).comp
        (mfderiv (𝓡∂ 2) (𝓡 4) j t : E2 →L[ℝ] E4))).toLinearMap
    have e : D = 0 := b.ext fun i => by
      fin_cases i
      exacts [hb.1, hb.2]
    exact fun v => LinearMap.congr_fun e v
  have hrange : ∀ (t : X), j t ∈ Φ.source → ∀ z, (fderiv ℝ Φ (j t) z).2 = 0 →
      ∃ v, (mfderiv (𝓡∂ 2) (𝓡 4) j t v : E4) = z := by
    intro t ht z hz
    let i : TangentSpace (𝓡∂ 2) t →ₗ[ℝ] E4 := (mfderiv (𝓡∂ 2) (𝓡 4) j t).toLinearMap
    exact (range_eq_ker finrank_euclideanSpace_fin (i := i) (hjd t)
      (D := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (fderiv ℝ Φ (j t))).toLinearMap)
      (surjective_snd_fderiv hΦ.contDiffOn hΦ.contDiffOn_symm ht) (hD t ht)).ge hz
  refine ⟨Φ.source ∩ V, Φ, ⟨hxΦ, hxV⟩, inter_subset_right, {
    isOpen := Φ.open_source.inter hV
    subset_source := inter_subset_left
    contDiffOn := hΦ.contDiffOn
    contDiffOn_symm := hΦ.contDiffOn_symm
    mem_iff := fun y hy => hΦ.mem_iff y hy.1
    mem_boundary_iff := fun y hy => hΦ.mem_boundary_iff y hy.1
    frames_iff := fun p hp => ?_
    normal_iff := fun v hv => ?_
    contDiffOn_normal := hn.mono inter_subset_right
    normal_transverse := fun y hy h0 => ?_ }⟩
  · constructor
    · intro hpS
      refine ⟨?_, (hΦ.tangent p hpS hp.2.1).1, (hΦ.tangent p hpS hp.2.1).2,
        hΦ.positive p hpS hp.2.1⟩
      rw [hSf] at hpS
      obtain ⟨t, b, -, rfl⟩ := hpS
      rfl
    · rintro ⟨h2, hu, hv, hpos⟩
      obtain ⟨t, ht⟩ := hSc.subset hp.1
      have hts : j t ∈ Φ.source := ht ▸ hp.2.1
      obtain ⟨u, hu'⟩ := hrange t hts _ (ht ▸ hu)
      obtain ⟨v, hv'⟩ := hrange t hts _ (ht ▸ hv)
      obtain ⟨a, ha⟩ := surjective_snd_fderiv hΦ.contDiffOn hΦ.contDiffOn_symm hts (1, 0)
      obtain ⟨b, hb⟩ := surjective_snd_fderiv hΦ.contDiffOn hΦ.contDiffOn_symm hts (0, 1)
      have hdet := hpos a b (ht ▸ ha) (ht ▸ hb)
      let i : TangentSpace (𝓡∂ 2) t →ₗ[ℝ] R3 × ℝ :=
        spaceTime.toLinearEquiv.toLinearMap ∘ₗ (mfderiv (𝓡∂ 2) (𝓡 4) j t).toLinearMap
      have hiu : i u = spaceTime (vec p.1) := congrArg spaceTime hu'
      have hiv : i v = spaceTime (vec p.2) := congrArg spaceTime hv'
      have hli : LinearIndependent ℝ ![u, v] := by
        rw [LinearIndependent.pair_iff]
        intro c d h0
        have h1 := congrArg i h0
        simp only [map_add, map_smul, map_zero, hiu, hiv] at h1
        exact ((combination_eq_zero hdet.ne' (x := c) (y := d) (z := 0) (r := 0)
          (by simpa using h1)).imp_right And.left)
      let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) t) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by
          rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)
      have hc0 : c 0 = u := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
      have hc1 : c 1 = v := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
      let o₂ := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) t)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun t)
      let e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) t) :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.adjustToOrientation o₂
      have he : e.orientation = o₂ := Basis.orientation_adjustToOrientation _ _
      have hpe := hΦ.positive _ (hSf.ge ⟨t, e, he, rfl⟩) hts a b ha hb
      refine hSf.ge ⟨t, c, ?_, ?_⟩
      · refine Eq.trans ?_ he
        have hk : ∀ k, i (c k) = e.repr (c k) 0 • i (e 0) + e.repr (c k) 1 • i (e 1) :=
          fun k => by
          rw [← i.map_smul, ← i.map_smul, ← i.map_add]
          exact congrArg i ((e.sum_repr (c k)).symm.trans (Fin.sum_univ_two _))
        rw [← hiu, ← hiv, ← hc0, ← hc1, hk 0, hk 1, frameDet_change_left] at hdet
        rw [eq_comm, e.orientation_eq_iff_det_pos c, Basis.det_apply, Matrix.det_fin_two]
        simp only [Basis.toMatrix_apply]
        rw [mul_comm (e.repr (c 1) 0) (e.repr (c 0) 1)]
        exact (mul_pos_iff_of_pos_right hpe).1 hdet
      · rw [hc0, hc1]
        exact Prod.ext (Bundle.TotalSpace.ext ht.symm (heq_of_eq hu'.symm))
          (Bundle.TotalSpace.ext (h2.trans ht.symm) (heq_of_eq hv'.symm))
  · have h1 := hnS v.proj ⟨hv.1, hv.2.2⟩
    constructor
    · intro hvS
      rw [hSn] at h1 hvS
      obtain ⟨t₁, e₁⟩ := h1
      obtain ⟨t₂, e₂⟩ := hvS
      obtain rfl : t₂ = t₁ := hjinj (by
        rw [← hνp, ← hνp, congrArg (·.proj) e₁, congrArg (·.proj) e₂])
      exact eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp (e₂.symm.trans e₁)).2
    · intro e
      have ev : v = ⟨v.proj, n v.proj⟩ := Bundle.TotalSpace.ext rfl (heq_of_eq e)
      exact ev ▸ h1
  · obtain ⟨t, ht⟩ := hSc.subset hy.1
    obtain ⟨w, hw⟩ := hrange t (ht ▸ hy.2.1) (n y) (ht ▸ h0)
    have h1 := hnS y ⟨hy.1, hy.2.2⟩
    rw [hSn] at h1
    obtain ⟨t', e⟩ := h1
    obtain rfl : t' = t := hjinj (by rw [← hνp, congrArg (·.proj) e, ht])
    exact hνn t' w (e.trans (Bundle.TotalSpace.ext ht.symm (heq_of_eq hw.symm)))

end Lasagna

end

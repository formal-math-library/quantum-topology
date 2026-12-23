/-
The core at height one of a cusped hyperbolic 3-manifold is a 3-manifold with boundary.
-/
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelFilling
import Canon.Lemmas.Hyperbolic.TruncatedCusp
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary

/-!
# The core at height one is a manifold with boundary

Let `S` be a complete hyperbolic structure on `X` and `D` a finite family of pairwise disjoint
cusp charts. The core `D.core 1`, the space `X` without the parts of the cusps above height
one, is a topological 3-manifold with boundary, and the tori of height one of the cusps lie in
its boundary.

* `CuspChart.exists_localSection`: near a point of the closed horoball of a cusp chart the
  projection `H³ → X` has a local inverse along which the height of the chart is the height of
  the Möbius coordinate of the chart.
* `FillingData.exists_boundaryChart`: a chart of the core at a point of a torus of height one,
  with values in the half-space, sending the point to the bounding plane: a local inverse of the
  projection followed by `(z, t) ↦ (1 - t, re z, im z)` in the coordinate of the cusp.
* `FillingData.isTopologicalManifold_core`: the core at height one is a topological 3-manifold.
* `FillingData.preimage_image_subset_boundary_core`: the tori of height one lie in its boundary.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

namespace CuspChart

/-- Near a point `g • P₀` of the closed horoball of a cusp chart there is an open partial
homeomorphism `e` that agrees with the projection `H³ → X` and along which heights correspond:
if the projection of a point `Q` of the source of `e` is the point `E q` of the cusp, then the
height of `q` is the height of `Q` in the coordinate `g`. -/
theorem exists_localSection (C : S.CuspChart) {P₀ : UpperHalfSpace} (hP : 1 ≤ P₀.t) :
    ∃ e : OpenPartialHomeomorph UpperHalfSpace X, C.g • P₀ ∈ e.source ∧ ⇑e = S.proj ∧
      ∀ Q ∈ e.source, ∀ q, C.E q = S.proj Q → (q.2.2 : ℝ) = (C.g⁻¹ • Q).t := by
  obtain ⟨e, he, hproj⟩ := S.proj_isCoveringMap.isLocalHomeomorph (C.g • P₀)
  obtain ⟨x₀, y₀, hxy⟩ := C.exists_eq_mul_add_mul P₀.z
  set F : ℝ × ℝ × Ici (1 : ℝ) → UpperHalfSpace := fun a =>
    C.g • UpperHalfSpace.mk (a.1 * C.w + a.2.1 * C.v) a.2.2 (lt_of_lt_of_le one_pos a.2.2.2)
    with hF
  have hFc : Continuous F :=
    (moebius C.g).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  set Ψ : ℝ × ℝ × Ici (1 : ℝ) → Circle × Circle × Ici (1 : ℝ) :=
    Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * x))
      (Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * x)) id) with hΨ
  have hΨo : IsOpenQuotientMap Ψ :=
    Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap
      (Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap IsOpenQuotientMap.id)
  have hEΨ : ∀ a, C.E (Ψ a) = S.proj (F a) := fun a => C.apply_exp a.1 a.2.1 a.2.2
  -- the points of the cusp with a lift in the source of `e` form an open set
  have hN : IsOpen (Ψ '' (F ⁻¹' e.source)) := hΨo.isOpenMap _ (e.open_source.preimage hFc)
  obtain ⟨V, hV, hVN⟩ := C.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.1 hN
  refine ⟨e.restrOpen (S.proj ⁻¹' V) (hV.preimage S.proj_continuous), ?_, hproj.symm, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨he, ?_⟩
    have ha₀ : F (x₀, y₀, ⟨P₀.t, hP⟩) = C.g • P₀ := by
      simp only [hF]
      congr 1
      exact UpperHalfSpace.ext (by rw [UpperHalfSpace.mk_z, hxy]) (by rw [UpperHalfSpace.mk_t])
    have hmem : Ψ (x₀, y₀, ⟨P₀.t, hP⟩) ∈ C.E ⁻¹' V := by
      rw [hVN]
      exact ⟨_, by rw [mem_preimage, ha₀]; exact he, rfl⟩
    change S.proj (C.g • P₀) ∈ V
    rw [← ha₀, ← hEΨ]
    exact hmem
  · intro Q hQ q hq
    rw [OpenPartialHomeomorph.restrOpen_source] at hQ
    obtain ⟨hQe, hQV⟩ := hQ
    have hqV : q ∈ C.E ⁻¹' V := by
      change C.E q ∈ V
      rw [hq]
      exact hQV
    rw [hVN] at hqV
    obtain ⟨a, ha, rfl⟩ := hqV
    have h1 : e (F a) = e Q := by
      rw [← hproj, ← hEΨ, hq]
    have h2 : F a = Q := e.injOn ha hQe h1
    rw [← h2]
    simp only [hF, inv_smul_smul, UpperHalfSpace.mk_t]
    rfl

/-- Along such a local inverse, a point projects into the part of the cusp above height one
exactly when its height in the coordinate of the chart is greater than one. -/
theorem proj_mem_image_Ioi_iff (C : S.CuspChart) {Q : UpperHalfSpace}
    (h : ∀ q, C.E q = S.proj Q → (q.2.2 : ℝ) = (C.g⁻¹ • Q).t) :
    S.proj Q ∈ C.E '' {q | 1 < (q.2.2 : ℝ)} ↔ 1 < (C.g⁻¹ • Q).t := by
  constructor
  · rintro ⟨q, hq, hqE⟩
    rw [← h q hqE]
    exact hq
  · intro ht
    have := C.image_setOf_mem (Ioi 1)
    simp only [mem_Ioi] at this
    rw [this]
    exact ⟨_, ⟨C.g⁻¹ • Q, ⟨ht.le, ht⟩, rfl⟩, congrArg S.proj (smul_inv_smul _ _)⟩

end CuspChart

namespace FillingData

variable {ι : Type} (D : S.FillingData ι)

/-- A chart of the core at a point of a torus of height one: it takes values in the half-space
and sends the point to the bounding plane. -/
theorem exists_boundaryChart [Finite ι] {i : ι} {q₀ : Circle × Circle × Ici (1 : ℝ)}
    (hq₀ : (q₀.2.2 : ℝ) = 1) (hx : (D.chart i).E q₀ ∈ D.core 1) :
    ∃ Φ : OpenPartialHomeomorph (D.core 1) (EuclideanHalfSpace 3),
      (⟨(D.chart i).E q₀, hx⟩ : D.core 1) ∈ Φ.source ∧
        (Φ ⟨(D.chart i).E q₀, hx⟩).1 0 = 0 := by
  classical
  obtain ⟨P₀, hP₀t, hP₀⟩ := (D.chart i).exists_proj_eq_apply q₀
  obtain ⟨e, he, hecoe, hheight⟩ := (D.chart i).exists_localSection (P₀ := P₀)
    (by rw [hP₀t, hq₀])
  -- away from the other cusps
  have hWc : IsClosed (⋃ j ∈ {j : ι | j ≠ i}, range (D.chart j).E) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (D.chart j).isClosedEmbedding.isClosed_range
  set W : Set X := (⋃ j ∈ {j : ι | j ≠ i}, range (D.chart j).E)ᶜ with hW
  have hWo : IsOpen W := hWc.isOpen_compl
  have hxW : (D.chart i).E q₀ ∈ W := by
    rw [hW, mem_compl_iff, mem_iUnion₂]
    rintro ⟨j, hj, q, hq⟩
    exact hj (D.eq_of_apply_eq hq).1
  set e₁ := e.restrOpen (S.proj ⁻¹' W) (hWo.preimage S.proj_continuous) with he₁
  have he₁s : e₁.source = e.source ∩ S.proj ⁻¹' W := OpenPartialHomeomorph.restrOpen_source _ _ _
  have he₁coe : ∀ Q, e₁ Q = S.proj Q := fun Q => by
    rw [← hecoe]
    rfl
  have hP₀s : (D.chart i).g • P₀ ∈ e₁.source := by
    rw [he₁s]
    exact ⟨he, by rw [mem_preimage, hP₀]; exact hxW⟩
  -- the coordinate `(z, t) ↦ (1 - t, re z, im z)` of the cusp
  have hψ : IsOpenEmbedding fun Q : UpperHalfSpace =>
      UpperHalfSpace.toFlippedSpace ((D.chart i).g⁻¹ • Q) :=
    UpperHalfSpace.isOpenEmbedding_toFlippedSpace.comp
      (moebius (D.chart i).g⁻¹).toHomeomorph.isOpenEmbedding
  set φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)) :=
    e₁.symm.trans (hψ.toOpenPartialHomeomorph _) with hφ
  have hφs : φ.source = e₁.target := by
    simp [hφ]
  have hφapply : ∀ y ∈ e₁.target, S.proj (e₁.symm y) = y ∧ e₁.symm y ∈ e₁.source ∧
      φ y = UpperHalfSpace.toFlippedSpace ((D.chart i).g⁻¹ • e₁.symm y) := fun y hy =>
    ⟨by rw [← he₁coe]; exact e₁.right_inv hy, e₁.map_target hy, rfl⟩
  have hAB : ∀ y ∈ φ.source, y ∈ D.core 1 ↔ 0 ≤ φ y 0 := by
    intro y hy
    rw [hφs] at hy
    obtain ⟨hyproj, hys, hyφ⟩ := hφapply y hy
    rw [he₁s] at hys
    have hiff := (D.chart i).proj_mem_image_Ioi_iff (hheight _ hys.1)
    rw [hyproj] at hiff
    rw [hyφ, UpperHalfSpace.toFlippedSpace_zero, sub_nonneg]
    constructor
    · intro hcore
      by_contra hlt
      exact hcore i (hiff.2 (not_le.1 hlt))
    · intro hle j hj
      by_cases hji : j = i
      · subst hji
        exact absurd (hiff.1 hj) (not_lt.2 hle)
      · have hyW : y ∈ W := by
          have := hys.2
          rwa [mem_preimage, hyproj] at this
        rw [hW, mem_compl_iff, mem_iUnion₂] at hyW
        exact hyW ⟨j, hji, image_subset_range _ _ hj⟩
  have hxt : (D.chart i).E q₀ ∈ e₁.target := by
    have := e₁.map_source hP₀s
    rwa [he₁coe, hP₀] at this
  have hsymm : e₁.symm ((D.chart i).E q₀) = (D.chart i).g • P₀ := by
    have := e₁.left_inv hP₀s
    rwa [he₁coe, hP₀] at this
  refine ⟨restrictSubtype φ (A := fun y => y ∈ D.core 1)
    (B := fun v : EuclideanSpace ℝ (Fin 3) => 0 ≤ v 0) hAB ⟨_, hx⟩ ⟨0, le_refl _⟩, ?_, ?_⟩
  · change (D.chart i).E q₀ ∈ φ.source
    rw [hφs]
    exact hxt
  · have h1 : (restrictSubtype φ (A := fun y => y ∈ D.core 1)
        (B := fun v : EuclideanSpace ℝ (Fin 3) => 0 ≤ v 0) hAB ⟨_, hx⟩ ⟨0, le_refl _⟩
        ⟨(D.chart i).E q₀, hx⟩).1 = φ ((D.chart i).E q₀) :=
      restrictSubtype_apply _ _ _ _ (by rw [hφs]; exact hxt)
    rw [h1, (hφapply _ hxt).2.2, hsymm, inv_smul_smul, UpperHalfSpace.toFlippedSpace_zero, hP₀t,
      hq₀, sub_self]

/-- A chart of the core at a point outside the cusps, with values in `ℝ³`. -/
theorem exists_interiorChart [Finite ι] {x : X} (hx : ∀ i, x ∉ range (D.chart i).E) :
    ∃ (hxc : x ∈ D.core 1) (Φ : OpenPartialHomeomorph (D.core 1) (EuclideanSpace ℝ (Fin 3))),
      (⟨x, hxc⟩ : D.core 1) ∈ Φ.source := by
  classical
  have hUc : IsClosed (⋃ j, range (D.chart j).E) :=
    isClosed_iUnion_of_finite fun j => (D.chart j).isClosedEmbedding.isClosed_range
  have hsub : (⋃ j, range (D.chart j).E)ᶜ ⊆ D.core 1 := fun y hy j hj =>
    hy (mem_iUnion.2 ⟨j, image_subset_range _ _ hj⟩)
  have hxU : x ∈ (⋃ j, range (D.chart j).E)ᶜ := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hx j hj
  set φ := (S.flippedChart x).restrOpen _ hUc.isOpen_compl with hφ
  have hφs : φ.source = (S.flippedChart x).source ∩ (⋃ j, range (D.chart j).E)ᶜ :=
    OpenPartialHomeomorph.restrOpen_source _ _ _
  have hAB : ∀ y ∈ φ.source, y ∈ D.core 1 ↔ φ y ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun y hy => by
      rw [hφs] at hy
      exact ⟨fun _ => mem_univ _, fun _ => hsub hy.2⟩
  refine ⟨hsub hxU, (restrictSubtype φ (A := fun y => y ∈ D.core 1)
    (B := fun v => v ∈ (univ : Set (EuclideanSpace ℝ (Fin 3)))) hAB ⟨x, hsub hxU⟩
    ⟨0, mem_univ _⟩).trans (Homeomorph.Set.univ _).toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, mem_univ _⟩
  change x ∈ φ.source
  rw [hφs]
  exact ⟨S.mem_flippedChart_source x, hxU⟩

/-- The core at height one of a finite family of pairwise disjoint cusps is a topological
3-manifold with boundary. -/
theorem isTopologicalManifold_core [Finite ι] :
    TopManifold.IsTopologicalManifold 3 (D.core 1) := by
  have := S.metrizableSpace
  have h2 : SecondCountableTopology X := by
    have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
    have : SecondCountableTopology (MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) :=
      ContinuousConstSMul.secondCountableTopology
    exact S.homeomorph.secondCountableTopology
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : ∃ i, x.1 ∈ range (D.chart i).E
  · obtain ⟨i, q, hq⟩ := hx
    have hq1 : (q.2.2 : ℝ) = 1 :=
      le_antisymm (D.apply_mem_core_iff.1 (hq ▸ x.2)) q.2.2.2
    obtain ⟨Φ, hΦ, hΦ0⟩ := D.exists_boundaryChart hq1 (hq ▸ x.2)
    have hxe : (⟨(D.chart i).E q, hq ▸ x.2⟩ : D.core 1) = x := Subtype.ext hq
    rw [hxe] at hΦ hΦ0
    exact Or.inr ⟨inferInstance, Φ, hΦ, hΦ0⟩
  · obtain ⟨hxc, Φ, hΦ⟩ := D.exists_interiorChart fun i hi => hx ⟨i, hi⟩
    exact Or.inl ⟨Φ, hΦ⟩

/-- The tori of height one of the cusps lie in the boundary of the core at height one. -/
theorem preimage_image_subset_boundary_core [Finite ι] (i : ι) :
    (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 1}) : Set (D.core 1)) ⊆
      TopManifold.boundary 3 (D.core 1) := by
  rintro x ⟨q, hq1, hq⟩
  obtain ⟨Φ, hΦ, hΦ0⟩ := D.exists_boundaryChart hq1 (hq ▸ x.2)
  have hxe : (⟨(D.chart i).E q, hq ▸ x.2⟩ : D.core 1) = x := Subtype.ext hq
  rw [hxe] at hΦ hΦ0
  exact ⟨Φ, hΦ, hΦ0⟩

end FillingData

end CompleteStructure

end Hyperbolic

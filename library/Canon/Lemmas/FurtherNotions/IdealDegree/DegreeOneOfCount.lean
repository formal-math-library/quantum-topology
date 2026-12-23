/-
A map whose ideal simplices cover almost every point once has degree one.
-/
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.FlattenedClass
import Canon.Lemmas.FurtherNotions.IdealDegree.CountOfDegreeOne

/-!
# The degree of a map from the count of its ideal simplices

A continuous map from an oriented gluing to the cusp compactification of an oriented hyperbolic
manifold of finite volume has a degree, and the signed volume of the ideal simplices of an
idealization is this multiple of the volume of the manifold. So the map has degree one if the ideal
simplices cover almost every point once, counted with signs.

## Main results

* `FurtherNotions.IdealDegree.hasDegreeOne_of_ae_coveringDegree_eq_one`
-/

noncomputable section

open Set Finsupp Hyperbolic MeasureTheory Hyperbolic.CompleteStructure FiniteTypeFoundations
  AlgebraicTopology SingularSubdivision TopManifold CuspChains
  Hyperbolic.CompleteStructure.IsCuspCoordinates
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

/-- The class of a multiple of a cycle. -/
theorem relativeClass_zsmul {Y : Type} [TopologicalSpace Y] {n : ℕ} (B : Set Y)
    {z : SChain Y (n + 1)} (hz : sbdry Y n z = 0) (c : ℤ) :
    relativeClass B (c • z) = c • relativeClass B z := by
  have hz' : ∀ c : ℤ, ∀ τ ∈ (sbdry Y n (c • z)).support, range τ ⊆ B := fun c τ hτ => by
    simp [hz] at hτ
  have h := map_zsmul (AddMonoidHom.mk' (fun c : ℤ => relativeClass B (c • z)) fun c c' => by
    rw [add_smul, relativeClass_add _ _ (hz' c) (hz' c')]) c 1
  simpa using h

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The class of the shapes is proportional to the class at a point.** -/
theorem sum_shape_eq_zsmul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {K K' : OrderedGluing} {φ : C(K.Space, CuspCompactification S.Γ)}
    {φ' : C(K'.Space, CuspCompactification S.Γ)} (I : IdealizationData S.Γ K φ)
    (I' : IdealizationData S.Γ K' φ') {ε : Fin K.numTet → ℤ} {ε' : Fin K'.numTet → ℤ}
    (hε : K.IsOrientation ε) (hε' : K'.IsOrientation ε') {p : UpperHalfSpace} (c : ℤ) :
    letI := cuspAction hΓ
    S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) →
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (K.imageChain ε φ) =
      c • relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (K'.imageChain ε' φ') →
    ∑ t, ε t • PreBloch.Group.symbol (I.shape t) =
      c • ∑ t, ε' t • PreBloch.Group.symbol (I'.shape t) := by
  let _ := cuspAction hΓ
  intro hp hcl
  have hval : ∀ {N : ℕ} (ε : Fin N → ℤ) (F : Fin N → FlattenedBloch.Flattening)
      (z : Fin N → PreBloch.Shape), (∀ t, (F t).z = z t) →
      FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass ε F) =
        ∑ t, ε t • PreBloch.Group.symbol (z t) := fun ε F z hz =>
    (FlattenedBloch.toPreBloch_flatteningClass ε F).trans
      (Finset.sum_congr rfl fun t _ => by rw [hz t])
  obtain ⟨F, hF, hs⟩ := h.exists_flattenings hΓ φ.continuous I hε
  obtain ⟨F', hF', hs'⟩ := h.exists_flattenings hΓ φ'.continuous I' hε'
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_refined_value hΓ
  obtain ⟨hv, -, hcyc⟩ := hW K φ φ.continuous I ε hε F hF hs
  obtain ⟨hv', -, hcyc'⟩ := hW K' φ' φ'.continuous I' ε' hε' F' hF' hs'
  rw [← hval ε F _ hF, ← hval ε' F' _ hF', ← map_zsmul, hv, hv', ← map_zsmul, ← map_zsmul,
    ← map_zsmul]
  refine congrArg _ (h.value_eq_of_relativeClass_eq hΓ W hWe hWb _ _ hcyc ?_ hp ?_ ?_ ?_)
  · rw [map_zsmul, mapDomain_smul, hcyc', smul_zero]
  · intro τ hτ
    rw [h.push_hatLift hΓ φ.continuous I ε, OrderedGluing.sbdry_imageChain hε] at hτ
    simp at hτ
  · intro τ hτ
    rw [map_zsmul, h.push_hatLift hΓ φ'.continuous I' ε', map_zsmul,
      OrderedGluing.sbdry_imageChain hε'] at hτ
    simp at hτ
  · rw [h.push_hatLift hΓ φ.continuous I ε, map_zsmul, h.push_hatLift hΓ φ'.continuous I' ε']
    exact hcl.trans (relativeClass_zsmul _ (OrderedGluing.sbdry_imageChain hε' φ') c).symm

/-- **A map whose ideal simplices cover almost every point once has degree one.** -/
theorem hasDegreeOne_of_ae_coveringDegree_eq_one (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) {K : OrderedGluing}
    {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε) {φ : C(K.Space, CuspCompactification S.Γ)}
    (I : IdealizationData S.Γ K φ) (hdeg : ∀ᵐ p : UpperHalfSpace, I.coveringDegree ε p = 1) :
    HasDegreeOne K ε φ := by
  let _ := cuspAction hΓ
  obtain ⟨D⟩ := exists_admissibleData hΓ h
  obtain ⟨c, hc, hcu⟩ := exists_simplexClass
  obtain ⟨ν, hν, hfam⟩ := AdmissibleData.exists_pointClass (S := S) hΓ
  obtain ⟨V, -, ⟨x, hx⟩, hVd⟩ := h.exists_isOpen_disjoint_ends hΓ
  obtain ⟨p, rfl⟩ := S.proj_surj x
  have hpe : S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) := Set.disjoint_left.1 hVd hx
  set y := CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)
  have hD := D.relativeClass_imageChain_eq_smul hΓ h hcu hν hfam (y := y) ⟨p, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • ν y = relativeClass ({y}ᶜ : Set _) (K.imageChain ε φ) := by
    have := S.t1Space_cuspCompactification
    obtain ⟨hO, -, ω, -, hspan, hω⟩ := hfam
    have h1 := (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _
      hO.isOpenEmbedding_subtypeVal ⟨y, p, rfl⟩ 3) _).2 (hspan ⟨y, p, rfl⟩)
    rw [hω] at h1
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1
      (h1.symm ▸ Submodule.mem_top : relativeClass ({y}ᶜ : Set _) (K.imageChain ε φ) ∈ _)
    exact ⟨n, (int_smul_eq_zsmul _ n _).symm.trans hn⟩
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have key := congrArg blochWignerHom (sum_shape_eq_zsmul hΓ h
    (φ' := ⟨D.homeo, D.homeo.continuous⟩) I D.idealization hε D.isOrientation_sign (n * c) hpe (by
      refine hn.symm.trans (Eq.trans ?_ (congrArg ((n * c) • ·) hD).symm)
      rw [smul_smul, mul_assoc, hcc, mul_one]))
  have hD1 := D.hasDegreeOne hΓ h
  rw [map_zsmul, hD1.blochWignerHom_eq_volume hΓ h hvol D.idealization] at key
  have hnc : n * c = 1 := by
    have e := (sum_blochWignerHom_eq_volume ε I.point I.distinct hdeg).symm.trans key
    rw [zsmul_eq_mul] at e
    exact_mod_cast (mul_eq_right₀ (ENNReal.toReal_pos S.volume_ne_zero hvol.ne).ne').1 e.symm
  have hn' : relativeClass ({y}ᶜ : Set _) (K.imageChain ε φ) = c • ν y := by
    rw [← hn, show n = c by rw [← mul_one n, ← hcc, ← mul_assoc, hnc, one_mul]]
  refine ⟨I.regime, hε, fun s v hs hv => ?_⟩
  have hy' : projectedSimplex S.Γ s v ∈
      range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p) := ⟨s v, rfl⟩
  rw [← hD1.localClass_eq s v hs hv, K.localClass_eq_relativeClass_imageChain,
    D.gluing.localClass_eq_relativeClass_imageChain]
  exact (h.relativeClass_eq_smul_of_eq hΓ (OrderedGluing.sbdry_imageChain hε φ) hfam c ⟨p, rfl⟩ hy'
    hn').trans (D.relativeClass_imageChain_eq_smul hΓ h hcu hν hfam hy').symm

end FurtherNotions.IdealDegree

end

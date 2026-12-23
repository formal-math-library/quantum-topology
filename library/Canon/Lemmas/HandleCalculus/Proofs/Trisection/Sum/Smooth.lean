/-
Smoothness of sums of capped pieces.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Sum
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Glue
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Smooth sums

The two formulas of the sum map of capped pieces agree only on the ball near the equator.  Blended
there in the coordinates of the ball they give a map which is the sum map on the sum and an
immersion wherever the two maps are.

## Main results

* `HandleCalculus.IsSumData.isGluing`: the gluing of a connected sum.
* `HandleCalculus.IsCappedPiece.exists_smooth_sumMap`: the smooth map of the sum.
-/

open Set Function Filter Metric Manifold Module EuclideanGeometry Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M N L : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [TopologicalSpace N]
  [ChartedSpace E4 N] [TopologicalSpace L] [ChartedSpace E4 L]

/-- The maps of sum data are a gluing. -/
theorem IsSumData.isGluing [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N]
    {o : Manifold.Orientation (𝓡 4) M} {oN : Manifold.Orientation (𝓡 4) N} {T T' : Fin 3 → Set M}
    {T₀ : Fin 3 → Set N} {φ : E4 → M} {ψ : E4 → N} {j : M → M} {j₀ : N → M}
    (h : IsSumData o oN T T₀ T' φ ψ j j₀) : IsGluing j j₀ φ ψ where
  continuousOn x hx := (h.smooth ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  injOn := h.injOn
  continuousOn₀ x hx := (h.smooth₀ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  injOn₀ := h.injOn₀
  glue := h.glue
  exists_of_eq _ hx _ hy := h.exists_of_eq hx hy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The map is smooth near the point and immersive at it. -/
def IsImmersedAt (f : E → M) (u : E) : Prop :=
  (∀ᶠ z in 𝓝 u, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ f z) ∧
    Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) f u)

omit [FiniteDimensional ℝ E] in
/-- Immersions are kept by maps equal nearby. -/
theorem IsImmersedAt.congr {f g : E → M} {u : E} (h : IsImmersedAt f u) (e : g =ᶠ[𝓝 u] f) :
    IsImmersedAt g u := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, e.eventuallyEq_nhds] with z hz hz'
    exact hz.congr_of_eventuallyEq hz'
  · rw [e.mfderiv_eq]
    exact h.2

omit [FiniteDimensional ℝ E] in
/-- Immersions are kept by local diffeomorphisms of the target. -/
theorem IsImmersedAt.comp_left {f : E → M} {u : E} (h : IsImmersedAt f u) {j : M → L}
    {U : Set M} (hU : IsOpen U) (hu : f u ∈ U)
    (hj : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x) : IsImmersedAt (j ∘ f) u := by
  have hd := h.1.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, hd.continuousAt.eventually_mem (hU.mem_nhds hu)] with z hz hzU
    exact (hj _ hzU).contMDiffAt.comp z hz
  · rw [mfderiv_comp u ((hj _ hu).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
    exact (((hj _ hu).mfderivToContinuousLinearEquiv (by simp)).injective).comp h.2

omit [FiniteDimensional ℝ E] in
/-- Immersions are kept by diffeomorphisms of the source. -/
theorem IsImmersedAt.comp_diffeomorph {f : E → M} {G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} {u : E}
    (h : IsImmersedAt f (G u)) : IsImmersedAt (f ∘ G) u := by
  refine ⟨?_, ?_⟩
  · filter_upwards [G.continuous.continuousAt.eventually h.1] with z hz
    exact hz.comp z G.contMDiff.contMDiffAt
  · rw [mfderiv_comp u (h.1.self_of_nhds.mdifferentiableAt (by simp))
      (G.contMDiff.mdifferentiableAt (by simp))]
    exact h.2.comp ((G.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv (by simp)).injective

namespace IsCappedPiece

variable {e : E} {K : E → E4} {φ : E4 → M} {ψ : E4 → N} {f : E → M} {f₀ : E → N}
  {P P₀ R R₀ : Set E} {a a₀ : E → E} {G G₀ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} {j : M → L} {j₀ : N → L}

/-- **The smooth sum.**  A map equal to the sum map on the sum is an immersion off `Z`, if the two
maps are immersions at the points over those off `Z`. -/
theorem exists_smooth_sumMap [T1Space M] [T1Space N] (h : IsCappedPiece e K φ f P R a G)
    (h₀ : IsCappedPiece e K ψ f₀ P₀ R₀ a₀ G₀) (hj : IsGluing j j₀ φ ψ) (he : ‖e‖ = 1)
    (hφ : IsOpenEmbedding φ) (hφl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ)
    (hψ : IsOpenEmbedding ψ) (hψl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ψ)
    (hjl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j {φ 0}ᶜ)
    (hjl₀ : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j₀ {ψ 0}ᶜ) {Z : Set E}
    (hf : ∀ y ∈ R, -(1 / 4) ≤ ⟪e, y⟫ → y ∉ Z → IsImmersedAt f (G.symm y))
    (hf₀ : ∀ y, equatorReflection e y ∈ R₀ → ⟪e, y⟫ ≤ 1 / 4 → y ∉ Z →
      IsImmersedAt f₀ (G₀.symm (equatorReflection e y))) :
    ∃ g : E → L, EqOn g (sumMap e j j₀ f f₀ G G₀) (capSum e R R₀) ∧
      ∀ y ∈ capSum e R R₀, y ∉ Z → IsImmersedAt g y := by
  classical
  set u : E → M := f ∘ G.symm
  set w : E → N := fun z => f₀ (G₀.symm (equatorReflection e z))
  set α : E → E4 := fun z => invFunOn φ univ (u z)
  set β : E → E4 := fun z => inversion (0 : E4) 1 (invFunOn ψ univ (w z))
  set χ : E → ℝ := fun z => Real.smoothTransition ((1 / 16 - ⟪e, z⟫) * 8)
  set γ : E → E4 := fun z => α z + χ z • (β z - α z)
  set W : Set E := {z | |⟪e, z⟫| < 1 / 4 ∧ u z ∈ range φ \ {φ 0} ∧ w z ∈ range ψ \ {ψ 0}}
  set g : E → L := fun z => if z ∈ W then j (φ (γ z)) else sumMap e j j₀ f f₀ G G₀ z
  have hφi := fun v => hφ.injective.injOn.leftInvOn_invFunOn (mem_univ v)
  have hψi := fun v => hψ.injective.injOn.leftInvOn_invFunOn (mem_univ v)
  have hball : ∀ y ∈ capSum e R R₀, |⟪e, y⟫| ≤ 1 / 4 → ‖y‖ ≤ 1 := by
    rintro y (hy | hy) hle
    · exact (h.isCapDomain.mem_iff y ((abs_le.1 hle).2.trans (by norm_num))).1 hy.1
    · rw [← (equatorReflection e).norm_map]
      exact (h₀.isCapDomain.mem_iff _ (by
        rw [inner_equatorReflection he]; linarith [(abs_le.1 hle).1])).1 hy.1
  have hmemR : ∀ y, |⟪e, y⟫| ≤ 1 / 4 → ‖y‖ ≤ 1 → y ∈ R ∧ equatorReflection e y ∈ R₀ :=
    fun y hle hy => ⟨(h.isCapDomain.mem_iff y ((abs_le.1 hle).2.trans (by norm_num))).2 hy,
      (h₀.isCapDomain.mem_iff _ (by
        rw [inner_equatorReflection he]; linarith [(abs_le.1 hle).1])).2
          (by rwa [LinearIsometryEquiv.norm_map])⟩
  -- the band
  have hband : ∀ y, |⟪e, y⟫| ≤ 1 / 4 → ‖y‖ ≤ 1 → ∃ v : E4, v ≠ 0 ∧ u y = φ v ∧
      w y = ψ (inversion (0 : E4) 1 v) ∧ α y = v ∧ β y = v := by
    intro y hle hy
    obtain ⟨x, hK, h1, h2⟩ := h.exists_band h₀ he (hmemR y hle hy).1 hle
    have h1' : u y = φ (K x) := h1
    have h2' : w y = ψ (inversion (0 : E4) 1 (K x)) := h2
    refine ⟨K x, hK, h1', h2', ?_, ?_⟩
    · simp only [α, h1', hφi]
    · simp only [β, h2', hψi, inversion_inversion (0 : E4) one_ne_zero]
  refine ⟨g, fun y hy => ?_, fun y hy hZ => ?_⟩
  · by_cases hW : y ∈ W
    · obtain ⟨v, hv, h1, h2, hα, hβ⟩ := hband y hW.1.le (hball y hy hW.1.le)
      have hγ : γ y = v := by simp [γ, hα, hβ]
      have hju : j (u y) = j₀ (w y) := by rw [h1, h2, hj.glue v hv]
      simp only [g, if_pos hW, hγ, ← h1, sumMap]
      split_ifs
      · rfl
      · exact hju
    · simp only [g, if_neg hW]
  have hlarge : ∀ {z}, 1 / 16 ≤ ⟪e, z⟫ → χ z = 0 := fun hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsmall : ∀ {z}, ⟪e, z⟫ ≤ -(1 / 16) → χ z = 1 := fun hz =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hi : Continuous fun z : E => ⟪e, z⟫ := continuous_const.inner continuous_id
  have hup : y ∈ R → -(1 / 4) ≤ ⟪e, y⟫ → IsImmersedAt u y := fun hyR hle =>
    IsImmersedAt.comp_diffeomorph (G := G.symm) (hf y hyR hle hZ)
  have hdown : equatorReflection e y ∈ R₀ → ⟪e, y⟫ ≤ 1 / 4 → IsImmersedAt w y := fun hyR hle => by
    have h1 := IsImmersedAt.comp_diffeomorph (G := G₀.symm) (hf₀ y hyR hle hZ)
    exact IsImmersedAt.comp_diffeomorph
      (G := (equatorReflection e).toContinuousLinearEquiv.toDiffeomorph) h1
  rcases lt_or_ge (1 / 8 : ℝ) ⟪e, y⟫ with hbig | hle
  · -- above the band
    have hyR : y ∈ R := hy.elim (fun h => h.1) fun h => by linarith [h.2]
    have hne : u y ≠ φ 0 := h.apply_symm_ne he hyR (ne_neg_of_inner_nonneg he (by linarith))
    refine ((hup hyR (by linarith)).comp_left isOpen_compl_singleton hne
      fun x hx => hjl ⟨x, hx⟩).congr ?_
    filter_upwards [(hi.tendsto y).eventually (eventually_gt_nhds hbig)] with z hz
    by_cases hW : z ∈ W
    · obtain ⟨v, hv⟩ := hW.2.1.1
      simp [g, if_pos hW, γ, hlarge (show 1 / 16 ≤ ⟪e, z⟫ by linarith), α, ← hv, hφi]
    · simp only [g, if_neg hW, sumMap, if_pos (show 0 ≤ ⟪e, z⟫ by linarith)]
      rfl
  rcases lt_or_ge ⟪e, y⟫ (-(1 / 8)) with hneg | hge
  · -- below the band
    have hyR : equatorReflection e y ∈ R₀ := hy.elim (fun h => by linarith [h.2]) fun h => h.1
    have hne : w y ≠ ψ 0 := h₀.apply_symm_ne he hyR
      (ne_neg_of_inner_nonneg he (by rw [inner_equatorReflection he]; linarith))
    refine ((hdown hyR (by linarith)).comp_left isOpen_compl_singleton hne
      fun x hx => hjl₀ ⟨x, hx⟩).congr ?_
    filter_upwards [(hi.tendsto y).eventually (eventually_lt_nhds hneg)] with z hz
    by_cases hW : z ∈ W
    · obtain ⟨v, hv⟩ := hW.2.2.1
      have hv0 : v ≠ 0 := fun h0 => hW.2.2.2 (by rw [← hv, h0]; rfl)
      simp [g, if_pos hW, γ, hsmall (show ⟪e, z⟫ ≤ -(1 / 16) by linarith), β, ← hv, hψi,
        hj.glue _ (fun h0 => hv0 ((inversion_eq_center one_ne_zero).1 h0)),
        inversion_inversion (0 : E4) one_ne_zero]
    · simp only [g, if_neg hW, sumMap, if_neg (show ¬ 0 ≤ ⟪e, z⟫ by linarith)]
      rfl
  -- in the band
  have habs : |⟪e, y⟫| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy1 := hball y hy habs
  obtain ⟨hyR, hyR₀⟩ := hmemR y habs hy1
  obtain ⟨v, hv, huy, hwy, hαy, hβy⟩ := hband y habs hy1
  have hu := hup hyR (by linarith)
  have hw := hdown hyR₀ (by linarith)
  have hv' : inversion (0 : E4) 1 v ≠ 0 := fun h0 => hv ((inversion_eq_center one_ne_zero).1 h0)
  set Uφ : Set M := range φ \ {φ 0}
  set Uψ : Set N := range ψ \ {ψ 0}
  have hUφ : IsOpen Uφ := hφ.isOpen_range.sdiff isClosed_singleton
  have hUψ : IsOpen Uψ := hψ.isOpen_range.sdiff isClosed_singleton
  have huU : u y ∈ Uφ := ⟨⟨v, huy.symm⟩, fun h0 => hv (hφ.injective (huy.symm.trans h0))⟩
  have hwU : w y ∈ Uψ := ⟨⟨_, hwy.symm⟩, fun h0 => hv' (hψ.injective (hwy.symm.trans h0))⟩
  have hinvφ : ∀ x ∈ Uφ, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (invFunOn φ univ) x := by
    rintro _ ⟨⟨z, rfl⟩, -⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hφ.injective.injOn (mem_univ z) (hφl z)
  have hinvψ : ∀ x ∈ Uψ, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (invFunOn ψ univ) x := by
    rintro _ ⟨⟨z, rfl⟩, -⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hψ.injective.injOn (mem_univ z) (hψl z)
  have hα := hu.comp_left hUφ huU hinvφ
  have hWev : ∀ᶠ z in 𝓝 y, z ∈ W := by
    filter_upwards [(hi.abs.tendsto y).eventually
        (eventually_lt_nhds (show |⟪e, y⟫| < 1 / 4 from abs_lt.2 ⟨by linarith, by linarith⟩)),
      hu.1.self_of_nhds.continuousAt.eventually_mem (hUφ.mem_nhds huU),
      hw.1.self_of_nhds.continuousAt.eventually_mem (hUψ.mem_nhds hwU)] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hαs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ α z :=
    hα.1.mono fun z hz => contMDiffAt_iff_contDiffAt.1 hz
  have hβs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ β z := by
    filter_upwards [(hw.comp_left hUψ hwU hinvψ).1, hWev] with z hz hzW
    have hne : invFunOn ψ univ (w z) ≠ 0 := by
      obtain ⟨v, hv⟩ := hzW.2.2.1
      rw [← hv, hψi]
      exact fun h0 => hzW.2.2.2 (by rw [← hv, h0]; rfl)
    exact contDiffAt_const.inversion contDiffAt_const (contMDiffAt_iff_contDiffAt.1 hz) hne
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.inner ℝ contDiff_id)).mul contDiff_const)
  have hγ : IsImmersedAt γ y := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hαs, hβs] with z h1 h2
      exact contMDiffAt_iff_contDiffAt.2 (h1.add (hχs.contDiffAt.smul (h2.sub h1)))
    · rw [mfderiv_eq_fderiv, fderiv_blend hy1 hαs.self_of_nhds hβs.self_of_nhds hχs ?_,
        ← mfderiv_eq_fderiv]
      · exact hα.2
      · filter_upwards [hWev] with z hz hz1
        obtain ⟨v, -, -, -, e1, e2⟩ := hband z hz.1.le hz1
        rw [e1, e2]
  have hγy : γ y = v := by simp [γ, hαy, hβy]
  have hjφ : ∀ x ∈ ({0}ᶜ : Set E4), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (j ∘ φ) x := fun x hx =>
    IsLocalDiffeomorphAt.comp (𝓡 4) L (hφl x) (hjl ⟨φ x, fun h0 => hx (hφ.injective h0)⟩)
  refine (hγ.comp_left isOpen_compl_singleton
    (by rw [hγy]; exact hv) hjφ).congr ?_
  filter_upwards [hWev] with z hz
  simp only [g, if_pos hz]
  rfl

end IsCappedPiece

end HandleCalculus

end

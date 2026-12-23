/-
The annuli of a sutured manifold are turned.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SuturedHomeomorph
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# Turning the annuli of a sutured manifold

An isotopy of a sutured manifold turns each annulus by a given angle and keeps the sides.

## Main results

* `InstantonKnot.exists_turn`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- An isotopy turns one annulus. -/
theorem exists_turn_annulus (γ : SuturedManifold o) (i : Fin γ.numAnnuli)
    (χ : ContDiffBump (0 : ℝ)) : ∃ F : ℝ → M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun q : ℝ × M => F q.1 q.2) ∧ (∀ x, F 0 x = x) ∧
        (∀ u z t, F u (γ.collar i (z, t)) = γ.collar i (Circle.exp (u * χ t) * z, t)) ∧
          ∀ u, ∀ x ∈ (𝓡∂ 3).boundary M, x ∉ range (γ.collar i) → F u x = x := by
  let := boundaryCharts M
  have := isManifold_boundaryCharts M
  obtain ⟨c, hc, hci, hc0, hcb⟩ := Manifold.exists_collar_boundary_halfSpace (M := M) (m := 2)
  let J := (𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ))
  let ψ : EuclideanHalfSpace 1 × (Circle × ℝ) → M := fun p => c (p.1, γ.collarToBoundary i p.2)
  have hψ : IsLocalDiffeomorph J (𝓡∂ 3) ∞ ψ := fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 3) M
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap
      (γ.isLocalDiffeomorph_collarToBoundary i)) p) (hc _)
  have hψi : Injective ψ := fun p q h => by
    have h1 := hci.injective h
    exact Prod.ext (Prod.ext_iff.1 h1).1 (γ.injective_collarToBoundary i (Prod.ext_iff.1 h1).2)
  have hψ0 (p : Circle × ℝ) : ψ (Manifold.halfLineMk 0, p) = γ.collar i p := hc0 _
  let a : ℝ → EuclideanHalfSpace 1 × (Circle × ℝ) → ℝ := fun u p =>
    u * (χ (Manifold.halfLineCoord p.1) * χ p.2.2)
  have ha : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞
      fun q : ℝ × (EuclideanHalfSpace 1 × (Circle × ℝ)) => a q.1 q.2 :=
    contMDiff_fst.mul ((χ.contDiff.contMDiff.comp (Manifold.contMDiff_halfLineCoord.comp
      (contMDiff_fst.comp contMDiff_snd))).mul (χ.contDiff.contMDiff.comp
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))))
  let g : ℝ → EuclideanHalfSpace 1 × (Circle × ℝ) → EuclideanHalfSpace 1 × (Circle × ℝ) :=
    fun u p => (p.1, (Circle.exp (a u p) * p.2.1, p.2.2))
  have hg : ContMDiff (𝓘(ℝ).prod J) J ∞
      fun q : ℝ × (EuclideanHalfSpace 1 × (Circle × ℝ)) => g q.1 q.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (((contMDiff_circleExp.comp ha).mul
      (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))
  let G : ℝ → (EuclideanHalfSpace 1 × (Circle × ℝ)) ≃ₘ^∞⟮J, J⟯
      (EuclideanHalfSpace 1 × (Circle × ℝ)) := fun u =>
    ⟨⟨g u, g (-u), fun p => by simp [g, a], fun p => by simp [g, a]⟩,
      hg.comp (contMDiff_const.prodMk contMDiff_id), hg.comp (contMDiff_const.prodMk contMDiff_id)⟩
  obtain ⟨Φ, h1, h2, h3, h4⟩ := Manifold.exists_diffeomorph_family_extend (ψ := ψ) (I := J)
    (J := 𝓡∂ 3) (.of_continuous_injective_isOpenMap hψ.contMDiff.continuous hψi hψ.isOpenMap)
    hψ.contMDiff (fun p => (hψ.mfderivToContinuousLinearEquiv (by simp) p).bijective) hg
    (fun u => (G u).bijective)
    (fun u p => ((G u).mfderivToContinuousLinearEquiv (by simp) p).bijective)
    (C := {p | Manifold.halfLineCoord p ≤ χ.rOut} ×ˢ univ ×ˢ Metric.closedBall (0 : ℝ) χ.rOut)
    ((Manifold.isCompact_halfLineCoord_le _).prod (isCompact_univ.prod (isCompact_closedBall _ _)))
    fun u p hp => by
      have h0 {s : ℝ} (hs : χ s ≠ 0) : |s| ≤ χ.rOut := le_of_not_ge fun h =>
        hs (χ.zero_of_le_dist (by rwa [Real.dist_0_eq_abs]))
      have h1 : a u p = 0 := by
        by_contra h
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).2
        exact hp ⟨(le_abs_self _).trans (h0 h1), trivial, mem_closedBall_zero_iff.2 (h0 h2)⟩
      simp [g, h1]
  refine ⟨Φ, h1, fun x => h3 0 (funext fun p => by simp [g, a]) x, fun u z t => ?_,
    fun u x hx hxi => ?_⟩
  · rw [← hψ0, h2, ← hψ0]
    have h5 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    simp [g, a, h5]
  · refine h4 u x ?_
    rintro ⟨⟨s, p⟩, -, rfl⟩
    rcases (Manifold.halfLineCoord_nonneg s).lt_or_eq with hs | hs
    · exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hcb s _ hs)
    · have h5 : s = Manifold.halfLineMk 0 := Manifold.halfLine_ext (by simp [← hs])
      exact hxi ⟨p, by rw [h5, hψ0]⟩

/-- An isotopy turns all annuli. -/
theorem exists_turn_annuli (γ : SuturedManifold o) (α : Fin γ.numAnnuli → ℝ)
    (χ : ContDiffBump (0 : ℝ)) : ∃ F : ℝ → M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun q : ℝ × M => F q.1 q.2) ∧ (∀ x, F 0 x = x) ∧
        (∀ u i z t, F u (γ.collar i (z, t)) = γ.collar i (Circle.exp (u * α i * χ t) * z, t)) ∧
          ∀ u, ∀ x ∈ (𝓡∂ 3).boundary M, (∀ i, x ∉ range (γ.collar i)) → F u x = x := by
  suffices h : ∀ s : Finset (Fin γ.numAnnuli), ∃ F : ℝ → M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun q : ℝ × M => F q.1 q.2) ∧ (∀ x, F 0 x = x) ∧
        (∀ u i z t, F u (γ.collar i (z, t)) = γ.collar i
          (Circle.exp (u * (if i ∈ s then α i else 0) * χ t) * z, t)) ∧
          ∀ u, ∀ x ∈ (𝓡∂ 3).boundary M, (∀ i, x ∉ range (γ.collar i)) → F u x = x by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => .refl _ _ _, contMDiff_snd, fun _ => rfl, by simp, fun _ _ _ _ => rfl⟩
  | insert k s hk ih =>
    obtain ⟨F, h1, h2, h3, h4⟩ := ih
    obtain ⟨G, g1, g2, g3, g4⟩ := exists_turn_annulus γ k χ
    refine ⟨fun u => (G (u * α k)).trans (F u), h1.comp (contMDiff_fst.prodMk (g1.comp
      ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd))), fun x => ?_,
      fun u i z t => ?_, fun u x hx hxi => ?_⟩
    · simp [g2, h2]
    · show F u (G _ _) = _
      by_cases hi : i = k
      · subst hi
        simp [g3, h3, hk]
      · rw [g4 _ _ (γ.collar_subset i ⟨_, rfl⟩), h3]
        · simp [hi]
        · exact fun h => disjoint_left.1 (γ.collar_disjoint hi) ⟨_, rfl⟩ h
    · show F u (G _ _) = _
      rw [g4 _ x hx (hxi k), h4 u x hx hxi]

/-- **The annuli of a sutured manifold can be turned** by an isotopy. -/
theorem exists_turn (γ : SuturedManifold o) (α : Fin γ.numAnnuli → ℝ) :
    ∃ (F : C(unitInterval × M, M)) (μ : M ≃ₜ M),
      (ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ ∧ o.Preserves o μ ∧
        IsSuturedHomeomorph γ γ μ (.refl _) fun i => .mulLeft (Circle.exp (α i))) ∧
        (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = μ x) ∧
          ∀ u i z, F (u, γ.collar i (z, 0)) = γ.collar i (Circle.exp (u * α i) * z, 0) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ {t : ℝ} (ht : t ∈ Icc (-1) 1) : χ t = 1 := χ.one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (abs_le.2 ht))
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_turn_annuli γ α χ
  have hF {S : Set M} (hS : S ⊆ (𝓡∂ 3).boundary M)
      (hc : ∀ i z w t, γ.collar i (z, t) ∈ S → γ.collar i (w, t) ∈ S) : F 1 '' S = S := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases h : ∃ i, x ∈ range (γ.collar i)
      · obtain ⟨i, ⟨z, t⟩, rfl⟩ := h
        rw [h3]
        exact hc i z _ t hx
      · rwa [h4 1 x (hS hx) (not_exists.1 h)]
    · by_cases h : ∃ i, x ∈ range (γ.collar i)
      · obtain ⟨i, ⟨z, t⟩, rfl⟩ := h
        refine ⟨γ.collar i ((Circle.exp (1 * α i * χ t))⁻¹ * z, t), hc i z _ t hx, ?_⟩
        rw [h3, mul_inv_cancel_left]
      · exact ⟨x, hx, h4 1 x (hS hx) (not_exists.1 h)⟩
  have ho := o.preserves_of_diffeomorph_family F h1 (Diffeomorph.ext h2) 1
  refine ⟨⟨fun q => F q.1 q.2, h1.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩, (F 1).toHomeomorph,
    ⟨(F 1).contMDiff, ho, ?_, fun i z t ht => ?_,
      hF ?_ fun i z w t h => (γ.mem_rPlus_iff i (w, t)).2 ((γ.mem_rPlus_iff i (z, t)).1 h),
      hF ?_ fun i z w t h => (γ.mem_rMinus_iff i (w, t)).2 ((γ.mem_rMinus_iff i (z, t)).1 h)⟩,
    h2, fun x => rfl, fun u i z => ?_⟩
  · exact Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => (F 1).mdifferentiable (by simp) x) fun x _ => ho x
  · show F 1 _ = _
    simp [h3, hχ ht]
  · exact fun x hx => γ.boundary_eq ▸ Or.inl (Or.inl (Or.inl hx))
  · exact fun x hx => γ.boundary_eq ▸ Or.inl (Or.inl (Or.inr hx))
  · show F u _ = _
    rw [h3, hχ (by simp), mul_one]

end FurtherProofs.InstantonKnot

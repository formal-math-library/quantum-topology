/-
Isotopies of bands in the boundary of a 4-manifold extend to the 4-manifold.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CompactCollar
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Isotopy extension in the boundary of a 4-manifold

A smooth family of bands in the boundary of a 4-manifold is induced by an isotopy of the boundary
with compact support (`Skein.isotopyCarries_family`).  Over a collar this isotopy extends to the
4-manifold: at greater depth it runs for a shorter time, and from some depth on nothing moves.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_of_isotopyCarries`: an isotopy of the boundary
  extends over a collar.
* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_of_band_family`: the extension of a family of
  bands of the boundary.
* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_of_boundary_bands`: the same for bands given as
  maps into the 4-manifold.
-/

open Set Function Topology TopologicalSpace Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace (EuclideanHalfSpace 4) B]
  [IsManifold (𝓡∂ 4) ∞ B]

/-- An isotopy of the boundary with compact support extends over a collar, damped in the depth. -/
theorem exists_diffeomorph_of_isotopyCarries {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {c : EuclideanHalfSpace 1 × N → B}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) (hi : Injective c) {α : Type*}
    {A : Set α} {f f' : α → N} (h : IsotopyCarries (𝓡 3) A f f') :
    ∃ Ψ : B ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧
      (∀ x ∉ range c, Ψ x = x) ∧
      ∀ a ∈ A, Ψ (c (halfLineMk 0, f a)) = c (halfLineMk 0, f' a) := by
  have : IsManifold (𝓡∂ 4) 1 B := IsManifold.of_le (n := ∞) (by simp)
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Diffeomorph.refl _ _ _, fun o => o.preserves_diffeomorph_refl,
      fun _ _ => rfl, fun a _ => hN.elim (f a)⟩
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hA⟩ := h
  -- the isotopy is slower at greater depth
  let τ : ℝ → EuclideanHalfSpace 1 × N → ℝ := fun r z =>
    r * (1 - Real.smoothTransition (halfLineCoord z.1))
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × EuclideanHalfSpace 1 × N => τ p.1 p.2 :=
    contMDiff_fst.mul (contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp
      (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd))))
  let k : ((ℝ × N) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × N)) → ℝ →
      EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := fun Θ r z =>
    (z.1, (Θ (τ r z, z.2)).2)
  have hk : ∀ Θ, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 3))) ((𝓡∂ 1).prod (𝓡 3)) ∞
      fun p : ℝ × EuclideanHalfSpace 1 × N => k Θ p.1 p.2 := fun Θ =>
    (contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_snd.comp (Θ.contMDiff.comp
      (hτ.prodMk (contMDiff_snd.comp contMDiff_snd))))
  have hs1 : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rwa [Φ.apply_symm_apply, eq_comm] at this
  have hkl : ∀ Θ Θ' : (ℝ × N) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × N),
      (∀ p, (Θ' p).1 = p.1) → (∀ p, Θ (Θ' p) = p) → ∀ r z, k Θ r (k Θ' r z) = z := by
    intro Θ Θ' h h' r z
    have e : (τ r (k Θ' r z), (k Θ' r z).2) = Θ' (τ r z, z.2) := Prod.ext (h (τ r z, z.2)).symm rfl
    change ((k Θ' r z).1, (Θ (τ r (k Θ' r z), (k Θ' r z).2)).2) = z
    rw [e, h']
  obtain ⟨Ξ, hΞ, hΞ0, hΞc, hΞid⟩ := exists_diffeomorph_family_implant (I := 𝓡∂ 4) hi hc
    (C := (halfLineMk '' Icc 0 1) ×ˢ K) ((isCompact_Icc.image continuous_halfLineMk).prod hK)
    (hk Φ) (hk Φ.symm) (hkl Φ Φ.symm hs1 Φ.apply_symm_apply)
    (hkl Φ.symm Φ h1 Φ.symm_apply_apply) (fun z => by simp [k, τ, h0]) fun r z hz => by
      by_cases hK' : z.2 ∈ K
      · have h2 : 1 ≤ halfLineCoord z.1 := by
          by_contra h2
          exact hz ⟨⟨_, ⟨halfLineCoord_nonneg z.1, (not_le.1 h2).le⟩, halfLineMk_coord z.1⟩, hK'⟩
        simp [k, τ, h0, Real.smoothTransition.one_of_one_le h2]
      · simp [k, hKΦ _ _ hK']
  refine ⟨Ξ 1, fun o => o.preserves_of_diffeomorph_family Ξ hΞ (Diffeomorph.ext hΞ0) 1,
    fun x hx => hΞid 1 x fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩, fun a ha => ?_⟩
  rw [hΞc]
  simp [k, τ, hA a ha]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {j : M → B}

/-- **Isotopy extension in the boundary.**  A smooth family of bands in the boundary of a
4-manifold, inside an open set `W`, is induced by a diffeomorphism of the 4-manifold which is the
identity outside `W` and preserves orientations. -/
theorem exists_diffeomorph_of_band_family (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hi : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (j x))
    {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (𝓡 3) (G u)) {W : Set B} (hW : IsOpen W)
    (hGW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → j (G u i (s, t)) ∈ W) :
    ∃ Ψ : B ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧
      (∀ x ∉ W, Ψ x = x) ∧ ∀ i s t, |t| ≤ 1 → Ψ (j (G 0 i (s, t))) = j (G 1 i (s, t)) := by
  -- a collar over the bands of all times
  have hK : IsCompact (⋃ i, (fun p : ℝ × ℝ × ℝ => G p.1 i p.2) ''
      (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1)) := isCompact_iUnion fun i =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (hG i).continuous
  obtain ⟨N, c, hKN, hc, hci, hcW, hc0⟩ := exists_collar_of_isCompact hj hi hd hb hK hW (by
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨i, ⟨u, s, t⟩, ⟨hu, -, ht⟩, rfl⟩ := mem_iUnion.1 hx
    exact hGW u hu i s t (abs_le.2 ht))
  -- the isotopy of the bands inside the collar
  have hGN : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → G u i (s, t) ∈ N := fun u hu i s t ht => by
    have h := (hband u hu).apply_add_int i (Int.fract s) t ⌊s⌋
    rw [Int.fract_add_floor] at h
    rw [h]
    exact hKN (mem_iUnion.2 ⟨i, (u, Int.fract s, t), ⟨hu, ⟨Int.fract_nonneg s,
      (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, rfl⟩)
  obtain ⟨F, hF, hFb, hF0, hF1⟩ := exists_bands_opens_of_family hG hband hGN
  have hpi := Real.two_pi_pos.ne'
  obtain ⟨Ψ, ho, hid, hΨ⟩ := exists_diffeomorph_of_isotopyCarries hc hci
    (isotopyCarries_family (by simp) (G := fun u i (x : ℝ × ℝ) => F u i (x.1 / (2 * Real.pi), x.2))
      (fun i => (hF i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
        ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1 / (2 * Real.pi), p.2.2)))))
      fun u _ => (hFb u).isTwistedBandFamily)
  refine ⟨Ψ, ho, fun x hx => hid x fun h => hx (hcW h), fun i s t ht => ?_⟩
  have h := hΨ (i, 2 * Real.pi * s, t) ht
  simp only [hc0, mul_div_cancel_left₀ s hpi] at h
  rwa [hF0 i s t ht, hF1 i s t ht] at h

/-- Isotopy extension for a smooth family of bands given as maps into the 4-manifold with values
in its boundary. -/
theorem exists_diffeomorph_of_boundary_bands {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → B}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 4) ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u i p, (𝓡∂ 4).IsBoundaryPoint (F u i p))
    (hper : ∀ u i s t, F u i (s + 1, t) = F u i (s, t))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (F u i) (s, t)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 →
      F u i (s, t) = F u j (s', t') → i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k)
    {W : Set B} (hW : IsOpen W)
    (hFW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → F u i (s, t) ∈ W) :
    ∃ Ψ : B ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧
      (∀ x ∉ W, Ψ x = x) ∧ ∀ i s t, |t| ≤ 1 → Ψ (F 0 i (s, t)) = F 1 i (s, t) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary B) :=
    BoundaryChart.boundaryChartedSpace 4 B
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 4 B
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary B) := BoundaryChart.isManifold_boundary 4 B
  have hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (Subtype.val : (𝓡∂ 4).boundary B → B) :=
    BoundaryChart.contMDiff_subtypeVal (n := 4) cs hcs
  have hjd : ∀ x, Injective
      (mfderiv (𝓡 3) (𝓡∂ 4) (Subtype.val : (𝓡∂ 4).boundary B → B) x) := fun x v w h => by
    have h' := (BoundaryChart.mfderiv_subtypeVal (n := 4) cs hcs x v).symm.trans
      (h.trans (BoundaryChart.mfderiv_subtypeVal (n := 4) cs hcs x w))
    rw [← BoundaryChartChange.dropZero_insertZero (n := 4) v, h',
      BoundaryChartChange.dropZero_insertZero (n := 4) w]
  let G : ℝ → Fin n → ℝ × ℝ → (𝓡∂ 4).boundary B := fun u i p => ⟨F u i p, hb u i p⟩
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2 :=
    fun i x => (contMDiffWithinAt_boundary_iff (m := 3) hcs).2 (hF i x)
  refine exists_diffeomorph_of_band_family hj Subtype.val_injective hjd (fun x => x.2) hG
    (fun u hu => ⟨fun i => ?_, fun i s t => Subtype.ext (hper u i s t), fun i s t ht => ?_,
      fun i j s t s' t' ht ht' h => hinj u hu i j s t s' t' ht ht' (congrArg Subtype.val h),
      fun i s t _ => ?_⟩) hW hFW
  · exact (hG i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  · have h := mfderiv_comp (s, t) ((hj (G u i (s, t))).mdifferentiableAt (by simp))
      (((hG i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p => (u, p))).mdifferentiableAt (by simp))
    exact .of_comp (h ▸ hd u hu i s t ht)
  · exact BoundarylessManifold.isInteriorPoint

end FurtherNotions.RelativeHandlebody

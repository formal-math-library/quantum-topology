/-
Lemmas only: the angle and the least generator of the frames of upper bands.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.UpperBands
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# The angle of the frames of upper bands

The angle of an open book, read backwards, is an angle of the frames of upper bands.  Their least
generator consists of the crossing of the last lower circle with the meridian and the tops of the
middles of the tunnels.  The angle and the generator are the same for all frames with these bands.

## Main results

* `FurtherProofs.ContactClass.IsUpperBands.exists_angle`
-/

open Set Function Topology Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Diag FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ}
  {oM : Manifold.Orientation (𝓡 3) M} {H : ℝ → M ≃ₜ M} {G : Fin d → ℝ × ℝ → M} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M}

/-- **The angle and the least generator** of the frames of upper bands. -/
theorem IsUpperBands.exists_angle (h : IsPageTunnels θ H T G)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ)
    (hC : SurfaceCollar oM (backTube T) (pageTunnel H G) oX C) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a₀ θ₀ : ℝ}
    {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S} {b : Circle → S} {δ : ℝ}
    {σ : ℝ × ℝ → ℝ}
    (R : IsUpperBands θ (backTube T) (pageTunnel H G) (level C ∘ Φ) a₀ θ₀ α B b δ σ) :
    ∃ (A : C(S, Circle)) (c : Fin (d + 1) → Circle),
      (∀ p, (A p : ℂ) = -conj (θ (level C (Φ p)))) ∧
      ∀ (F : WindingFrame S (d + 1)) (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
        (range (α (Fin.last d)) ∪ upperArcs θ (level C ∘ Φ) B ∪
          B (Fin.last d) '' (Icc θ₀ (2 * π) ×ˢ {0}))),
        F.μ = Fin.last d → F.lower = (fun i => D.map 1 ∘ α i) → F.s₀ = θ₀ →
        (∀ j s, F.band j (s, 0) = B j (s, 0)) → range F.long = range b →
        (∃ r : ℝ → ℝ, Continuous r ∧ (∀ s, r (s + 2 * π) = r s + 2 * π) ∧
          ∀ p s, θ (level C (Φ p)) = -(Circle.exp (-s) : ℂ) →
            F.map (D.map 1 p) = Circle.exp (r s)) →
        IsFrameAngle F (Fin.last d) A ∧ IsLeastTuple F A c := by
  obtain ⟨A₀, hA₀, hA₀s, hA₀T, hA₀φ⟩ := exists_backAngle h hθ
  have hιc : Continuous (level C ∘ Φ) :=
    (contMDiff_level hC.isLocalDiffeomorph).continuous.comp Φ.continuous
  have hιi : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (hC.injective e))
  have hout : ∀ p, (level C ∘ Φ) p ∉ ⋃ j, range (K j) := fun p => hC.mem_complement _
  let A : C(S, Circle) := ⟨fun p => A₀ ((level C ∘ Φ) p), continuous_induced_rng.2
    (hA₀s.continuousOn.comp_continuous hιc hout)⟩
  have hA : ∀ p, (A p : ℂ) = -conj (θ ((level C ∘ Φ) p)) := fun p => hA₀ _ (hout p)
  have hA1 : ∀ p, A p = 1 ↔ p ∈ range (α (Fin.last d)) := fun p => by
    rw [R.mem_last_iff, ← Circle.coe_eq_one, hA, neg_eq_iff_eq_neg]
    exact ⟨fun h => by rw [← Complex.conj_conj (θ _), h, map_neg, map_one],
      fun h => by rw [h, map_neg, map_one]⟩
  have hr : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  have him : ∀ p, (A p : ℂ).im = (θ ((level C ∘ Φ) p)).im := fun p => by simp [hA]
  -- the angle on the cores about the tunnels
  have hAφ : ∀ {x j u}, (level C ∘ Φ) x = pageTunnel H G j (Surgery.sidePoint 0 u) →
      A x = Circle.exp (-Real.arctan (√(sideSq 0) * (u : ℂ).re)) := fun {x j u} e => by
    show A₀ _ = _
    rw [e, hA₀φ]
    simp [Surgery.sidePoint]
  have hneg : ∀ {x j u}, (level C ∘ Φ) x = pageTunnel H G j (Surgery.sidePoint 0 u) →
      ((A x : ℂ).im < 0 ↔ 0 < (u : ℂ).re) := fun {x j u} e => by
    rw [hAφ e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg_iff_pos,
      Real.sin_arctan_pos, mul_pos_iff_of_pos_left hr]
  have hcore : ∀ j : Fin d, (level C ∘ Φ) '' range (graphCircle (B j.castSucc) 0) =
      range fun u => pageTunnel H G j (Surgery.sidePoint 0 u) := fun j => by
    rw [R.isRadialBands.level_core, upperCircle, Fin.snoc_castSucc]
  have hside : ∀ (j : Fin d) u, ∃ v,
      (level C ∘ Φ) (graphCircle (B j.castSucc) 0 u) = pageTunnel H G j (Surgery.sidePoint 0 v) :=
    fun j u => by
      obtain ⟨v, hv⟩ := (hcore j).subset (mem_image_of_mem _ (mem_range_self u))
      exact ⟨v, hv.symm⟩
  have htop : ∀ j : Fin d, ∃ u, (level C ∘ Φ) (graphCircle (B j.castSucc) 0 u) =
      pageTunnel H G j (Surgery.sidePoint 0 1) := fun j => by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (hcore j).symm.subset (mem_range_self 1)
    exact ⟨u, hu⟩
  choose v hv using htop
  refine ⟨A, Fin.snoc v 1, hA, fun F D hFμ hlow hs₀ hband hlong ⟨r, hr0, hr2, hmap⟩ => ?_⟩
  have hFc : ∀ j, F.core j = graphCircle (B j) 0 := fun j => graphCircle_zero_congr (hband j)
  -- the lower circles where the isotopy is at rest
  have hfix : ∀ p ∈ range (α (Fin.last d)) ∪ upperArcs θ (level C ∘ Φ) B ∪
      B (Fin.last d) '' (Icc θ₀ (2 * π) ×ˢ {0}), ∀ i, p ∈ range (F.lower i) ↔ p ∈ range (α i) :=
    fun p hp i => by
      rw [hlow]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, (D.map 1).injective (hw.trans (D.map_eq_self 1 p hp).symm)⟩
      · rintro ⟨w, rfl⟩
        exact ⟨w, D.map_eq_self 1 _ hp⟩
  have hone : ∀ p, A p = 1 ↔ p ∈ range (F.lower (Fin.last d)) := fun p => by
    rw [hA1]
    refine ⟨fun hp => (hfix p (Or.inl (Or.inl hp)) _).2 hp, ?_⟩
    rw [hlow]
    rintro ⟨w, rfl⟩
    exact ⟨w, (D.map_eq_self 1 _ (Or.inl (Or.inl (mem_range_self w)))).symm⟩
  have hsymm : ∀ t p, A p = 1 → (D.map t).symm p = p := fun t p hp =>
    (D.map t).injective (((D.map t).apply_symm_apply p).trans
      (D.map_eq_self t p (Or.inl (Or.inl ((hA1 p).1 hp)))).symm)
  have hangle : IsFrameAngle F (Fin.last d) A := by
    refine ⟨hone, fun j hj u => ?_, fun u => ?_, ?_, fun i s hs hm => ?_, fun u hu => ?_,
      fun p => (D.map p.1).symm p.2, r, D.contMDiff_symm.continuous, fun p => ?_, fun t p hp => ?_,
      fun t p hp hp' => hp ?_, hr0, hr2, fun p s hp => ?_⟩
    · rw [hFμ] at hj
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      obtain ⟨w, hw⟩ := hside j u
      rw [hFc, hAφ hw]
      intro e
      have h1 := congrArg (fun z : Circle => (z : ℂ).re) e
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Circle.coe_neg,
        Circle.coe_one, Complex.neg_re, Complex.one_re] at h1
      linarith [Real.cos_arctan_pos (√(sideSq 0) * (w : ℂ).re)]
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.core_exp, hFμ, hband]
      show A₀ ((level C ∘ Φ) _) = _
      rw [R.isRadialBands.level_band (s, 0) (by simp), hA₀T, R.isRadialBands.angle_zero]
    · rw [hs₀]
      exact ⟨by linarith [R.angle_mem.1, Real.pi_pos], by linarith [R.angle_mem.2, Real.pi_pos]⟩
    · rw [hs₀] at hs
      have h1 := ((F.isRadial F.μ).mem_iff i (s, 0) (by simp)).2 hm
      rw [hFμ, hband, ← (R.isRadialBands.isBand _).periodic] at h1
      have h2 : s + 2 * π ∈ Ico θ₀ (2 * π) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact R.notMem_meridian i _ h2
        ((hfix _ (Or.inr ⟨(s + 2 * π, 0), ⟨Ico_subset_Icc_self h2, rfl⟩, rfl⟩) i).1 h1)
    · obtain ⟨w, hw⟩ := hlong.subset (mem_range_self u)
      obtain ⟨a, ha⟩ := R.isRadialBands.level_long.subset (mem_range_self w)
      have h1 := (hone _).2 hu
      rw [← hw] at h1
      change A₀ ((level C ∘ Φ) (b w)) = 1 at h1
      rw [← ha, hA₀T] at h1
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
      have h2 := R.angle_mem
      rw [hn] at h2
      have h3 : (0 : ℝ) < n := by nlinarith [h2.1, Real.pi_pos]
      have h4 : (n : ℝ) < 1 := by nlinarith [h2.2, Real.pi_pos]
      have h3' : 0 < n := by exact_mod_cast h3
      have h4' : n < 1 := by exact_mod_cast h4
      omega
    · exact (D.map 0).injective (((D.map 0).apply_symm_apply p).trans (D.map_zero p).symm)
    · exact hsymm t p hp
    · have h1 := (D.map t).apply_symm_apply p
      rw [D.map_eq_self t _ (Or.inl (Or.inl ((hA1 _).1 hp')))] at h1
      rwa [h1] at hp'
    · have h1 : A ((D.map 1).symm p) = Circle.exp s := hp
      have h2 := hmap ((D.map 1).symm p) s (by
        rw [Circle.exp_neg, Circle.coe_inv_eq_conj, ← h1, hA, map_neg, Complex.conj_conj, neg_neg]
        rfl)
      rwa [(D.map 1).apply_symm_apply] at h2
  -- the upper halves of the cores about the tunnels
  have hup : ∀ {j : Fin d} {u w}, (level C ∘ Φ) (graphCircle (B j.castSucc) 0 u) =
      pageTunnel H G j (Surgery.sidePoint 0 w) → 0 < (w : ℂ).re → ∀ i,
      graphCircle (B j.castSucc) 0 u ∈ range (F.lower i) ↔
        graphCircle (B j.castSucc) 0 u ∈ range (α i) := fun {j u w} e hw =>
    hfix _ (Or.inl (Or.inr ⟨by
      have h1 := (hneg e).2 hw
      rw [him] at h1
      exact h1.le, mem_iUnion.2 ⟨j, mem_range_self u⟩⟩))
  refine ⟨hangle, ⟨Equiv.refl _, fun j => ?_⟩, fun j hj => ?_, fun j hj i u hu hlt => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      have h1 := hangle.core_self 1
      rw [hFμ] at h1
      simpa using (hone _).1 h1
    | cast j =>
      rw [Fin.snoc_castSucc, hFc]
      exact (hup (hv j) (by simp) _).2 ((R.mem_top_iff j j _ 1 (by simp) (hv j)).2 ⟨rfl, rfl⟩)
  · rw [hFμ] at hj
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    rw [Fin.snoc_castSucc, hFc]
    exact (hneg (hv j)).2 (by simp)
  · rw [hFμ] at hj
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    have hinj := (F.isSmoothEmbedding_core j.castSucc).isEmbedding.injective
    rw [hFc] at hu hlt hinj
    obtain ⟨w, hw⟩ := hside j u
    have hre := (hneg hw).1 hlt
    have h1 := (hup hw hre i).1 hu
    have hi : i ≠ Fin.last d := by
      rintro rfl
      rw [(hA1 _).2 h1] at hlt
      simp at hlt
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    obtain ⟨-, rfl⟩ := (R.mem_top_iff i j _ w hre hw).1 h1
    rw [Fin.snoc_castSucc]
    exact hinj (hιi (hw.trans (hv j).symm))

end FurtherProofs.ContactClass

end

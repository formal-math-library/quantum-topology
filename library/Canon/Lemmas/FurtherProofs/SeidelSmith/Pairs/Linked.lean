import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Comparison
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.End

/-!
# Pairs of submanifolds linked to pairs that are exact for a potential

## Main results

* `SeidelSmith.IsPairOf.isSame_of_linkedAlong`: a pair is the same as each pair, exact for a
  potential, to which its two submanifolds are linked along one path.
-/

open Set Function Module EmbeddedKahler HeegaardFloer FurtherTheory.SymplecticKhovanov
open SeidelSmith.Transport SymplecticKhovanov FurtherProofs.SeidelSmith
open Real (smoothTransition)
open scoped ContDiff Manifold

namespace SeidelSmith

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {S : Set T} {P : MarkedPair T} {m : ℕ}
  {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {A B K₀ K₁ : Set (Slice m)}
  {a b b₀ b₁ : Slice m → ℝ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin (2 * m) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω X]

/-- **Pairs that are linked to a pair for a potential.**  If two graded submanifolds are linked
along one path to submanifolds that are exact for a potential, then their pairs are the same as the
pair of these. -/
theorem IsPairOf.isSame_of_linkedAlong (hm : 1 ≤ m) {p : Path x y} {γ : ℝ → Fin (2 * m) → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (hp : HasTrace γ p) (h₀ : LinkedAlong p A a K₀ b₀)
    (h₁ : LinkedAlong p B b K₁ b₁) {Ψ : Slice m → ℝ} {ι : X → Slice m}
    {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) X} {deg : X → ℤ} (hr : range ι = fibre m (γ 1))
    (h : IsPotentialPair m (fibreVolume m) Ψ K₀ b₀ K₁ b₁ ι J deg) {v : ℝ × Slice m → T}
    (hv : ContDiff ℝ ∞ v) (hS : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ fibre m (γ r), v (r, y) ∈ S)
    (hP : IsPairOf m (fibreVolume m) (fibre m (γ 0)) A a B b (fun y => v (0, y)) P) :
    P.IsSame S ⟨2 * m, X, J, ι ⁻¹' K₀, ι ⁻¹' K₁, deg, fun x => v (1, ι x)⟩ 0 := by
  have hG := isTameFamily_fibreEquation hm
  have hη := isVolumeFamily_fibreEquation hm
  have hlev := level_fibreEquation hm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hι := h.isKahlerEmbedding.1.contMDiff
  have hinj : ∀ r ∈ Icc (0 : ℝ) 1, Injective (γ r) := fun r hr => (hp ⟨r, hr⟩).1
  have hy : IsConfigurationOf (γ 1) y := by simpa using hp 1
  -- the two submanifolds at the start
  obtain ⟨hA, hB, hsA, hsB⟩ : (∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ A, ∀ v ∈ tangent A y,
      liouvilleForm y v = fderiv ℝ k y v) ∧ (∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ B,
        ∀ v ∈ tangent B y, liouvilleForm y v = fderiv ℝ k y v) ∧ IsSpherePower m A ∧
          IsSpherePower m B := by
    obtain ⟨_, _, _, _, _, -, -, -, -, hf, -⟩ := h₀
    cases hP with | mk _ hB h =>
    obtain ⟨k, hk, hkA⟩ := exists_contDiff_primitive h.isGradedLagrangian_fst
      hf.isCompact.isClosed
    obtain ⟨f', θ', hf', -⟩ := id hB
    obtain ⟨k', hk', hkB⟩ := hf'.toIsExactPath.start.exists_primitive
    exact ⟨⟨k, hk, fun y hy v hv => (hkA y hy v hv).symm⟩, ⟨k', hk', fun y hy v hv =>
      (hkB y hy v hv).symm⟩, h.isSpherePower_fst,
        isSpherePower_of_areJoined hB.symm h.isSpherePower_snd⟩
  have hΨ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => γ 1) univ 1 fun _ => Ψ := by
    obtain ⟨R, hR⟩ := h.flat
    refine ⟨h.contDiff.comp contDiff_snd, fun _ _ z hz w hw hw0 => ?_, one_pos, R,
      fun _ _ z hz hRz => ?_⟩
    · refine h.levi_pos z (hr ▸ hlev (γ 1) ▸ hz) w ?_ hw0
      rw [hr, ← hlev]
      exact (hG.mem_tangent_iff (hinj 1 h1) hz w).2 hw
    · rw [hR z (hr ▸ hlev (γ 1) ▸ hz) hRz, one_mul]
  -- the pair for the potential comes from a flat one
  obtain ⟨C, hC, hJ⟩ := h.isTamedFor
  obtain ⟨g, e, K₀', K₁', a₀, a₁, J', hg, hg0, hgm, hge, hj₀, hj₁, hK, hJJ', e₀, e₁⟩ :=
    exists_isRegularPair_of_linkedAlong hm h₀ h₁ hA hB hy hΨ h.isExactFor_fst h.isExactFor_snd
      h.isKahlerEmbedding hr hC hJ h.isRegularFor fun q hq => hr ▸ h.hasAngleDegree q hq
  have hA' := hj₀.areJoined hm hγ hp (.refl p)
  have hB' := hj₁.areJoined hm hγ hp (.refl p)
  have hpair : IsSpherePair m (fibreVolume m) K₀' a₀ K₁' a₁ ι J' (deg ∘ e) := by
    obtain ⟨hp₀, hg₀⟩ := areJoined_right hA'
    obtain ⟨hp₁, hg₁⟩ := areJoined_right hB'
    exact ⟨hr.symm ▸ hK, rfl, h.isVolumeFormOn, hr ▸ isGradedLagrangian_of_isExactPath hp₀ hg₀,
      hr ▸ isGradedLagrangian_of_isExactPath hp₁ hg₁, isSpherePower_of_areJoined hA' hsA,
      isSpherePower_of_areJoined hB' hsB⟩
  have hQ : IsPairOf m (fibreVolume m) (fibre m (γ 1)) K₀' a₀ K₁' a₁ (fun y => v (1, y))
      ⟨2 * m, X, J', ι ⁻¹' K₀', ι ⁻¹' K₁', deg ∘ e, fun x => v (1, ι x)⟩ :=
    .mk hr hB'.right hpair
  -- the path, the family of diffeomorphisms of the last fibre, and the last of them
  have s₁ : P.IsSame S ⟨2 * m, X, J', ι ⁻¹' K₀', ι ⁻¹' K₁', deg ∘ e, fun x => v (1, ι x)⟩ 0 := by
    simp only [← hlev] at hA' hB' hP hQ hS
    exact hP.isSame hG hη (finrank_slice_eq_add m) hγ hinj hA' hB' hv hS hQ
  have s₂ : MarkedPair.IsSame S
      ⟨2 * m, X, J', ι ⁻¹' K₀', ι ⁻¹' K₁', deg ∘ e, fun x => v (1, ι x)⟩
      ⟨2 * m, X, J', ι ⁻¹' K₀', ι ⁻¹' K₁', deg ∘ e, fun x => v (1, ι (e x))⟩ 0 := by
    have hw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (2 * m) → ℂ)) 𝓘(ℝ, T) ∞
        fun q : ℝ × X => v (1, g (smoothTransition q.1) (ι q.2)) :=
      (hv.comp (contDiff_const.prodMk (hg.comp ((smoothTransition.contDiff.comp
        contDiff_fst).prodMk contDiff_snd)))).contMDiff.comp
          (contMDiff_fst.prodMk_space (hι.comp contMDiff_snd))
    have h2 := MarkedPair.IsSame.isotopy (S := S) (hr ▸ hlev (γ 1) ▸ hG.isRegularFibre (hinj 1 h1))
      hpair hpair (hr ▸ hB'.right) hw fun q => hS 1 h1 _ (hgm _ (smoothTransition_mem _)
        (hr ▸ mem_range_self _))
    simpa only [smoothTransition.zero, smoothTransition.one, hg0 (hr ▸ mem_range_self _), id,
      ← hge] using h2
  have s₃ : MarkedPair.IsSame S
      ⟨2 * m, X, J', ι ⁻¹' K₀', ι ⁻¹' K₁', deg ∘ e, fun x => v (1, ι (e x))⟩
      ⟨2 * m, X, J, ι ⁻¹' K₀, ι ⁻¹' K₁, deg, fun x => v (1, ι x)⟩ 0 := by
    have h2 := MarkedPair.IsSame.transport (S := S) hpair e hJJ' (deg' := deg) (fun _ _ => rfl)
      (v := fun x => v (1, ι x)) (hv.contMDiff.comp (contMDiff_const.prodMk_space hι)) fun x =>
        hS 1 h1 _ (hr ▸ mem_range_self x)
    rwa [e₀, e₁] at h2
  exact (s₁.trans s₂).trans s₃

end SeidelSmith
